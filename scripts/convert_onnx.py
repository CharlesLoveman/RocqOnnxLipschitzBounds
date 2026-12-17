#!/usr/bin/env python3
"""Convert an ONNX ReLU network using MatMul/Add/Sub/Flatten into an opset-23
Gemm/Relu-only ONNX model compatible with the verified Rocq Lipschitz tool.

Zero third-party Python dependencies (pure-Python protobuf wire codec).

Usage:
    python3 scripts/convert_onnx.py <input.onnx> <output.onnx>
"""

import math
import struct
import sys
from collections import Counter


# ---------------------------------------------------------------------------
# Minimal protobuf wire-format reader / writer
# ---------------------------------------------------------------------------

def read_varint(buf, pos):
    res = 0
    shift = 0
    while True:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if not (b & 0x80):
            return res, pos
        shift += 7


def encode_varint(v):
    if v < 0:
        v &= (1 << 64) - 1
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def encode_tag(field_num, wire_type):
    return encode_varint((field_num << 3) | wire_type)


def encode_bytes(field_num, data):
    return encode_tag(field_num, 2) + encode_varint(len(data)) + data


def encode_string(field_num, s):
    return encode_bytes(field_num, s.encode("utf-8"))


def encode_int64(field_num, v):
    return encode_tag(field_num, 0) + encode_varint(v)


def encode_float(field_num, v):
    return encode_tag(field_num, 5) + struct.pack("<f", v)


def parse_fields(buf):
    """Return list of (field_num, wire_type, raw_value)."""
    pos = 0
    n = len(buf)
    fields = []
    while pos < n:
        tag, pos = read_varint(buf, pos)
        fnum = tag >> 3
        wtype = tag & 7
        if wtype == 0:
            val, pos = read_varint(buf, pos)
            fields.append((fnum, wtype, val))
        elif wtype == 1:
            val = buf[pos:pos + 8]
            pos += 8
            fields.append((fnum, wtype, val))
        elif wtype == 2:
            ln, pos = read_varint(buf, pos)
            val = buf[pos:pos + ln]
            pos += ln
            fields.append((fnum, wtype, val))
        elif wtype == 5:
            val = buf[pos:pos + 4]
            pos += 4
            fields.append((fnum, wtype, val))
        else:
            raise ValueError(f"Unsupported protobuf wire type {wtype}")
    return fields


def decode_packed_varints(b):
    pos = 0
    out = []
    while pos < len(b):
        v, pos = read_varint(b, pos)
        out.append(v)
    return out


def signed_int64(v):
    return v - (1 << 64) if v >= (1 << 63) else v


# ---------------------------------------------------------------------------
# ONNX message helpers (preserving all tensor data bit-for-bit)
# ---------------------------------------------------------------------------

def parse_tensor_proto(buf):
    dims = []
    data_type = None
    name = None
    float_data_raw = bytearray()
    raw_data = None
    extra = []
    for fnum, wtype, val in parse_fields(buf):
        if fnum == 1:
            if wtype == 0:
                dims.append(signed_int64(val))
            elif wtype == 2:
                dims.extend(signed_int64(x) for x in decode_packed_varints(val))
        elif fnum == 2 and wtype == 0:
            data_type = val
        elif fnum == 4:
            if wtype == 5:
                float_data_raw.extend(val)
            elif wtype == 2:
                float_data_raw.extend(val)
        elif fnum == 8 and wtype == 2:
            name = val.decode("utf-8")
        elif fnum == 9 and wtype == 2:
            raw_data = val
        else:
            extra.append((fnum, wtype, val))
    return {
        "dims": dims,
        "data_type": data_type,
        "name": name,
        "float_data_raw": bytes(float_data_raw),
        "raw_data": raw_data,
        "extra": extra,
    }


def encode_tensor_proto(t):
    out = bytearray()
    for d in t["dims"]:
        out.extend(encode_int64(1, d))
    if t["data_type"] is not None:
        out.extend(encode_int64(2, t["data_type"]))
    if t["float_data_raw"]:
        out.extend(encode_bytes(4, t["float_data_raw"]))
    if t["name"] is not None:
        out.extend(encode_string(8, t["name"]))
    if t["raw_data"] is not None:
        out.extend(encode_bytes(9, t["raw_data"]))
    for fnum, wtype, val in t["extra"]:
        if wtype == 0:
            out.extend(encode_int64(fnum, val))
        elif wtype == 1:
            out.extend(encode_tag(fnum, 1) + val)
        elif wtype == 2:
            out.extend(encode_bytes(fnum, val))
        elif wtype == 5:
            out.extend(encode_tag(fnum, 5) + val)
    return bytes(out)


def make_identity_tensor(name, n):
    vals = []
    for i in range(n):
        for j in range(n):
            vals.append(1.0 if i == j else 0.0)
    raw = b"".join(struct.pack("<f", v) for v in vals)
    return {
        "dims": [n, n],
        "data_type": 1,  # FLOAT
        "name": name,
        "float_data_raw": b"",
        "raw_data": raw,
        "extra": [],
    }


def parse_value_info(buf):
    name = None
    elem_type = None
    dims = []
    for fnum, wtype, val in parse_fields(buf):
        if fnum == 1 and wtype == 2:
            name = val.decode("utf-8")
        elif fnum == 2 and wtype == 2:
            for tf, tw, tv in parse_fields(val):
                if tf == 1 and tw == 2:  # tensor_type
                    for ttf, ttw, ttv in parse_fields(tv):
                        if ttf == 1 and ttw == 0:
                            elem_type = ttv
                        elif ttf == 2 and ttw == 2:  # shape
                            for sf, sw, sv in parse_fields(ttv):
                                if sf == 1 and sw == 2:  # dim
                                    for df, dw, dv in parse_fields(sv):
                                        if df == 1 and dw == 0:
                                            dims.append(signed_int64(dv))
    return {"name": name, "elem_type": elem_type, "dims": dims}


def encode_value_info(v):
    shape_bytes = bytearray()
    for d in v["dims"]:
        dim_msg = encode_int64(1, d)
        shape_bytes.extend(encode_bytes(1, dim_msg))
    tensor_type = bytearray()
    if v["elem_type"] is not None:
        tensor_type.extend(encode_int64(1, v["elem_type"]))
    tensor_type.extend(encode_bytes(2, bytes(shape_bytes)))
    type_proto = encode_bytes(1, bytes(tensor_type))
    out = bytearray()
    if v["name"] is not None:
        out.extend(encode_string(1, v["name"]))
    out.extend(encode_bytes(2, type_proto))
    return bytes(out)


def parse_attribute(buf):
    name = None
    atype = None
    f_val = None
    i_val = None
    for fnum, wtype, val in parse_fields(buf):
        if fnum == 1 and wtype == 2:
            name = val.decode("utf-8")
        elif fnum == 20 and wtype == 0:
            atype = val
        elif fnum == 2 and wtype == 5:
            f_val = struct.unpack("<f", val)[0]
        elif fnum == 3 and wtype == 0:
            i_val = signed_int64(val)
    return {"name": name, "type": atype, "f": f_val, "i": i_val, "raw": buf}


def encode_attr_float(name, val):
    return encode_string(1, name) + encode_float(2, val) + encode_int64(20, 1)


def encode_attr_int(name, val):
    return encode_string(1, name) + encode_int64(3, val) + encode_int64(20, 2)


def parse_node(buf):
    inputs = []
    outputs = []
    name = None
    op_type = None
    attrs = []
    for fnum, wtype, val in parse_fields(buf):
        if fnum == 1 and wtype == 2:
            inputs.append(val.decode("utf-8"))
        elif fnum == 2 and wtype == 2:
            outputs.append(val.decode("utf-8"))
        elif fnum == 3 and wtype == 2:
            name = val.decode("utf-8")
        elif fnum == 4 and wtype == 2:
            op_type = val.decode("utf-8")
        elif fnum == 5 and wtype == 2:
            attrs.append(parse_attribute(val))
    return {
        "input": inputs,
        "output": outputs,
        "name": name,
        "op_type": op_type,
        "attrs": attrs,
    }


def encode_node(n):
    out = bytearray()
    for inp in n["input"]:
        out.extend(encode_string(1, inp))
    for o in n["output"]:
        out.extend(encode_string(2, o))
    if n["name"] is not None:
        out.extend(encode_string(3, n["name"]))
    if n["op_type"] is not None:
        out.extend(encode_string(4, n["op_type"]))
    for a in n["attrs"]:
        out.extend(encode_bytes(5, a["raw"]))
    return bytes(out)


def make_gemm_node(name, inputs, output, alpha=1.0, beta=1.0, transA=0, transB=0):
    attrs = [
        {"name": "alpha", "type": 1, "f": alpha, "i": None, "raw": encode_attr_float("alpha", alpha)},
        {"name": "beta", "type": 1, "f": beta, "i": None, "raw": encode_attr_float("beta", beta)},
        {"name": "transA", "type": 2, "f": None, "i": transA, "raw": encode_attr_int("transA", transA)},
        {"name": "transB", "type": 2, "f": None, "i": transB, "raw": encode_attr_int("transB", transB)},
    ]
    return {
        "input": list(inputs),
        "output": [output],
        "name": name,
        "op_type": "Gemm",
        "attrs": attrs,
    }


# ---------------------------------------------------------------------------
# Graph transformation: Flatten/Sub/MatMul/Add -> Gemm/Relu (opset 23)
# ---------------------------------------------------------------------------

def flatten_dims(dims, axis=1):
    if len(dims) <= 2:
        return dims
    d0 = math.prod(dims[:axis]) if axis > 0 else 1
    d1 = math.prod(dims[axis:])
    return [d0, d1]


def convert_model(in_bytes):
    graph_bytes = None
    for fnum, wtype, val in parse_fields(in_bytes):
        if fnum == 7 and wtype == 2:
            graph_bytes = val
    if graph_bytes is None:
        raise ValueError("ModelProto has no graph")

    nodes = []
    graph_name = "converted_graph"
    inits = []
    inputs = []
    outputs = []

    for fnum, wtype, val in parse_fields(graph_bytes):
        if fnum == 1 and wtype == 2:
            nodes.append(parse_node(val))
        elif fnum == 2 and wtype == 2:
            graph_name = val.decode("utf-8")
        elif fnum == 5 and wtype == 2:
            inits.append(parse_tensor_proto(val))
        elif fnum == 11 and wtype == 2:
            inputs.append(parse_value_info(val))
        elif fnum == 12 and wtype == 2:
            outputs.append(parse_value_info(val))

    # 1. Remove legacy IR-v3 duplicate inputs that are actually initializers
    init_names = {t["name"] for t in inits}
    inputs = [v for v in inputs if v["name"] not in init_names]
    init_map = {t["name"]: t for t in inits}
    input_map = {v["name"]: v for v in inputs}

    # 2. Drop Flatten nodes and reshape >2D inputs / upstream initializers to 2D
    flatten_axis = {}
    for n in nodes:
        if n["op_type"] == "Flatten":
            axis = 1
            for a in n["attrs"]:
                if a["name"] == "axis" and a["i"] is not None:
                    axis = a["i"]
            flatten_axis[n["output"][0]] = (n["input"][0], axis)

    if flatten_axis:
        # Reshape any >2D graph inputs and initializers to 2D using the first Flatten axis
        axis0 = next(iter(flatten_axis.values()))[1]
        for v in inputs:
            if len(v["dims"]) > 2:
                v["dims"] = flatten_dims(v["dims"], axis0)
        for t in inits:
            if len(t["dims"]) > 2:
                t["dims"] = flatten_dims(t["dims"], axis0)

    # Rewire Flatten outputs -> Flatten inputs and remove Flatten nodes
    remap = {}
    new_nodes = []
    for n in nodes:
        n["input"] = [remap.get(x, x) for x in n["input"]]
        if n["op_type"] == "Flatten":
            remap[n["output"][0]] = n["input"][0]
        else:
            new_nodes.append(n)
    # Also update graph outputs if a Flatten was the final node
    for o in outputs:
        if o["name"] in remap:
            o["name"] = remap[o["name"]]
    nodes = new_nodes

    # Track tensor shapes as we rewrite ops to Gemm
    shapes = {}
    for v in inputs:
        shapes[v["name"]] = list(v["dims"])
    for t in inits:
        shapes[t["name"]] = list(t["dims"])

    # Count consumers of each tensor name for MatMul+Add fusion
    use_count = Counter()
    for n in nodes:
        for inp in n["input"]:
            use_count[inp] += 1
    for o in outputs:
        use_count[o["name"]] += 1

    # Helper to get/create an n x n identity initializer
    identity_inits = {}

    def get_identity(n_dim):
        if n_dim not in identity_inits:
            nm = f"__lip_eye_{n_dim}"
            t = make_identity_tensor(nm, n_dim)
            inits.append(t)
            init_map[nm] = t
            shapes[nm] = [n_dim, n_dim]
            identity_inits[n_dim] = nm
        return identity_inits[n_dim]

    # 3. Rewrite MatMul+Add, MatMul, Add, Sub -> Gemm
    out_nodes = []
    i = 0
    while i < len(nodes):
        n = nodes[i]
        op = n["op_type"]

        # Pattern 1: MatMul(A, B) -> Y followed immediately by Add(Y, C) or Add(C, Y)
        if (
            op == "MatMul"
            and i + 1 < len(nodes)
            and nodes[i + 1]["op_type"] == "Add"
            and use_count[n["output"][0]] == 1
            and n["output"][0] in nodes[i + 1]["input"]
        ):
            nxt = nodes[i + 1]
            y_name = n["output"][0]
            a_name, b_name = n["input"][0], n["input"][1]
            c_name = nxt["input"][1] if nxt["input"][0] == y_name else nxt["input"][0]
            gemm = make_gemm_node(
                name=nxt["name"] or n["name"] or f"Gemm_{i}",
                inputs=[a_name, b_name, c_name],
                output=nxt["output"][0],
                alpha=1.0,
                beta=1.0,
                transA=0,
                transB=0,
            )
            out_nodes.append(gemm)
            if a_name in shapes and b_name in shapes:
                shapes[nxt["output"][0]] = [shapes[a_name][0], shapes[b_name][1]]
            i += 2
            continue

        # Pattern 2: standalone MatMul(A, B) -> Gemm(A, B)
        if op == "MatMul":
            a_name, b_name = n["input"][0], n["input"][1]
            gemm = make_gemm_node(
                name=n["name"] or f"Gemm_{i}",
                inputs=[a_name, b_name],
                output=n["output"][0],
                alpha=1.0,
                beta=1.0,
                transA=0,
                transB=0,
            )
            out_nodes.append(gemm)
            if a_name in shapes and b_name in shapes:
                shapes[n["output"][0]] = [shapes[a_name][0], shapes[b_name][1]]
            i += 1
            continue

        # Pattern 3: Sub(A, B) or Add(A, B) -> Gemm(A, I_k, B) with beta = -1 or +1
        if op in ("Sub", "Add"):
            a_name, b_name = n["input"][0], n["input"][1]
            sh_a = shapes.get(a_name)
            if sh_a is None or len(sh_a) != 2:
                raise ValueError(f"Cannot convert {op} node '{n['name']}': expected 2D input '{a_name}', got shape {sh_a}")
            k_dim = sh_a[1]
            eye_name = get_identity(k_dim)
            beta = -1.0 if op == "Sub" else 1.0
            gemm = make_gemm_node(
                name=n["name"] or f"Gemm_{i}",
                inputs=[a_name, eye_name, b_name],
                output=n["output"][0],
                alpha=1.0,
                beta=beta,
                transA=0,
                transB=0,
            )
            out_nodes.append(gemm)
            shapes[n["output"][0]] = list(sh_a)
            i += 1
            continue

        # Pattern 4: Relu or Gemm kept as-is
        if op == "Relu":
            out_nodes.append(n)
            if n["input"][0] in shapes:
                shapes[n["output"][0]] = list(shapes[n["input"][0]])
            i += 1
            continue

        if op == "Gemm":
            out_nodes.append(n)
            i += 1
            continue

        raise ValueError(f"Unsupported op_type '{op}' in node '{n['name']}'")

    # Re-encode GraphProto & ModelProto with opset 23
    g_out = bytearray()
    for n in out_nodes:
        g_out.extend(encode_bytes(1, encode_node(n)))
    g_out.extend(encode_string(2, graph_name))
    for t in inits:
        g_out.extend(encode_bytes(5, encode_tensor_proto(t)))
    for v in inputs:
        g_out.extend(encode_bytes(11, encode_value_info(v)))
    for o in outputs:
        g_out.extend(encode_bytes(12, encode_value_info(o)))

    opset23 = encode_int64(2, 23)
    m_out = bytearray()
    m_out.extend(encode_int64(1, 9))  # ir_version = 9
    m_out.extend(encode_string(2, "lipschitz-onnx-converter"))
    m_out.extend(encode_bytes(7, bytes(g_out)))
    m_out.extend(encode_bytes(8, opset23))
    return bytes(m_out)


def main():
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} <input.onnx> <output.onnx>", file=sys.stderr)
        sys.exit(2)
    in_path, out_path = sys.argv[1], sys.argv[2]
    with open(in_path, "rb") as f:
        in_bytes = f.read()
    out_bytes = convert_model(in_bytes)
    with open(out_path, "wb") as f:
        f.write(out_bytes)
    print(f"Converted {in_path} -> {out_path} ({len(out_bytes)} bytes)")


if __name__ == "__main__":
    main()
