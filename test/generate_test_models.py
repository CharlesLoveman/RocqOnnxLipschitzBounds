#!/usr/bin/env python3
"""Generate opset-23 ONNX test models using protoc (zero third-party Python deps)."""

import os
import struct
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROTO = os.path.join(ROOT, "vendor/onnx-formalization/data/onnx.proto")
OUT_DIR = os.path.join(ROOT, "test/models")


def encode_raw_floats(vals):
    """Encode a list of Python floats as IEEE-754 little-endian float32 escaped bytes."""
    raw = b"".join(struct.pack("<f", v) for v in vals)
    return "".join(f"\\{b:03o}" for b in raw)


def encode_raw_u32(vals):
    raw = b"".join(struct.pack("<I", v) for v in vals)
    return "".join(f"\\{b:03o}" for b in raw)


def initializer_proto(name, dims, floats=None, raw_u32=None):
    dims_str = "\n".join(f"    dims: {d}" for d in dims)
    if raw_u32 is not None:
        raw_str = encode_raw_u32(raw_u32)
    else:
        raw_str = encode_raw_floats(floats)
    return f"""  initializer {{
{dims_str}
    data_type: 1
    name: "{name}"
    raw_data: "{raw_str}"
  }}"""


def value_info_proto(kind, name, dims):
    dims_str = "\n".join(f"          dim {{ dim_value: {d} }}" for d in dims)
    return f"""  {kind} {{
    name: "{name}"
    type {{
      tensor_type {{
        elem_type: 1
        shape {{
{dims_str}
        }}
      }}
    }}
  }}"""


def gemm_node(name, inputs, output, alpha=1.0, beta=1.0, transA=0, transB=1):
    inps = "\n".join(f'    input: "{i}"' for i in inputs)
    return f"""  node {{
{inps}
    output: "{output}"
    name: "{name}"
    op_type: "Gemm"
    attribute {{ name: "alpha" f: {alpha} type: FLOAT }}
    attribute {{ name: "beta" f: {beta} type: FLOAT }}
    attribute {{ name: "transA" i: {transA} type: INT }}
    attribute {{ name: "transB" i: {transB} type: INT }}
  }}"""


def unary_node(op_type, name, inp, output):
    return f"""  node {{
    input: "{inp}"
    output: "{output}"
    name: "{name}"
    op_type: "{op_type}"
  }}"""


def build_model(graph_body, opset=23):
    return f"""ir_version: 9
producer_name: "lipschitz-test-gen"
graph {{
  name: "test_graph"
{graph_body}
}}
opset_import {{
  version: {opset}
}}
"""


def write_onnx(filename, text_proto):
    os.makedirs(OUT_DIR, exist_ok=True)
    out_path = os.path.join(OUT_DIR, filename)
    proc = subprocess.run(
        ["protoc", "--encode=onnx.ModelProto", "-I", os.path.dirname(PROTO), PROTO],
        input=text_proto.encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    )
    with open(out_path, "wb") as f:
        f.write(proc.stdout)
    print(f"Generated {out_path}")


def main():
    # 1. mlp2_exact.onnx: L_inf = 18, L_1 = 14
    body1 = "\n".join([
        gemm_node("Gemm_0", ["x", "W1", "b1"], "h1", alpha=1.0, beta=1.0, transB=1),
        unary_node("Relu", "Relu_1", "h1", "h2"),
        gemm_node("Gemm_2", ["h2", "W2", "b2"], "y", alpha=1.0, beta=1.0, transB=1),
        initializer_proto("W1", [2, 2], [1.0, -2.0, 0.5, 1.5]),
        initializer_proto("b1", [2], [0.25, -0.5]),
        initializer_proto("W2", [1, 2], [2.0, -4.0]),
        initializer_proto("b2", [1], [1.0]),
        value_info_proto("input", "x", [1, 2]),
        value_info_proto("output", "y", [1, 1]),
    ])
    write_onnx("mlp2_exact.onnx", build_model(body1))

    # 2. mlp2_alpha_beta_notrans.onnx: L_inf = 12, L_1 = 9
    body2 = "\n".join([
        gemm_node("Gemm_0", ["x", "B1", "b1"], "h1", alpha=0.5, beta=2.0, transB=0),
        unary_node("Relu", "Relu_1", "h1", "h2"),
        gemm_node("Gemm_2", ["h2", "B2"], "y", alpha=1.5, beta=1.0, transB=0),
        initializer_proto("B1", [2, 2], [2.0, 0.0, -2.0, 4.0]),
        initializer_proto("b1", [2], [1.0, -1.0]),
        initializer_proto("B2", [2, 1], [2.0, -2.0]),
        value_info_proto("input", "x", [1, 2]),
        value_info_proto("output", "y", [1, 1]),
    ])
    write_onnx("mlp2_alpha_beta_notrans.onnx", build_model(body2))

    # 3. residual_dag.onnx: L_inf = 5/2, L_1 = 5/2
    body3 = "\n".join([
        gemm_node("Gemm_0", ["x", "W1", "b1"], "h1", alpha=1.0, beta=1.0, transB=1),
        unary_node("Relu", "Relu_1", "h1", "h2"),
        gemm_node("Gemm_2", ["h2", "W2", "x"], "y", alpha=1.0, beta=0.5, transB=1),
        initializer_proto("W1", [2, 2], [1.0, 0.0, 0.0, 2.0]),
        initializer_proto("b1", [2], [0.0, 0.0]),
        initializer_proto("W2", [2, 2], [0.5, 0.5, -0.5, 0.5]),
        value_info_proto("input", "x", [1, 2]),
        value_info_proto("output", "y", [1, 2]),
    ])
    write_onnx("residual_dag.onnx", build_model(body3))

    # 4. cartpole_opset23.onnx: upgrade vendor cartpole.onnx from opset 9 -> 23
    cartpole_src = os.path.join(ROOT, "vendor/onnx-formalization/data/cartpole.onnx")
    with open(cartpole_src, "rb") as f:
        dec = subprocess.run(
            ["protoc", "--decode=onnx.ModelProto", "-I", os.path.dirname(PROTO), PROTO],
            input=f.read(),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        ).stdout.decode("utf-8")
    dec23 = dec.replace("version: 9", "version: 23")
    write_onnx("cartpole_opset23.onnx", dec23)

    # 5. Negative: bad_sigmoid.onnx (unsupported op)
    body_sig = "\n".join([
        unary_node("Sigmoid", "Sig_0", "x", "y"),
        value_info_proto("input", "x", [1, 2]),
        value_info_proto("output", "y", [1, 2]),
    ])
    write_onnx("bad_sigmoid.onnx", build_model(body_sig))

    # 6. Negative: bad_bilinear_gemm.onnx (both A and B non-constant)
    body_bilin = "\n".join([
        gemm_node("Gemm_0", ["x", "x"], "y", alpha=1.0, beta=1.0, transB=0),
        value_info_proto("input", "x", [2, 2]),
        value_info_proto("output", "y", [2, 2]),
    ])
    write_onnx("bad_bilinear_gemm.onnx", build_model(body_bilin))

    # 7. Negative: bad_nan_weight.onnx (NaN float32 weight)
    body_nan = "\n".join([
        gemm_node("Gemm_0", ["x", "W1"], "y", alpha=1.0, beta=1.0, transB=1),
        initializer_proto("W1", [1, 2], raw_u32=[0x7FC00000, 0x3F800000]),
        value_info_proto("input", "x", [1, 2]),
        value_info_proto("output", "y", [1, 1]),
    ])
    write_onnx("bad_nan_weight.onnx", build_model(body_nan))


if __name__ == "__main__":
    main()
