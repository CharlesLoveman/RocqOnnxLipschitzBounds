(* Direct binary protobuf decoder from `.onnx` bytes into extracted
 * `Rocq_lipschitz.modelProto`, using `pbrt`.
 *
 * Matches the representation expected by `well_formed_model.model_well_formed`:
 * - String fields are wrapped in double quotes (matching `onnx-formalization`'s
 *   text-proto parser convention, e.g. `"Gemm"`, `"Relu"`, `"alpha"`).
 * - `TensorProto.raw_data` payloads are decoded directly into `float_data`,
 *   `int32_data`, or `int64_data` (clearing `raw_data := None`).
 *)

module R = Rocq_lipschitz
module D = Pbrt.Decoder

let quote (s : string) : string = "\"" ^ s ^ "\""

(* Convert unsigned 32-bit pattern in OCaml int32 to Rocq positive *)
let int32_bits_to_positive (bits : int32) : R.positive =
  let rec loop b =
    if Int32.equal b 0l || Int32.equal b 1l then R.XH
    else if Int32.equal (Int32.logand b 1l) 0l then
      R.XO (loop (Int32.shift_right_logical b 1))
    else
      R.XI (loop (Int32.shift_right_logical b 1))
  in
  loop bits

let coq_float32_of_bits (bits : int32) : R.float32 =
  let z =
    if Int32.equal bits 0l then R.Z0
    else R.Zpos (int32_bits_to_positive bits)
  in
  R.b32_of_bits z

(* Big-endian 4-byte tuple for Rocq int32 *)
let coq_int32_of_int32 (i : int32) : R.int32 =
  let byte shift =
    Char.chr (Int32.to_int (Int32.logand (Int32.shift_right_logical i shift) 0xFFl))
  in
  (((byte 24, byte 16), byte 8), byte 0)

(* Big-endian 8-byte tuple for Rocq int64 *)
let coq_int64_of_int64 (i : int64) : R.int64 =
  let byte shift =
    Char.chr (Int64.to_int (Int64.logand (Int64.shift_right_logical i shift) 0xFFL))
  in
  (((((((byte 56, byte 48), byte 40), byte 32), byte 24), byte 16), byte 8), byte 0)

let coq_bytes_of_bytes (b : bytes) : R.bytes =
  let n = Bytes.length b in
  let rec loop i acc =
    if i < 0 then acc
    else loop (i - 1) (Bytes.get b i :: acc)
  in
  loop (n - 1) []

let decode_raw_float32 (b : bytes) : (R.float32 list, string) result =
  let n = Bytes.length b in
  if n mod 4 <> 0 then
    Error (Printf.sprintf "raw_data float32 length %d is not a multiple of 4" n)
  else
    let count = n / 4 in
    let rec loop i acc =
      if i < 0 then acc
      else
        let bits = Bytes.get_int32_le b (i * 4) in
        loop (i - 1) (coq_float32_of_bits bits :: acc)
    in
    Ok (loop (count - 1) [])

let decode_raw_int32 (b : bytes) : (R.int32 list, string) result =
  let n = Bytes.length b in
  if n mod 4 <> 0 then
    Error (Printf.sprintf "raw_data int32 length %d is not a multiple of 4" n)
  else
    let count = n / 4 in
    let rec loop i acc =
      if i < 0 then acc
      else
        let v = Bytes.get_int32_le b (i * 4) in
        loop (i - 1) (coq_int32_of_int32 v :: acc)
    in
    Ok (loop (count - 1) [])

let decode_raw_int64 (b : bytes) : (R.int64 list, string) result =
  let n = Bytes.length b in
  if n mod 8 <> 0 then
    Error (Printf.sprintf "raw_data int64 length %d is not a multiple of 8" n)
  else
    let count = n / 8 in
    let rec loop i acc =
      if i < 0 then acc
      else
        let v = Bytes.get_int64_le b (i * 8) in
        loop (i - 1) (coq_int64_of_int64 v :: acc)
    in
    Ok (loop (count - 1) [])

let decode_attribute_type (v : int) : R.attributeType_AttributeProto =
  match v with
  | 0 -> R.UNDEFINED_AttributeProto
  | 1 -> R.FLOAT_AttributeProto
  | 2 -> R.INT_AttributeProto
  | 3 -> R.STRING_AttributeProto
  | 4 -> R.TENSOR_AttributeProto
  | 5 -> R.GRAPH_AttributeProto
  | 6 -> R.FLOATS_AttributeProto
  | 7 -> R.INTS_AttributeProto
  | 8 -> R.STRINGS_AttributeProto
  | 9 -> R.TENSORS_AttributeProto
  | 10 -> R.GRAPHS_AttributeProto
  | 11 -> R.SPARSE_TENSOR_AttributeProto
  | 12 -> R.SPARSE_TENSORS_AttributeProto
  | 13 -> R.TYPE_PROTO_AttributeProto
  | 14 -> R.TYPE_PROTOS_AttributeProto
  | _ -> R.UNDEFINED_AttributeProto

let decode_dimension (d : D.t) : R.dimension_TensorShapeProto =
  let value = ref None in
  let denotation = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Varint) ->
        value := Some (R.Dim_value_value_Dimension_TensorShapeProto
                         (coq_int64_of_int64 (D.int64_as_varint d)));
        loop ()
    | Some (2, Pbrt.Bytes) ->
        value := Some (R.Dim_param_value_Dimension_TensorShapeProto
                         (quote (D.string d)));
        loop ()
    | Some (3, Pbrt.Bytes) ->
        denotation := Some (quote (D.string d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  R.Dimension_TensorShapeProto_constructor (!value, !denotation)

let decode_tensor_shape (d : D.t) : R.tensorShapeProto =
  let dims = ref [] in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        dims := decode_dimension (D.nested d) :: !dims;
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  List.rev !dims

let decode_type_tensor (d : D.t) : R.tensor_TypeProto =
  let elem_type = ref None in
  let shape = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Varint) ->
        elem_type := Some (coq_int32_of_int32 (D.int32_as_varint d));
        loop ()
    | Some (2, Pbrt.Bytes) ->
        shape := Some (decode_tensor_shape (D.nested d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  R.Tensor_TypeProto_constructor (!elem_type, !shape)

let decode_type_proto (d : D.t) : R.typeProto =
  let value = ref None in
  let denotation = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        value := Some (R.Tensor_type_value_TypeProto (decode_type_tensor (D.nested d)));
        loop ()
    | Some (6, Pbrt.Bytes) ->
        denotation := Some (quote (D.string d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  R.TypeProto_constructor (!value, !denotation)

let decode_value_info (d : D.t) : R.valueInfoProto =
  let name = ref None in
  let typ = ref None in
  let doc = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        name := Some (quote (D.string d));
        loop ()
    | Some (2, Pbrt.Bytes) ->
        typ := Some (decode_type_proto (D.nested d));
        loop ()
    | Some (3, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  R.ValueInfoProto_constructor (!name, !typ, !doc, [])

let decode_tensor_proto (d : D.t) : (R.tensorProto, string) result =
  let dims = ref [] in
  let data_type_raw = ref None in
  let float_data = ref [] in
  let int32_data = ref [] in
  let string_data = ref [] in
  let int64_data = ref [] in
  let name = ref None in
  let doc = ref None in
  let raw_data = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Varint) ->
        dims := coq_int64_of_int64 (D.int64_as_varint d) :: !dims;
        loop ()
    | Some (1, Pbrt.Bytes) ->
        dims := D.packed_fold (fun acc dec -> coq_int64_of_int64 (D.int64_as_varint dec) :: acc) !dims d;
        loop ()
    | Some (2, Pbrt.Varint) ->
        data_type_raw := Some (D.int32_as_varint d);
        loop ()
    | Some (4, Pbrt.Bits32) ->
        float_data := coq_float32_of_bits (D.int32_as_bits32 d) :: !float_data;
        loop ()
    | Some (4, Pbrt.Bytes) ->
        float_data := D.packed_fold (fun acc dec -> coq_float32_of_bits (D.int32_as_bits32 dec) :: acc) !float_data d;
        loop ()
    | Some (5, Pbrt.Varint) ->
        int32_data := coq_int32_of_int32 (D.int32_as_varint d) :: !int32_data;
        loop ()
    | Some (5, Pbrt.Bytes) ->
        int32_data := D.packed_fold (fun acc dec -> coq_int32_of_int32 (D.int32_as_varint dec) :: acc) !int32_data d;
        loop ()
    | Some (6, Pbrt.Bytes) ->
        string_data := coq_bytes_of_bytes (D.bytes d) :: !string_data;
        loop ()
    | Some (7, Pbrt.Varint) ->
        int64_data := coq_int64_of_int64 (D.int64_as_varint d) :: !int64_data;
        loop ()
    | Some (7, Pbrt.Bytes) ->
        int64_data := D.packed_fold (fun acc dec -> coq_int64_of_int64 (D.int64_as_varint dec) :: acc) !int64_data d;
        loop ()
    | Some (8, Pbrt.Bytes) ->
        name := Some (quote (D.string d));
        loop ()
    | Some (9, Pbrt.Bytes) ->
        raw_data := Some (D.bytes d);
        loop ()
    | Some (12, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  let dims_list = List.rev !dims in
  let dt_opt = Option.map coq_int32_of_int32 !data_type_raw in
  let f_list = List.rev !float_data in
  let i32_list = List.rev !int32_data in
  let s_list = List.rev !string_data in
  let i64_list = List.rev !int64_data in
  (* Normalize raw_data directly into typed lists (matching well_formed_model) *)
  let mk f_l i32_l i64_l raw_opt =
    Ok (R.TensorProto_constructor
          (dims_list, dt_opt, None, f_l, i32_l, s_list, i64_l,
           !name, !doc, raw_opt, [], None, [], [], []))
  in
  match !data_type_raw, !raw_data with
  | Some 1l, Some b when f_list = [] ->
      (match decode_raw_float32 b with
       | Ok fs -> mk fs i32_list i64_list None
       | Error e -> Error e)
  | Some 6l, Some b when i32_list = [] ->
      (match decode_raw_int32 b with
       | Ok is -> mk f_list is i64_list None
       | Error e -> Error e)
  | Some 7l, Some b when i64_list = [] ->
      (match decode_raw_int64 b with
       | Ok is -> mk f_list i32_list is None
       | Error e -> Error e)
  | _, Some b ->
      mk f_list i32_list i64_list (Some (coq_bytes_of_bytes b))
  | _, None ->
      mk f_list i32_list i64_list None

let decode_attribute (d : D.t) : (R.attributeProto, string) result =
  let name = ref None in
  let ref_attr_name = ref None in
  let doc = ref None in
  let attr_type = ref None in
  let f = ref None in
  let i = ref None in
  let s = ref None in
  let t = ref None in
  let tp = ref None in
  let floats = ref [] in
  let ints = ref [] in
  let strings = ref [] in
  let tensors = ref [] in
  let type_protos = ref [] in
  let err = ref None in
  let rec loop () =
    if !err <> None then ()
    else match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        name := Some (quote (D.string d));
        loop ()
    | Some (21, Pbrt.Bytes) ->
        ref_attr_name := Some (quote (D.string d));
        loop ()
    | Some (13, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (20, Pbrt.Varint) ->
        attr_type := Some (decode_attribute_type (D.int_as_varint d));
        loop ()
    | Some (2, Pbrt.Bits32) ->
        f := Some (coq_float32_of_bits (D.int32_as_bits32 d));
        loop ()
    | Some (3, Pbrt.Varint) ->
        i := Some (coq_int64_of_int64 (D.int64_as_varint d));
        loop ()
    | Some (4, Pbrt.Bytes) ->
        s := Some (coq_bytes_of_bytes (D.bytes d));
        loop ()
    | Some (5, Pbrt.Bytes) ->
        (match decode_tensor_proto (D.nested d) with
         | Ok tp_val -> t := Some tp_val; loop ()
         | Error e -> err := Some e)
    | Some (14, Pbrt.Bytes) ->
        tp := Some (decode_type_proto (D.nested d));
        loop ()
    | Some (7, Pbrt.Bits32) ->
        floats := coq_float32_of_bits (D.int32_as_bits32 d) :: !floats;
        loop ()
    | Some (7, Pbrt.Bytes) ->
        floats := D.packed_fold (fun acc dec -> coq_float32_of_bits (D.int32_as_bits32 dec) :: acc) !floats d;
        loop ()
    | Some (8, Pbrt.Varint) ->
        ints := coq_int64_of_int64 (D.int64_as_varint d) :: !ints;
        loop ()
    | Some (8, Pbrt.Bytes) ->
        ints := D.packed_fold (fun acc dec -> coq_int64_of_int64 (D.int64_as_varint dec) :: acc) !ints d;
        loop ()
    | Some (9, Pbrt.Bytes) ->
        strings := coq_bytes_of_bytes (D.bytes d) :: !strings;
        loop ()
    | Some (10, Pbrt.Bytes) ->
        (match decode_tensor_proto (D.nested d) with
         | Ok tp_val -> tensors := tp_val :: !tensors; loop ()
         | Error e -> err := Some e)
    | Some (15, Pbrt.Bytes) ->
        type_protos := decode_type_proto (D.nested d) :: !type_protos;
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  match !err with
  | Some e -> Error e
  | None ->
      Ok (R.AttributeProto_constructor
            (!name, !ref_attr_name, !doc, !attr_type, !f, !i, !s, !t,
             None, !tp, List.rev !floats, List.rev !ints, List.rev !strings,
             List.rev !tensors, [], List.rev !type_protos))

let decode_node (d : D.t) : (R.nodeProto, string) result =
  let inputs = ref [] in
  let outputs = ref [] in
  let name = ref None in
  let op_type = ref None in
  let domain = ref None in
  let overload = ref None in
  let attrs = ref [] in
  let doc = ref None in
  let err = ref None in
  let rec loop () =
    if !err <> None then ()
    else match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        inputs := quote (D.string d) :: !inputs;
        loop ()
    | Some (2, Pbrt.Bytes) ->
        outputs := quote (D.string d) :: !outputs;
        loop ()
    | Some (3, Pbrt.Bytes) ->
        name := Some (quote (D.string d));
        loop ()
    | Some (4, Pbrt.Bytes) ->
        op_type := Some (quote (D.string d));
        loop ()
    | Some (7, Pbrt.Bytes) ->
        domain := Some (quote (D.string d));
        loop ()
    | Some (8, Pbrt.Bytes) ->
        overload := Some (quote (D.string d));
        loop ()
    | Some (5, Pbrt.Bytes) ->
        (match decode_attribute (D.nested d) with
         | Ok a -> attrs := a :: !attrs; loop ()
         | Error e -> err := Some e)
    | Some (6, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  match !err with
  | Some e -> Error e
  | None ->
      Ok (R.NodeProto_constructor
            (List.rev !inputs, List.rev !outputs, !name, !op_type,
             !domain, !overload, List.rev !attrs, !doc, [], []))

let decode_graph (d : D.t) : (R.graphProto, string) result =
  let nodes = ref [] in
  let name = ref None in
  let inits = ref [] in
  let doc = ref None in
  let inputs = ref [] in
  let outputs = ref [] in
  let value_info = ref [] in
  let err = ref None in
  let rec loop () =
    if !err <> None then ()
    else match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        (match decode_node (D.nested d) with
         | Ok n -> nodes := n :: !nodes; loop ()
         | Error e -> err := Some e)
    | Some (2, Pbrt.Bytes) ->
        name := Some (quote (D.string d));
        loop ()
    | Some (5, Pbrt.Bytes) ->
        (match decode_tensor_proto (D.nested d) with
         | Ok t -> inits := t :: !inits; loop ()
         | Error e -> err := Some e)
    | Some (10, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (11, Pbrt.Bytes) ->
        inputs := decode_value_info (D.nested d) :: !inputs;
        loop ()
    | Some (12, Pbrt.Bytes) ->
        outputs := decode_value_info (D.nested d) :: !outputs;
        loop ()
    | Some (13, Pbrt.Bytes) ->
        value_info := decode_value_info (D.nested d) :: !value_info;
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  match !err with
  | Some e -> Error e
  | None ->
      Ok (R.GraphProto_constructor
            (List.rev !nodes, !name, List.rev !inits, [], !doc,
             List.rev !inputs, List.rev !outputs, List.rev !value_info, [], []))

let decode_opset_import (d : D.t) : R.operatorSetIdProto =
  let domain = ref None in
  let version = ref None in
  let rec loop () =
    match D.key d with
    | None -> ()
    | Some (1, Pbrt.Bytes) ->
        domain := Some (quote (D.string d));
        loop ()
    | Some (2, Pbrt.Varint) ->
        version := Some (coq_int64_of_int64 (D.int64_as_varint d));
        loop ()
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  R.OperatorSetIdProto_constructor (!domain, !version)

let decode_model_proto (d : D.t) : (R.modelProto, string) result =
  let ir_version = ref None in
  let opset_import = ref [] in
  let producer_name = ref None in
  let producer_version = ref None in
  let domain = ref None in
  let model_version = ref None in
  let doc = ref None in
  let graph = ref None in
  let err = ref None in
  let rec loop () =
    if !err <> None then ()
    else match D.key d with
    | None -> ()
    | Some (1, Pbrt.Varint) ->
        ir_version := Some (coq_int64_of_int64 (D.int64_as_varint d));
        loop ()
    | Some (8, Pbrt.Bytes) ->
        opset_import := decode_opset_import (D.nested d) :: !opset_import;
        loop ()
    | Some (2, Pbrt.Bytes) ->
        producer_name := Some (quote (D.string d));
        loop ()
    | Some (3, Pbrt.Bytes) ->
        producer_version := Some (quote (D.string d));
        loop ()
    | Some (4, Pbrt.Bytes) ->
        domain := Some (quote (D.string d));
        loop ()
    | Some (5, Pbrt.Varint) ->
        model_version := Some (coq_int64_of_int64 (D.int64_as_varint d));
        loop ()
    | Some (6, Pbrt.Bytes) ->
        doc := Some (quote (D.string d));
        loop ()
    | Some (7, Pbrt.Bytes) ->
        (match decode_graph (D.nested d) with
         | Ok g -> graph := Some g; loop ()
         | Error e -> err := Some e)
    | Some (_, pk) ->
        D.skip d pk;
        loop ()
  in
  loop ();
  match !err with
  | Some e -> Error e
  | None ->
      Ok (R.ModelProto_constructor
            (!ir_version, List.rev !opset_import, !producer_name,
             !producer_version, !domain, !model_version, !doc,
             !graph, [], [], [], []))

let decode_file (path : string) : (R.modelProto, string) result =
  if not (Sys.file_exists path) then
    Error (Printf.sprintf "Input ONNX model not found at: %s" path)
  else
    try
      let ic = open_in_bin path in
      let len = in_channel_length ic in
      let buf = Bytes.create len in
      really_input ic buf 0 len;
      close_in ic;
      Lipschitz_log.log "Read %d bytes from %s; decoding binary protobuf..." len path;
      decode_model_proto (D.of_bytes buf)
    with
    | D.Failure err ->
        Error (Printf.sprintf "Protobuf decode error: %s" (D.error_to_string err))
    | e ->
        Error (Printf.sprintf "Failed to read/decode %s: %s" path (Printexc.to_string e))
