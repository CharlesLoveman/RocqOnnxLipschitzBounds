Set Warnings "-notation-overridden,-ambiguous-paths".

From Stdlib Require Import Strings.String List QArith.
From ONNXFormalization.External Require Import error_option.
From ONNXFormalization.ProtobufDatatypes Require Import float int.
From ONNXFormalization.ONNXConverter Require Import model bytes_converter onnx_converter.
From ONNXFormalization.VNNLIB.ONNX Require Import well_formed_model.
From Lipschitz Require Import TensorNorms LipschitzAlgo.

Import ListNotations.
Open Scope string_scope.

(** Normalize a [TensorProto] initializer by decoding [raw_data] (if present and
    the typed data list is empty) into [float_data], [int32_data], or [int64_data],
    matching the representation expected by [well_formed_model.tensorProtoSized]. *)
Definition normalize_tensor_raw_data (t : TensorProto) : error_option TensorProto :=
  match t with
  | TensorProto_constructor dims dt seg fd i32 sd i64 nm doc raw ext dloc f64 u64 md =>
      match dt, raw with
      | Some dt_i32, Some b =>
          match DataType_TensorProto_of_int32 dt_i32 with
          | Some FLOAT_TensorProto =>
              match fd with
              | [] =>
                  match float32_of_bytes b with
                  | Success fs =>
                      Success (TensorProto_constructor dims dt seg fs i32 sd i64 nm doc None ext dloc f64 u64 md)
                  | Error e => Error e
                  end
              | _ => Success t
              end
          | Some INT32_TensorProto =>
              match i32 with
              | [] =>
                  match int32_of_bytes b with
                  | Success is =>
                      Success (TensorProto_constructor dims dt seg fd is sd i64 nm doc None ext dloc f64 u64 md)
                  | Error e => Error e
                  end
              | _ => Success t
              end
          | Some INT64_TensorProto =>
              match i64 with
              | [] =>
                  match int64_of_bytes b with
                  | Success is =>
                      Success (TensorProto_constructor dims dt seg fd i32 sd is nm doc None ext dloc f64 u64 md)
                  | Error e => Error e
                  end
              | _ => Success t
              end
          | _ => Success t
          end
      | _, _ => Success t
      end
  end.

Fixpoint normalize_tensors (ts : list TensorProto) : error_option (list TensorProto) :=
  match ts with
  | [] => Success []
  | t :: rest =>
      match normalize_tensor_raw_data t, normalize_tensors rest with
      | Success t', Success rest' => Success (t' :: rest')
      | Error e, _ => Error e
      | _, Error e => Error e
      end
  end.

Definition normalize_model_raw_data (m : ModelProto) : error_option ModelProto :=
  match m with
  | ModelProto_constructor ir ops pn pv dom mv doc (Some g) meta tr fs cfg =>
      match g with
      | GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp =>
          match normalize_tensors inits with
          | Error e => Error e
          | Success inits' =>
              Success (ModelProto_constructor ir ops pn pv dom mv doc
                (Some (GraphProto_constructor nodes nm inits' sp ds inps outs vi qa mp))
                meta tr fs cfg)
          end
      end
  | _ => Success m
  end.

(** End-to-end computable pipeline:
    parses a text-format ONNX [ModelProto] (produced by [protoc --decode=onnx.ModelProto]),
    decodes any [raw_data] initializer payloads into typed tensor fields,
    and computes a verified rational upper bound on its Lipschitz constant
    under the requested norm ([LInf] or [L1]). *)
Definition compute_lipschitz_from_text (p : norm_kind) (text_proto : string)
  : error_option Q :=
  match onnx_converter_to_onnx_model text_proto with
  | Error e => Error ("ONNX parse error: " ++ e)
  | Success m =>
      match normalize_model_raw_data m with
      | Error e => Error ("ONNX raw_data decode error: " ++ e)
      | Success m' => lipschitz_model p m'
      end
  end.
