From Stdlib Require Import Extraction extraction.ExtrOcamlNativeString.
From ONNXFormalization.ONNXConverter Require Import onnx_converter.
From Lipschitz Require Import TensorNorms LipschitzAlgo Pipeline.

Extract Constant LipschitzAlgo.trace_step => "Lipschitz_log.trace_step".

Extraction "rocq_lipschitz.ml"
  LInf L1
  onnx_converter_to_onnx_model
  normalize_model_raw_data
  lipschitz_model
  compute_lipschitz_from_text.
