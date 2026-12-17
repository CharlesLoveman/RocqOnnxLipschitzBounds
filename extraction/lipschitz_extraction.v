From Stdlib Require Import Extraction extraction.ExtrOcamlNativeString.
From Lipschitz Require Import TensorNorms Pipeline.

Extraction "rocq_lipschitz.ml"
  LInf L1
  compute_lipschitz_from_text.
