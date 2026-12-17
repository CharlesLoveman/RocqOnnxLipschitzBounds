Set Warnings "-notation-overridden,-ambiguous-paths".

From Stdlib Require Import Strings.String ZArith QArith List.
From mathcomp Require Import boot.
From ONNXFormalization.External Require Import error_option.
From ONNXFormalization.ProtobufDatatypes Require Import float int.
From ONNXFormalization.ONNXConverter Require Import model.
From ONNXFormalization.VNNLIB.ONNX Require Import well_formed_model inst_sem.
From Lipschitz Require Import QFloat TensorNorms MatrixNormQ.

Import ListNotations.
Open Scope string_scope.

(** * Computable DAG Lipschitz bound algorithm over ONNX [ModelProto] *)

(** Pure identity hook for progress logging during OCaml extraction.
    Definitionally equal to [f tt] in Rocq (zero impact on proofs/axioms);
    extracted to a verbose logger in OCaml. *)
Definition trace_step {A : Type} (_ : string) (f : unit -> A) : A := f tt.

Definition node_label (n : NodeProto) : string :=
  match n with
  | NodeProto_constructor _ _ nm op _ _ _ _ _ _ =>
      let op_s := match op with Some s => s | None => "?" end in
      match nm with
      | Some s => op_s ++ " (" ++ s ++ ")"
      | None => op_s
      end
  end.

Fixpoint assoc_lookup {A : Type} (s : string) (env : list (string * A)) : option A :=
  match env with
  | [] => None
  | (k, v) :: rest => if String.eqb s k then Some v else assoc_lookup s rest
  end.

Definition bind_outputs_lip (outs : list string) (L : Q) (lenv : list (string * Q)) : list (string * Q) :=
  fold_right (fun o acc => (o, L) :: acc) lenv outs.

Fixpoint build_const_env (inits : list TensorProto) : error_option (list (string * TensorQ)) :=
  match inits with
  | [] => Success []
  | tp :: rest =>
      match tensor_name tp with
      | None => Error "Lipschitz: initializer without name"
      | Some nm =>
          trace_step ("  initializer: " ++ nm) (fun _ =>
            match tensorQ_of_proto tp with
            | None => Error ("Lipschitz: unsupported dtype or non-finite weight in initializer " ++ nm)
            | Some tq =>
                match build_const_env rest with
                | Error e => Error e
                | Success env' => Success ((nm, tq) :: env')
                end
            end)
      end
  end.

Fixpoint build_init_lip_env (inits : list TensorProto) : list (string * Q) :=
  match inits with
  | [] => []
  | tp :: rest =>
      match tensor_name tp with
      | Some nm => (nm, 0 # 1) :: build_init_lip_env rest
      | None => build_init_lip_env rest
      end
  end.

Fixpoint build_input_lip_env (inps : list ValueInfoProto) (base : list (string * Q)) : list (string * Q) :=
  match inps with
  | [] => base
  | v :: rest =>
      match value_name v with
      | Some nm => (nm, 1 # 1) :: build_input_lip_env rest base
      | None => build_input_lip_env rest base
      end
  end.

Definition gemm_bcast_factor (shn : string -> option (seq nat))
  (A B C : string) (tA tB : int64) : option nat :=
  match shn A, shn B, shn C with
  | Some da, Some db, Some dc =>
      let '(out_r, _) := trans_dims tA (mat_of_dims da) in
      let '(_, out_c) := trans_dims tB (mat_of_dims db) in
      let '(rc, cc) := mat_of_dims dc in
      Some (bcast_factor rc cc out_r out_c)
  | _, _, _ => None
  end.

Definition gemm_c_contrib (p : norm_kind) (shn : string -> option (seq nat))
  (lenv : list (string * Q)) (A B : string) (optC : option string)
  (q_beta : Q) (tA tB : int64) : error_option Q :=
  match optC with
  | None => Success (0 # 1)
  | Some C =>
      match assoc_lookup C lenv with
      | None => Error ("Lipschitz: missing Lipschitz bound for Gemm input C: " ++ C)
      | Some L_C =>
          if Qeq_bool L_C (0 # 1) then Success (0 # 1)
          else
            match p with
            | LInf => Success (Qmul (Qabs_r q_beta) L_C)
            | L1 =>
                match gemm_bcast_factor shn A B C tA tB with
                | Some bf => Success (Qmul (Qabs_r q_beta) (Qmul (inject_Z (Z.of_nat bf)) L_C))
                | None => Error ("Lipschitz: missing inferred dims for Gemm broadcast of " ++ C)
                end
            end
      end
  end.

Definition gemm_ab_contrib (p : norm_kind)
  (cenv : list (string * TensorQ)) (lenv : list (string * Q))
  (A B : string) (q_alpha : Q) (tA tB : int64) : error_option Q :=
  match assoc_lookup A cenv, assoc_lookup B cenv with
  | Some _, Some _ => Success (0 # 1)
  | None, Some tqB =>
      match tq_to_2d tqB, assoc_lookup A lenv with
      | Some (rb, cb, dataB), Some L_A =>
          let want_linf := match p with LInf => false | L1 => true end in
          let w_norm := mx_opnorm_Q want_linf tB rb cb dataB in
          Success (Qmul (Qabs_r q_alpha) (Qmul w_norm L_A))
      | None, _ => Error ("Lipschitz: weight tensor B has rank > 2: " ++ B)
      | _, None => Error ("Lipschitz: missing Lipschitz bound for Gemm input A: " ++ A)
      end
  | Some tqA, None =>
      match tq_to_2d tqA, assoc_lookup B lenv with
      | Some (ra, ca, dataA), Some L_B =>
          let want_linf := match p with LInf => true | L1 => false end in
          let w_norm := mx_opnorm_Q want_linf tA ra ca dataA in
          Success (Qmul (Qabs_r q_alpha) (Qmul w_norm L_B))
      | None, _ => Error ("Lipschitz: weight tensor A has rank > 2: " ++ A)
      | _, None => Error ("Lipschitz: missing Lipschitz bound for Gemm input B: " ++ B)
      end
  | None, None =>
      Error ("Lipschitz: non-affine Gemm node (neither " ++ A ++ " nor " ++ B ++ " is a constant initializer)")
  end.

Definition step_node (p : norm_kind) (shn : string -> option (seq nat))
  (cenv : list (string * TensorQ)) (lenv : list (string * Q)) (n : NodeProto)
  : error_option (list (string * Q)) :=
  match n with
  | NodeProto_constructor inps outs _ (Some op) _ _ attribs _ _ _ =>
      if String.eqb op """Relu""" then
        match inps with
        | [A] =>
            match assoc_lookup A lenv with
            | Some L_A => Success (bind_outputs_lip outs L_A lenv)
            | None => Error ("Lipschitz: missing Lipschitz bound for Relu input " ++ A)
            end
        | _ => Error "Lipschitz: Relu must have exactly 1 input"
        end
      else if String.eqb op """Gemm""" then
        match Q_of_float32 (gemm_alpha attribs), Q_of_float32 (gemm_beta attribs) with
        | Some q_alpha, Some q_beta =>
            let tA := gemm_transA attribs in
            let tB := gemm_transB attribs in
            match inps with
            | [A; B] =>
                match gemm_ab_contrib p cenv lenv A B q_alpha tA tB with
                | Error e => Error e
                | Success L_ab => Success (bind_outputs_lip outs L_ab lenv)
                end
            | [A; B; C] =>
                match gemm_ab_contrib p cenv lenv A B q_alpha tA tB,
                      gemm_c_contrib p shn lenv A B (Some C) q_beta tA tB with
                | Success L_ab, Success L_c =>
                    Success (bind_outputs_lip outs (Qadd L_ab L_c) lenv)
                | Error e, _ => Error e
                | _, Error e => Error e
                end
            | _ => Error "Lipschitz: Gemm must have 2 or 3 inputs"
            end
        | _, _ => Error "Lipschitz: non-finite alpha or beta attribute in Gemm"
        end
      else
        Error ("Lipschitz: unsupported operator " ++ op)
  | _ => Error "Lipschitz: node without op_type"
  end.

Fixpoint run_nodes (p : norm_kind) (shn : string -> option (seq nat))
  (cenv : list (string * TensorQ)) (lenv : list (string * Q)) (nodes : list NodeProto)
  : error_option (list (string * Q)) :=
  match nodes with
  | [] => Success lenv
  | n :: ns =>
      trace_step ("  node: " ++ node_label n) (fun _ =>
        match step_node p shn cenv lenv n with
        | Error e => Error e
        | Success lenv' => run_nodes p shn cenv lenv' ns
        end)
  end.

Fixpoint aggregate_outputs (p : norm_kind) (lenv : list (string * Q))
  (outs : list ValueInfoProto) : error_option Q :=
  match outs with
  | [] => Success (0 # 1)
  | o :: os =>
      match value_name o with
      | None => Error "Lipschitz: output without name"
      | Some nm =>
          match assoc_lookup nm lenv, aggregate_outputs p lenv os with
          | Some L_o, Success L_rest =>
              match p with
              | LInf => Success (Qmax_r L_o L_rest)
              | L1 => Success (Qadd L_o L_rest)
              end
          | None, _ => Error ("Lipschitz: missing Lipschitz bound for output " ++ nm)
          | _, Error e => Error e
          end
      end
  end.

(** Top-level computable Lipschitz bound computation on a [ModelProto]. *)
Definition lipschitz_model (p : norm_kind) (m : ModelProto) : error_option Q :=
  trace_step "Checking model well-formedness..." (fun _ =>
    if negb (model_well_formed m) then
      Error "Lipschitz: ONNX model failed well-formedness check (must be opset 23 acyclic Gemm/Relu graph)"
    else
      match m with
      | ModelProto_constructor _ _ _ _ _ _ _
          (Some (GraphProto_constructor nodes _ inits _ _ inps outs _ _ _)) _ _ _ _ =>
          trace_step "Decoding constant initializers to exact rationals..." (fun _ =>
            match build_const_env inits with
            | Error e => Error e
            | Success cenv =>
                let shn := infer_dims nodes inps inits in
                let lenv0 := build_input_lip_env inps (build_init_lip_env inits) in
                trace_step "Propagating Lipschitz bounds through graph nodes..." (fun _ =>
                  match run_nodes p shn cenv lenv0 nodes with
                  | Error e => Error e
                  | Success lenv_final => aggregate_outputs p lenv_final outs
                  end)
            end)
      | _ => Error "Lipschitz: model has no graph"
      end).
