Set Warnings "-notation-overridden,-ambiguous-paths".

From Stdlib Require Import ZArith QArith Qabs Qminmax Qreals Reals Lra Lia.
From Flocq Require Import Bits Binary Defs Core.
From ONNXFormalization.ProtobufDatatypes Require Import float int.
From ONNXFormalization.VNNLIB.ONNX Require Import inst_reals.

(** * Exact rational conversion for ONNX scalar values

    Provides computable, exact conversion from IEEE-754 float32 (and int32/int64)
    to Rocq rationals [Q], together with proofs that [Q2R] agrees with
    [inst_reals.R_of_float32] (= [Flocq.IEEE754.Binary.B2R 24 128]).
*)

(** Reduced rational operations to prevent denominator blowup during extraction. *)
Definition Qadd (a b : Q) : Q := Qred (Qplus a b).
Definition Qmul (a b : Q) : Q := Qred (Qmult a b).
Definition Qabs_r (a : Q) : Q := Qred (Qabs a).
Definition Qmax_r (a b : Q) : Q := if Qle_bool a b then b else a.

Definition Q_pow2 (e : Z) : Q :=
  match e with
  | Z0 => 1 # 1
  | Zpos p => Z.pow_pos 2 p # 1
  | Zneg p => 1 # Pos.pow 2 p
  end.

Definition Q_of_float32 (f : float32) : option Q :=
  match f with
  | Binary.B754_zero _ => Some (0 # 1)
  | Binary.B754_finite s m e _ =>
      Some (Qmul ((if s then Z.neg m else Z.pos m) # 1) (Q_pow2 e))
  | Binary.B754_infinity _ => None
  | Binary.B754_nan _ _ _ => None
  end.

Definition Q_of_int32 (i : int32) : Q := inject_Z (Z_of_int32 i).
Definition Q_of_int64 (i : int64) : Q := inject_Z (Z_of_int64 i).

Lemma Q2R_Qred (q : Q) : Q2R (Qred q) = Q2R q.
Proof.
  apply Qeq_eqR.
  apply Qred_correct.
Qed.

Lemma Q2R_inject_Z (z : Z) : Q2R (inject_Z z) = IZR z.
Proof.
  unfold Q2R, inject_Z; simpl.
  field.
Qed.

Lemma Q2R_Qadd (a b : Q) : Q2R (Qadd a b) = (Q2R a + Q2R b)%R.
Proof.
  unfold Qadd. rewrite Q2R_Qred, Q2R_plus. reflexivity.
Qed.

Lemma Q2R_Qmul (a b : Q) : Q2R (Qmul a b) = (Q2R a * Q2R b)%R.
Proof.
  unfold Qmul. rewrite Q2R_Qred, Q2R_mult. reflexivity.
Qed.

Lemma Q2R_Qabs (q : Q) : Q2R (Qabs q) = Rabs (Q2R q).
Proof.
  destruct q as [n d].
  unfold Q2R, Qabs, Rdiv; simpl.
  rewrite Rabs_mult.
  rewrite Rabs_inv.
  rewrite (Rabs_pos_eq (IZR (Z.pos d))); [| apply IZR_le; lia].
  rewrite <- abs_IZR. reflexivity.
Qed.

Lemma Q2R_Qabs_r (q : Q) : Q2R (Qabs_r q) = Rabs (Q2R q).
Proof.
  unfold Qabs_r. rewrite Q2R_Qred, Q2R_Qabs. reflexivity.
Qed.

Lemma Q2R_Qmax_r (a b : Q) : Q2R (Qmax_r a b) = Rmax (Q2R a) (Q2R b).
Proof.
  unfold Qmax_r.
  destruct (Qle_bool a b) eqn:H.
  - apply Qle_bool_iff in H. apply Qle_Rle in H.
    symmetry. apply Rmax_right. exact H.
  - assert (Hba : (b <= a)%Q).
    { destruct (Qlt_le_dec a b) as [Hlt | Hle].
      - exfalso. apply Qlt_le_weak in Hlt. apply Qle_bool_iff in Hlt. congruence.
      - exact Hle. }
    apply Qle_Rle in Hba.
    symmetry. apply Rmax_left. exact Hba.
Qed.

Lemma Q2R_0 : Q2R (0 # 1) = 0%R.
Proof.
  unfold Q2R; simpl; lra.
Qed.

Lemma Q2R_1 : Q2R (1 # 1) = 1%R.
Proof.
  unfold Q2R; simpl; lra.
Qed.

Lemma IZR_Zpow_pos (p : positive) : IZR (Z.pow_pos 2 p) = bpow radix2 (Z.pos p).
Proof.
  rewrite Z.pow_pos_fold.
  rewrite <- (IZR_Zpower radix2 (Z.pos p)); [reflexivity | lia].
Qed.

Lemma Q2R_Q_pow2 (e : Z) : Q2R (Q_pow2 e) = bpow radix2 e.
Proof.
  destruct e as [| p | p].
  - unfold Q_pow2; rewrite Q2R_1; reflexivity.
  - unfold Q_pow2, Q2R; simpl.
    rewrite Rinv_1, Rmult_1_r.
    apply IZR_Zpow_pos.
  - unfold Q_pow2, Q2R; simpl.
    rewrite Rmult_1_l.
    f_equal. f_equal.
    rewrite Z.pow_pos_fold.
    rewrite Pos2Z.inj_pow_pos. reflexivity.
Qed.

Lemma Q2R_Q_of_float32 (f : float32) (q : Q) :
  Q_of_float32 f = Some q -> Q2R q = R_of_float32 f.
Proof.
  destruct f; unfold Q_of_float32; intro H; try discriminate.
  - injection H as <-. rewrite Q2R_0. reflexivity.
  - injection H as <-.
    rewrite Q2R_Qmul, Q2R_Q_pow2.
    unfold R_of_float32, Binary.B2R, Defs.F2R; simpl.
    f_equal.
    unfold Q2R; simpl. rewrite Rinv_1, Rmult_1_r.
    destruct s; reflexivity.
Qed.

Lemma Q2R_Q_of_int32 (i : int32) : Q2R (Q_of_int32 i) = IZR (Z_of_int32 i).
Proof. apply Q2R_inject_Z. Qed.

Lemma Q2R_Q_of_int64 (i : int64) : Q2R (Q_of_int64 i) = IZR (Z_of_int64 i).
Proof. apply Q2R_inject_Z. Qed.
