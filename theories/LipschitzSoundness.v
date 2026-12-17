Set Warnings "-notation-overridden,-ambiguous-paths,-notation-incompatible-prefix".

From Stdlib Require Import Strings.String ZArith QArith Qreals Reals List PeanoNat Eqdep_dec.
From mathcomp Require Import boot algebra order reals Rstruct finmap.
From mathcomp Require Import interval_inference.
From ONNXFormalization.External Require Import error_option.
From ONNXFormalization.ProtobufDatatypes Require Import float int.
From ONNXFormalization.ONNXConverter Require Import model.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst well_formed_model inst_sem inst_reals.
From Lipschitz Require Import QFloat TensorNorms MatrixNormQ LipschitzAlgo.

Import Order.TTheory.
Import GRing.Theory.
Import Num.Theory.
Import EqNotations.

Open Scope ring_scope.
Open Scope order_scope.
Open Scope fmap_scope.

(** * Soundness of [lipschitz_model] with respect to [inst_reals.interp_modelR] *)

(** ** Shape equality from [shapeR] *)

Lemma shapeR_eq_tensor_shape (u v : T R) :
  shapeR u = shapeR v -> tensor_shape u = tensor_shape v.
Proof.
  case: u => k1 [us1 t1]; case: v => k2 [us2 t2].
  rewrite /shapeR /tensor_shape /= => E.
  have E1 := dims_typeE (map (fun q : {posnum nat} => q%:num) (tval us1)) k1 us1 erefl.
  have E2 := dims_typeE (map (fun q : {posnum nat} => q%:num) (tval us2)) k2 us2 erefl.
  by rewrite E1 E2 E.
Qed.

Lemma gammaR_ok_same_shape {shn defined gamma1 gamma2} (s : string)
  (H1 : s \in domf gamma1) (H2 : s \in domf gamma2) :
  gammaR_ok shn defined gamma1 -> gammaR_ok shn defined gamma2 -> s \in defined ->
  tensor_shape gamma1.[H1] = tensor_shape gamma2.[H2].
Proof.
  move=> ok1 ok2 sin.
  have E1 := gammaR_ok_get s H1 ok1 sin.
  have E2 := gammaR_ok_get s H2 ok2 sin.
  apply: shapeR_eq_tensor_shape.
  by move: E1 E2 => -> [->].
Qed.

(** ** Environment soundness invariants *)

Definition const_env_sound (defined : seq string) (cenv : list (string * TensorQ))
  (gamma1 gamma2 : {fmap string -> T R}) : Prop :=
  forall s tq,
    assoc_lookup s cenv = Some tq ->
    s \in defined /\
    exists (tp : TensorProto) (Hs : tensorProtoSized tp),
      tensorQ_of_proto tp = Some tq /\
      gamma1.[? s] = Some (real_value (tensorProto_elem tp Hs)) /\
      gamma2.[? s] = Some (real_value (tensorProto_elem tp Hs)).

Definition lip_env_sound (p : norm_kind) (d : R) (lenv : list (string * Q))
  (gamma1 gamma2 : {fmap string -> T R}) : Prop :=
  forall s L,
    assoc_lookup s lenv = Some L ->
    0 <= Q2R L /\
    forall (H1 : s \in domf gamma1) (H2 : s \in domf gamma2),
      tensor_dist p gamma1.[H1] gamma2.[H2] <= Q2R L * d.

(** ** Lookup helper lemmas *)

Lemma assoc_lookup_bind_outputs (outs : list string) (L : Q) (lenv : list (string * Q)) (s : string) :
  assoc_lookup s (bind_outputs_lip outs L lenv) =
  if s \in outs then Some L else assoc_lookup s lenv.
Proof.
  elim: outs => [| o outs IH] //=.
  rewrite in_cons; case: (String.eqb_spec s o) => [-> | Hne].
  - by rewrite eqxx.
  - have Hne' : (s == o) = false by apply/eqP.
    by rewrite Hne' /= IH.
Qed.

Lemma build_const_env_inits (inits : seq TensorProto) (Hi : all (fun t => tensorNamed t && tensorProtoSized t) inits)
  (cenv : list (string * TensorQ)) :
  build_const_env inits = Success cenv ->
  forall s tq,
    assoc_lookup s cenv = Some tq ->
    s \in pmap tensor_name inits /\
    exists (tp : TensorProto) (Hs : tensorProtoSized tp),
      tensorQ_of_proto tp = Some tq /\
      (inits_fmapR inits Hi).[? s] = Some (real_value (tensorProto_elem tp Hs)).
Proof.
  elim: inits Hi cenv => [| tp rest IH] Hi cenv /=.
  - by move=> [<-] s tq.
  - case Etn: (tensor_name tp) => [nm|] //.
    case Etq: (tensorQ_of_proto tp) => [tq0|] //.
    case Erec: (build_const_env rest) => [env'|e] // [<-] s tq /=.
    rewrite fnd_set (init_nameP _ Etn).
    case: (String.eqb_spec s nm) => [-> [<-] | Hne Hlk].
    + rewrite eqxx in_cons eqxx; split => //.
      exists tp, (andP (andP Hi).1).2; split; [exact: Etq | reflexivity].
    + have Hne' : (s == nm) = false by apply/eqP.
      rewrite Hne' in_cons Hne' /=.
      case: (IH (andP Hi).2 env' Erec s tq Hlk) => [Hin [tp' [Hs' [Htq' Hfnd']]]].
      by split => //; exists tp', Hs'.
Qed.

Lemma inputs_fmapR_preserve {vs : seq ValueInfoProto}
  (Hn : forall i : 'I_(size vs), value_named (tnth (in_tuple vs) i))
  (xs : 'I_(size vs) -> T R) (gamma : {fmap string -> T R}) (s : string) :
  s \notin pmap value_name vs ->
  (@inputs_fmapR vs Hn xs gamma).[? s] = gamma.[? s].
Proof.
  move=> Hnot; rewrite /inputs_fmapR.
  have : forall l : seq 'I_(size vs),
    (foldr (fun i g => g.[input_name _ (Hn i) <- xs i]) gamma l).[? s] = gamma.[? s].
  { elim => [| i l IH] //=.
    rewrite fnd_set.
    have Hne : (s == input_name (tnth (in_tuple vs) i) (Hn i)) = false.
    { apply/eqP => Es; apply: (negP Hnot).
      rewrite mem_pmap; apply/mapP; exists (tnth (in_tuple vs) i); first exact: mem_tnth.
      by rewrite Es (input_nameE _ (Hn i)). }
    by rewrite Hne IH. }
  exact.
Qed.

Lemma build_init_lip_env_lookup (inits : seq TensorProto) (s : string) (L : Q) :
  assoc_lookup s (build_init_lip_env inits) = Some L ->
  L = (0 # 1) /\ s \in pmap tensor_name inits.
Proof.
  elim: inits => [| tp rest IH] //=.
  case Etn: (tensor_name tp) => [nm|] /=.
  - case: (String.eqb_spec s nm) => [-> [<-] | Hne Hlk].
    + by rewrite in_cons eqxx.
    + case: (IH Hlk) => -> Hin; by rewrite in_cons Hin orbT.
  - by move=> /IH [-> Hin].
Qed.

Lemma build_input_lip_env_lookup (inps : seq ValueInfoProto) (base : list (string * Q))
  (s : string) (L : Q) :
  assoc_lookup s (build_input_lip_env inps base) = Some L ->
  (L = (1 # 1) /\ s \in pmap value_name inps) \/
  (s \notin pmap value_name inps /\ assoc_lookup s base = Some L).
Proof.
  elim: inps => [| v rest IH] //=.
  - by move=> H; right; split.
  - case Evn: (value_name v) => [nm|] /=.
    + case: (String.eqb_spec s nm) => [-> [<-] | Hne Hlk].
      * by left; rewrite in_cons eqxx.
      * case: (IH Hlk) => [[-> Hin] | [Hnot Hbase]].
        -- by left; rewrite in_cons Hin orbT.
        -- right; split => //.
           by rewrite in_cons negb_or Hnot andbT; apply/eqP.
    + exact: IH.
Qed.

(** ** Helper: uniqueness of input names gives injectivity of index *)

Lemma pmap_uniq_nth {A B : eqType} (f : A -> option B) (s : seq A)
  (Hall : forall i : 'I_(size s), isSome (f (tnth (in_tuple s) i)))
  (Hu : uniq (pmap f s)) (i1 i2 : 'I_(size s)) (b : B) :
  f (tnth (in_tuple s) i1) = Some b ->
  f (tnth (in_tuple s) i2) = Some b ->
  i1 = i2.
Proof.
  elim: s Hall Hu i1 i2 => [| a s IH] Hall Hu i1 i2; first by case: i1.
  have Hfa : isSome (f a) by have := Hall ord0; rewrite (tnth_nth a).
  case Efa: (f a) Hfa => [b0|] // _.
  move: Hu => /=; rewrite Efa /= => /andP [Hb0 Hus].
  have Hall' : forall i : 'I_(size s), isSome (f (tnth (in_tuple s) i)).
  { move=> i; have := Hall (lift ord0 i); by rewrite !(tnth_nth a). }
  case: (unliftP ord0 i1) => [j1 -> | ->]; case: (unliftP ord0 i2) => [j2 -> | ->].
  - rewrite !(tnth_nth a) /= => E1 E2; congr (lift ord0).
    apply: (IH Hall' Hus j1 j2); [by rewrite (tnth_nth a) | by rewrite (tnth_nth a)].
  - rewrite !(tnth_nth a) /= Efa => E1 [Eb]; exfalso; apply: (negP Hb0).
    rewrite Eb mem_pmap; apply/mapP; exists (tnth (in_tuple s) j1); first exact: mem_tnth.
    by rewrite (tnth_nth a) E1.
  - rewrite !(tnth_nth a) /= Efa => /Some_inj Eb E2; exfalso; apply: (negP Hb0).
    rewrite Eb mem_pmap; apply/mapP; exists (tnth (in_tuple s) j2); first exact: mem_tnth.
    by rewrite (tnth_nth a) E2.
  - done.
Qed.

Lemma init_envs_sound (p : norm_kind) (inps : seq ValueInfoProto) (inits : seq TensorProto)
  (Hn : forall i : 'I_(size inps), value_named (tnth (in_tuple inps) i))
  (Hi : all (fun t => tensorNamed t && tensorProtoSized t) inits)
  (Huniq : uniq (pmap value_name inps ++ pmap tensor_name inits)%SEQ)
  (xs ys : 'I_(size inps) -> T R)
  (cenv : list (string * TensorQ)) :
  build_const_env inits = Success cenv ->
  let gamma1 := inputs_fmapR Hn xs (inits_fmapR inits Hi) in
  let gamma2 := inputs_fmapR Hn ys (inits_fmapR inits Hi) in
  const_env_sound (pmap value_name inps ++ pmap tensor_name inits)%SEQ cenv gamma1 gamma2 /\
  lip_env_sound p (tuple_dist p xs ys) (build_input_lip_env inps (build_init_lip_env inits)) gamma1 gamma2.
Proof.
  move=> Hcenv /=.
  move: Huniq; rewrite cat_uniq => /and3P [Hui Hdisj Huit].
  split.
  - (* const_env_sound *)
    move=> s tq Hlk.
    case: (build_const_env_inits inits Hi cenv Hcenv s tq Hlk) => [Hin [tp [Hs [Htq Hfnd]]]].
    split; first by rewrite mem_cat Hin orbT.
    have Hnotin : s \notin pmap value_name inps.
    { apply/negP => Hvin; move/hasP: Hdisj; apply; by exists s. }
    exists tp, Hs; split; first exact: Htq.
    by rewrite !inputs_fmapR_preserve //; split.
  - (* lip_env_sound *)
    move=> s L /build_input_lip_env_lookup [[-> Hin] | [Hnot /build_init_lip_env_lookup [-> Hin]]].
    + (* Input variable: L = 1 *)
      rewrite Q2R_1_mc mul1r; split; first exact: ler01.
      move=> H1 H2.
      have H1f := in_fnd H1; have H2f := in_fnd H2.
      case: (inputs_fmapR_fnd _ _ _ _ _ _ H1f) => [[i1 [Ev1 E1]] | Hf1]; first last.
      { exfalso; case: (inits_fmapR_fnd _ _ _ _ Hf1) => [tp [tin Etn _]].
        have Ht : s \in pmap tensor_name inits by rewrite mem_pmap; apply/mapP; exists tp.
        by move/hasP: Hdisj; apply; exists s. }
      case: (inputs_fmapR_fnd _ _ _ _ _ _ H2f) => [[i2 [Ev2 E2]] | Hf2]; first last.
      { exfalso; case: (inits_fmapR_fnd _ _ _ _ Hf2) => [tp [tin Etn _]].
        have Ht : s \in pmap tensor_name inits by rewrite mem_pmap; apply/mapP; exists tp.
        by move/hasP: Hdisj; apply; exists s. }
      have Hall : forall i : 'I_(size inps), isSome (value_name (tnth (in_tuple inps) i)).
      { move=> i; by rewrite (input_nameE _ (Hn i)). }
      have Ei : i1 = i2 := pmap_uniq_nth value_name inps Hall Hui i1 i2 s Ev1 Ev2.
      rewrite E1 E2 Ei; exact: tensor_dist_le_tuple_dist.
    + (* Initializer: L = 0 *)
      rewrite Q2R_0_mc mul0r; split; first exact: lexx.
      move=> H1 H2.
      have E1 : Some (inputs_fmapR Hn xs (inits_fmapR inits Hi)).[H1] = (inits_fmapR inits Hi).[? s].
      { by rewrite -in_fnd inputs_fmapR_preserve. }
      have E2 : Some (inputs_fmapR Hn ys (inits_fmapR inits Hi)).[H2] = (inits_fmapR inits Hi).[? s].
      { by rewrite -in_fnd inputs_fmapR_preserve. }
      have Eq : (inputs_fmapR Hn xs (inits_fmapR inits Hi)).[H1] =
                (inputs_fmapR Hn ys (inits_fmapR inits Hi)).[H2].
      { by apply: Some_inj; rewrite E1 -E2. }
      by rewrite Eq tensor_dist_refl.
Qed.

(** ** Preservation of invariants across [bind_outputsR] *)

Lemma const_env_sound_bind {defined outs cenv gamma1 gamma2} (v1 v2 : T R) :
  all (fun o => o \notin defined) outs ->
  const_env_sound defined cenv gamma1 gamma2 ->
  const_env_sound (outs ++ defined)%SEQ cenv (bind_outputsR gamma1 outs v1) (bind_outputsR gamma2 outs v2).
Proof.
  move=> Hdisj Hc s tq Hlk.
  case: (Hc s tq Hlk) => [Hin [tp [Hs [Htq [E1 E2]]]]].
  split; first by rewrite mem_cat Hin orbT.
  have Hnot : (s \in outs) = false.
  { apply/negP => Hso; move: (allP Hdisj s Hso); by rewrite Hin. }
  exists tp, Hs; split; first exact: Htq.
  by rewrite !bind_outputsR_fnd Hnot; split.
Qed.

Lemma lip_env_sound_bind {p d outs lenv gamma1 gamma2} (L : Q) (v1 v2 : T R) :
  0 <= Q2R L ->
  tensor_dist p v1 v2 <= Q2R L * d ->
  lip_env_sound p d lenv gamma1 gamma2 ->
  lip_env_sound p d (bind_outputs_lip outs L lenv) (bind_outputsR gamma1 outs v1) (bind_outputsR gamma2 outs v2).
Proof.
  move=> HL0 Hdist Hlip s L'.
  rewrite assoc_lookup_bind_outputs.
  case Eout: (s \in outs).
  - move=> [<-]; split; first exact: HL0.
    move=> H1 H2.
    have E1 : (bind_outputsR gamma1 outs v1).[H1] = v1.
    { by have := in_fnd H1; rewrite bind_outputsR_fnd Eout => -[]. }
    have E2 : (bind_outputsR gamma2 outs v2).[H2] = v2.
    { by have := in_fnd H2; rewrite bind_outputsR_fnd Eout => -[]. }
    by rewrite E1 E2.
  - move=> Hlk; case: (Hlip s L' Hlk) => [HL'0 Hbound]; split; first exact: HL'0.
    move=> H1 H2.
    have H1' : s \in domf gamma1 by move: H1; rewrite bind_outputsR_dom Eout.
    have H2' : s \in domf gamma2 by move: H2; rewrite bind_outputsR_dom Eout.
    have E1 : (bind_outputsR gamma1 outs v1).[H1] = gamma1.[H1'].
    { by have := in_fnd H1; rewrite bind_outputsR_fnd Eout in_fnd => -[]. }
    have E2 : (bind_outputsR gamma2 outs v2).[H2] = gamma2.[H2'].
    { by have := in_fnd H2; rewrite bind_outputsR_fnd Eout in_fnd => -[]. }
    by rewrite E1 E2; exact: Hbound.
Qed.

(** ** Helper: [bcast2] on two equal-shape tensors with [castmx] *)

Lemma bcast2_eq {u v : T R} (Hu : (projT1 u <= 2)%nat) (Hv : (projT1 v <= 2)%nat)
  (E : u = v) :
  bcast2 u Hu = bcast2 v Hv.
Proof.
  subst v; by rewrite (bool_irrelevance Hu Hv).
Qed.

Lemma castmx_scale {m m' n n' : nat} (eqm : m = m') (eqn : n = n') (a : R) (M : 'M[R]_(m, n)) :
  castmx (eqm, eqn) (a *: M) = a *: castmx (eqm, eqn) M.
Proof. by subst m' n'; rewrite !castmx_id. Qed.

Lemma castmx_mulr {m k n n' : nat} (eq_c : n = n') (A : 'M[R]_(m, k)) (B : 'M[R]_(k, n)) :
  castmx (erefl m, eq_c) (A *m B) = A *m castmx (erefl k, eq_c) B.
Proof. by subst n'; rewrite !castmx_id. Qed.

Lemma castmx_mull {m m' k k' n : nat} (eq_r : m = m') (eq_k : k = k') (A : 'M[R]_(m, k)) (B : 'M[R]_(k, n)) :
  castmx (eq_r, erefl n) (A *m B) = castmx (eq_r, eq_k) A *m castmx (eq_k, erefl n) B.
Proof. by subst m' k'; rewrite !castmx_id. Qed.

Lemma mx_dist_trans_mx (p : norm_kind) (t : int64) {r1 c1 r2 c2 : {posnum nat}}
  (er : r2%:num = r1%:num) (ec : c2%:num = c1%:num)
  (er' : (trans_shape t (r2, c2)).1%:num = (trans_shape t (r1, c1)).1%:num)
  (ec' : (trans_shape t (r2, c2)).2%:num = (trans_shape t (r1, c1)).2%:num)
  (M1 : 'M[R]_(r1%:num, c1%:num)) (M2 : 'M[R]_(r2%:num, c2%:num)) :
  mx_dist p (trans_mx t M1) (castmx (er', ec') (trans_mx t M2)) =
  mx_dist p M1 (castmx (er, ec) M2).
Proof.
  have Er : r2 = r1 by apply: val_inj.
  have Ec : c2 = c1 by apply: val_inj.
  subst r2 c2.
  have -> : castmx (er, ec) M2 = M2
    by rewrite (eq_irrelevance er erefl) (eq_irrelevance ec erefl) castmx_id.
  have -> : castmx (er', ec') (trans_mx t M2) = trans_mx t M2
    by rewrite (eq_irrelevance er' erefl) (eq_irrelevance ec' erefl) castmx_id.
  rewrite /trans_mx /trans_shape; case: (Z_of_int64 t) => [| ? | ?]; [done | exact: mx_dist_tr | exact: mx_dist_tr].
Qed.

Lemma mx_opnorm_cast (want_linf : bool) {m1 n1 m2 n2 : nat} (eqm : m1 = m2) (eqn : n1 = n2) (M : 'M[R]_(m1, n1)) :
  (if want_linf then mx_opnorm_linf (castmx (eqm, eqn) M) else mx_opnorm_l1 (castmx (eqm, eqn) M)) =
  (if want_linf then mx_opnorm_linf M else mx_opnorm_l1 M).
Proof. by subst m2 n2; rewrite castmx_id. Qed.

(** ** Gemm node soundness *)

Lemma gemm_ab_contrib_sound (p : norm_kind) {shn defined cenv lenv gamma1 gamma2}
  (d : R) (Hd : 0 <= d)
  (A B : string) (HA1 : A \in domf gamma1) (HB1 : B \in domf gamma1)
  (HA2 : A \in domf gamma2) (HB2 : B \in domf gamma2)
  (HinA : A \in defined) (HinB : B \in defined)
  (ok1 : gammaR_ok shn defined gamma1) (ok2 : gammaR_ok shn defined gamma2)
  (Hc : const_env_sound defined cenv gamma1 gamma2)
  (Hlip : lip_env_sound p d lenv gamma1 gamma2)
  (attribs : seq AttributeProto) (q_alpha L_ab : Q)
  (Hqa : Q_of_float32 (gemm_alpha attribs) = Some q_alpha)
  (optC1 optC2 : option (T R))
  (Hok1 : gemm_valuesR_ok gamma1.[HA1] gamma1.[HB1] optC1 attribs)
  (Hok2 : gemm_valuesR_ok gamma2.[HA2] gamma2.[HB2] optC2 attribs) :
  gemm_ab_contrib p cenv lenv A B q_alpha (gemm_transA attribs) (gemm_transB attribs) = Success L_ab ->
  let A1' := trans_mx (gemm_transA attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HA1] (gemmR_rank_a Hok1))))) in
  let B1' := castmx (gemmR_inner Hok1, erefl) (trans_mx (gemm_transB attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HB1] (gemmR_rank_b Hok1)))))) in
  let A2' := trans_mx (gemm_transA attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HA2] (gemmR_rank_a Hok2))))) in
  let B2' := castmx (gemmR_inner Hok2, erefl) (trans_mx (gemm_transB attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HB2] (gemmR_rank_b Hok2)))))) in
  let EA := gammaR_ok_same_shape A HA1 HA2 ok1 ok2 HinA in
  let EB := gammaR_ok_same_shape B HB1 HB2 ok1 ok2 HinB in
  0 <= Q2R L_ab /\
  mx_dist p (R_of_float32 (gemm_alpha attribs) *: (A1' *m B1'))
            (castmx (congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA),
                     congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB))
                    (R_of_float32 (gemm_alpha attribs) *: (A2' *m B2')))
  <= Q2R L_ab * d.
Proof.
  move=> Hab.
  set EA := gammaR_ok_same_shape A HA1 HA2 ok1 ok2 HinA.
  set EB := gammaR_ok_same_shape B HB1 HB2 ok1 ok2 HinB.
  have Halpha : Q2R q_alpha = R_of_float32 (gemm_alpha attribs) := Q2R_Q_of_float32 _ _ Hqa.
  rewrite /gemm_ab_contrib in Hab.
  case Eca: (assoc_lookup A cenv) Hab => [tqA|] Hab;
  case Ecb: (assoc_lookup B cenv) Hab => [tqB|] Hab //.
  - (* Case 1: Both A and B are constant *)
    case: Hab => <-.
    rewrite Q2R_0_mc mul0r; split; first exact: lexx.
    case: (Hc A tqA Eca) => [_ [tpA [HsA [_ [EA1 EA2]]]]].
    case: (Hc B tqB Ecb) => [_ [tpB [HsB [_ [EB1 EB2]]]]].
    have EqA : gamma1.[HA1] = gamma2.[HA2].
    { by move: (in_fnd HA1) (in_fnd HA2); rewrite EA1 EA2 => -[<-] [<-]. }
    have EqB : gamma1.[HB1] = gamma2.[HB2].
    { by move: (in_fnd HB1) (in_fnd HB2); rewrite EB1 EB2 => -[<-] [<-]. }
    (* Equal inputs -> castmx is identity and distance is 0 *)
    move: EA EB Hok2; rewrite -EqA -EqB => EA' EB' Hok2'.
    rewrite (eq_axiomK EA') (eq_axiomK EB') /= castmx_id.
    have -> : gemmR_rank_a Hok2' = gemmR_rank_a Hok1 by exact: bool_irrelevance.
    have -> : gemmR_rank_b Hok2' = gemmR_rank_b Hok1 by exact: bool_irrelevance.
    have -> : gemmR_inner Hok2' = gemmR_inner Hok1 by exact: eq_irrelevance.
    by rewrite mx_dist_refl.
  - (* Case 2: A constant, B variable *)
    case E2d: (tq_to_2d tqA) Hab => [[[ra ca] dataA]|] // Hab.
    case Elb: (assoc_lookup B lenv) Hab => [L_B|] // [<-].
    case: (Hc A tqA Eca) => [_ [tpA [HsA [HtqA [EA1 EA2]]]]].
    case: (Hlip B L_B Elb) => [HLB0 HLB].
    have EqA : gamma1.[HA1] = gamma2.[HA2].
    { by move: (in_fnd HA1) (in_fnd HA2); rewrite EA1 EA2 => -[<-] [<-]. }
    have EAv : gamma1.[HA1] = real_value (tensorProto_elem tpA HsA).
    { by move: (in_fnd HA1); rewrite EA1 => -[]. }
    (* Bring A2' to A1' and cast B2' to match B1's shape *)
    move: EA Hok2; rewrite -EqA => EA' Hok2'.
    rewrite (eq_axiomK EA').
    have -> : gemmR_rank_a Hok2' = gemmR_rank_a Hok1 by exact: bool_irrelevance.
    (* Relate A1' to dataA via real_value_bcast2_entry *)
    have HrankA : (projT1 (real_value (tensorProto_elem tpA HsA)) <= 2)%nat
      by rewrite -EAv; exact: gemmR_rank_a Hok1.
    case: (real_value_bcast2_entry tpA HsA tqA HrankA ra ca dataA HtqA E2d) => [[Hra Hca] [HszA HentA]].
    set MA := matrix_of_ntensor (projT2 (projT2 (bcast2 (real_value (tensorProto_elem tpA HsA)) HrankA))).
    set want_linf := match p with LInf => true | L1 => false end.
    have HnormA : Q2R (mx_opnorm_Q want_linf (gemm_transA attribs) ra ca dataA) =
                  if want_linf then mx_opnorm_linf (trans_mx (gemm_transA attribs) MA)
                  else mx_opnorm_l1 (trans_mx (gemm_transA attribs) MA).
    { rewrite -Hra -Hca; apply: Q2R_mx_opnorm_Q; [by rewrite Hra Hca | by move=> i j; rewrite [X in nth _ _ (i * X + j)]Hca; exact: HentA]. }
    have HnormA_ge0 : 0 <= Q2R (mx_opnorm_Q want_linf (gemm_transA attribs) ra ca dataA).
    { rewrite HnormA; case: ifP => _; [exact: mx_opnorm_linf_ge0 | exact: mx_opnorm_l1_ge0]. }
    split.
    { rewrite Q2R_Qmul_mc Q2R_Qabs_mc Q2R_Qmul_mc.
      exact: mulr_ge0 (normr_ge0 _) (mulr_ge0 HnormA_ge0 HLB0). }
    (* Rewrite A1' using EAv *)
    move: Hok1 Hok2' (gemmR_rank_a Hok1) => Hok1 Hok2' Hra1.
    rewrite castmx_scale mx_dist_scale Q2R_Qmul_mc Q2R_Qabs_mc Halpha Q2R_Qmul_mc.
    rewrite -mulrA -mulrA; apply: ler_wpM2l; first exact: normr_ge0.
    (* Move castmx inside A1' *m B2' *)
    set A1' := trans_mx (gemm_transA attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HA1] Hra1)))).
    set B1' := castmx (gemmR_inner Hok1, erefl) (trans_mx (gemm_transB attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HB1] (gemmR_rank_b Hok1)))))).
    set B2' := castmx (gemmR_inner Hok2', erefl) (trans_mx (gemm_transB attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HB2] (gemmR_rank_b Hok2')))))).
    set eq_c := congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB).
    rewrite castmx_mulr.
    have HdistB : mx_dist p B1' (castmx (erefl, eq_c) B2') = tensor_dist p gamma1.[HB1] gamma2.[HB2].
    { rewrite -(bcast2_dist p gamma1.[HB1] gamma2.[HB2] (gemmR_rank_b Hok1) (gemmR_rank_b Hok2') EB).
      rewrite /B1' /B2' -(mx_dist_cast p (esym (gemmR_inner Hok1), esym erefl)) castmxK !castmx_comp.
      exact: mx_dist_trans_mx. }
    have HnormA' : Q2R (mx_opnorm_Q want_linf (gemm_transA attribs) ra ca dataA) =
                   if want_linf then mx_opnorm_linf A1' else mx_opnorm_l1 A1'.
    { rewrite HnormA /A1' /MA; move: (Hra1); rewrite EAv => Hra1'.
      by rewrite (bool_irrelevance Hra1' HrankA). }
    rewrite /want_linf in HnormA' *; move: HdistB HLB HLB0 HnormA'; clear Hlip HnormA HnormA_ge0 want_linf; case: p => HdistB HLB HLB0 HnormA'.
    + cbv iota zeta; rewrite HnormA'; apply: le_trans (mx_dist_linf_mul_left A1' B1' (castmx (erefl, eq_c) B2')) _.
      rewrite /= in HdistB; rewrite HdistB; apply: ler_wpM2l; [exact: mx_opnorm_linf_ge0 | exact: HLB].
    + cbv iota zeta; rewrite HnormA'; apply: le_trans (mx_dist_l1_mul_left A1' B1' (castmx (erefl, eq_c) B2')) _.
      rewrite /= in HdistB; rewrite HdistB; apply: ler_wpM2l; [exact: mx_opnorm_l1_ge0 | exact: HLB].
  - (* Case 3: A variable, B constant *)
    case E2d: (tq_to_2d tqB) Hab => [[[rb cb] dataB]|] // Hab.
    case Ela: (assoc_lookup A lenv) Hab => [L_A|] // [<-].
    case: (Hc B tqB Ecb) => [_ [tpB [HsB [HtqB [EB1 EB2]]]]].
    case: (Hlip A L_A Ela) => [HLA0 HLA].
    have EqB : gamma1.[HB1] = gamma2.[HB2].
    { by move: (in_fnd HB1) (in_fnd HB2); rewrite EB1 EB2 => -[<-] [<-]. }
    have EBv : gamma1.[HB1] = real_value (tensorProto_elem tpB HsB).
    { by move: (in_fnd HB1); rewrite EB1 => -[]. }
    move: EB Hok2; rewrite -EqB => EB' Hok2'.
    rewrite (eq_axiomK EB').
    have -> : gemmR_rank_b Hok2' = gemmR_rank_b Hok1 by exact: bool_irrelevance.
    have HrankB : (projT1 (real_value (tensorProto_elem tpB HsB)) <= 2)%nat
      by rewrite -EBv; exact: gemmR_rank_b Hok1.
    case: (real_value_bcast2_entry tpB HsB tqB HrankB rb cb dataB HtqB E2d) => [[Hrb Hcb] [HszB HentB]].
    set MB := matrix_of_ntensor (projT2 (projT2 (bcast2 (real_value (tensorProto_elem tpB HsB)) HrankB))).
    set want_linf := match p with LInf => false | L1 => true end.
    have HnormB : Q2R (mx_opnorm_Q want_linf (gemm_transB attribs) rb cb dataB) =
                  if want_linf then mx_opnorm_linf (trans_mx (gemm_transB attribs) MB)
                  else mx_opnorm_l1 (trans_mx (gemm_transB attribs) MB).
    { rewrite -Hrb -Hcb; apply: Q2R_mx_opnorm_Q; [by rewrite Hrb Hcb | by move=> i j; rewrite [X in nth _ _ (i * X + j)]Hcb; exact: HentB]. }
    have HnormB_ge0 : 0 <= Q2R (mx_opnorm_Q want_linf (gemm_transB attribs) rb cb dataB).
    { rewrite HnormB; case: ifP => _; [exact: mx_opnorm_linf_ge0 | exact: mx_opnorm_l1_ge0]. }
    split.
    { rewrite Q2R_Qmul_mc Q2R_Qabs_mc Q2R_Qmul_mc.
      exact: mulr_ge0 (normr_ge0 _) (mulr_ge0 HnormB_ge0 HLA0). }
    move: Hok1 Hok2' (gemmR_rank_b Hok1) => Hok1 Hok2' Hrb1.
    rewrite castmx_scale mx_dist_scale Q2R_Qmul_mc Q2R_Qabs_mc Halpha Q2R_Qmul_mc.
    rewrite -mulrA -mulrA; apply: ler_wpM2l; first exact: normr_ge0.
    set A1' := trans_mx (gemm_transA attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HA1] (gemmR_rank_a Hok1))))).
    set A2' := trans_mx (gemm_transA attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HA2] (gemmR_rank_a Hok2'))))).
    set B0 := trans_mx (gemm_transB attribs) (matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HB1] Hrb1)))).
    set B1' := castmx (gemmR_inner Hok1, erefl) B0.
    set B2' := castmx (gemmR_inner Hok2', erefl) B0.
    set eq_r := congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA).
    set eq_k := congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EA).
    rewrite (castmx_mull eq_r eq_k).
    have -> : castmx (eq_k, erefl) B2' = B1'.
    { rewrite /B1' /B2' castmx_comp; by rewrite (eq_irrelevance (etrans (gemmR_inner Hok2') eq_k) (gemmR_inner Hok1)) (eq_irrelevance (etrans erefl erefl) erefl). }
    have HdistA : mx_dist p A1' (castmx (eq_r, eq_k) A2') = tensor_dist p gamma1.[HA1] gamma2.[HA2].
    { rewrite -(bcast2_dist p gamma1.[HA1] gamma2.[HA2] (gemmR_rank_a Hok1) (gemmR_rank_a Hok2') EA).
      exact: mx_dist_trans_mx. }
    have HnormB' : Q2R (mx_opnorm_Q want_linf (gemm_transB attribs) rb cb dataB) =
                   if want_linf then mx_opnorm_linf B1' else mx_opnorm_l1 B1'.
    { rewrite HnormB /B1' mx_opnorm_cast /B0 /MB; move: (Hrb1); rewrite EBv => Hrb1'.
      by rewrite (bool_irrelevance Hrb1' HrankB). }
    rewrite /want_linf in HnormB' *; move: HdistA HLA HLA0 HnormB'; clear Hlip HnormB HnormB_ge0 want_linf; case: p => HdistA HLA HLA0 HnormB'.
    + cbv iota zeta; rewrite HnormB'; apply: le_trans (mx_dist_linf_mul_right A1' (castmx (eq_r, eq_k) A2') B1') _.
      rewrite /= in HdistA; rewrite HdistA; apply: ler_wpM2l; [exact: mx_opnorm_l1_ge0 | exact: HLA].
    + cbv iota zeta; rewrite HnormB'; apply: le_trans (mx_dist_l1_mul_right A1' (castmx (eq_r, eq_k) A2') B1') _.
      rewrite /= in HdistA; rewrite HdistA; apply: ler_wpM2l; [exact: mx_opnorm_linf_ge0 | exact: HLA].
Qed.

Lemma castmx_bcast_mx {h1 w1 h2 w2 : {posnum nat}} {nr1 nc1 nr2 nc2 : nat}
  (eh : h2%:num = h1%:num) (ew : w2%:num = w1%:num)
  (er : nr2 = nr1) (ec : nc2 = nc1) (C : 'M[R]_(h2%:num, w2%:num)) :
  castmx (er, ec) (@bcast_mx R h2 w2 nr2 nc2 C) =
  @bcast_mx R h1 w1 nr1 nc1 (castmx (eh, ew) C).
Proof.
  have Eh : h2 = h1 by apply: val_inj.
  have Ew : w2 = w1 by apply: val_inj.
  subst h2 w2 nr2 nc2.
  by rewrite (eq_irrelevance eh erefl) (eq_irrelevance ew erefl) !castmx_id.
Qed.

Lemma gemm_c_contrib_sound (p : norm_kind) {shn defined lenv gamma1 gamma2}
  (d : R) (Hd : 0 <= d)
  (A B C : string) (HA1 : A \in domf gamma1) (HB1 : B \in domf gamma1) (HC1 : C \in domf gamma1)
  (HA2 : A \in domf gamma2) (HB2 : B \in domf gamma2) (HC2 : C \in domf gamma2)
  (HinA : A \in defined) (HinB : B \in defined) (HinC : C \in defined)
  (ok1 : gammaR_ok shn defined gamma1) (ok2 : gammaR_ok shn defined gamma2)
  (Hlip : lip_env_sound p d lenv gamma1 gamma2)
  (attribs : seq AttributeProto) (q_beta L_c : Q)
  (Hqb : Q_of_float32 (gemm_beta attribs) = Some q_beta)
  (Hok1 : gemm_valuesR_ok gamma1.[HA1] gamma1.[HB1] (Some gamma1.[HC1]) attribs)
  (Hok2 : gemm_valuesR_ok gamma2.[HA2] gamma2.[HB2] (Some gamma2.[HC2]) attribs) :
  gemm_c_contrib p shn lenv A B (Some C) q_beta (gemm_transA attribs) (gemm_transB attribs) = Success L_c ->
  let nr1 := (trans_shape (gemm_transA attribs) ((gemm_shape (projT1 (projT2 gamma1.[HA1]))).1, (gemm_shape (projT1 (projT2 gamma1.[HA1]))).2)).1%:num in
  let nc1 := (trans_shape (gemm_transB attribs) ((gemm_shape (projT1 (projT2 gamma1.[HB1]))).1, (gemm_shape (projT1 (projT2 gamma1.[HB1]))).2)).2%:num in
  let nr2 := (trans_shape (gemm_transA attribs) ((gemm_shape (projT1 (projT2 gamma2.[HA2]))).1, (gemm_shape (projT1 (projT2 gamma2.[HA2]))).2)).1%:num in
  let nc2 := (trans_shape (gemm_transB attribs) ((gemm_shape (projT1 (projT2 gamma2.[HB2]))).1, (gemm_shape (projT1 (projT2 gamma2.[HB2]))).2)).2%:num in
  let EA := gammaR_ok_same_shape A HA1 HA2 ok1 ok2 HinA in
  let EB := gammaR_ok_same_shape B HB1 HB2 ok1 ok2 HinB in
  let C1' := matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HC1] (gemmR_c Hok1)))) in
  let C2' := matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HC2] (gemmR_c Hok2)))) in
  0 <= Q2R L_c /\
  mx_dist p (R_of_float32 (gemm_beta attribs) *: @bcast_mx R _ _ nr1 nc1 C1')
            (castmx (congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA),
                     congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB))
                    (R_of_float32 (gemm_beta attribs) *: @bcast_mx R _ _ nr2 nc2 C2'))
  <= Q2R L_c * d.
Proof.
  move=> Hcc.
  set EA := gammaR_ok_same_shape A HA1 HA2 ok1 ok2 HinA.
  set EB := gammaR_ok_same_shape B HB1 HB2 ok1 ok2 HinB.
  set EC := gammaR_ok_same_shape C HC1 HC2 ok1 ok2 HinC.
  have Hbeta : Q2R q_beta = R_of_float32 (gemm_beta attribs) := Q2R_Q_of_float32 _ _ Hqb.
  rewrite /gemm_c_contrib in Hcc.
  case Elc: (assoc_lookup C lenv) Hcc => [L_C|] // Hcc.
  case: (Hlip C L_C Elc) => [HLC0 HLC].
  set C1' := matrix_of_ntensor (projT2 (projT2 (bcast2 gamma1.[HC1] (gemmR_c Hok1)))).
  set C2' := matrix_of_ntensor (projT2 (projT2 (bcast2 gamma2.[HC2] (gemmR_c Hok2)))).
  set nr1 := (trans_shape (gemm_transA attribs) ((gemm_shape (projT1 (projT2 gamma1.[HA1]))).1, (gemm_shape (projT1 (projT2 gamma1.[HA1]))).2)).1%:num.
  set nc1 := (trans_shape (gemm_transB attribs) ((gemm_shape (projT1 (projT2 gamma1.[HB1]))).1, (gemm_shape (projT1 (projT2 gamma1.[HB1]))).2)).2%:num.
  set nr2 := (trans_shape (gemm_transA attribs) ((gemm_shape (projT1 (projT2 gamma2.[HA2]))).1, (gemm_shape (projT1 (projT2 gamma2.[HA2]))).2)).1%:num.
  set nc2 := (trans_shape (gemm_transB attribs) ((gemm_shape (projT1 (projT2 gamma2.[HB2]))).1, (gemm_shape (projT1 (projT2 gamma2.[HB2]))).2)).2%:num.
  set eq_r := congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA).
  set eq_c := congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB).
  set eh := congr1 (fun s => (gemm_shape (projT2 s)).1%:num) (esym EC).
  set ew := congr1 (fun s => (gemm_shape (projT2 s)).2%:num) (esym EC).
  set C2_cast := castmx (eh, ew) C2'.
  have Hcbcast : castmx (eq_r, eq_c) (@bcast_mx R _ _ nr2 nc2 C2') = @bcast_mx R _ _ nr1 nc1 C2_cast.
  { exact: (castmx_bcast_mx eh ew eq_r eq_c C2'). }
  have HdistC : mx_dist p C1' C2_cast = tensor_dist p gamma1.[HC1] gamma2.[HC2].
  { exact: bcast2_dist p gamma1.[HC1] gamma2.[HC2] (gemmR_c Hok1) (gemmR_c Hok2) EC. }
  case Ezero: (Qeq_bool L_C (0 # 1)) Hcc.
  - move=> [<-]; rewrite Q2R_0_mc mul0r; split; first exact: lexx.
    have HLCz : Q2R L_C = 0.
    { rewrite -Q2R_0_mc; apply/Qeq_eqR; exact/Qeq_bool_iff. }
    have HC0 : tensor_dist p gamma1.[HC1] gamma2.[HC2] = 0.
    { apply: le_anti; apply/andP; split; last exact: tensor_dist_ge0.
      by apply: le_trans (HLC HC1 HC2) _; rewrite HLCz mul0r. }
    rewrite castmx_scale Hcbcast mx_dist_scale.
    have Hb0 : mx_dist p (@bcast_mx R _ _ nr1 nc1 C1') (@bcast_mx R _ _ nr1 nc1 C2_cast) <= 0.
    { move: HdistC HC0; clear Hlip HLC HLC0; case: p => HdistC HC0 /=.
      - apply: le_trans (mx_dist_bcast_linf C1' C2_cast) _; by rewrite /= in HdistC; rewrite HdistC HC0.
      - apply: le_trans (mx_dist_bcast_l1 C1' C2_cast) _; by rewrite /= in HdistC; rewrite HdistC HC0 mulr0. }
    have Hb_eq0 : mx_dist p (@bcast_mx R _ _ nr1 nc1 C1') (@bcast_mx R _ _ nr1 nc1 C2_cast) = 0
      by apply: le_anti; apply/andP; split; [exact: Hb0 | exact: mx_dist_ge0].
    by rewrite Hb_eq0 mulr0.
  - move: HdistC HLC HLC0; clear Hlip; case: p => HdistC HLC HLC0.
    + (* LInf *)
      move=> [<-]; rewrite Q2R_Qmul_mc Q2R_Qabs_mc Hbeta.
      split; first exact: mulr_ge0 (normr_ge0 _) HLC0.
      rewrite castmx_scale Hcbcast mx_dist_scale -mulrA.
      apply: ler_wpM2l; first exact: normr_ge0.
      rewrite /=; apply: le_trans (mx_dist_bcast_linf C1' C2_cast) _.
      rewrite /= in HdistC; rewrite HdistC; exact: HLC.
    + (* L1 *)
      case Ebf: (gemm_bcast_factor shn A B C (gemm_transA attribs) (gemm_transB attribs)) => [bf|] // [<-].
      rewrite Q2R_Qmul_mc Q2R_Qabs_mc Hbeta Q2R_Qmul_mc Q2R_inject_Z_nat.
      split; first exact: mulr_ge0 (normr_ge0 _) (mulr_ge0 (ler0n _ bf) HLC0).
      have Hbf_eq : bf = bcast_factor
                           (gemm_shape (projT1 (projT2 gamma1.[HC1]))).1%:num
                           (gemm_shape (projT1 (projT2 gamma1.[HC1]))).2%:num
                           nr1 nc1.
      { rewrite /gemm_bcast_factor in Ebf.
        rewrite (gammaR_ok_get A HA1 ok1 HinA) (gammaR_ok_get B HB1 ok1 HinB) (gammaR_ok_get C HC1 ok1 HinC) in Ebf.
        have tAE := trans_gemm_shapeRE (gemm_transA attribs) gamma1.[HA1].
        have tBE := trans_gemm_shapeRE (gemm_transB attribs) gamma1.[HB1].
        have rA : (size (shapeR gamma1.[HA1]) <= 2)%nat by rewrite shapeR_rank; exact: gemmR_rank_a Hok1.
        have rB : (size (shapeR gamma1.[HB1]) <= 2)%nat by rewrite shapeR_rank; exact: gemmR_rank_b Hok1.
        have rC : (size (shapeR gamma1.[HC1]) <= 2)%nat by rewrite shapeR_rank; exact: gemmR_c Hok1.
        have EshA := tAE rA; have EshB := tBE rB.
        have EshC : ((gemm_shape (projT1 (projT2 gamma1.[HC1]))).1%:num,
                     (gemm_shape (projT1 (projT2 gamma1.[HC1]))).2%:num) = mat_of_dims (shapeR gamma1.[HC1]).
        { by rewrite gemm_shapeE //; exact: gemmR_c Hok1. }
        move: Ebf; rewrite -EshA -EshB -EshC /= => -[<-]; reflexivity. }
      rewrite castmx_scale Hcbcast mx_dist_scale -mulrA -mulrA.
      apply: ler_wpM2l; first exact: normr_ge0.
      rewrite /=; apply: le_trans (mx_dist_bcast_l1 C1' C2_cast) _.
      rewrite -Hbf_eq; apply: ler_wpM2l; first exact: ler0n.
      rewrite /= in HdistC; rewrite HdistC; exact: HLC.
Qed.

Lemma tensor_dist_of_mx_cast (p : norm_kind) {r1 c1 r2 c2 : {posnum nat}}
  (er : r2%:num = r1%:num) (ec : c2%:num = c1%:num)
  (M1 : 'M[R]_(r1%:num, c1%:num)) (M2 : 'M[R]_(r2%:num, c2%:num)) :
  tensor_dist p (tensor_of_mx M1) (tensor_of_mx M2) =
  mx_dist p M1 (castmx (er, ec) M2).
Proof.
  have Er : r2 = r1 by apply: val_inj.
  have Ec : c2 = c1 by apply: val_inj.
  subst r2 c2.
  by rewrite (eq_irrelevance er erefl) (eq_irrelevance ec erefl) castmx_id tensor_dist_of_mx.
Qed.

Lemma interp_nodeR_gemm2 gamma A B outs nm dom ov attribs doc meta dev Hv Hin Hok :
  interp_nodeR gamma (NodeProto_constructor [:: A; B] outs nm (Some """Gemm"""%string) dom ov attribs doc meta dev) Hv Hin Hok =
  bind_outputsR gamma outs
    (interp_gemmR (bcast2 gamma.[(andP Hin).1] (gemmR_rank_a (Hok (andP Hin).1 (andP (andP Hin).2).1)))
                  (bcast2 gamma.[(andP (andP Hin).2).1] (gemmR_rank_b (Hok (andP Hin).1 (andP (andP Hin).2).1)))
                  None attribs (gemmR_inner (Hok (andP Hin).1 (andP (andP Hin).2).1))).
Proof. by []. Qed.

Lemma interp_nodeR_gemm3 gamma A B C outs nm dom ov attribs doc meta dev Hv Hin Hok :
  interp_nodeR gamma (NodeProto_constructor [:: A; B; C] outs nm (Some """Gemm"""%string) dom ov attribs doc meta dev) Hv Hin Hok =
  bind_outputsR gamma outs
    (interp_gemmR (bcast2 gamma.[(andP Hin).1] (gemmR_rank_a (Hok (andP Hin).1 (andP (andP Hin).2).1 (andP (andP (andP Hin).2).2).1)))
                  (bcast2 gamma.[(andP (andP Hin).2).1] (gemmR_rank_b (Hok (andP Hin).1 (andP (andP Hin).2).1 (andP (andP (andP Hin).2).2).1)))
                  (Some (bcast2 gamma.[(andP (andP (andP Hin).2).2).1] (gemmR_c (Hok (andP Hin).1 (andP (andP Hin).2).1 (andP (andP (andP Hin).2).2).1))))
                  attribs (gemmR_inner (Hok (andP Hin).1 (andP (andP Hin).2).1 (andP (andP (andP Hin).2).2).1))).
Proof. by []. Qed.

Lemma interp_nodeR_relu gamma A outs nm dom ov attribs doc meta dev Hv Hin Hok :
  interp_nodeR gamma (NodeProto_constructor [:: A] outs nm (Some """Relu"""%string) dom ov attribs doc meta dev) Hv Hin Hok =
  bind_outputsR gamma outs (interp_reluR gamma.[(andP Hin).1]).
Proof. by []. Qed.

(** ** Single-node soundness *)

Lemma step_node_sound (p : norm_kind) {shn defined cenv lenv lenv' gamma1 gamma2}
  (d : R) (Hd : 0 <= d) (n : NodeProto)
  (Hv : valid_op n)
  (Hts : all (fun i => i \in defined) (node_inputs n))
  (Hdisj : all (fun o => o \notin defined) (node_outputs n))
  (Hnd : node_dims_ok shn n)
  (ok1 : gammaR_ok shn defined gamma1) (ok2 : gammaR_ok shn defined gamma2)
  (Hc : const_env_sound defined cenv gamma1 gamma2)
  (Hlip : lip_env_sound p d lenv gamma1 gamma2) :
  step_node p shn cenv lenv n = Success lenv' ->
  let Hin1 := gammaR_ok_inputs n ok1 Hts in
  let Hin2 := gammaR_ok_inputs n ok2 Hts in
  let Hok1 := node_valuesR_okP n ok1 Hts Hnd in
  let Hok2 := node_valuesR_okP n ok2 Hts Hnd in
  const_env_sound (node_outputs n ++ defined)%SEQ cenv
    (interp_nodeR gamma1 n Hv Hin1 Hok1) (interp_nodeR gamma2 n Hv Hin2 Hok2) /\
  lip_env_sound p d lenv'
    (interp_nodeR gamma1 n Hv Hin1 Hok1) (interp_nodeR gamma2 n Hv Hin2 Hok2).
Proof.
  case: n Hv Hts Hdisj Hnd => inps outs nm [op|] dom ov attribs doc meta dev // Hv Hts Hdisj Hnd.
  move: Hv Hts Hdisj Hnd.
  case: (String.eqb_spec op """Gemm""") => [-> {op} | Hng].
  - (* Gemm *)
    move=> Hv Hts Hdisj Hnd; rewrite /step_node; cbn [String.eqb].
    case Hqa: (Q_of_float32 (gemm_alpha attribs)) => [q_alpha|] //.
    case Hqb: (Q_of_float32 (gemm_beta attribs)) => [q_beta|] //.
    move: Hv Hts Hdisj Hnd.
    case: inps => [| A [| B [| C [| ? ?]]]] // Hv Hts Hdisj Hnd.
    + (* Gemm 2 inputs *)
      case Hab: (gemm_ab_contrib p cenv lenv A B q_alpha (gemm_transA attribs) (gemm_transB attribs)) => [L_ab|] // [<-].
      have /and3P [HinA HinB _] := Hts.
      set Hin1 := gammaR_ok_inputs _ ok1 Hts.
      set Hin2 := gammaR_ok_inputs _ ok2 Hts.
      set Hok1 := node_valuesR_okP _ ok1 Hts Hnd.
      set Hok2 := node_valuesR_okP _ ok2 Hts Hnd.
      have [HL0 Hdist] :=
        gemm_ab_contrib_sound p d Hd A B (andP Hin1).1 (andP (andP Hin1).2).1
          (andP Hin2).1 (andP (andP Hin2).2).1 HinA HinB ok1 ok2 Hc Hlip attribs q_alpha L_ab Hqa
          None None
          (Hok1 (andP Hin1).1 (andP (andP Hin1).2).1)
          (Hok2 (andP Hin2).1 (andP (andP Hin2).2).1) Hab.
      rewrite !interp_nodeR_gemm2; split; first exact: const_env_sound_bind Hdisj Hc.
      apply: lip_env_sound_bind; [exact: HL0 | | exact: Hlip].
      rewrite /interp_gemmR.
      set EA := gammaR_ok_same_shape A (andP Hin1).1 (andP Hin2).1 ok1 ok2 HinA.
      set EB := gammaR_ok_same_shape B (andP (andP Hin1).2).1 (andP (andP Hin2).2).1 ok1 ok2 HinB.
      set er := congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA).
      set ec := congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB).
      by rewrite (tensor_dist_of_mx_cast p er ec).
    + (* Gemm 3 inputs *)
      case Hab: (gemm_ab_contrib p cenv lenv A B q_alpha (gemm_transA attribs) (gemm_transB attribs)) => [L_ab|] //.
      case Hcc: (gemm_c_contrib p shn lenv A B (Some C) q_beta (gemm_transA attribs) (gemm_transB attribs)) => [L_c|] // [<-].
      have /and4P [HinA HinB HinC _] := Hts.
      set Hin1 := gammaR_ok_inputs _ ok1 Hts.
      set Hin2 := gammaR_ok_inputs _ ok2 Hts.
      set Hok1 := node_valuesR_okP _ ok1 Hts Hnd.
      set Hok2 := node_valuesR_okP _ ok2 Hts Hnd.
      have [HLab0 Hdist_ab] :=
        gemm_ab_contrib_sound p d Hd A B (andP Hin1).1 (andP (andP Hin1).2).1
          (andP Hin2).1 (andP (andP Hin2).2).1 HinA HinB ok1 ok2 Hc Hlip attribs q_alpha L_ab Hqa
          (Some gamma1.[(andP (andP (andP Hin1).2).2).1])
          (Some gamma2.[(andP (andP (andP Hin2).2).2).1])
          (Hok1 (andP Hin1).1 (andP (andP Hin1).2).1 (andP (andP (andP Hin1).2).2).1)
          (Hok2 (andP Hin2).1 (andP (andP Hin2).2).1 (andP (andP (andP Hin2).2).2).1) Hab.
      have [HLc0 Hdist_c] :=
        gemm_c_contrib_sound p d Hd A B C (andP Hin1).1 (andP (andP Hin1).2).1 (andP (andP (andP Hin1).2).2).1
          (andP Hin2).1 (andP (andP Hin2).2).1 (andP (andP (andP Hin2).2).2).1
          HinA HinB HinC ok1 ok2 Hlip attribs q_beta L_c Hqb
          (Hok1 (andP Hin1).1 (andP (andP Hin1).2).1 (andP (andP (andP Hin1).2).2).1)
          (Hok2 (andP Hin2).1 (andP (andP Hin2).2).1 (andP (andP (andP Hin2).2).2).1) Hcc.
      rewrite !interp_nodeR_gemm3; split; first exact: const_env_sound_bind Hdisj Hc.
      apply: lip_env_sound_bind; [by rewrite Q2R_Qadd_mc; exact: addr_ge0 | | exact: Hlip].
      rewrite /interp_gemmR Q2R_Qadd_mc mulrDl.
      set EA := gammaR_ok_same_shape A (andP Hin1).1 (andP Hin2).1 ok1 ok2 HinA.
      set EB := gammaR_ok_same_shape B (andP (andP Hin1).2).1 (andP (andP Hin2).2).1 ok1 ok2 HinB.
      set er := congr1 (fun s => (trans_shape (gemm_transA attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).1%:num) (esym EA).
      set ec := congr1 (fun s => (trans_shape (gemm_transB attribs) ((gemm_shape (projT2 s)).1, (gemm_shape (projT2 s)).2)).2%:num) (esym EB).
      rewrite (tensor_dist_of_mx_cast p er ec).
      have Hcast_add : forall (m1 n1 m2 n2 : nat) (em : m1 = m2) (en : n1 = n2) (X Y : 'M[R]_(m1, n1)),
        castmx (em, en) (X + Y) = castmx (em, en) X + castmx (em, en) Y.
      { by move=> ? ? ? ? em en X Y; subst; rewrite !castmx_id. }
      rewrite Hcast_add.
      exact: le_trans (mx_dist_add p _ _ _ _) (lerD Hdist_ab Hdist_c).
  - case: (String.eqb_spec op """Relu""") => [-> {op Hng} | Hnr].
    + (* Relu *)
      move=> Hv Hts Hdisj Hnd; rewrite /step_node; cbn [String.eqb].
      move: Hv Hts Hdisj Hnd; case: inps => [| A [| ? ?]] // Hv Hts Hdisj Hnd.
      case Ela: (assoc_lookup A lenv) => [L_A|] // [<-].
      case: (Hlip A L_A Ela) => [HLA0 HLA].
      rewrite !interp_nodeR_relu; split.
      * exact: const_env_sound_bind Hdisj Hc.
      * apply: lip_env_sound_bind; [exact: HLA0 | | exact: Hlip].
        apply: le_trans (tensor_dist_relu p _ _) _; exact: HLA.
    + move=> Hv Hts Hdisj Hnd; exfalso; move: Hv; rewrite /valid_op /=.
      have -> : (op =? """Gemm""")%string = false by apply/String.eqb_neq.
      by have -> : (op =? """Relu""")%string = false by apply/String.eqb_neq.
Qed.

(** ** Multi-node induction matching [interp_nodesR] *)

Lemma run_nodes_sound (p : norm_kind) {shn cenv} (d : R) (Hd : 0 <= d)
  (nodes : seq NodeProto) (defined : seq string)
  (gamma1 gamma2 : {fmap string -> T R})
  (Hts : topo_sorted defined nodes) (Hnd : all (node_dims_ok shn) nodes)
  (ok1 : gammaR_ok shn defined gamma1) (ok2 : gammaR_ok shn defined gamma2)
  (lenv lenv' : list (string * Q)) :
  const_env_sound defined cenv gamma1 gamma2 ->
  lip_env_sound p d lenv gamma1 gamma2 ->
  run_nodes p shn cenv lenv nodes = Success lenv' ->
  lip_env_sound p d lenv'
    (sval (interp_nodesR shn defined gamma1 nodes Hts Hnd ok1))
    (sval (interp_nodesR shn defined gamma2 nodes Hts Hnd ok2)).
Proof.
  elim: nodes defined gamma1 gamma2 Hts Hnd ok1 ok2 lenv => [| n ns IH] defined gamma1 gamma2 Hts Hnd ok1 ok2 lenv /=.
  - by move=> _ Hlip [<-].
  - move=> Hc Hlip.
    case Estep: (step_node p shn cenv lenv n) => [lenv1|e] // Hrun.
    have [Hc1 Hlip1] :=
      step_node_sound p d Hd n (node_dims_ok_valid_op shn n (andP Hnd).1)
        (andP Hts).1 (andP (andP Hts).2).1 (andP Hnd).1 ok1 ok2 Hc Hlip Estep.
    exact: (IH (node_outputs n ++ defined)%SEQ _ _ _ _ _ _ lenv1 Hc1 Hlip1 Hrun).
Qed.

(** ** Output aggregation soundness *)

Lemma aggregate_outputs_sound (p : norm_kind) (d : R) (Hd : 0 <= d)
  (outs : seq ValueInfoProto)
  (Hn : forall i : 'I_(size outs), value_named (tnth (in_tuple outs) i))
  (gamma1 gamma2 : {fmap string -> T R})
  (Hs1 : forall i : 'I_(size outs), input_name (tnth (in_tuple outs) i) (Hn i) \in domf gamma1)
  (Hs2 : forall i : 'I_(size outs), input_name (tnth (in_tuple outs) i) (Hn i) \in domf gamma2)
  (lenv : list (string * Q)) (L : Q) :
  lip_env_sound p d lenv gamma1 gamma2 ->
  aggregate_outputs p lenv outs = Success L ->
  0 <= Q2R L /\
  tuple_dist p (fun i => gamma1.[Hs1 i]) (fun i => gamma2.[Hs2 i]) <= Q2R L * d.
Proof.
  elim: outs Hn Hs1 Hs2 L => [| o os IH] Hn Hs1 Hs2 L /=.
  - move=> _ [<-]; rewrite Q2R_0_mc mul0r; split; first exact: lexx.
    by case: p => /=; rewrite big_ord0.
  - move=> Hlip.
    have Ho : value_named o by have := Hn ord0; rewrite (tnth_nth o).
    case Evo: (value_name o) Ho => [nm|] // _.
    case Elo: (assoc_lookup nm lenv) => [L_o|] //.
    case Eagg: (aggregate_outputs p lenv os) => [L_rest|] // Hres.
    have [HLo0 HLo] := Hlip nm L_o Elo.
    have Hlift : forall i : 'I_(size os), tnth (in_tuple (o :: os)) (lift ord0 i) = tnth (in_tuple os) i.
    { by move=> i; rewrite !(tnth_nth o). }
    have Hn' : forall i : 'I_(size os), value_named (tnth (in_tuple os) i).
    { move=> i; rewrite -Hlift; exact: (Hn (lift ord0 i)). }
    have Hnm_eq : forall i : 'I_(size os),
      input_name (tnth (in_tuple os) i) (Hn' i) = input_name (tnth (in_tuple (o :: os)) (lift ord0 i)) (Hn (lift ord0 i)).
    { move=> i; apply: Some_inj; rewrite -(input_nameE _ (Hn' i)) -(input_nameE _ (Hn (lift ord0 i))); by rewrite Hlift. }
    have Hs1' : forall i : 'I_(size os), input_name (tnth (in_tuple os) i) (Hn' i) \in domf gamma1.
    { move=> i; rewrite Hnm_eq; exact: (Hs1 (lift ord0 i)). }
    have Hs2' : forall i : 'I_(size os), input_name (tnth (in_tuple os) i) (Hn' i) \in domf gamma2.
    { move=> i; rewrite Hnm_eq; exact: (Hs2 (lift ord0 i)). }
    have [HLr0 HLr] := IH Hn' Hs1' Hs2' L_rest Hlip Eagg.
    have H0_eq : input_name (tnth (in_tuple (o :: os)) ord0) (Hn ord0) = nm.
    { apply: input_nameP; by rewrite (tnth_nth o). }
    have Hdist0 : tensor_dist p gamma1.[Hs1 ord0] gamma2.[Hs2 ord0] <= Q2R L_o * d.
    { move: (Hs1 ord0) (Hs2 ord0); rewrite H0_eq => H1' H2'; exact: HLo H1' H2'. }
    have Hdist_tail : forall i : 'I_(size os),
      tensor_dist p gamma1.[Hs1 (lift ord0 i)] gamma2.[Hs2 (lift ord0 i)] =
      tensor_dist p gamma1.[Hs1' i] gamma2.[Hs2' i].
    { move=> i; move: (Hs1' i) (Hs2' i); rewrite Hnm_eq => H1' H2'.
      by rewrite (bool_irrelevance H1' (Hs1 (lift ord0 i))) (bool_irrelevance H2' (Hs2 (lift ord0 i))). }
    move: Hres HLo Hdist0 HLr Hdist_tail; clear IH Hlip Eagg; case: p; move=> [<-] HLo Hdist0 HLr Hdist_tail /=.
    + (* LInf *)
      rewrite Q2R_Qmax_mc; split; first by rewrite le_max HLo0.
      rewrite big_ord_recl /= ge_max; apply/andP; split.
      * apply: le_trans Hdist0 _; apply: ler_wpM2r => //; by rewrite le_max lexx.
      * rewrite (eq_bigr _ (fun i _ => Hdist_tail i)).
        apply: le_trans HLr _; apply: ler_wpM2r => //; by rewrite le_max lexx orbT.
    + (* L1 *)
      rewrite Q2R_Qadd_mc mulrDl; split; first exact: addr_ge0 HLo0 HLr0.
      rewrite big_ord_recl /= (eq_bigr _ (fun i _ => Hdist_tail i)).
      apply: lerD; [exact: Hdist0 | exact: HLr].
Qed.

(** ** Main Soundness Theorem *)

Theorem lipschitz_model_sound (p : norm_kind) (m : ModelProto) (Hm : model_well_formed m) (L : Q) :
  lipschitz_model p m = Success L ->
  0 <= Q2R L /\
  forall (xs ys : 'I_(size (graph_inputs m)) -> T R) Hxs Hys,
    tuple_dist p (sval (interp_modelR m Hm xs Hxs)) (sval (interp_modelR m Hm ys Hys))
    <= Q2R L * tuple_dist p xs ys.
Proof.
  rewrite /lipschitz_model Hm /=.
  case: m Hm => ir ops pn pv dom mv doc g meta tr fs cfg Hm.
  case: ops Hm => [| op [| ? ?]] Hm //=.
  case: g Hm => [[nodes nm inits sp ds inps outs vi qa mp]|] Hm //=.
  case Hcenv: (build_const_env inits) => [cenv|e] //.
  case Hrun: (run_nodes p (infer_dims nodes inps inits) cenv
                (build_input_lip_env inps (build_init_lip_env inits)) nodes) => [lenv_final|e] //.
  move=> Hagg.
  (* Extract non-negativity using a dummy call or directly; prove both parts together *)
  have Hmain : forall (xs ys : 'I_(size inps) -> T R) Hxs Hys,
    0 <= Q2R L /\
    tuple_dist p
      (sval (interp_modelR (ModelProto_constructor ir [:: op] pn pv dom mv doc
              (Some (GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp)) meta tr fs cfg) Hm xs Hxs))
      (sval (interp_modelR (ModelProto_constructor ir [:: op] pn pv dom mv doc
              (Some (GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp)) meta tr fs cfg) Hm ys Hys))
    <= Q2R L * tuple_dist p xs ys.
  { move=> xs ys Hxs Hys.
    set m0 := ModelProto_constructor ir [:: op] pn pv dom mv doc
                (Some (GraphProto_constructor nodes nm inits sp ds inps outs vi qa mp)) meta tr fs cfg.
    have Huniq : uniq (pmap value_name inps ++ pmap tensor_name inits)%SEQ.
    { by have := model_acyclic Hm; rewrite /graph_acyclic => /andP []. }
    have [Hc0 Hlip0] :=
      init_envs_sound p inps inits
        (fun i => input_value_named Hm (mem_tnth i (in_tuple (graph_inputs m0))))
        (model_inits_ok Hm) Huniq xs ys cenv Hcenv.
    have Hlip_final :=
      run_nodes_sound p (tuple_dist p xs ys) (tuple_dist_ge0 p xs ys) nodes
        (pmap value_name inps ++ pmap tensor_name inits)%SEQ _ _
        (model_topo Hm) (model_dims Hm)
        (gammaR_ok_initial _ _ _ _ _ _ (model_acyclic Hm) Hxs)
        (gammaR_ok_initial _ _ _ _ _ _ (model_acyclic Hm) Hys)
        _ lenv_final Hc0 Hlip0 Hrun.
    exact: aggregate_outputs_sound p (tuple_dist p xs ys) (tuple_dist_ge0 p xs ys) outs _ _ _ _ _ lenv_final L Hlip_final Hagg. }
  split; last exact: (fun xs ys Hxs Hys => proj2 (Hmain xs ys Hxs Hys)).
  (* Non-negativity of L: construct a dummy input tuple of the declared shapes *)
  have Hzero : exists (xs : 'I_(size inps) -> T R),
    forall i, omap (map int64_to_dim) (value_dims (tnth (in_tuple inps) i)) = Some (shapeR (xs i)).
  { exists (fun i =>
      let ds0 := map int64_to_dim (odflt [::] (value_dims (tnth (in_tuple inps) i))) in
      existT (fun k => {us : {posnum nat} ^ k & 'nT[R]_(us)}) (projT1 (dims_type ds0))
        (existT (fun us => 'nT[R]_(us)) (projT2 (dims_type ds0)) (Tensor (const_mx 0%R)))).
    have Hio_all :
      all (fun v => [&& if value_tensor_type v is Some t then t \in supported_types else false,
                        all (fun x => 0 < int64_to_dim x)%nat (odflt [::] (value_dims v)),
                        value_tensor_type v != None,
                        value_tensor_type v == (if outs is o :: _ then value_tensor_type o else None),
                        value_name v != None & value_dims v != None]) (inps ++ outs).
    { move: (Hm); rewrite /model_well_formed => /andP [_ /andP [_ /andP [_ /andP [? _]]]] //. }
    move=> i; rewrite /shapeR /=.
    have Hv := allP Hio_all (tnth (in_tuple inps) i).
    rewrite mem_cat mem_tnth /= in Hv.
    move/(_ isT): Hv => /andP [_ /andP [Hpos /andP [_ /andP [_ /andP [_ Hsome]]]]].
    case Evd: (value_dims (tnth (in_tuple inps) i)) Hpos Hsome => [vs|] //= Hpos _.
    congr Some.
    set ds0 := map int64_to_dim vs.
    have Hsh : map (fun q : {posnum nat} => q%:num) (tval (projT2 (dims_type ds0))) = map dimc ds0.
    { apply: (eq_from_nth (x0 := 0%nat)); first by rewrite size_map size_tuple size_map.
      move=> j Hj; rewrite size_map size_tuple in Hj.
      rewrite (nth_map 1%:posnat) ?size_tuple // (nth_map 0%nat) //.
      rewrite -(tnth_nth 1%:posnat _ (Ordinal Hj)) /tuple_of_finfun tnth_mktuple.
      by rewrite dims_type_num (tnth_nth 0%nat). }
    rewrite Hsh /ds0; clear Evd Hsh ds0.
    elim: vs Hpos => //= d' ds' IH' /andP [Hd' Hds'].
    by congr (_ :: _); [apply/esym/dimc_id | exact: IH' Hds']. }
  case: Hzero => [xs Hxs].
  exact: proj1 (Hmain xs xs Hxs Hxs).
Qed.
