Set Warnings "-notation-overridden,-ambiguous-paths".

From Stdlib Require Import ZArith QArith Qabs Qreals Reals Lia Lra List.
From mathcomp Require Import boot algebra order reals Rstruct.
From mathcomp Require Import interval_inference.
From ONNXFormalization.ProtobufDatatypes Require Import float int.
From ONNXFormalization.ONNXConverter Require Import model.
From ONNXFormalization.VNNLIB.ONNX Require Import mc_inst well_formed_model inst_sem inst_reals.
From Lipschitz Require Import QFloat TensorNorms.

Import Order.TTheory.
Import GRing.Theory.
Import Num.Theory.

Open Scope ring_scope.
Open Scope order_scope.

(** * Computable matrix norms over Q and soundness w.r.t. MathComp R matrices *)

(** ** MathComp R <-> Stdlib R bridges *)

Lemma Rle_mc (x y : R) : Rle x y -> x <= y.
Proof. by move=> H; apply/RleP. Qed.

Lemma mc_Rle (x y : R) : x <= y -> Rle x y.
Proof. by move=> /RleP. Qed.

Lemma Rabs_mc (x : R) : Rabs x = `|x|.
Proof.
  rewrite /Rabs; case: (Rcase_abs x) => Hlt.
  - have H : x < 0 by apply/RltP.
    by rewrite ltr0_norm.
  - have H : 0 <= x by apply/RleP; exact: Rge_le.
    by rewrite ger0_norm.
Qed.

Lemma Rmax_mc (x y : R) : Rmax x y = Order.max x y.
Proof.
  rewrite /Rmax /Order.max; case: (Rle_dec x y) => H; case: (ltP x y) => H2 //.
  - have Hxy : x <= y by apply/RleP.
    by apply: le_anti; apply/andP; split.
  - exfalso; apply: H; apply/RleP; exact: ltW H2.
Qed.

Lemma Q2R_Qadd_mc (a b : Q) : Q2R (Qadd a b) = Q2R a + Q2R b.
Proof. exact: Q2R_Qadd. Qed.

Lemma Q2R_Qmul_mc (a b : Q) : Q2R (Qmul a b) = Q2R a * Q2R b.
Proof. exact: Q2R_Qmul. Qed.

Lemma Q2R_Qabs_mc (a : Q) : Q2R (Qabs_r a) = `|Q2R a|.
Proof. by rewrite Q2R_Qabs_r Rabs_mc. Qed.

Lemma Q2R_Qmax_mc (a b : Q) : Q2R (Qmax_r a b) = Order.max (Q2R a) (Q2R b).
Proof. by rewrite Q2R_Qmax_r Rmax_mc. Qed.

Lemma Q2R_0_mc : Q2R (0 # 1) = 0.
Proof. exact: Q2R_0. Qed.

Lemma Q2R_1_mc : Q2R (1 # 1) = 1.
Proof. exact: Q2R_1. Qed.

Lemma Q2R_inject_Z_nat (n : nat) : Q2R (inject_Z (Z.of_nat n)) = n%:R.
Proof.
  rewrite Q2R_inject_Z.
  elim: n => [| n IH]; first by [].
  by rewrite Nat2Z.inj_succ succ_IZR IH -addn1 natrD.
Qed.

(** ** Transpose identities on MathComp operator norms *)

Lemma mx_opnorm_linf_tr {m n : nat} (W : 'M[R]_(m, n)) :
  mx_opnorm_linf W^T = mx_opnorm_l1 W.
Proof.
  rewrite /mx_opnorm_linf /mx_opnorm_l1.
  apply: eq_bigr => j _; apply: eq_bigr => i _.
  by rewrite mxE.
Qed.

Lemma mx_opnorm_l1_tr {m n : nat} (W : 'M[R]_(m, n)) :
  mx_opnorm_l1 W^T = mx_opnorm_linf W.
Proof.
  rewrite /mx_opnorm_linf /mx_opnorm_l1.
  apply: eq_bigr => i _; apply: eq_bigr => j _.
  by rewrite mxE.
Qed.

(** ** Computable flat-list matrix norms over Q *)

Fixpoint list_abs_sum_Q (l : list Q) : Q :=
  match l with
  | nil => 0 # 1
  | x :: xs => Qadd (Qabs_r x) (list_abs_sum_Q xs)
  end.

Fixpoint list_max_Q (l : list Q) : Q :=
  match l with
  | nil => 0 # 1
  | x :: xs => Qmax_r x (list_max_Q xs)
  end.

Fixpoint list_add_abs_Q (row acc : list Q) : list Q :=
  match row, acc with
  | x :: xs, y :: ys => Qadd (Qabs_r x) y :: list_add_abs_Q xs ys
  | _, _ => nil
  end.

Fixpoint take_drop_Q (n : nat) (l : list Q) : list Q * list Q :=
  match n, l with
  | O, _ => (nil, l)
  | S n', nil => (nil, nil)
  | S n', x :: xs =>
      let '(tk, dr) := take_drop_Q n' xs in
      (x :: tk, dr)
  end.

Fixpoint mx_opnorm_linf_aux (rows cols : nat) (data : list Q) : Q :=
  match rows with
  | O => 0 # 1
  | S r' =>
      let '(row, rest) := take_drop_Q cols data in
      Qmax_r (list_abs_sum_Q row) (mx_opnorm_linf_aux r' cols rest)
  end.

Definition mx_opnorm_linf_Q (rows cols : nat) (data : list Q) : Q :=
  mx_opnorm_linf_aux rows cols data.

Fixpoint mx_col_sums_aux (rows cols : nat) (data acc : list Q) : list Q :=
  match rows with
  | O => acc
  | S r' =>
      let '(row, rest) := take_drop_Q cols data in
      mx_col_sums_aux r' cols rest (list_add_abs_Q row acc)
  end.

Definition mx_opnorm_l1_Q (rows cols : nat) (data : list Q) : Q :=
  list_max_Q (mx_col_sums_aux rows cols data (nseq cols (0 # 1))).

Definition mx_opnorm_Q (want_linf : bool) (trans : int64) (rows cols : nat) (data : list Q) : Q :=
  let eff_linf := if Z.eqb (Z_of_int64 trans) Z0 then want_linf else negb want_linf in
  if eff_linf then mx_opnorm_linf_Q rows cols data else mx_opnorm_l1_Q rows cols data.

(** ** Lemmas relating computable Q norms to MathComp R norms *)

Lemma take_drop_Q_spec (n : nat) (l : list Q) :
  take_drop_Q n l = (take n l, drop n l).
Proof.
  elim: n l => [| n IH] [| x xs] //=.
  by rewrite IH.
Qed.

Lemma Q2R_list_abs_sum_Q (l : list Q) :
  Q2R (list_abs_sum_Q l) = \sum_(j : 'I_(size l)) `|Q2R (nth (0 # 1) l j)|.
Proof.
  elim: l => [| x xs IH] /=.
  - by rewrite Q2R_0_mc big_ord0.
  - rewrite Q2R_Qadd_mc Q2R_Qabs_mc IH big_ord_recl /=.
    by congr (_ + _); apply: eq_bigr => j _.
Qed.

Lemma Q2R_list_max_Q (l : list Q) :
  Q2R (list_max_Q l) = \big[Order.max/0%R]_(i : 'I_(size l)) Q2R (nth (0 # 1) l i).
Proof.
  elim: l => [| x xs IH] /=.
  - by rewrite Q2R_0_mc big_ord0.
  - rewrite Q2R_Qmax_mc IH big_ord_recl /=.
    by congr (Order.max _ _); apply: eq_bigr => j _.
Qed.

Lemma Q2R_mx_opnorm_linf_Q {r c : nat} (data : list Q) (M : 'M[R]_(r, c)) :
  size data = (r * c)%nat ->
  (forall (i : 'I_r) (j : 'I_c), M i j = Q2R (nth (0 # 1) data (i * c + j))) ->
  Q2R (mx_opnorm_linf_Q r c data) = mx_opnorm_linf M.
Proof.
  rewrite /mx_opnorm_linf_Q /mx_opnorm_linf.
  elim: r data M => [| r IH] data M Hsz Hent /=.
  - by rewrite Q2R_0_mc big_ord0.
  - rewrite take_drop_Q_spec Q2R_Qmax_mc big_ord_recl /=.
    have Htk : size (take c data) = c.
    { rewrite size_take Hsz.
      case: ifP => // Hlt; apply/eqP; rewrite eqn_leq.
      have Hle : (c <= r.+1 * c)%nat by rewrite mulSn leq_addr.
      move/negbT: Hlt; rewrite -leqNgt => Hge.
      by apply/andP; split. }
    have Hdr : size (drop c data) = (r * c)%nat.
    { by rewrite size_drop Hsz mulSn addKn. }
    congr (Order.max _ _).
    + rewrite Q2R_list_abs_sum_Q.
      have Hbij : bijective (cast_ord (esym Htk)).
      { exists (cast_ord Htk); [exact: cast_ordKV | exact: cast_ordK]. }
      rewrite (reindex _ (onW_bij _ Hbij)) /=.
      apply: eq_bigr => j _.
      by rewrite Hent mul0n add0n nth_take.
    + set M' : 'M[R]_(r, c) := \matrix_(i, j) M (lift ord0 i) j.
      have -> : \big[Order.max/0%R]_(i : 'I_r) \sum_(j : 'I_c) `|M (lift ord0 i) j| =
                \big[Order.max/0%R]_(i : 'I_r) \sum_(j : 'I_c) `|M' i j|.
      { by apply: eq_bigr => i _; apply: eq_bigr => j _; rewrite mxE. }
      apply: (IH (drop c data) M' Hdr) => i j.
      rewrite mxE Hent nth_drop /=.
      by rewrite mulSn -addnA.
Qed.

Lemma size_list_add_abs_Q (row acc : list Q) :
  size row = size acc -> size (list_add_abs_Q row acc) = size acc.
Proof.
  elim: row acc => [| x xs IH] [| y ys] //= [H].
  by rewrite IH.
Qed.

Lemma nth_list_add_abs_Q (row acc : list Q) (j : nat) :
  size row = size acc -> (j < size acc)%nat ->
  Q2R (nth (0 # 1) (list_add_abs_Q row acc) j) =
  `|Q2R (nth (0 # 1) row j)| + Q2R (nth (0 # 1) acc j).
Proof.
  elim: row acc j => [| x xs IH] [| y ys] //= [| j] [Hsz] Hlt.
  - by rewrite Q2R_Qadd_mc Q2R_Qabs_mc.
  - exact: IH.
Qed.

Lemma mx_col_sums_aux_spec {r c : nat} (data acc : list Q) (M : 'M[R]_(r, c)) :
  size data = (r * c)%nat ->
  size acc = c ->
  (forall (i : 'I_r) (j : 'I_c), M i j = Q2R (nth (0 # 1) data (i * c + j))) ->
  size (mx_col_sums_aux r c data acc) = c /\
  forall j : 'I_c,
    Q2R (nth (0 # 1) (mx_col_sums_aux r c data acc) j) =
    (\sum_(i : 'I_r) `|M i j|) + Q2R (nth (0 # 1) acc j).
Proof.
  elim: r data acc M => [| r IH] data acc M Hsz Hacc Hent /=.
  - split => // j; by rewrite big_ord0 add0r.
  - rewrite take_drop_Q_spec.
    have Htk : size (take c data) = c.
    { rewrite size_take Hsz.
      case: ifP => // Hlt; apply/eqP; rewrite eqn_leq.
      have Hle : (c <= r.+1 * c)%nat by rewrite mulSn leq_addr.
      move/negbT: Hlt; rewrite -leqNgt => Hge.
      by apply/andP; split. }
    have Hdr : size (drop c data) = (r * c)%nat by rewrite size_drop Hsz mulSn addKn.
    have Hacc' : size (list_add_abs_Q (take c data) acc) = c.
    { by rewrite size_list_add_abs_Q // Htk Hacc. }
    set M' : 'M[R]_(r, c) := \matrix_(i, j) M (lift ord0 i) j.
    have Hent' : forall (i : 'I_r) (j : 'I_c), M' i j = Q2R (nth (0 # 1) (drop c data) (i * c + j)).
    { move=> i j; rewrite mxE Hent nth_drop /= mulSn -addnA //. }
    case: (IH (drop c data) (list_add_abs_Q (take c data) acc) M' Hdr Hacc' Hent') => Hsz' Hval'.
    split => // j.
    rewrite Hval' nth_list_add_abs_Q ?Htk ?Hacc //.
    rewrite nth_take // big_ord_recl /= addrA.
    congr (_ + _).
    rewrite addrC; congr (_ + _).
    - by rewrite Hent mul0n add0n.
    - apply: eq_bigr => i _; by rewrite mxE.
Qed.

Lemma Q2R_mx_opnorm_l1_Q {r c : nat} (data : list Q) (M : 'M[R]_(r, c)) :
  size data = (r * c)%nat ->
  (forall (i : 'I_r) (j : 'I_c), M i j = Q2R (nth (0 # 1) data (i * c + j))) ->
  Q2R (mx_opnorm_l1_Q r c data) = mx_opnorm_l1 M.
Proof.
  move=> Hsz Hent; rewrite /mx_opnorm_l1_Q /mx_opnorm_l1.
  have Hnseq : size (nseq c (0 # 1)) = c by rewrite size_nseq.
  case: (mx_col_sums_aux_spec data (nseq c (0 # 1)) M Hsz Hnseq Hent) => Hsz' Hval'.
  rewrite Q2R_list_max_Q.
  have Hbij : bijective (cast_ord (esym Hsz')).
  { exists (cast_ord Hsz'); [exact: cast_ordKV | exact: cast_ordK]. }
  rewrite (reindex _ (onW_bij _ Hbij)) /=.
  apply: eq_bigr => j _.
  rewrite Hval' nth_nseq (ltn_ord j) Q2R_0_mc addr0 //.
Qed.

Lemma Q2R_mx_opnorm_Q (want_linf : bool) (trans : int64) {r c : {posnum nat}}
  (data : list Q) (M : 'M[R]_(r%:num, c%:num)) :
  size data = (r%:num * c%:num)%nat ->
  (forall (i : 'I_r%:num) (j : 'I_c%:num), M i j = Q2R (nth (0 # 1) data (i * c%:num + j))) ->
  Q2R (mx_opnorm_Q want_linf trans r%:num c%:num data) =
  if want_linf then mx_opnorm_linf (trans_mx trans M) else mx_opnorm_l1 (trans_mx trans M).
Proof.
  move=> Hsz Hent; rewrite /mx_opnorm_Q /trans_mx /trans_shape.
  case: (Z_of_int64 trans) => [| p | p] /=; case: want_linf => /=.
  - exact: Q2R_mx_opnorm_linf_Q.
  - exact: Q2R_mx_opnorm_l1_Q.
  - by rewrite mx_opnorm_linf_tr; exact: Q2R_mx_opnorm_l1_Q.
  - by rewrite mx_opnorm_l1_tr; exact: Q2R_mx_opnorm_linf_Q.
  - by rewrite mx_opnorm_linf_tr; exact: Q2R_mx_opnorm_l1_Q.
  - by rewrite mx_opnorm_l1_tr; exact: Q2R_mx_opnorm_linf_Q.
Qed.

(** ** Converting ONNX [TensorProto] initializers to [TensorQ] *)

Record TensorQ : Type := mkTensorQ {
  tq_dims : list nat;
  tq_data : list Q
}.

Fixpoint map_opt {A B : Type} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | nil => Some nil
  | x :: xs =>
      match f x, map_opt f xs with
      | Some y, Some ys => Some (y :: ys)
      | _, _ => None
      end
  end.

Definition tensorQ_of_proto (tp : TensorProto) : option TensorQ :=
  let dims := map int64_to_dim (get_dims tp) in
  match tp with
  | TensorProto_constructor _ (Some dt) _ fd i32 _ i64 _ _ _ _ _ _ _ _ =>
      match DataType_TensorProto_of_int32 dt with
      | Some FLOAT_TensorProto =>
          match map_opt Q_of_float32 fd with
          | Some qs => Some (mkTensorQ dims qs)
          | None => None
          end
      | Some INT32_TensorProto => Some (mkTensorQ dims (map Q_of_int32 i32))
      | Some INT64_TensorProto => Some (mkTensorQ dims (map Q_of_int64 i64))
      | _ => None
      end
  | _ => None
  end.

Definition tq_to_2d (t : TensorQ) : option (nat * nat * list Q) :=
  match tq_dims t with
  | nil => Some (1%nat, 1%nat, tq_data t)
  | w :: nil => Some (1%nat, w, tq_data t)
  | h :: w :: nil => Some (h, w, tq_data t)
  | _ => None
  end.

(** ** Proof that [tensorQ_of_proto] matches [inst_reals.real_value] entry-by-entry *)

Lemma map_opt_size {A B : Type} (f : A -> option B) (xs : list A) (ys : list B) :
  map_opt f xs = Some ys -> size ys = size xs.
Proof.
  elim: xs ys => [| x xs IH] ys /=.
  - by move=> [<-].
  - case: (f x) => // y; case E: (map_opt f xs) => [ys'|] // [<-] /=.
    by rewrite (IH ys' E).
Qed.

Lemma map_opt_nth {A B : Type} (f : A -> option B) (dA : A) (dB : B)
  (xs : list A) (ys : list B) (k : nat) :
  map_opt f xs = Some ys -> (k < size xs)%nat ->
  f (nth dA xs k) = Some (nth dB ys k).
Proof.
  elim: xs ys k => [| x xs IH] ys k //=.
  case Ef: (f x) => [y|] //; case Em: (map_opt f xs) => [ys'|] // [<-].
  case: k => [| k] //= Hlt.
  exact: IH Em Hlt.
Qed.

Lemma val_enum_rank {T : finType} (x : T) :
  val (enum_rank x) = index x (enum T).
Proof.
  have Hin : x \in enum T by rewrite mem_enum.
  have Hnth : nth x (enum T) (enum_rank x) = nth x (enum T) (index x (enum T)).
  { by rewrite -enum_val_nth enum_rankK nth_index. }
  apply/eqP; rewrite -(nth_uniq x _ _ (enum_uniq T)) ?Hnth ?eqxx //;
    [by rewrite -cardE ltn_ord | by rewrite index_mem].
Qed.

Lemma enum_rank_prod_ord {m n : nat} (i : 'I_m) (j : 'I_n) :
  val (enum_rank (i, j)) = (i * n + j)%nat.
Proof.
  rewrite val_enum_rank enumT /=.
  have Hlen : forall (s1 : seq 'I_m) (s2 : seq 'I_n) (a : 'I_m) (b : 'I_n),
    uniq s1 -> uniq s2 -> a \in s1 -> b \in s2 ->
    index (a, b) [seq (x, y) | x <- s1, y <- s2] = (index a s1 * size s2 + index b s2)%nat.
  { elim => [| x s1 IH] s2 a b //= /andP [Hx Hs1] Hs2.
    rewrite inE => /orP [/eqP -> | Ha] Hb.
    - rewrite eqxx mul0n add0n index_cat.
      have Hin1 : (x, b) \in [seq (x, y) | y <- s2] by apply/mapP; exists b.
      rewrite Hin1 index_map //; exact: (fun y1 y2 E => congr1 snd E).
    - rewrite eq_sym (negbTE (memPn Hx a Ha)) index_cat.
      have Hnot : (a, b) \notin [seq (x, y) | y <- s2].
      { apply/negP => /mapP [y _ [Eax _]]; by rewrite -Eax Ha in Hx. }
      rewrite (negbTE Hnot) size_map IH // mulSn addnA //. }
  rewrite unlock /= /prod_enum.
  rewrite Hlen ?enum_uniq ?mem_enum //.
  by rewrite size_enum_ord -!val_enum_rank !enum_rank_ord.
Qed.

Lemma val_tensormx_index2 {r c : {posnum nat}} (i : 'I_r%:num) (j : 'I_c%:num)
  (r0 : 'I_(\big[muln/1%N]_(x : 'I_0) (finfun_of_tuple [tuple] x)%:num)) :
  val (tensormx_index (i, tensormx_index (j, r0))) = (i * c%:num + j)%nat.
Proof.
  have Hprod := prod_ord0 (finfun_of_tuple [tuple]).
  have Hc1 : (\big[muln/1%N]_(x : 'I_1) (finfun_of_tuple [tuple c] x)%:num) = c%:num.
  { rewrite big_ord_recl /= ffunE tnth0.
    have -> : (\big[muln/1%N]_(x : 'I_0) (finfun_of_tuple [tuple c] (lift ord0 x))%:num) = 1%nat
      by apply: big_pred0 => -[? ?].
    by rewrite muln1. }
  rewrite /tensormx_index /= enum_rank_prod_ord; congr (_ + _)%N.
  - by rewrite Hc1.
  - rewrite /= enum_rank_prod_ord.
    have Hr0 : nat_of_ord r0 = 0%nat by case: r0 => rv Hrv /=; rewrite Hprod in Hrv; case: rv Hrv.
    by rewrite Hr0 addn0 Hprod muln1.
Qed.

Lemma val_tensormx_index1 {c : {posnum nat}} (j : 'I_c%:num)
  (r0 : 'I_(\big[muln/1%N]_(x : 'I_0) (finfun_of_tuple [tuple] x)%:num)) :
  val (tensormx_index (j, r0)) = j.
Proof.
  have Hprod := prod_ord0 (finfun_of_tuple [tuple]).
  rewrite /tensormx_index /= enum_rank_prod_ord.
  have Hr0 : nat_of_ord r0 = 0%nat by case: r0 => rv Hrv /=; rewrite Hprod in Hrv; case: rv Hrv.
  by rewrite Hr0 addn0 Hprod muln1.
Qed.

Lemma tensor_val_ecast {k : nat} {u u' : {posnum nat} ^ k} (E : u = u') (t : 'nT[R]_(u)) :
  \val (ecast u0 'nT[R]_(u0) E t) =
  castmx (congr1 (fun u0 : {posnum nat} ^ k => (\big[muln/1%N]_(i : 'I_k) (u0 i)%:num)) E, erefl)
         (\val t).
Proof. by subst u'; rewrite castmx_id. Qed.

Lemma mx_of_tensor0_seq {A : Type} (f : A -> R) (dA : A) (u : {posnum nat} ^ 0)
  (s : seq A) (E : (\big[muln/1%N]_(i : 'I_0) (u i)%:num) = size s) (i j : 'I_1) :
  mx_of_tensor0 (Tensor (map_mx f (tensor_val (tensor_of_seq u s E)))) i j = f (nth dA s 0).
Proof.
  by rewrite /mx_of_tensor0 mxE /tensor_nil tensor_val_ecast castmxE /= !mxE /= (tnth_nth dA).
Qed.

Lemma mx_of_tensor1_seq {A : Type} (f : A -> R) (dA : A) (u : {posnum nat} ^ 1)
  (s : seq A) (E : (\big[muln/1%N]_(i : 'I_1) (u i)%:num) = size s) (i : 'I_1) (j : 'I_(u ord0)%:num) :
  mx_of_tensor1 (Tensor (map_mx f (tensor_val (tensor_of_seq u s E)))) i j = f (nth dA s j).
Proof.
  rewrite /mx_of_tensor1 mxE /tensor_nil !mxE tensor_val_ecast castmxE /= !mxE /= (tnth_nth dA).
  congr (f (nth dA s _)).
  exact: val_tensormx_index1.
Qed.

Lemma mx_of_tensor2_seq {A : Type} (f : A -> R) (dA : A) (u : {posnum nat} ^ 2)
  (s : seq A) (E : (\big[muln/1%N]_(i : 'I_2) (u i)%:num) = size s)
  (i : 'I_(u ord0)%:num) (j : 'I_(u ord_max)%:num) :
  mx_of_tensor (Tensor (map_mx f (tensor_val (tensor_of_seq u s E)))) i j =
  f (nth dA s (i * (u ord_max)%:num + j)).
Proof.
  rewrite /mx_of_tensor /matrix_of_ntensor mxE /tensor_nil !mxE tensor_val_ecast castmxE /= !mxE /= (tnth_nth dA).
  congr (f (nth dA s _)).
  exact: val_tensormx_index2.
Qed.

Lemma tensorProto_elem_dtype (tp : TensorProto) (Hs : tensorProtoSized tp) (x : DataType_TensorProto)
  (Hx : x \in supported_types) (Ht : Tensor_has_type tp x) :
  tensorProto_elem tp Hs =
  existT _ (exist _ x Hx)
    (existT _ (projT1 (tensorProto_shape tp))
       (existT _ (projT2 (tensorProto_shape tp))
          (tensorProto_tensor (projT2 (tensorProto_shape tp)) x Hx tp (dims_match_shape Hs Ht) Hs))).
Proof.
  rewrite /tensorProto_elem.
  have E : tensor_dtype tp = Some x.
  { case: tp Ht {Hs} => ? [dt|] ? ? ? ? ? ? ? ? ? ? ? ? ? //=; rewrite /Tensor_has_type /=.
    by case: (DataType_TensorProto_of_int32 dt) => [y|] // /eqP ->. }
  move: (tensorProtoSized_dtype Hs); case: (tensor_dtype tp) E => [y|] // [->] H /=.
  suff : forall (Hx1 Hx2 : x \in supported_types) (Ht1 Ht2 : Tensor_has_type tp x),
    existT (fun e : Elem => T (denote e)) (exist _ x Hx1)
      (existT _ (projT1 (tensorProto_shape tp))
         (existT _ (projT2 (tensorProto_shape tp))
            (tensorProto_tensor (projT2 (tensorProto_shape tp)) x Hx1 tp (dims_match_shape Hs Ht1) Hs))) =
    existT (fun e : Elem => T (denote e)) (exist _ x Hx2)
      (existT _ (projT1 (tensorProto_shape tp))
         (existT _ (projT2 (tensorProto_shape tp))
            (tensorProto_tensor (projT2 (tensorProto_shape tp)) x Hx2 tp (dims_match_shape Hs Ht2) Hs)))
    by exact.
  by move=> Hx1 Hx2 Ht1 Ht2; rewrite (bool_irrelevance Hx1 Hx2) (bool_irrelevance Ht1 Ht2).
Qed.

Lemma real_value_bcast2_entry (tp : TensorProto) (Hs : tensorProtoSized tp)
  (tq : TensorQ) (Hrank : (projT1 (real_value (tensorProto_elem tp Hs)) <= 2)%nat)
  (r c : nat) (data : list Q) :
  tensorQ_of_proto tp = Some tq ->
  tq_to_2d tq = Some (r, c, data) ->
  let M := matrix_of_ntensor (projT2 (projT2 (bcast2 (real_value (tensorProto_elem tp Hs)) Hrank))) in
  ((gemm_shape (projT1 (projT2 (real_value (tensorProto_elem tp Hs))))).1%:num = r /\
   (gemm_shape (projT1 (projT2 (real_value (tensorProto_elem tp Hs))))).2%:num = c) /\
  size data = (r * c)%nat /\
  forall (i : 'I_(gemm_shape (projT1 (projT2 (real_value (tensorProto_elem tp Hs))))).1%:num)
         (j : 'I_(gemm_shape (projT1 (projT2 (real_value (tensorProto_elem tp Hs))))).2%:num),
    M i j = Q2R (nth (0 # 1) data (i * c + j)).
Proof.
  move=> Htq H2d.
  case: tp Hs Hrank Htq => dims dt seg fd i32 sd i64 tn ds rd ed dl dd u64 mp Hs Hrank Htq.
  rewrite /tensorQ_of_proto /= in Htq.
  case: dt Hs Hrank Htq => [dt|] // Hs Hrank Htq.
  move: (tensorProtoSized_dtype Hs) => /= Hdt.
  case Edt: (DataType_TensorProto_of_int32 dt) Hdt Htq => [x|] // Hdt Htq.
  have Htq_dims : tq_dims tq = map int64_to_dim dims.
  { case: x Hdt Htq Edt => // _ Htq _.
    - by case: (map_opt Q_of_float32 fd) Htq => [qs|] // [<-].
    - by case: Htq => <-.
    - by case: Htq => <-. }
  have Hdims_pos : all (fun d => (0 < int64_to_dim d)%nat) dims := tensorProtoSized_pos _ Hs.
  have Hsz_data : size (tq_data tq) = \prod_(d <- map int64_to_dim dims) d /\
                  (forall k (Hk : (k < size (tq_data tq))%nat),
                    Q2R (nth (0 # 1) (tq_data tq) k) =
                    match x as x0 return (x0 \in supported_types) -> R with
                    | FLOAT_TensorProto => fun _ => R_of_float32 (nth (Binary.B754_zero 24 128 false) fd k)
                    | INT32_TensorProto => fun _ => IZR (Z_of_int32 (nth (int32_of_Z 0) i32 k))
                    | INT64_TensorProto => fun _ => IZR (Z_of_int64 (nth (int64_of_Z 0) i64 k))
                    | _ => fun H => False_rect _ (notF H)
                    end (andP Hdt).1).
  { have Hdp : \prod_(d <- map int64_to_dim dims) d = dims_prod dims.
    { by rewrite dims_prodE big_map. }
    case: x Hdt Htq Edt => // Hdt Htq Edt; have := Hs; rewrite /tensorProtoSized /= Edt => /andP [_ /eqP Hlen].
    - case Emo: (map_opt Q_of_float32 fd) Htq => [qs|] // [<-] /=.
      rewrite (map_opt_size _ _ _ Emo) Hdp Hlen; split => // k Hk.
      rewrite -Hlen in Hk.
      exact: Q2R_Q_of_float32 (map_opt_nth _ (Binary.B754_zero 24 128 false) (0 # 1) _ _ _ Emo Hk).
    - case: Htq => <- /=; rewrite size_map Hdp Hlen; split => // k Hk.
      rewrite -Hlen in Hk.
      by rewrite (nth_map (int32_of_Z 0)) // Q2R_Q_of_int32.
    - case: Htq => <- /=; rewrite size_map Hdp Hlen; split => // k Hk.
      rewrite -Hlen in Hk.
      by rewrite (nth_map (int64_of_Z 0)) // Q2R_Q_of_int64. }
  move: H2d; rewrite /tq_to_2d Htq_dims; clear Htq Htq_dims.
  have Htt : Tensor_has_type (TensorProto_constructor dims (Some dt) seg fd i32 sd i64 tn ds rd ed dl dd u64 mp) x.
  { by rewrite /Tensor_has_type /= Edt eqxx. }
  have Helem := tensorProto_elem_dtype _ Hs x (andP Hdt).1 Htt.
  move: Hrank; rewrite Helem /real_value /=.
  move=> Hrank.
  case: dims Hdims_pos Hsz_data Hs Htt Hrank {Helem} => [| d0 [| d1 [| d2 ds']]] //= Hdims_pos [Hsz_d Hval_d] Hs Htt Hrank.
  - (* rank 0 *)
    move=> [<- <- <-]; rewrite big_nil in Hsz_d.
    split; first by [].
    split; first by rewrite muln1.
    move=> i j; rewrite /bcast2 /= matrix_of_ntensorK_local /mx_of_tensor_le2 /=.
    have -> : (i * 1 + j)%nat = 0%nat by rewrite (ord1 i) (ord1 j).
    have Hk0 : (0 < size (tq_data tq))%nat by rewrite Hsz_d.
    rewrite (Hval_d 0%nat Hk0) /tensorProto_tensor /=.
    case: x Hdt Htt Hval_d Edt => //= Hdt Htt Hval_d Edt;
      [ exact: mx_of_tensor0_seq | exact: mx_of_tensor0_seq | exact: mx_of_tensor0_seq ].
  - (* rank 1 *)
    move=> [<- <- <-]; rewrite big_seq1 in Hsz_d.
    have Hd0 : (0 < int64_to_dim d0)%nat by move: Hdims_pos => /andP [].
    have Hdim0 : (projT2 (tensorProto_shape (TensorProto_constructor [:: d0] (Some dt) seg fd i32 sd i64 tn ds rd ed dl dd u64 mp)) ord0)%:num = int64_to_dim d0.
    { by rewrite /tensorProto_shape dims_type_num /= (tnth_nth 0%nat) /= dimc_id. }
    split; first by split => //; exact: Hdim0.
    split; first by rewrite mul1n.
    move=> i j; rewrite /bcast2 /= matrix_of_ntensorK_local /mx_of_tensor_le2 /=.
    have Hi0 : val i = 0%nat by rewrite (ord1 i).
    rewrite Hi0 mul0n add0n.
    have Hkj : (j < size (tq_data tq))%nat.
    { have Hj := ltn_ord j; rewrite [X in (_ < X)%N]Hdim0 in Hj; by rewrite Hsz_d. }
    rewrite (Hval_d j Hkj) /tensorProto_tensor /=.
    case: x Hdt Htt Hval_d Edt => //= Hdt Htt Hval_d Edt;
      [ exact: mx_of_tensor1_seq | exact: mx_of_tensor1_seq | exact: mx_of_tensor1_seq ].
  - (* rank 2 *)
    move=> [<- <- <-]; rewrite big_cons big_seq1 in Hsz_d.
    move: Hdims_pos => /and3P [Hd0 Hd1 _].
    have Hdim0 : (projT2 (tensorProto_shape (TensorProto_constructor [:: d0; d1] (Some dt) seg fd i32 sd i64 tn ds rd ed dl dd u64 mp)) ord0)%:num = int64_to_dim d0.
    { by rewrite /tensorProto_shape dims_type_num /= (tnth_nth 0%nat) /= dimc_id. }
    have Hdim1 : (projT2 (tensorProto_shape (TensorProto_constructor [:: d0; d1] (Some dt) seg fd i32 sd i64 tn ds rd ed dl dd u64 mp)) ord_max)%:num = int64_to_dim d1.
    { by rewrite /tensorProto_shape dims_type_num /= (tnth_nth 0%nat) /= dimc_id. }
    split; first by split; [exact: Hdim0 | exact: Hdim1].
    split; first exact: Hsz_d.
    move=> i j; rewrite /bcast2 /= matrix_of_ntensorK_local /mx_of_tensor_le2 /=.
    have Hkij : (i * int64_to_dim d1 + j < size (tq_data tq))%nat.
    { have Hi := ltn_ord i; have Hj := ltn_ord j.
      rewrite [X in (_ < X)%N]Hdim0 in Hi; rewrite [X in (_ < X)%N]Hdim1 in Hj; rewrite Hsz_d.
      apply: (@leq_trans (i * int64_to_dim d1 + int64_to_dim d1)); first by rewrite ltn_add2l.
      by rewrite addnC -mulSn; exact: leq_mul Hi (leqnn _). }
    rewrite (Hval_d _ Hkij) /tensorProto_tensor /=.
    case: x Hdt Htt Hval_d Edt => //= Hdt Htt Hval_d Edt;
      rewrite [X in nth _ _ (i * X + j)](esym Hdim1);
      [ exact: mx_of_tensor2_seq | exact: mx_of_tensor2_seq | exact: mx_of_tensor2_seq ].
Qed.
