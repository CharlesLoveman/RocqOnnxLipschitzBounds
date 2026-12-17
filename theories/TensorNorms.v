Set Warnings "-notation-overridden,-ambiguous-paths".

From mathcomp Require Import boot algebra order reals Rstruct.
From mathcomp Require Import interval_inference.
From Stdlib Require Import Reals PeanoNat Eqdep_dec.
From ONNXFormalization.VNNLIB.ONNX Require Import Syntax Semantics mc_inst well_formed_model inst_sem inst_reals.

Import Order.TTheory.
Import GRing.Theory.
Import Num.Theory.
Import EqNotations.

Open Scope ring_scope.
Open Scope order_scope.

(** * L_inf and L_1 norms on MathComp matrices and ONNX tensors over R *)

Inductive norm_kind : Type :=
| LInf : norm_kind
| L1 : norm_kind.

(** ** Helper lemmas on finite maximum over R *)

Section BigMax.

Lemma bigmax_ge0 {I : finType} (f : I -> R) :
  0 <= \big[Order.max/0%R]_(i : I) f i.
Proof.
  elim/big_rec: _ => [| i x _ IH]; first exact: lexx.
  by rewrite le_max IH orbT.
Qed.

Lemma le_bigmax {I : finType} (f : I -> R) (i : I) :
  f i <= \big[Order.max/0%R]_(j : I) f j.
Proof.
  rewrite (bigD1 i) //=.
  by rewrite le_max lexx.
Qed.

Lemma bigmax_le {I : finType} (f : I -> R) (c : R) :
  0 <= c -> (forall i : I, f i <= c) ->
  \big[Order.max/0%R]_(i : I) f i <= c.
Proof.
  move=> Hc Hle.
  elim/big_rec: _ => [// | i x _ IH].
  rewrite ge_max; apply/andP; split; [exact: Hle | exact: IH].
Qed.

Lemma bigmax_mulr {I : finType} (a : R) (f : I -> R) :
  0 <= a ->
  a * (\big[Order.max/0%R]_(i : I) f i) = \big[Order.max/0%R]_(i : I) (a * f i).
Proof.
  move=> Ha; apply: le_anti; apply/andP; split.
  - case: (ltP 0 a) => Hpos.
    + have Hinv : 0 < a^-1 by rewrite invr_gt0.
      rewrite -(ler_pM2l Hinv) mulrA mulVf ?gt_eqF // mul1r.
      apply: bigmax_le; first exact: mulr_ge0 (ltW Hinv) (bigmax_ge0 _).
      move=> i; rewrite -(ler_pM2l Hpos) mulrA mulrV ?unitfE ?gt_eqF // mul1r.
      exact: le_bigmax (fun j => a * f j) i.
    + have Ha0 : a = 0 by apply: le_anti; apply/andP; split.
      rewrite Ha0 mul0r; exact: bigmax_ge0.
  - apply: bigmax_le; first exact: mulr_ge0 Ha (bigmax_ge0 _).
    move=> i; apply: ler_wpM2l => //; exact: le_bigmax f i.
Qed.

Lemma sum_ord_eq1 {m : nat} (Hm : m = 1%nat) (f : 'I_m -> R) :
  \sum_(i : 'I_m) f i = f (cast_ord (esym Hm) ord0).
Proof.
  subst m; by rewrite big_ord1 cast_ord_id.
Qed.

Lemma bigmax_le_sum {I : finType} (f g : I -> R) :
  \big[Order.max/0%R]_(i : I) (f i + g i) <=
  \big[Order.max/0%R]_(i : I) f i + \big[Order.max/0%R]_(i : I) g i.
Proof.
  apply: bigmax_le.
  - exact: addr_ge0 (bigmax_ge0 f) (bigmax_ge0 g).
  - move=> i; exact: lerD (le_bigmax f i) (le_bigmax g i).
Qed.

Lemma bigmax_eq_bij {I J : finType} (h : I -> J) (f : J -> R) :
  bijective h ->
  \big[Order.max/0%R]_(i : I) f (h i) = \big[Order.max/0%R]_(j : J) f j.
Proof.
  move=> [g hK gK].
  apply: le_anti; apply/andP; split.
  - apply: bigmax_le => [| i]; first exact: bigmax_ge0.
    exact: le_bigmax f (h i).
  - apply: bigmax_le => [| j]; first exact: bigmax_ge0.
    rewrite -(gK j).
    exact: le_bigmax (fun i => f (h i)) (g j).
Qed.

Lemma bigmax_pair {I J : finType} (f : I -> J -> R) :
  \big[Order.max/0%R]_(i : I) \big[Order.max/0%R]_(j : J) f i j =
  \big[Order.max/0%R]_(p : I * J) f p.1 p.2.
Proof.
  apply: le_anti; apply/andP; split.
  - apply: bigmax_le => [| i]; first exact: bigmax_ge0.
    apply: bigmax_le => [| j]; first exact: bigmax_ge0.
    exact: le_bigmax (fun p : I * J => f p.1 p.2) (i, j).
  - apply: bigmax_le => [| [i j]]; first exact: bigmax_ge0.
    exact: le_trans (le_bigmax (fun j' => f i j') j) (le_bigmax (fun i' => \big[Order.max/0%R]_j' f i' j') i).
Qed.

Lemma bigmax_exchange {I J : finType} (f : I -> J -> R) :
  \big[Order.max/0%R]_(i : I) \big[Order.max/0%R]_(j : J) f i j =
  \big[Order.max/0%R]_(j : J) \big[Order.max/0%R]_(i : I) f i j.
Proof.
  apply: le_anti; apply/andP; split.
  - apply: bigmax_le => [| i]; first exact: bigmax_ge0.
    apply: bigmax_le => [| j]; first exact: bigmax_ge0.
    exact: le_trans (le_bigmax (fun i' => f i' j) i) (le_bigmax _ j).
  - apply: bigmax_le => [| j]; first exact: bigmax_ge0.
    apply: bigmax_le => [| i]; first exact: bigmax_ge0.
    exact: le_trans (le_bigmax (fun j' => f i j') j) (le_bigmax _ i).
Qed.

End BigMax.

(** ** Matrix distances and induced operator norms *)

Definition mx_dist_linf {m n : nat} (A B : 'M[R]_(m, n)) : R :=
  \big[Order.max/0%R]_(i : 'I_m) \big[Order.max/0%R]_(j : 'I_n) `|A i j - B i j|.

Definition mx_dist_l1 {m n : nat} (A B : 'M[R]_(m, n)) : R :=
  \sum_(i : 'I_m) \sum_(j : 'I_n) `|A i j - B i j|.

Definition mx_dist (p : norm_kind) {m n : nat} (A B : 'M[R]_(m, n)) : R :=
  match p with
  | LInf => mx_dist_linf A B
  | L1 => mx_dist_l1 A B
  end.

Definition mx_opnorm_linf {m n : nat} (W : 'M[R]_(m, n)) : R :=
  \big[Order.max/0%R]_(i : 'I_m) \sum_(j : 'I_n) `|W i j|.

Definition mx_opnorm_l1 {m n : nat} (W : 'M[R]_(m, n)) : R :=
  \big[Order.max/0%R]_(j : 'I_n) \sum_(i : 'I_m) `|W i j|.

Lemma mx_dist_ge0 (p : norm_kind) {m n : nat} (A B : 'M[R]_(m, n)) :
  0 <= mx_dist p A B.
Proof.
  case: p => /=.
  - exact: bigmax_ge0.
  - apply: sumr_ge0 => i _; apply: sumr_ge0 => j _; exact: normr_ge0.
Qed.

Lemma mx_opnorm_linf_ge0 {m n : nat} (W : 'M[R]_(m, n)) :
  0 <= mx_opnorm_linf W.
Proof. exact: bigmax_ge0. Qed.

Lemma mx_opnorm_l1_ge0 {m n : nat} (W : 'M[R]_(m, n)) :
  0 <= mx_opnorm_l1 W.
Proof. exact: bigmax_ge0. Qed.

Lemma mx_dist_refl (p : norm_kind) {m n : nat} (A : 'M[R]_(m, n)) :
  mx_dist p A A = 0.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - apply: le_anti; apply/andP; split; last exact: bigmax_ge0.
    apply: bigmax_le => [| i]; first exact: lexx.
    apply: bigmax_le => [| j]; first exact: lexx.
    by rewrite subrr normr0.
  - apply: big1 => i _; apply: big1 => j _.
    by rewrite subrr normr0.
Qed.

Lemma mx_dist_add (p : norm_kind) {m n : nat} (A1 A2 B1 B2 : 'M[R]_(m, n)) :
  mx_dist p (A1 + B1) (A2 + B2) <= mx_dist p A1 A2 + mx_dist p B1 B2.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - apply: bigmax_le.
    + exact: addr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
    + move=> i; apply: bigmax_le.
      * exact: addr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
      * move=> j; rewrite !mxE.
        have -> : A1 i j + B1 i j - (A2 i j + B2 i j) = (A1 i j - A2 i j) + (B1 i j - B2 i j)
          by rewrite opprD addrACA.
        apply: le_trans (ler_normD _ _) _.
        apply: lerD.
        -- exact: le_trans (le_bigmax (fun j' => `|A1 i j' - A2 i j'|) j) (le_bigmax _ i).
        -- exact: le_trans (le_bigmax (fun j' => `|B1 i j' - B2 i j'|) j) (le_bigmax _ i).
  - rewrite -big_split /=.
    apply: ler_sum => i _; rewrite -big_split /=.
    apply: ler_sum => j _; rewrite !mxE.
    have -> : A1 i j + B1 i j - (A2 i j + B2 i j) = (A1 i j - A2 i j) + (B1 i j - B2 i j)
      by rewrite opprD addrACA.
    exact: ler_normD.
Qed.

Lemma mx_dist_scale (p : norm_kind) {m n : nat} (a : R) (A1 A2 : 'M[R]_(m, n)) :
  mx_dist p (a *: A1) (a *: A2) = `|a| * mx_dist p A1 A2.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - rewrite (bigmax_mulr _ _ (normr_ge0 a)).
    apply: eq_bigr => i _.
    rewrite (bigmax_mulr _ _ (normr_ge0 a)).
    apply: eq_bigr => j _.
    by rewrite !mxE -mulrBr normrM.
  - rewrite mulr_sumr; apply: eq_bigr => i _.
    rewrite mulr_sumr; apply: eq_bigr => j _.
    by rewrite !mxE -mulrBr normrM.
Qed.

Lemma mx_dist_tr (p : norm_kind) {m n : nat} (A B : 'M[R]_(m, n)) :
  mx_dist p A^T B^T = mx_dist p A B.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - rewrite bigmax_exchange; apply: eq_bigr => i _; apply: eq_bigr => j _.
    by rewrite !mxE.
  - rewrite exchange_big; apply: eq_bigr => i _; apply: eq_bigr => j _.
    by rewrite !mxE.
Qed.

Lemma mx_dist_cast (p : norm_kind) {m n m' n' : nat} (eq : (m = m') * (n = n'))
  (A B : 'M[R]_(m, n)) :
  mx_dist p (castmx eq A) (castmx eq B) = mx_dist p A B.
Proof.
  case: eq => eqm eqn; subst m' n'.
  by rewrite !castmx_id.
Qed.

(** ReLU is 1-Lipschitz entrywise. *)
Lemma relu_lipschitz_scalar (x y : R) :
  `|Num.max x 0 - Num.max y 0| <= `|x - y|.
Proof.
  rewrite /Num.max; case: (ltP x 0) => Hx; case: (ltP y 0) => Hy.
  - by rewrite subrr normr0 normr_ge0.
  - rewrite sub0r normrN ger0_norm // ler_normr; apply/orP; right.
    by rewrite opprB lerBrDr gerDl ltW.
  - rewrite subr0 ger0_norm // ler_normr; apply/orP; left.
    by rewrite lerBrDr gerDl ltW.
  - exact: lexx.
Qed.

Lemma mx_dist_relu (p : norm_kind) {m n : nat} (A B : 'M[R]_(m, n)) :
  mx_dist p (map_mx (fun x => Num.max x 0) A) (map_mx (fun x => Num.max x 0) B)
  <= mx_dist p A B.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - apply: bigmax_le; first exact: bigmax_ge0.
    move=> i; apply: bigmax_le; first exact: bigmax_ge0.
    move=> j; rewrite !mxE.
    apply: le_trans (relu_lipschitz_scalar _ _) _.
    exact: le_trans (le_bigmax (fun j' => `|A i j' - B i j'|) j) (le_bigmax _ i).
  - apply: ler_sum => i _; apply: ler_sum => j _; rewrite !mxE.
    exact: relu_lipschitz_scalar.
Qed.

(** ** Broadcast bounds *)

Definition bcast_dim_factor (h n : nat) : nat :=
  if (n <= h)%nat then 1%nat else n.

Definition bcast_factor (h w n p : nat) : nat :=
  (bcast_dim_factor h n * bcast_dim_factor w p)%nat.

Lemma bidx_pos_lt (h : {posnum nat}) (k : nat) (Hk : (k < h%:num)%nat) :
  val (bidx_pos h k) = k.
Proof.
  rewrite /bidx_pos.
  move: (erefl (k < h%:num)%nat).
  case: {2 3}(k < h%:num)%nat => [// | E].
  by rewrite Hk in E.
Qed.

Lemma sum_bidx_le (h : {posnum nat}) (n : nat) (f : 'I_h%:num -> R) :
  (forall r, 0 <= f r) ->
  \sum_(i : 'I_n) f (bidx_pos h i) <= (bcast_dim_factor h%:num n)%:R * \sum_(r : 'I_h%:num) f r.
Proof.
  move=> Hf; rewrite /bcast_dim_factor.
  case: ifP => Hnh.
  - rewrite mul1r.
    have -> : \sum_(i : 'I_n) f (bidx_pos h i) = \sum_(i : 'I_n) f (widen_ord Hnh i).
    { apply: eq_bigr => i _; congr f; apply: val_inj => /=.
      exact: bidx_pos_lt (leq_trans (ltn_ord i) Hnh). }
    have E : (n + (h%:num - n))%nat = h%:num by rewrite subnKC.
    have Hbij : bijective (cast_ord E).
    { exists (cast_ord (esym E)); [exact: cast_ordK | exact: cast_ordKV]. }
    rewrite [X in _ <= X](reindex _ (onW_bij _ Hbij)) /= big_split_ord /=.
    have -> : \sum_(i < n) f (cast_ord E (lshift (h%:num - n) i)) =
              \sum_(i < n) f (widen_ord Hnh i)
      by apply: eq_bigr => i _; congr f; apply: val_inj.
    rewrite lerDl; apply: sumr_ge0 => j _; exact: Hf.
  - have Hle : forall i : 'I_n, f (bidx_pos h i) <= \sum_(r : 'I_h%:num) f r.
    { move=> i; rewrite (bigD1 (bidx_pos h i)) //= lerDl; apply: sumr_ge0 => r _; exact: Hf. }
    apply: le_trans; first by apply: ler_sum => i _; exact: Hle.
    by rewrite sumr_const card_ord mulr_natl.
Qed.

Lemma mx_dist_bcast_linf {h w : {posnum nat}} {n p : nat} (C1 C2 : 'M[R]_(h%:num, w%:num)) :
  mx_dist_linf (@bcast_mx R h w n p C1) (@bcast_mx R h w n p C2) <= mx_dist_linf C1 C2.
Proof.
  rewrite /mx_dist_linf.
  apply: bigmax_le; first exact: bigmax_ge0.
  move=> i; apply: bigmax_le; first exact: bigmax_ge0.
  move=> j; rewrite !mxE.
  exact: le_trans (le_bigmax (fun j' => `|C1 (bidx_pos h i) j' - C2 (bidx_pos h i) j'|) (bidx_pos w j))
                  (le_bigmax _ (bidx_pos h i)).
Qed.

Lemma mx_dist_bcast_l1 {h w : {posnum nat}} {n p : nat} (C1 C2 : 'M[R]_(h%:num, w%:num)) :
  mx_dist_l1 (@bcast_mx R h w n p C1) (@bcast_mx R h w n p C2)
  <= (bcast_factor h%:num w%:num n p)%:R * mx_dist_l1 C1 C2.
Proof.
  rewrite /mx_dist_l1 /bcast_factor natrM.
  have Hrow : forall i : 'I_n,
    \sum_(j : 'I_p) `|(@bcast_mx R h w n p C1) i j - (@bcast_mx R h w n p C2) i j|
    <= (bcast_dim_factor w%:num p)%:R * \sum_(c : 'I_w%:num) `|C1 (bidx_pos h i) c - C2 (bidx_pos h i) c|.
  { move=> i.
    have -> : \sum_(j : 'I_p) `|(@bcast_mx R h w n p C1) i j - (@bcast_mx R h w n p C2) i j|
              = \sum_(j : 'I_p) `|C1 (bidx_pos h i) (bidx_pos w j) - C2 (bidx_pos h i) (bidx_pos w j)|
      by apply: eq_bigr => j _; rewrite !mxE.
    exact: (sum_bidx_le w p (fun c => `|C1 (bidx_pos h i) c - C2 (bidx_pos h i) c|)) (fun _ => normr_ge0 _). }
  apply: le_trans; first by apply: ler_sum => i _; exact: Hrow.
  rewrite -mulr_sumr [X in _ <= X * _]mulrC -mulrA; apply: ler_wpM2l; first exact: ler0n.
  apply: (sum_bidx_le h n (fun r => \sum_(c : 'I_w%:num) `|C1 r c - C2 r c|)) => r.
  by apply: sumr_ge0 => c _; exact: normr_ge0.
Qed.

(** ** Induced matrix multiplication bounds *)

Lemma mx_dist_linf_mul_right {m k n : nat} (A1 A2 : 'M[R]_(m, k)) (B : 'M[R]_(k, n)) :
  mx_dist_linf (A1 *m B) (A2 *m B) <= mx_opnorm_l1 B * mx_dist_linf A1 A2.
Proof.
  rewrite /mx_dist_linf /mx_opnorm_l1.
  apply: bigmax_le; first exact: mulr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
  move=> i; apply: bigmax_le; first exact: mulr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
  move=> j; rewrite !mxE -sumrB.
  apply: le_trans (ler_norm_sum _ _ _) _.
  have Hterm : forall r : 'I_k,
    `|A1 i r * B r j - A2 i r * B r j| <= `|B r j| * mx_dist_linf A1 A2.
  { move=> r; rewrite -mulrBl normrM mulrC.
    apply: ler_wpM2l; first exact: normr_ge0.
    exact: le_trans (le_bigmax (fun r' => `|A1 i r' - A2 i r'|) r) (le_bigmax _ i). }
  apply: le_trans; first by apply: ler_sum => r _; exact: Hterm.
  rewrite -mulr_suml.
  apply: ler_wpM2r; first exact: bigmax_ge0.
  exact: le_bigmax (fun j' => \sum_(r : 'I_k) `|B r j'|) j.
Qed.

Lemma mx_dist_l1_mul_right {m k n : nat} (A1 A2 : 'M[R]_(m, k)) (B : 'M[R]_(k, n)) :
  mx_dist_l1 (A1 *m B) (A2 *m B) <= mx_opnorm_linf B * mx_dist_l1 A1 A2.
Proof.
  rewrite /mx_dist_l1 /mx_opnorm_linf.
  have Hstep : \sum_(i : 'I_m) \sum_(j : 'I_n) `|(A1 *m B) i j - (A2 *m B) i j|
               <= \sum_(i : 'I_m) \sum_(j : 'I_n) \sum_(r : 'I_k) (`|A1 i r - A2 i r| * `|B r j|).
  { apply: ler_sum => i _; apply: ler_sum => j _.
    rewrite !mxE -sumrB.
    apply: le_trans (ler_norm_sum _ _ _) _.
    apply: ler_sum => r _; by rewrite -mulrBl normrM. }
  apply: le_trans Hstep _.
  rewrite mulr_sumr; apply: ler_sum => i _.
  rewrite exchange_big /= mulr_sumr; apply: ler_sum => r _.
  rewrite -mulr_sumr mulrC; apply: ler_wpM2r; first exact: normr_ge0.
  exact: le_bigmax (fun r' => \sum_(j : 'I_n) `|B r' j|) r.
Qed.

Lemma mx_dist_linf_mul_left {m k n : nat} (A : 'M[R]_(m, k)) (B1 B2 : 'M[R]_(k, n)) :
  mx_dist_linf (A *m B1) (A *m B2) <= mx_opnorm_linf A * mx_dist_linf B1 B2.
Proof.
  rewrite /mx_dist_linf /mx_opnorm_linf.
  apply: bigmax_le; first exact: mulr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
  move=> i; apply: bigmax_le; first exact: mulr_ge0 (bigmax_ge0 _) (bigmax_ge0 _).
  move=> j; rewrite !mxE -sumrB.
  apply: le_trans (ler_norm_sum _ _ _) _.
  have Hterm : forall r : 'I_k,
    `|A i r * B1 r j - A i r * B2 r j| <= `|A i r| * mx_dist_linf B1 B2.
  { move=> r; rewrite -mulrBr normrM.
    apply: ler_wpM2l; first exact: normr_ge0.
    exact: le_trans (le_bigmax (fun j' => `|B1 r j' - B2 r j'|) j) (le_bigmax _ r). }
  apply: le_trans; first by apply: ler_sum => r _; exact: Hterm.
  rewrite -mulr_suml.
  apply: ler_wpM2r; first exact: bigmax_ge0.
  exact: le_bigmax (fun i' => \sum_(r : 'I_k) `|A i' r|) i.
Qed.

Lemma mx_dist_l1_mul_left {m k n : nat} (A : 'M[R]_(m, k)) (B1 B2 : 'M[R]_(k, n)) :
  mx_dist_l1 (A *m B1) (A *m B2) <= mx_opnorm_l1 A * mx_dist_l1 B1 B2.
Proof.
  rewrite /mx_dist_l1 /mx_opnorm_l1.
  have Hstep : \sum_(i : 'I_m) \sum_(j : 'I_n) `|(A *m B1) i j - (A *m B2) i j|
               <= \sum_(i : 'I_m) \sum_(j : 'I_n) \sum_(r : 'I_k) (`|A i r| * `|B1 r j - B2 r j|).
  { apply: ler_sum => i _; apply: ler_sum => j _.
    rewrite !mxE -sumrB.
    apply: le_trans (ler_norm_sum _ _ _) _.
    apply: ler_sum => r _; by rewrite -mulrBr normrM. }
  apply: le_trans Hstep _.
  rewrite [X in X <= _]exchange_big /= [X in _ <= _ * X]exchange_big /= mulr_sumr.
  apply: ler_sum => j _.
  rewrite exchange_big /= mulr_sumr; apply: ler_sum => r _.
  rewrite -mulr_suml; apply: ler_wpM2r; first exact: normr_ge0.
  exact: le_bigmax (fun r' => \sum_(i : 'I_m) `|A i r'|) r.
Qed.

(** ** Distances on arbitrary-rank tensors [T R] *)

Definition tensor_shape (v : T R) : {k : nat & {posnum nat} ^ k} :=
  existT _ (projT1 v) (projT1 (projT2 v)).

Definition ntensor_dist (p : norm_kind) {k : nat} {us : {posnum nat} ^ k}
  (u v : 'nT[R]_(us)) : R :=
  mx_dist p (tensor_val u) (tensor_val v).

Definition tensor_dist (p : norm_kind) (u v : T R) : R :=
  match tensor_shape u =P tensor_shape v with
  | ReflectT E =>
      ntensor_dist p (ecast s 'nT[R]_(projT2 s) E (projT2 (projT2 u))) (projT2 (projT2 v))
  | ReflectF _ => 0%R
  end.

Lemma tensor_dist_ge0 (p : norm_kind) (u v : T R) : 0 <= tensor_dist p u v.
Proof.
  rewrite /tensor_dist; case: eqP => [E | _]; last exact: lexx.
  exact: mx_dist_ge0.
Qed.

Lemma tensor_dist_refl (p : norm_kind) (u : T R) : tensor_dist p u u = 0.
Proof.
  rewrite /tensor_dist; case: eqP => [E | //].
  rewrite (eq_axiomK E) /=.
  exact: mx_dist_refl.
Qed.

Lemma tensor_dist_same {k : nat} {us : {posnum nat} ^ k} (p : norm_kind)
  (u v : 'nT[R]_(us)) :
  tensor_dist p (existT _ k (existT _ us u)) (existT _ k (existT _ us v)) =
  ntensor_dist p u v.
Proof.
  rewrite /tensor_dist; case: eqP => [E | //].
  by rewrite (eq_axiomK E).
Qed.

Lemma tensor_dist_relu (p : norm_kind) (u v : T R) :
  tensor_dist p (interp_reluR u) (interp_reluR v) <= tensor_dist p u v.
Proof.
  case: u => k1 [us1 t1]; case: v => k2 [us2 t2].
  rewrite /interp_reluR /tensor_dist /tensor_shape /=.
  case: eqP => [E | _]; last exact: lexx.
  have Hk : k1 = k2 by exact: (f_equal (@projT1 _ _) E).
  subst k2.
  have Hus : us1 = us2 by exact: (inj_pair2_eq_dec _ Nat.eq_dec _ _ _ _ E).
  subst us2.
  rewrite (eq_axiomK E) /=.
  exact: mx_dist_relu.
Qed.

(** Equivalence between [ntensor_of_matrix] / [matrix_of_ntensor] and [mx_dist]. *)
Lemma ntensor_of_matrix_entry {n m : {posnum nat}} (A : 'M[R]_(n%:num, m%:num))
  (i : 'I_n%:num) (j : 'I_m%:num) :
  tensor_nil (nindex (nindex (ntensor_of_matrix A) i) j) = A i j.
Proof.
  by rewrite /ntensor_of_matrix nstackE nstackE const_tK.
Qed.

Lemma matrix_of_ntensorK_local {n m : {posnum nat}} (A : 'M[R]_(n%:num, m%:num)) :
  matrix_of_ntensor (ntensor_of_matrix A) = A.
Proof.
  apply/matrixP => i j; rewrite mxE.
  exact: ntensor_of_matrix_entry.
Qed.

Lemma tensor_val_nstack_dist (p : norm_kind) {n : {posnum nat}} {k : nat} {us : k.-tuple {posnum nat}}
  (f g : 'I_n%:num -> 'nT[R]_(us)) :
  mx_dist p (tensor_val (nstack f)) (tensor_val (nstack g)) =
  match p with
  | LInf => \big[Order.max/0%R]_(i : 'I_n%:num) mx_dist LInf (tensor_val (f i)) (tensor_val (g i))
  | L1 => \sum_(i : 'I_n%:num) mx_dist L1 (tensor_val (f i)) (tensor_val (g i))
  end.
Proof.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - (* LInf *)
    apply: le_anti; apply/andP; split.
    + apply: bigmax_le; first exact: bigmax_ge0.
      move=> idx; apply: bigmax_le; first exact: bigmax_ge0.
      move=> j; rewrite !mxE.
      set p1 := (tensormx_unindex idx).1.
      set p2 := (tensormx_unindex idx).2.
      apply: le_trans (le_bigmax (fun j' => `|(tensor_val (f p1)) p2 j' - (tensor_val (g p1)) p2 j'|) j) _.
      apply: le_trans (le_bigmax (fun r => \big[Order.max/0%R]_j' `|(tensor_val (f p1)) r j' - (tensor_val (g p1)) r j'|) p2) _.
      exact: le_bigmax (fun i => \big[Order.max/0%R]_r \big[Order.max/0%R]_j' `|(tensor_val (f i)) r j' - (tensor_val (g i)) r j'|) p1.
    + apply: bigmax_le; first exact: bigmax_ge0.
      move=> i; apply: bigmax_le; first exact: bigmax_ge0.
      move=> r; apply: bigmax_le; first exact: bigmax_ge0.
      move=> j.
      have -> : `|(tensor_val (f i)) r j - (tensor_val (g i)) r j| =
                `|(tensor_val (nstack f)) (tensormx_index (i, r)) j -
                  (tensor_val (nstack g)) (tensormx_index (i, r)) j|.
      { by rewrite !mxE tensormx_indexK. }
      exact: le_trans (le_bigmax (fun j' => `|(tensor_val (nstack f)) (tensormx_index (i, r)) j' -
                                               (tensor_val (nstack g)) (tensormx_index (i, r)) j'|) j)
                      (le_bigmax _ (tensormx_index (i, r))).
  - (* L1 *)
    have Hbij : bijective (@tensormx_index n k us).
    { exists (@tensormx_unindex n k us);
      [exact: tensormx_indexK | exact: tensormx_unindexK]. }
    rewrite (reindex _ (onW_bij _ Hbij)) /= [RHS]pair_big /=.
    apply: eq_bigr => -[i r] _; apply: eq_bigr => j _.
    by rewrite !mxE tensormx_indexK.
Qed.

Lemma const_t_dist (p : norm_kind) (x y : R) :
  mx_dist p (tensor_val (const_t x : 'nT[R]_([tuple])))
            (tensor_val (const_t y : 'nT[R]_([tuple]))) = `|x - y|.
Proof.
  have Hprod := prod_ord0 (finfun_of_tuple [tuple]).
  set r0 := cast_ord (esym Hprod) ord0.
  case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
  - apply: le_anti; apply/andP; split.
    + apply: bigmax_le; first exact: normr_ge0.
      move=> r; apply: bigmax_le; first exact: normr_ge0.
      move=> c; rewrite !mxE; exact: lexx.
    + have -> : `|x - y| = `|(tensor_val (const_t x)) r0 r0 - (tensor_val (const_t y)) r0 r0|
        by rewrite !mxE.
      exact: le_trans (le_bigmax (fun c => `|(tensor_val (const_t x)) r0 c - (tensor_val (const_t y)) r0 c|) r0)
                      (le_bigmax _ r0).
  - by rewrite (sum_ord_eq1 Hprod) (sum_ord_eq1 Hprod) !mxE.
Qed.

Lemma tensor0_eq_const (t : 'nT[R]_([tuple])) :
  t = const_t (tensor_nil t).
Proof.
  have Hprod := prod_ord0 (finfun_of_tuple [tuple]).
  apply/val_inj/matrixP => -[rv Hrv] [cv Hcv]; rewrite !mxE /tensor_nil.
  congr (tensor_val t _ _); apply: val_inj => /=.
  - by rewrite Hprod in Hrv; case: rv Hrv.
  - by rewrite Hprod in Hcv; case: cv Hcv.
Qed.

Lemma ntensor_of_matrix_dist (p : norm_kind) {n m : {posnum nat}} (A B : 'M[R]_(n%:num, m%:num)) :
  ntensor_dist p (ntensor_of_matrix A) (ntensor_of_matrix B) = mx_dist p A B.
Proof.
  rewrite /ntensor_dist /ntensor_of_matrix tensor_val_nstack_dist.
  case: p.
  - apply: eq_bigr => i _.
    rewrite (tensor_val_nstack_dist LInf); apply: eq_bigr => j _.
    exact: const_t_dist LInf (A i j) (B i j).
  - apply: eq_bigr => i _.
    rewrite (tensor_val_nstack_dist L1); apply: eq_bigr => j _.
    exact: const_t_dist L1 (A i j) (B i j).
Qed.

Lemma tensor_dist_of_mx (p : norm_kind) {n m : {posnum nat}} (A B : 'M[R]_(n%:num, m%:num)) :
  tensor_dist p (tensor_of_mx A) (tensor_of_mx B) = mx_dist p A B.
Proof.
  rewrite /tensor_of_mx tensor_dist_same.
  exact: ntensor_of_matrix_dist.
Qed.

Lemma ntensor_of_matrix_K_dist (p : norm_kind) {n m : {posnum nat}}
  (t1 t2 : 'nT[R]_([tuple n; m])) :
  mx_dist p (matrix_of_ntensor t1) (matrix_of_ntensor t2) = ntensor_dist p t1 t2.
Proof.
  have Hk : forall t : 'nT[R]_([tuple n; m]), ntensor_of_matrix (matrix_of_ntensor t) = t.
  { move=> t; apply/ntensorP => i; apply/ntensorP => j.
    rewrite /ntensor_of_matrix nstackE nstackE /matrix_of_ntensor mxE.
    exact: esym (tensor0_eq_const _). }
  rewrite -{2}(Hk t1) -{2}(Hk t2).
  by rewrite ntensor_of_matrix_dist.
Qed.

Lemma ecast_ntensor_dist (p : norm_kind) {k : nat} {us us' : {posnum nat} ^ k}
  (E : us = us') (t1 t2 : 'nT[R]_(us)) :
  ntensor_dist p (ecast u 'nT[R]_(u) E t1) (ecast u 'nT[R]_(u) E t2) = ntensor_dist p t1 t2.
Proof. by subst us'. Qed.

(** [bcast2] preserves tensor distances for any rank <= 2 tensors of equal shape. *)
Lemma bcast2_dist (p : norm_kind) (u v : T R) (Hu : (projT1 u <= 2)%nat) (Hv : (projT1 v <= 2)%nat)
  (E : tensor_shape u = tensor_shape v) :
  mx_dist p (matrix_of_ntensor (projT2 (projT2 (bcast2 u Hu))))
            (castmx (congr1 (fun s => ((gemm_shape (projT2 s)).1%:num)) (esym E),
                     congr1 (fun s => ((gemm_shape (projT2 s)).2%:num)) (esym E))
                    (matrix_of_ntensor (projT2 (projT2 (bcast2 v Hv)))))
  = tensor_dist p u v.
Proof.
  case: u Hu E => k1 [us1 t1] Hu; case: v Hv => k2 [us2 t2] Hv.
  rewrite /tensor_shape /= => E.
  have Hk : k1 = k2 by exact: (f_equal (@projT1 _ _) E).
  subst k2.
  have Hus : us1 = us2 by exact: (inj_pair2_eq_dec _ Nat.eq_dec _ _ _ _ E).
  subst us2.
  rewrite (eq_axiomK E) /= castmx_id tensor_dist_same /bcast2 /=.
  rewrite !matrix_of_ntensorK_local /mx_of_tensor_le2 /=.
  destruct k1 as [| [| [| k1']]]; try discriminate.
  - (* rank 0 *)
    rewrite /mx_of_tensor0 -(ecast_ntensor_dist p (esym (shape0E us1))) /ntensor_dist /=.
    set t1' := ecast u 'nT[R]_(u) (esym (shape0E us1)) t1.
    set t2' := ecast u 'nT[R]_(u) (esym (shape0E us1)) t2.
    rewrite {2}(tensor0_eq_const t1') {2}(tensor0_eq_const t2') const_t_dist.
    case: p => /=; rewrite /mx_dist_linf /mx_dist_l1.
    + apply: le_anti; apply/andP; split.
      * apply: bigmax_le; first exact: normr_ge0.
        move=> i; apply: bigmax_le; first exact: normr_ge0.
        move=> j; rewrite !mxE; exact: lexx.
      * have -> : `|tensor_nil t1' - tensor_nil t2'| =
                  `|(const_mx (tensor_nil t1') : 'M[R]_(1, 1)) ord0 ord0 -
                    (const_mx (tensor_nil t2') : 'M[R]_(1, 1)) ord0 ord0| by rewrite !mxE.
        exact: le_trans (le_bigmax (fun j => `|(const_mx (tensor_nil t1') : 'M[R]_(1, 1)) ord0 j -
                                               (const_mx (tensor_nil t2') : 'M[R]_(1, 1)) ord0 j|) ord0)
                        (le_bigmax _ ord0).
    + by rewrite !big_ord1 !mxE.
  - (* rank 1 *)
    rewrite /mx_of_tensor1 -(ecast_ntensor_dist p (esym (shape1E us1))) /ntensor_dist /=.
    set t1' := ecast u 'nT[R]_(u) (esym (shape1E us1)) t1.
    set t2' := ecast u 'nT[R]_(u) (esym (shape1E us1)) t2.
    have Hrec : forall t : 'nT[R]_([tuple us1 ord0]),
      t = nstack (fun j => const_t (tensor_nil (nindex t j))).
    { move=> t; apply/ntensorP => j; rewrite nstackE; exact: tensor0_eq_const. }
    rewrite {2}(Hrec t1') {2}(Hrec t2') tensor_val_nstack_dist.
    case: p.
    + have Hconst : forall j : 'I_(us1 ord0)%:num,
        mx_dist LInf (tensor_val (const_t (tensor_nil (nindex t1' j)) : 'nT[R]_([tuple])))
                     (tensor_val (const_t (tensor_nil (nindex t2' j)) : 'nT[R]_([tuple])))
        = `|tensor_nil (nindex t1' j) - tensor_nil (nindex t2' j)|
        by move=> j; exact: const_t_dist.
      rewrite (eq_bigr _ (fun j _ => Hconst j)) /mx_dist /mx_dist_linf.
      apply: le_anti; apply/andP; split.
      * apply: bigmax_le; first exact: bigmax_ge0.
        move=> i; apply: bigmax_le; first exact: bigmax_ge0.
        move=> j; rewrite !mxE; exact: le_bigmax (fun j' => `|tensor_nil (nindex t1' j') - tensor_nil (nindex t2' j')|) j.
      * apply: bigmax_le; first exact: bigmax_ge0.
        move=> j.
        have -> : `|tensor_nil (nindex t1' j) - tensor_nil (nindex t2' j)| =
                  `|(\matrix_(i, j0) tensor_nil (nindex t1' j0) : 'M[R]_(1, (us1 ord0)%:num)) ord0 j -
                    (\matrix_(i, j0) tensor_nil (nindex t2' j0) : 'M[R]_(1, (us1 ord0)%:num)) ord0 j| by rewrite !mxE.
        exact: le_trans (le_bigmax (fun j' => `|(\matrix_(i, j0) tensor_nil (nindex t1' j0) : 'M[R]_(1, (us1 ord0)%:num)) ord0 j' -
                                                (\matrix_(i, j0) tensor_nil (nindex t2' j0) : 'M[R]_(1, (us1 ord0)%:num)) ord0 j'|) j)
                        (le_bigmax _ ord0).
    + rewrite /mx_dist /mx_dist_l1 big_ord1; apply: eq_bigr => j _; rewrite !mxE.
      exact: esym (const_t_dist L1 _ _).
  - (* rank 2 *)
    rewrite /mx_of_tensor -(ecast_ntensor_dist p (esym (shape2E us1))).
    exact: ntensor_of_matrix_K_dist.
Qed.

(** ** Distances on input and output tensor tuples *)

Definition tuple_dist (p : norm_kind) {n : nat} (xs ys : 'I_n -> T R) : R :=
  match p with
  | LInf => \big[Order.max/0%R]_(i : 'I_n) tensor_dist LInf (xs i) (ys i)
  | L1 => \sum_(i : 'I_n) tensor_dist L1 (xs i) (ys i)
  end.

Lemma tuple_dist_ge0 (p : norm_kind) {n : nat} (xs ys : 'I_n -> T R) :
  0 <= tuple_dist p xs ys.
Proof.
  case: p => /=.
  - exact: bigmax_ge0.
  - apply: sumr_ge0 => i _; exact: tensor_dist_ge0.
Qed.

Lemma tensor_dist_le_tuple_dist (p : norm_kind) {n : nat} (xs ys : 'I_n -> T R) (i : 'I_n) :
  tensor_dist p (xs i) (ys i) <= tuple_dist p xs ys.
Proof.
  case: p => /=.
  - exact: le_bigmax (fun j => tensor_dist LInf (xs j) (ys j)) i.
  - rewrite (bigD1 i) //= lerDl; apply: sumr_ge0 => j _; exact: tensor_dist_ge0.
Qed.
