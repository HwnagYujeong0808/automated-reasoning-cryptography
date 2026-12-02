(** SubBytes and MixColumns are inverted by InvSubBytes and InvMixColumns.

    This file proves the last two hypotheses of
    AES128StepProofs.aes_block_recovery_from_sub_mix. Both statements come
    down to arithmetic in GF(2^8), so the proofs are kept together here.

    Method (Boolean reflection):

    1. The extracted gf28Mult goes through polyMul and ecPmod, which contain
       casts whose equality proofs are opaque, so evaluating them gets
       stuck. We prove gf28Mult (a, b) = gmul a b, where gmul is the same
       computation with the casts removed. The casts are removed with
       UIP_refl_nat, which needs no axiom.

    2. A Boolean function on bytes is run on all 256 values with
       forall_vec, and forall_vec_sound turns the result true into a proof
       for every byte. The check is by evaluation (vm_compute) of a closed
       term.

    3. SubBytes: InvSubByte (SubByte' b) = b is proven for all bytes this
       way, then lifted to the 4x4 state.

    4. MixColumns: multiplication by each of the seven matrix constants is
       XOR-linear in the byte. For each constant c, gmul c x equals the XOR
       of the 8 rows of a table (one row per bit of x that is set). That is
       proven for all bytes by reflection. With it, both matrix products
       become XOR and AND expressions over the 128 state bits, and btauto
       proves that InvMixColumns undoes MixColumns bit by bit.

    No axioms are used beyond the extracted [error]. *)

#[local] Set Warnings "-stdlib-vector".
From Stdlib Require Import Vectors.Vector.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Btauto.
From Stdlib Require Import Logic.Eqdep_dec.

From CryptolToRocq Require Import SAWCoreScaffolding.
From CryptolToRocq Require Import SAWCoreVectorsAsRocqVectors.
From CryptolToRocq Require Import SAWCorePrelude.
From CryptolToRocq Require Import CryptolPrimitivesForSAWCore.

From CBC Require AESAdapted.
From CBC Require AES128Recovery.
From CBC Require AES128Proof.
From CBC Require AES128StepProofs.

Import VectorNotations.

Local Notation Byte := (Vec 8 bool).

(** ------------------------------------------------------------------ *)
(** Removing the casts from gf28Mult.                                     *)
(** ------------------------------------------------------------------ *)

Lemma foldl_ext (a b : Type) n (f g : b -> a -> b)
    (H : forall z x, f z x = g z x) :
  forall (acc : b) (v : Vec n a),
    SAWCoreVectorsAsRocqVectors.foldl a b n f acc v
    = SAWCoreVectorsAsRocqVectors.foldl a b n g acc v.
Proof.
  intros acc v. revert acc.
  induction v as [|h n v IH]; intros acc; simpl; [reflexivity|].
  rewrite H. apply IH.
Qed.

Lemma coerce_vecCong a n m (p : n = m) (v : Vec n a) :
  SAWCoreScaffolding.coerce (Vec n a) (Vec m a)
    (SAWCorePrelude.vecCong a n m p) v
  = coerceVec a n m p v.
Proof. destruct p. reflexivity. Qed.

Lemma coerceVec_nn a n (H : n = n) (v : Vec n a) : coerceVec a n n H v = v.
Proof. rewrite (UIP_refl_nat n H). reflexivity. Qed.

(** Carry-less multiplication of two bytes, without casts. *)
Definition polyMulC (x y : Byte) : Vec 15 bool :=
  SAWCoreVectorsAsRocqVectors.foldl bool (Vec 15 bool) 8
    (fun z yi => SAWCorePrelude.bvXor 15 (bvShl 15 z 1)
       (SAWCorePrelude.bvUExt 7 8 (if yi then x else bvNat 8 0)))
    (bvNat 15 0) y.

Lemma polyMul_77 (x y : Byte) :
  SAWCorePrelude.polyMul 7 7 x y = polyMulC x y.
Proof.
  unfold SAWCorePrelude.polyMul, polyMulC.
  apply foldl_ext. intros z yi.
  f_equal.
  rewrite coerce_vecCong.
  apply (coerceVec_nn bool 15).
Qed.

(** Multiplication in GF(2^8) modulo the AES polynomial, without casts. *)
Definition irr9 : Vec 9 bool := bvNat 9 283.
Definition gmul (x y : Byte) : Byte :=
  SAWCorePrelude.polyMod 15 8 (polyMulC x y) irr9.

Definition PV (a b : Byte) :=
  PairValue Byte (PairType Byte UnitType) a (PairValue Byte UnitType b Unit).

Lemma ecPmult_77 (x y : Byte) :
  CryptolPrimitivesForSAWCore.ecPmult
    (CryptolPrimitivesForSAWCore.TCNum 7) (CryptolPrimitivesForSAWCore.TCNum 7)
    (CryptolPrimitivesForSAWCore.PFin_TCNum 7)
    (CryptolPrimitivesForSAWCore.PFin_TCNum 7) x y
  = SAWCorePrelude.polyMul 7 7 x y.
Proof.
  cbv beta iota zeta delta
    [CryptolPrimitivesForSAWCore.ecPmult CryptolPrimitivesForSAWCore.PFinNumRec
     CryptolPrimitivesForSAWCore.Num_rect].
  refine (eq_trans (coerceVec_nn bool 15 _ _) _).
  f_equal.
  - exact (coerceVec_nn bool 8 _ x).
  - exact (coerceVec_nn bool 8 _ y).
Qed.

Lemma gf28Mult_gmul (a b : Byte) : AESAdapted.gf28Mult (PV a b) = gmul a b.
Proof.
  unfold gmul. rewrite <- polyMul_77.
  unfold AESAdapted.gf28Mult.
  cbv beta iota zeta delta
    [CryptolPrimitivesForSAWCore.ecPmod CryptolPrimitivesForSAWCore.PFinNumRec
     CryptolPrimitivesForSAWCore.Num_rect PV].
  f_equal.
  - exact (ecPmult_77 a b).
  - refine (eq_trans (coerceVec_nn bool 9 _ _) _). vm_compute. reflexivity.
Qed.

(** ------------------------------------------------------------------ *)
(** Boolean reflection over all bytes.                                    *)
(** ------------------------------------------------------------------ *)

(** [forall_vec n f] runs f on every bit vector of length n. *)
Fixpoint forall_vec (n : nat) : (Vec n bool -> bool) -> bool :=
  match n with
  | 0 => fun f => f (Vector.nil bool)
  | S k => fun f =>
      andb (forall_vec k (fun v => f (Vector.cons bool false k v)))
           (forall_vec k (fun v => f (Vector.cons bool true k v)))
  end.

Lemma forall_vec_sound n :
  forall f, forall_vec n f = true -> forall v, f v = true.
Proof.
  induction n as [|k IH]; intros f H v.
  - rewrite (Vec_0_nil _ v). exact H.
  - destruct (Vec_S_cons k _ v) as [h [t ->]].
    simpl in H. apply Bool.andb_true_iff in H as [H0 H1].
    destruct h; [apply (IH _ H1) | apply (IH _ H0)].
Qed.

(** Two functions from bit vectors to bytes agree everywhere if the Boolean
    check of their equality passes on every input. *)
Lemma forall_vec_eq n (f g : Vec n bool -> Byte) :
  forall_vec n (fun v => Vector.eqb bool Bool.eqb (f v) (g v)) = true ->
  forall v, f v = g v.
Proof.
  intros H v.
  pose proof (forall_vec_sound n _ H v) as E. simpl in E.
  exact (proj1 (Vector.eqb_eq bool Bool.eqb Bool.eqb_true_iff 8 (f v) (g v)) E).
Qed.

(** ------------------------------------------------------------------ *)
(** SubBytes.                                                             *)
(** ------------------------------------------------------------------ *)

(** InvSubByte is gf28Pow x 254 after the affine step; both are folds over
    gf28Mult, which is replaced by gmul. *)
Definition powc (x e : Byte) : Byte :=
  SAWCoreVectorsAsRocqVectors.foldl bool Byte 8
    (fun acc i => if i then gmul x (gmul acc acc) else gmul acc acc)
    (bvNat 8 1) e.

Lemma gf28Pow_c (x e : Byte) : AESAdapted.gf28Pow (PV x e) = powc x e.
Proof.
  unfold AESAdapted.gf28Pow, powc.
  cbv beta iota zeta delta
    [CryptolPrimitivesForSAWCore.ecFoldl CryptolPrimitivesForSAWCore.PFinNumRec
     CryptolPrimitivesForSAWCore.Num_rect PV].
  rewrite (foldl_ext bool Byte 8 _
    (fun acc i => if i then gmul x (gmul acc acc) else gmul acc acc)).
  - f_equal.
  - intros z yi. destruct yi; cbv beta.
    + refine (eq_trans (gf28Mult_gmul x _) _). f_equal.
      exact (gf28Mult_gmul z z).
    + exact (gf28Mult_gmul z z).
Qed.

Lemma InvSubByte_c (b : Byte) :
  AESAdapted.InvSubByte b = powc (AESAdapted.xformByte' b) (bvNat 8 254).
Proof.
  unfold AESAdapted.InvSubByte, AESAdapted.gf28Inverse.
  refine (eq_trans (gf28Pow_c _ _) _).
  f_equal.
Qed.

(** InvSubByte undoes SubByte' on every byte: proven by evaluating the
    closed Boolean check on all 256 bytes. *)
Lemma byte_inv : forall b : Byte,
  AESAdapted.InvSubByte (AESAdapted.SubByte' b) = b.
Proof.
  intro b. rewrite InvSubByte_c.
  revert b.
  apply (forall_vec_eq 8
    (fun b => powc (AESAdapted.xformByte' (AESAdapted.SubByte' b)) (bvNat 8 254))
    (fun b => b)).
  vm_compute. reflexivity.
Qed.

(** Lift to the 4x4 state: split the state into its 16 bytes, evaluate the
    two maps, and apply byte_inv to each. *)
Theorem sub_bytes_inverts : AES128Recovery.SubBytesInverts.
Proof.
  intro s.
  destruct (AES128StepProofs.vec4 s) as [r0 [r1 [r2 [r3 ->]]]].
  destruct (AES128StepProofs.vec4 r0) as [a0 [a1 [a2 [a3 ->]]]].
  destruct (AES128StepProofs.vec4 r1) as [b0 [b1 [b2 [b3 ->]]]].
  destruct (AES128StepProofs.vec4 r2) as [c0 [c1 [c2 [c3 ->]]]].
  destruct (AES128StepProofs.vec4 r3) as [d0 [d1 [d2 [d3 ->]]]].
  unfold AESAdapted.InvSubBytes, AESAdapted.SubBytes.
  cbv -[AESAdapted.SubByte' AESAdapted.InvSubByte].
  rewrite !byte_inv. reflexivity.
Qed.

(** ------------------------------------------------------------------ *)
(** MixColumns: multiplication by a constant is XOR-linear.               *)
(** ------------------------------------------------------------------ *)

Definition scale (b : bool) (v : Byte) : Byte := Vector.map (andb b) v.

Fixpoint map2' {n} (f : bool -> bool -> bool) (u : Vec n bool)
  : Vec n bool -> Vec n bool :=
  match u in Vector.t _ n return Vec n bool -> Vec n bool with
  | [] => fun _ => []
  | a :: u' => fun v => f a (Vector.hd v) :: map2' f u' (Vector.tl v)
  end.

Definition xb (u v : Byte) : Byte := map2' xorb u v.
Definition zero8 : Byte := [false;false;false;false;false;false;false;false].

(** The byte with only bit i set (bit 0 is the least significant). *)
Definition basisByte (i : nat) : Byte := bvNat 8 (Nat.pow 2 i).

(** Row j of the table for c is gmul c applied to the byte with only the j-th
    bit (most significant first) set. *)
Definition Kvec (c : Byte) : Vec 8 Byte :=
  [gmul c (basisByte 7); gmul c (basisByte 6); gmul c (basisByte 5);
   gmul c (basisByte 4); gmul c (basisByte 3); gmul c (basisByte 2);
   gmul c (basisByte 1); gmul c (basisByte 0)].

(** XOR of the table rows selected by the bits of x. *)
Fixpoint linF {n} (x : Vec n bool) : Vec n Byte -> Byte :=
  match x in Vector.t _ n return Vec n Byte -> Byte with
  | [] => fun _ => zero8
  | b :: x' => fun K => xb (scale b (Vector.hd K)) (linF x' (Vector.tl K))
  end.
Definition lin (K : Vec 8 Byte) (x : Byte) : Byte := linF x K.

(** The seven constants in the MixColumns and InvMixColumns matrices. *)
Definition c1 : Byte := bvNat 8 1.
Definition c2 : Byte := bvNat 8 2.
Definition c3 : Byte := bvNat 8 3.
Definition c9 : Byte := bvNat 8 9.
Definition c11 : Byte := bvNat 8 11.
Definition c13 : Byte := bvNat 8 13.
Definition c14 : Byte := bvNat 8 14.

(** Their tables, computed once. *)
Definition K1 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c1) in exact v).
Definition K2 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c2) in exact v).
Definition K3 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c3) in exact v).
Definition K9 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c9) in exact v).
Definition K11 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c11) in exact v).
Definition K13 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c13) in exact v).
Definition K14 : Vec 8 Byte := ltac:(let v := eval vm_compute in (Kvec c14) in exact v).

(** For each constant, gmul c x equals the table combination: proven for all
    256 bytes x by evaluation. *)
Ltac lin_ok c K :=
  apply (forall_vec_eq 8 (gmul c) (lin K)); vm_compute; reflexivity.
Lemma lin_ok1 : forall x, gmul c1 x = lin K1 x. Proof. lin_ok c1 K1. Qed.
Lemma lin_ok2 : forall x, gmul c2 x = lin K2 x. Proof. lin_ok c2 K2. Qed.
Lemma lin_ok3 : forall x, gmul c3 x = lin K3 x. Proof. lin_ok c3 K3. Qed.
Lemma lin_ok9 : forall x, gmul c9 x = lin K9 x. Proof. lin_ok c9 K9. Qed.
Lemma lin_ok11 : forall x, gmul c11 x = lin K11 x. Proof. lin_ok c11 K11. Qed.
Lemma lin_ok13 : forall x, gmul c13 x = lin K13 x. Proof. lin_ok c13 K13. Qed.
Lemma lin_ok14 : forall x, gmul c14 x = lin K14 x. Proof. lin_ok c14 K14. Qed.

Definition byteEq (u v : Byte) : bool := Vector.eqb bool Bool.eqb u v.
Lemma byteEq_true u v : byteEq u v = true -> u = v.
Proof.
  intro H.
  exact (proj1 (Vector.eqb_eq bool Bool.eqb Bool.eqb_true_iff 8 u v) H).
Qed.

(** gmulL uses the table when the first factor is one of the seven
    constants, and gmul otherwise. It equals gmul everywhere. *)
Definition Kopt (c : Byte) : option (Vec 8 Byte) :=
  if byteEq c c1 then Some K1
  else if byteEq c c2 then Some K2
  else if byteEq c c3 then Some K3
  else if byteEq c c9 then Some K9
  else if byteEq c c11 then Some K11
  else if byteEq c c13 then Some K13
  else if byteEq c c14 then Some K14
  else None.

Definition gmulL (c x : Byte) : Byte :=
  match Kopt c with Some K => lin K x | None => gmul c x end.

Lemma gmulL_gmul c x : gmulL c x = gmul c x.
Proof.
  unfold gmulL, Kopt.
  destruct (byteEq c c1) eqn:E1;
    [apply byteEq_true in E1; subst; rewrite lin_ok1; reflexivity|].
  destruct (byteEq c c2) eqn:E2;
    [apply byteEq_true in E2; subst; rewrite lin_ok2; reflexivity|].
  destruct (byteEq c c3) eqn:E3;
    [apply byteEq_true in E3; subst; rewrite lin_ok3; reflexivity|].
  destruct (byteEq c c9) eqn:E4;
    [apply byteEq_true in E4; subst; rewrite lin_ok9; reflexivity|].
  destruct (byteEq c c11) eqn:E5;
    [apply byteEq_true in E5; subst; rewrite lin_ok11; reflexivity|].
  destruct (byteEq c c13) eqn:E6;
    [apply byteEq_true in E6; subst; rewrite lin_ok13; reflexivity|].
  destruct (byteEq c c14) eqn:E7;
    [apply byteEq_true in E7; subst; rewrite lin_ok14; reflexivity|].
  reflexivity.
Qed.

(** The extracted gf28Mult on a pair equals gmulL on its two components. *)
Definition gL (p : PairType Byte (PairType Byte UnitType)) : Byte :=
  gmulL (SAWCorePrelude.Pair_fst Byte (PairType Byte UnitType) p)
        (SAWCorePrelude.Pair_fst Byte UnitType
           (SAWCorePrelude.Pair_snd Byte (PairType Byte UnitType) p)).

Lemma gf28Mult_gL (p : PairType Byte (PairType Byte UnitType)) :
  AESAdapted.gf28Mult p = gL p.
Proof.
  destruct p as [a [b u]]. destruct u.
  unfold gL. cbn [SAWCorePrelude.Pair_fst SAWCorePrelude.Pair_snd].
  rewrite gmulL_gmul. exact (gf28Mult_gmul a b).
Qed.

(** ------------------------------------------------------------------ *)
(** Swapping gf28Mult for gL inside MixColumns and InvMixColumns.         *)
(** ------------------------------------------------------------------ *)

(** MixColumns and InvMixColumns use gf28Mult only through gf28DotProduct,
    gf28VectorMult and gf28MatrixMult. We abstract gf28Mult out of each, as a
    parameter g; the abstracted versions are the same terms, so the first
    equations below hold by reflexivity. *)
Definition dotG := ltac:(
  let t := eval cbv delta [AESAdapted.gf28DotProduct] in AESAdapted.gf28DotProduct in
  let t' := eval pattern AESAdapted.gf28Mult in t in
  match t' with ?f _ => exact f end).

Definition vecG := ltac:(
  let t := eval cbv delta [AESAdapted.gf28VectorMult] in AESAdapted.gf28VectorMult in
  let t' := eval pattern AESAdapted.gf28DotProduct in t in
  match t' with ?f _ => exact (fun g => f (dotG g)) end).

Definition matG := ltac:(
  let t := eval cbv delta [AESAdapted.gf28MatrixMult] in AESAdapted.gf28MatrixMult in
  let t' := eval pattern AESAdapted.gf28VectorMult in t in
  match t' with ?f _ => exact (fun g => f (vecG g)) end).

Definition MixG := ltac:(
  let t := eval cbv delta [AESAdapted.MixColumns] in AESAdapted.MixColumns in
  let t' := eval pattern AESAdapted.gf28MatrixMult in t in
  match t' with ?f _ => exact (fun g => f (matG g)) end).
Lemma MixG_eq : AESAdapted.MixColumns = MixG AESAdapted.gf28Mult.
Proof. reflexivity. Qed.

Definition IMixG := ltac:(
  let t := eval cbv delta [AESAdapted.InvMixColumns] in AESAdapted.InvMixColumns in
  let t' := eval pattern AESAdapted.gf28MatrixMult in t in
  match t' with ?f _ => exact (fun g => f (matG g)) end).
Lemma IMixG_eq : AESAdapted.InvMixColumns = IMixG AESAdapted.gf28Mult.
Proof. reflexivity. Qed.

(** If g and g' agree on every argument, the abstracted functions agree.
    This avoids function extensionality: the abstracted functions only apply
    g inside seqMap, and seqMap is pointwise. *)
Lemma gen_ext n T (f g : nat -> T) (H : forall i, f i = g i) :
  SAWCoreVectorsAsRocqVectors.gen n T f = SAWCoreVectorsAsRocqVectors.gen n T g.
Proof.
  revert f g H. induction n as [|n IH]; intros f g H; [reflexivity|].
  simpl. rewrite (H 0). f_equal. apply IH. intro i. apply H.
Qed.

Lemma map_ext a b {Ia : Inhabited a} (f f' : a -> b)
    (H : forall x, f x = f' x) n (v : Vec n a) :
  SAWCorePrelude.map a b f n v = SAWCorePrelude.map a b f' n v.
Proof. unfold SAWCorePrelude.map. apply gen_ext. intro i. apply H. Qed.

Lemma seqMap_ext a {Ia : Inhabited a} b (f f' : a -> b)
    (H : forall x, f x = f' x) k v :
  CryptolPrimitivesForSAWCore.seqMap a b (CryptolPrimitivesForSAWCore.TCNum k) f v
  = CryptolPrimitivesForSAWCore.seqMap a b (CryptolPrimitivesForSAWCore.TCNum k) f' v.
Proof. apply map_ext. exact H. Qed.

Lemma dotG_ext g g' (H : forall p, g p = g' p) k P p :
  dotG g (CryptolPrimitivesForSAWCore.TCNum k) P p
  = dotG g' (CryptolPrimitivesForSAWCore.TCNum k) P p.
Proof.
  unfold dotG. cbv beta. f_equal.
  apply seqMap_ext. intro x. unfold SAWCorePrelude.uncurry. apply H.
Qed.

Lemma vecG_ext g g' (H : forall p, g p = g' p) n m P p :
  vecG g (CryptolPrimitivesForSAWCore.TCNum n) (CryptolPrimitivesForSAWCore.TCNum m) P p
  = vecG g' (CryptolPrimitivesForSAWCore.TCNum n) (CryptolPrimitivesForSAWCore.TCNum m) P p.
Proof.
  unfold vecG. cbv beta.
  apply seqMap_ext. intro x. apply dotG_ext. exact H.
Qed.

Lemma matG_ext g g' (H : forall p, g p = g' p) n m k P p :
  matG g (CryptolPrimitivesForSAWCore.TCNum n) (CryptolPrimitivesForSAWCore.TCNum m)
    (CryptolPrimitivesForSAWCore.TCNum k) P p
  = matG g' (CryptolPrimitivesForSAWCore.TCNum n) (CryptolPrimitivesForSAWCore.TCNum m)
    (CryptolPrimitivesForSAWCore.TCNum k) P p.
Proof.
  unfold matG. cbv beta.
  apply seqMap_ext. intro x. apply vecG_ext. exact H.
Qed.

Lemma Mix_L s : AESAdapted.MixColumns s = MixG gL s.
Proof.
  rewrite MixG_eq. unfold MixG at 1. cbv beta. unfold MixG. cbv beta.
  apply matG_ext. exact gf28Mult_gL.
Qed.

Lemma IMix_L s : AESAdapted.InvMixColumns s = IMixG gL s.
Proof.
  rewrite IMixG_eq. unfold IMixG at 1. cbv beta. unfold IMixG. cbv beta.
  apply matG_ext. exact gf28Mult_gL.
Qed.

(** ------------------------------------------------------------------ *)
(** InvMixColumns undoes MixColumns.                                      *)
(** ------------------------------------------------------------------ *)

Lemma cons_eq A n (x y : A) (u v : Vector.t A n) :
  x = y -> u = v -> Vector.cons A x n u = Vector.cons A y n v.
Proof. intros; subst; reflexivity. Qed.

(** Split the state into its 128 bits, evaluate both matrix products into
    XOR and AND expressions over those bits, split the goal into one
    equation per output bit, and let btauto decide each. *)
Theorem mix_columns_inverts : AES128Recovery.MixColumnsInverts.
Proof.
  intro s.
  rewrite Mix_L, IMix_L.
  destruct (AES128StepProofs.vec4 s) as [r0 [r1 [r2 [r3 ->]]]].
  destruct (AES128StepProofs.vec4 r0) as [a0 [a1 [a2 [a3 ->]]]].
  destruct (AES128StepProofs.vec4 r1) as [b0 [b1 [b2 [b3 ->]]]].
  destruct (AES128StepProofs.vec4 r2) as [c0 [c1 [c2 [c3 ->]]]].
  destruct (AES128StepProofs.vec4 r3) as [d0 [d1 [d2 [d3 ->]]]].
  AES128StepProofs.expand_all.
  cbv -[xorb gmul].
  repeat (apply cons_eq).
  all: first [reflexivity | btauto].
Qed.

(** ------------------------------------------------------------------ *)
(** AES-128 block recovery.                                               *)
(** ------------------------------------------------------------------ *)

Theorem aes128_block_recovery : AES128Proof.AESBlockRecovery.
Proof.
  exact (AES128StepProofs.aes_block_recovery_from_sub_mix
           sub_bytes_inverts mix_columns_inverts).
Qed.

(** AES-128 in CBC mode recovers the plaintext, for any number of blocks,
    any key and any IV. This is aes128_cbc_decrypts with block recovery
    discharged, with no assumptions left. *)
Definition aes128_cbc_decrypts_final :=
  AES128StepProofs.aes128_cbc_decrypts_from_sub_mix
    sub_bytes_inverts mix_columns_inverts.

Print Assumptions sub_bytes_inverts.
Print Assumptions mix_columns_inverts.
Print Assumptions aes128_block_recovery.
Print Assumptions aes128_cbc_decrypts_final.
