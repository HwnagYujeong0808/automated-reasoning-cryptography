(** Proofs of the step lemmas stated in AES128Recovery.v.

    Each lemma here discharges one of the hypotheses of
    AES128Recovery.aes_block_recovery_from_steps. Lemmas not proved yet are
    listed at the end of this file. *)

#[local] Set Warnings "-stdlib-vector".
From Stdlib Require Import Vectors.Vector.

From CryptolToRocq Require Import SAWCoreScaffolding.
From CryptolToRocq Require Import SAWCoreVectorsAsRocqVectors.
From CryptolToRocq Require Import SAWCorePrelude.
From CryptolToRocq Require Import CryptolPrimitivesForSAWCore.
From CryptolToRocq Require SAWCoreBitvectors.
From CryptolToRocq Require SAWCorePrelude_proofs.
From CryptolToRocq Require SAWCorePreludeExtra.
From Stdlib Require List.
From Stdlib Require Import Lia.

From CBC Require AESAdapted.
From CBC Require AES128Recovery.
From CBC Require AES128Proof.
From CBC Require Import Wrapper.

Import VectorNotations.

Local Notation St := (Vec 4 (Vec 4 (Vec 8 bool))).

(** ------------------------------------------------------------------ *)
(** AddRoundKey is its own inverse.                                       *)
(** ------------------------------------------------------------------ *)

(** zipWith over vectors, with a constructor on each side. *)
Lemma zipWith_cons a b c `{Inhabited a} `{Inhabited b} (f : a -> b -> c)
    n x xs y ys :
  SAWCorePrelude.zipWith a b c f (S n) (Vector.cons a x n xs) (Vector.cons b y n ys)
  = Vector.cons c (f x y) n (SAWCorePrelude.zipWith a b c f n xs ys).
Proof.
  unfold SAWCorePrelude.zipWith. cbn [SAWCoreVectorsAsRocqVectors.gen].
  f_equal.
Qed.

(** If f x (f x y) = y for all x y, so does zipWith f. *)
Lemma zipWith_cancel a `{Inhabited a} (f : a -> a -> a)
    (Hf : forall x y, f x (f x y) = y) n :
  forall v w : Vec n a,
    SAWCorePrelude.zipWith a a a f n v (SAWCorePrelude.zipWith a a a f n v w) = w.
Proof.
  induction n as [|n IH]; intros v w.
  - rewrite (Vec_0_nil _ w). reflexivity.
  - destruct (Vec_S_cons _ _ v) as [x [xs ->]].
    destruct (Vec_S_cons _ _ w) as [y [ys ->]].
    rewrite !zipWith_cons, Hf, IH. reflexivity.
Qed.

(** The same for Cryptol's xor on a vector of elements. *)
Lemma ecXor_vec_cancel n a `{Inhabited a}
    (pa : CryptolPrimitivesForSAWCore.PLogic a)
    (Hxor : forall x y,
       CryptolPrimitivesForSAWCore.ecXor a pa x
         (CryptolPrimitivesForSAWCore.ecXor a pa x y) = y)
    (v w : Vec n a) :
  CryptolPrimitivesForSAWCore.ecXor (Vec n a)
    (CryptolPrimitivesForSAWCore.PLogicVec n a pa) v
    (CryptolPrimitivesForSAWCore.ecXor (Vec n a)
       (CryptolPrimitivesForSAWCore.PLogicVec n a pa) v w) = w.
Proof.
  unfold CryptolPrimitivesForSAWCore.ecXor, CryptolPrimitivesForSAWCore.PLogicVec.
  simpl. apply zipWith_cancel. exact Hxor.
Qed.

(** And for xor on bitvectors. *)
Lemma ecXor_word_cancel w (a b : Vec w bool) :
  CryptolPrimitivesForSAWCore.ecXor (Vec w bool)
    (CryptolPrimitivesForSAWCore.PLogicWord w) a
    (CryptolPrimitivesForSAWCore.ecXor (Vec w bool)
       (CryptolPrimitivesForSAWCore.PLogicWord w) a b) = b.
Proof.
  change (SAWCorePrelude.bvXor w a (SAWCorePrelude.bvXor w a b) = b).
  rewrite SAWCoreBitvectors.bvXor_assoc, SAWCoreBitvectors.bvXor_same,
    SAWCoreBitvectors.bvXor_comm.
  apply SAWCoreBitvectors.bvXor_zero.
Qed.

Theorem add_round_key_involution : AES128Recovery.AddRoundKeyInvolution.
Proof.
  intros k s. unfold AES128Recovery.aes_ark.
  change (CryptolPrimitivesForSAWCore.ecXor St
     (CryptolPrimitivesForSAWCore.PLogicVec 4 (Vec 4 (Vec 8 bool))
       (CryptolPrimitivesForSAWCore.PLogicVec 4 (Vec 8 bool)
          (CryptolPrimitivesForSAWCore.PLogicWord 8))) k
     (CryptolPrimitivesForSAWCore.ecXor St
       (CryptolPrimitivesForSAWCore.PLogicVec 4 (Vec 4 (Vec 8 bool))
         (CryptolPrimitivesForSAWCore.PLogicVec 4 (Vec 8 bool)
            (CryptolPrimitivesForSAWCore.PLogicWord 8))) k s) = s).
  apply ecXor_vec_cancel. intros x y.
  apply ecXor_vec_cancel. intros x' y'.
  apply ecXor_word_cancel.
Qed.

(** ------------------------------------------------------------------ *)
(** ShiftRows is inverted by InvShiftRows.                                *)
(** ------------------------------------------------------------------ *)

(** A vector of length 4 is four elements. *)
Lemma vec4 {A} (v : Vec 4 A) : exists a b c d, v = [a; b; c; d].
Proof.
  destruct (Vec_S_cons _ _ v) as [a [v1 ->]].
  destruct (Vec_S_cons _ _ v1) as [b [v2 ->]].
  destruct (Vec_S_cons _ _ v2) as [c [v3 ->]].
  destruct (Vec_S_cons _ _ v3) as [d [v4 ->]].
  rewrite (Vec_0_nil _ v4). eauto 8.
Qed.

(** Split the state into its 16 bytes, then evaluate: rotating each row one
    way and then the other gives the row back. *)
Theorem shift_rows_inverts : AES128Recovery.ShiftRowsInverts.
Proof.
  intro s.
  destruct (vec4 s) as [r0 [r1 [r2 [r3 ->]]]].
  destruct (vec4 r0) as [a0 [a1 [a2 [a3 ->]]]].
  destruct (vec4 r1) as [b0 [b1 [b2 [b3 ->]]]].
  destruct (vec4 r2) as [c0 [c1 [c2 [c3 ->]]]].
  destruct (vec4 r3) as [d0 [d1 [d2 [d3 ->]]]].
  vm_compute. reflexivity.
Qed.

(** ------------------------------------------------------------------ *)
(** Message and state conversions undo each other.                        *)
(** ------------------------------------------------------------------ *)

(** Split every vector in the context into its elements, down to single
    bits, so that evaluation can see the whole structure. *)
Ltac expand_all :=
  repeat match goal with
  | v : Vec (S ?k) _ |- _ =>
      destruct (Vec_S_cons k _ v) as [? [? ->]]
  | v : Vec 0 _ |- _ =>
      rewrite (Vec_0_nil _ v); clear v
  end.

(** With the 128 message bits (or the 16 state bytes, each split into bits)
    as separate variables, the split, join and transpose in msgToState and
    stateToMsg evaluate away. *)
Theorem state_to_msg_inverts : AES128Recovery.StateToMsgInverts.
Proof.
  intro m. expand_all. vm_compute. reflexivity.
Qed.

Theorem msg_to_state_inverts : AES128Recovery.MsgToStateInverts.
Proof.
  intro s. expand_all. vm_compute. reflexivity.
Qed.

(** ------------------------------------------------------------------ *)
(** The extracted aesEncrypt and aesDecrypt equal the abstract ones.      *)
(** ------------------------------------------------------------------ *)

(** The round functions in the form scanl expects: (state, round key). *)
Definition aes_round (s rk : St) : St :=
  AESAdapted.AESRound
    (PairValue St (PairType St UnitType) rk (PairValue St UnitType s Unit)).
Definition aes_inv_round (s rk : St) : St :=
  AESAdapted.AESInvRound
    (PairValue St (PairType St UnitType) rk (PairValue St UnitType s Unit)).
Definition aes_final_round (k s : St) : St :=
  AESAdapted.AESFinalRound
    (PairValue St (PairType St UnitType) k (PairValue St UnitType s Unit)).
Definition aes_final_inv_round (k s : St) : St :=
  AESAdapted.AESFinalInvRound
    (PairValue St (PairType St UnitType) k (PairValue St UnitType s Unit)).

(** The last element of scanl is the fold_left. *)
Lemma sawAt_cons_S A `{Inhabited A} n h (t : Vec n A) i :
  SAWCorePrelude.sawAt (S n) A (Vector.cons A h n t) (S i)
  = SAWCorePrelude.sawAt n A t i.
Proof. reflexivity. Qed.

Lemma last_scanl A `{Inhabited A} (f : A -> A -> A) n :
  forall (ks : Vec n A) z,
  SAWCorePrelude.sawAt (S n) A (SAWCoreVectorsAsRocqVectors.scanl A A n f z ks) n
  = List.fold_left f (Vector.to_list ks) z.
Proof.
  induction n as [|n IH]; intros ks z.
  - rewrite (Vec_0_nil _ ks). reflexivity.
  - destruct (Vec_S_cons _ _ ks) as [h [t ->]].
    simpl SAWCoreVectorsAsRocqVectors.scanl.
    rewrite sawAt_cons_S. rewrite IH. reflexivity.
Qed.

Lemma sawAt_reverse_0 A `{Inhabited A} n (v : Vec (S n) A) :
  SAWCorePrelude.sawAt (S n) A (SAWCorePrelude.reverse (S n) A v) 0
  = SAWCorePrelude.sawAt (S n) A v n.
Proof.
  transitivity (SAWCorePrelude.sawAt (S n) A v
    (SAWCoreScaffolding.subNat (SAWCoreScaffolding.subNat (S n) 1) 0)).
  - reflexivity.
  - f_equal.
Qed.

(** Cryptol's "last element of a scanl" is the fold_left over the list. *)
Lemma atBack_scanl A `{Inhabited A} (f : A -> A -> A) n (ks : Vec n A) z :
  CryptolPrimitivesForSAWCore.ecAtBack
    (CryptolPrimitivesForSAWCore.TCNum (S n)) A Integer
    (CryptolPrimitivesForSAWCore.PFin_TCNum (S n))
    CryptolPrimitivesForSAWCore.PIntegralInteger
    (CryptolPrimitivesForSAWCore.ecScanl
       (CryptolPrimitivesForSAWCore.TCNum n) A A f z ks)
    (CryptolPrimitivesForSAWCore.ecNumber
       (CryptolPrimitivesForSAWCore.TCNum 0) Integer
       CryptolPrimitivesForSAWCore.PLiteralInteger)
  = List.fold_left f (Vector.to_list ks) z.
Proof.
  unfold CryptolPrimitivesForSAWCore.ecAtBack, CryptolPrimitivesForSAWCore.ecAt.
  simpl.
  transitivity (SAWCorePrelude.sawAt (S n) A
    (SAWCorePrelude.reverse (S n) A
       (SAWCoreVectorsAsRocqVectors.scanl A A n f z ks)) 0).
  - reflexivity.
  - rewrite sawAt_reverse_0. apply last_scanl.
Qed.

(** Reversing a key vector is reversing its list. *)
Lemma to_list_length A n (v : Vec n A) : List.length (Vector.to_list v) = n.
Proof.
  induction v as [|h n v IH]; simpl; auto.
Qed.

Lemma to_list_nth A `{Inhabited A} n (v : Vec n A) d i :
  i < n -> List.nth i (Vector.to_list v) d = SAWCorePrelude.sawAt n A v i.
Proof.
  revert i. induction v as [|h n v IH]; intros i Hi.
  - lia.
  - destruct i as [|i]; simpl.
    + reflexivity.
    + rewrite IH by lia. reflexivity.
Qed.

Lemma gen_nth A `{Inhabited A} n (f : nat -> A) d i :
  i < n ->
  List.nth i (Vector.to_list (SAWCoreVectorsAsRocqVectors.gen n A f)) d = f i.
Proof.
  revert f i. induction n as [|n IH]; intros f i Hi.
  - lia.
  - destruct i as [|i]; simpl.
    + reflexivity.
    + apply (IH (fun k => f (S k)) i). lia.
Qed.

Lemma len_snoc {A} (l : list A) x :
  List.length (List.app l (List.cons x List.nil)) = S (List.length l).
Proof. induction l; simpl; auto. Qed.

Lemma rev_len {A} (l : list A) : List.length (List.rev l) = List.length l.
Proof.
  induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite len_snoc, IH. reflexivity.
Qed.

Lemma to_list_reverse A `{Inhabited A} n (v : Vec n A) :
  Vector.to_list (SAWCorePrelude.reverse n A v) = List.rev (Vector.to_list v).
Proof.
  apply (List.nth_ext _ _ inhabitant inhabitant).
  - rewrite rev_len, !to_list_length. reflexivity.
  - intros i Hi. rewrite to_list_length in Hi.
    unfold SAWCorePrelude.reverse.
    rewrite (gen_nth A n _ inhabitant i Hi).
    assert (Hi2 : i < List.length (Vector.to_list v))
      by (rewrite to_list_length; exact Hi).
    rewrite (List.rev_nth (Vector.to_list v) inhabitant Hi2).
    rewrite to_list_length.
    rewrite (to_list_nth A n v inhabitant (n - S i)) by lia.
    f_equal. rewrite !SAWCorePreludeExtra.subNat_sub. lia.
Qed.

Local Notation Word := (Vec 128 bool).

Theorem encrypt_link
    (Hsub : AES128Recovery.SubBytesInverts)
    (Hshift : AES128Recovery.ShiftRowsInverts)
    (Hmix : AES128Recovery.MixColumnsInverts)
    (Hark : AES128Recovery.AddRoundKeyInvolution) :
  AES128Recovery.EncryptLink (AES128Recovery.aes_steps Hsub Hshift Hmix Hark).
Proof.
  intros b k.
  transitivity
    (AESAdapted.stateToMsg
       (aes_final_round (AES128Recovery.k_fin k)
          (CryptolPrimitivesForSAWCore.ecAtBack
             (CryptolPrimitivesForSAWCore.TCNum 10) St Integer
             (CryptolPrimitivesForSAWCore.PFin_TCNum 10)
             CryptolPrimitivesForSAWCore.PIntegralInteger
             (CryptolPrimitivesForSAWCore.ecScanl
                (CryptolPrimitivesForSAWCore.TCNum 9) St St aes_round
                (AES128Recovery.aes_ark (AES128Recovery.k_init k)
                   (AESAdapted.msgToState b))
                (AES128Recovery.k_mid k))
             (CryptolPrimitivesForSAWCore.ecNumber
                (CryptolPrimitivesForSAWCore.TCNum 0) Integer
                CryptolPrimitivesForSAWCore.PLiteralInteger)))).
  - reflexivity.
  - rewrite atBack_scanl. reflexivity.
Qed.

Theorem decrypt_link
    (Hsub : AES128Recovery.SubBytesInverts)
    (Hshift : AES128Recovery.ShiftRowsInverts)
    (Hmix : AES128Recovery.MixColumnsInverts)
    (Hark : AES128Recovery.AddRoundKeyInvolution) :
  AES128Recovery.DecryptLink (AES128Recovery.aes_steps Hsub Hshift Hmix Hark).
Proof.
  intros c k.
  transitivity
    (AESAdapted.stateToMsg
       (aes_final_inv_round (AES128Recovery.k_init k)
          (CryptolPrimitivesForSAWCore.ecAtBack
             (CryptolPrimitivesForSAWCore.TCNum 10) St Integer
             (CryptolPrimitivesForSAWCore.PFin_TCNum 10)
             CryptolPrimitivesForSAWCore.PIntegralInteger
             (CryptolPrimitivesForSAWCore.ecScanl
                (CryptolPrimitivesForSAWCore.TCNum 9) St St aes_inv_round
                (AES128Recovery.aes_ark (AES128Recovery.k_fin k)
                   (AESAdapted.msgToState c))
                (SAWCorePrelude.reverse 9 St (AES128Recovery.k_mid k)))
             (CryptolPrimitivesForSAWCore.ecNumber
                (CryptolPrimitivesForSAWCore.TCNum 0) Integer
                CryptolPrimitivesForSAWCore.PLiteralInteger)))).
  - reflexivity.
  - rewrite atBack_scanl, to_list_reverse. reflexivity.
Qed.

(** ------------------------------------------------------------------ *)
(** AES-128 block recovery, and CBC, from the two remaining lemmas.       *)
(** ------------------------------------------------------------------ *)

Theorem aes_block_recovery_from_sub_mix
    (Hsub : AES128Recovery.SubBytesInverts)
    (Hmix : AES128Recovery.MixColumnsInverts) :
  AES128Proof.AESBlockRecovery.
Proof.
  exact (AES128Recovery.aes_block_recovery_from_steps
           Hsub shift_rows_inverts Hmix add_round_key_involution
           state_to_msg_inverts msg_to_state_inverts
           (encrypt_link Hsub shift_rows_inverts Hmix add_round_key_involution)
           (decrypt_link Hsub shift_rows_inverts Hmix add_round_key_involution)).
Qed.

Theorem aes128_cbc_decrypts_from_sub_mix
    (Hsub : AES128Recovery.SubBytesInverts)
    (Hmix : AES128Recovery.MixColumnsInverts)
    (m : nat) (k iv : Word) (pt : Vec m Word) :
  decrypt Word Word (CryptolPrimitivesForSAWCore.TCNum m)
    (CryptolPrimitivesForSAWCore.PLogicWord 128)
    (CryptolPrimitivesForSAWCore.PLogicWord 128) AES128Proof.aesParams k iv
    (encrypt Word Word (CryptolPrimitivesForSAWCore.TCNum m)
       (CryptolPrimitivesForSAWCore.PLogicWord 128)
       (CryptolPrimitivesForSAWCore.PLogicWord 128) AES128Proof.aesParams k iv pt)
  = pt.
Proof.
  exact (AES128Proof.aes128_cbc_decrypts
           (aes_block_recovery_from_sub_mix Hsub Hmix) m k iv pt).
Qed.

(** ------------------------------------------------------------------ *)
(** Not proved yet: SubBytesInverts and MixColumnsInverts.               *)
(** ------------------------------------------------------------------ *)

Print Assumptions add_round_key_involution.
Print Assumptions shift_rows_inverts.
Print Assumptions state_to_msg_inverts.
Print Assumptions msg_to_state_inverts.
Print Assumptions encrypt_link.
Print Assumptions decrypt_link.
Print Assumptions aes128_cbc_decrypts_from_sub_mix.
