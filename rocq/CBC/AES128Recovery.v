(** AES-128 block recovery, reduced to named facts about the extracted AES.

    AESBlockRecovery (AES128Proof.v) says decrypting an encrypted block gives
    the block back. Here it is proved from smaller statements about the
    extracted functions in AESAdapted.v. The abstract argument lives in
    AESAbstract.v and does not mention the extracted code.

    Each hypothesis below is a statement still to be proved. They are listed
    in the order we plan to discharge them. None is proved yet; this file
    only checks that the pieces fit together. *)

#[local] Set Warnings "-stdlib-vector".
From Stdlib Require Import Vectors.Vector.

From CryptolToRocq Require Import SAWCoreScaffolding.
From CryptolToRocq Require Import SAWCoreVectorsAsRocqVectors.
From CryptolToRocq Require Import SAWCorePrelude.
From CryptolToRocq Require Import CryptolPrimitivesForSAWCore.

From CBC Require AESAbstract.
From CBC Require AESAdapted.
From CBC Require AES128Proof.

Local Notation Word := (Vec 128 bool).
Local Notation St := (Vec 4 (Vec 4 (Vec 8 bool))).

(** AddRoundKey as a curried function of (key, state). *)
Definition aes_ark (k s : St) : St :=
  AESAdapted.AddRoundKey
    (PairValue St (PairType St UnitType) k (PairValue St UnitType s Unit)).

(** Step lemmas: each AES step is undone by its inverse. *)
Definition AddRoundKeyInvolution : Prop :=
  forall k s : St, aes_ark k (aes_ark k s) = s.
Definition SubBytesInverts : Prop :=
  forall s : St, AESAdapted.InvSubBytes (AESAdapted.SubBytes s) = s.
Definition ShiftRowsInverts : Prop :=
  forall s : St, AESAdapted.InvShiftRows (AESAdapted.ShiftRows s) = s.
Definition MixColumnsInverts : Prop :=
  forall s : St, AESAdapted.InvMixColumns (AESAdapted.MixColumns s) = s.

(** Reshaping lemmas: the message to state conversions undo each other. *)
Definition StateToMsgInverts : Prop :=
  forall m : Word, AESAdapted.stateToMsg (AESAdapted.msgToState m) = m.
Definition MsgToStateInverts : Prop :=
  forall s : St, AESAdapted.msgToState (AESAdapted.stateToMsg s) = s.

(** The three parts of the key schedule. *)
Definition k_init (k : Word) : St :=
  SAWCorePrelude.Pair_fst St (PairType (Vec 9 St) (PairType St UnitType))
    (AESAdapted.ExpandKey k).
Definition k_mid (k : Word) : Vec 9 St :=
  SAWCorePrelude.Pair_fst (Vec 9 St) (PairType St UnitType)
    (SAWCorePrelude.Pair_snd St (PairType (Vec 9 St) (PairType St UnitType))
       (AESAdapted.ExpandKey k)).
Definition k_fin (k : Word) : St :=
  SAWCorePrelude.Pair_fst St UnitType
    (SAWCorePrelude.Pair_snd (Vec 9 St) (PairType St UnitType)
       (SAWCorePrelude.Pair_snd St (PairType (Vec 9 St) (PairType St UnitType))
          (AESAdapted.ExpandKey k))).

(** The abstract steps, built from the extracted functions and the step
    lemmas. *)
Definition aes_steps
    (Hsub : SubBytesInverts) (Hshift : ShiftRowsInverts)
    (Hmix : MixColumnsInverts) (Hark : AddRoundKeyInvolution)
  : AESAbstract.Steps St :=
  {| AESAbstract.st_sub := AESAdapted.SubBytes;
     AESAbstract.st_isub := AESAdapted.InvSubBytes;
     AESAbstract.st_shift := AESAdapted.ShiftRows;
     AESAbstract.st_ishift := AESAdapted.InvShiftRows;
     AESAbstract.st_mix := AESAdapted.MixColumns;
     AESAbstract.st_imix := AESAdapted.InvMixColumns;
     AESAbstract.st_ark := aes_ark;
     AESAbstract.st_sub_inv := Hsub;
     AESAbstract.st_shift_inv := Hshift;
     AESAbstract.st_mix_inv := Hmix;
     AESAbstract.st_ark_inv := Hark |}.

(** Link lemmas: the extracted aesEncrypt and aesDecrypt (which use scanl and
    take the last element) equal the abstract encrypt and decrypt (which use
    fold_left over a list of round keys). *)
Definition EncryptLink (steps : AESAbstract.Steps St) : Prop :=
  forall b k : Word,
    AESAdapted.aesEncrypt
      (PairValue Word (PairType Word UnitType) b (PairValue Word UnitType k Unit))
    = AESAdapted.stateToMsg
        (AESAbstract.encrypt St steps (k_init k)
           (Vector.to_list (k_mid k)) (k_fin k) (AESAdapted.msgToState b)).

Definition DecryptLink (steps : AESAbstract.Steps St) : Prop :=
  forall c k : Word,
    AESAdapted.aesDecrypt
      (PairValue Word (PairType Word UnitType) c (PairValue Word UnitType k Unit))
    = AESAdapted.stateToMsg
        (AESAbstract.decrypt St steps (k_init k)
           (Vector.to_list (k_mid k)) (k_fin k) (AESAdapted.msgToState c)).

(** AES-128 block recovery from the facts above. *)
Theorem aes_block_recovery_from_steps
    (Hsub : SubBytesInverts) (Hshift : ShiftRowsInverts)
    (Hmix : MixColumnsInverts) (Hark : AddRoundKeyInvolution)
    (Hm1 : StateToMsgInverts) (Hm2 : MsgToStateInverts)
    (Henc : EncryptLink (aes_steps Hsub Hshift Hmix Hark))
    (Hdec : DecryptLink (aes_steps Hsub Hshift Hmix Hark))
  : AES128Proof.AESBlockRecovery.
Proof.
  intros k b.
  change (AESAdapted.aesDecrypt
            (PairValue Word (PairType Word UnitType)
               (AESAdapted.aesEncrypt
                  (PairValue Word (PairType Word UnitType) b
                     (PairValue Word UnitType k Unit)))
               (PairValue Word UnitType k Unit)) = b).
  rewrite (Henc b k).
  rewrite (Hdec _ k).
  rewrite Hm2.
  rewrite AESAbstract.block_recovery.
  apply Hm1.
Qed.
