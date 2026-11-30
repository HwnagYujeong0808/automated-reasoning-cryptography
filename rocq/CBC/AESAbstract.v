(** Abstract block recovery for an AES-shaped cipher.

    This file does not mention the extracted Cryptol. It proves, for an
    arbitrary state type and arbitrary round keys, that decryption undoes
    encryption, assuming each step has the expected inverse:

      SubBytes, ShiftRows, MixColumns   invert (InvSubBytes, InvShiftRows,
                                        InvMixColumns)
      AddRoundKey                       is its own inverse (XOR twice)

    The key schedule never enters the argument, as in the NSA Foundation
    AES proofs. The encryption and decryption below have the same shape as
    aesEncrypt and aesDecrypt in examples/AESAdapted.cry:

      encrypt = AddRoundKey k0, then Round k1 .. Round k(n-1), then
                FinalRound kn
      decrypt = AddRoundKey kn, then InvRound k(n-1) .. InvRound k1, then
                FinalInvRound k0

    where InvRound groups the steps as (InvShiftRows, InvSubBytes,
    AddRoundKey, InvMixColumns), which differs from the reverse of Round.
    The proof regroups them inside the induction. *)

From Stdlib Require Import List.
Import ListNotations.

(** The six AES steps and AddRoundKey on an abstract state type, together
    with the facts that each step is inverted by its inverse. *)
Record Steps (S : Type) := {
  st_sub    : S -> S;
  st_isub   : S -> S;
  st_shift  : S -> S;
  st_ishift : S -> S;
  st_mix    : S -> S;
  st_imix   : S -> S;
  st_ark    : S -> S -> S;   (* st_ark key state *)
  st_sub_inv   : forall s, st_isub (st_sub s) = s;
  st_shift_inv : forall s, st_ishift (st_shift s) = s;
  st_mix_inv   : forall s, st_imix (st_mix s) = s;
  st_ark_inv   : forall k s, st_ark k (st_ark k s) = s
}.

Section AESAbstract.
  Variable S : Type.
  Variable st : Steps S.

  Definition round (rk s : S) : S :=
    st_ark S st rk (st_mix S st (st_shift S st (st_sub S st s))).
  Definition final_round (rk s : S) : S :=
    st_ark S st rk (st_shift S st (st_sub S st s)).
  Definition inv_round (rk s : S) : S :=
    st_imix S st (st_ark S st rk (st_isub S st (st_ishift S st s))).
  Definition final_inv_round (rk s : S) : S :=
    st_ark S st rk (st_isub S st (st_ishift S st s)).

  (** Same shape as aesEncrypt / aesDecrypt: the middle keys are a list,
      decryption walks them in reverse. *)
  Definition encrypt (kinit : S) (ks : list S) (kfin : S) (m : S) : S :=
    final_round kfin
      (fold_left (fun s rk => round rk s) ks (st_ark S st kinit m)).

  Definition decrypt (kinit : S) (ks : list S) (kfin : S) (c : S) : S :=
    final_inv_round kinit
      (fold_left (fun s rk => inv_round rk s) (rev ks) (st_ark S st kfin c)).

  Definition V (s : S) : S := st_shift S st (st_sub S st s).
  Definition U (s : S) : S := st_isub S st (st_ishift S st s).

  Lemma U_V : forall s, U (V s) = s.
  Proof.
    intro s. unfold U, V.
    rewrite (st_shift_inv S st), (st_sub_inv S st). reflexivity.
  Qed.

  (** One decryption round undoes one encryption round, seen through V. *)
  Lemma inv_round_V_round : forall rk s,
      inv_round rk (V (round rk s)) = V s.
  Proof.
    intros rk s. unfold inv_round.
    change (st_isub S st (st_ishift S st (V (round rk s)))) with (U (V (round rk s))).
    rewrite U_V. unfold round.
    rewrite (st_ark_inv S st), (st_mix_inv S st). reflexivity.
  Qed.

  Lemma rounds_inverts : forall ks s,
      fold_left (fun s rk => inv_round rk s) (rev ks)
        (V (fold_left (fun s rk => round rk s) ks s)) = V s.
  Proof.
    intro ks. induction ks as [|rk ks IH] using rev_ind; intro s.
    - reflexivity.
    - rewrite fold_left_app, rev_app_distr. simpl.
      rewrite inv_round_V_round. apply IH.
  Qed.

  (** Block recovery: decrypting an encrypted block gives the block back,
      for any round keys. *)
  Theorem block_recovery : forall kinit ks kfin m,
      decrypt kinit ks kfin (encrypt kinit ks kfin m) = m.
  Proof.
    intros kinit ks kfin m.
    unfold decrypt, encrypt, final_round, final_inv_round.
    rewrite (st_ark_inv S st).
    change (st_shift S st (st_sub S st ?x)) with (V x).
    rewrite rounds_inverts.
    change (st_isub S st (st_ishift S st (V (st_ark S st kinit m))))
      with (U (V (st_ark S st kinit m))).
    rewrite U_V. apply (st_ark_inv S st).
  Qed.
End AESAbstract.
Print Assumptions block_recovery.
