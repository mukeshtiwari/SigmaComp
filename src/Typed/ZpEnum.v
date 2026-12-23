From Stdlib Require Import Utf8 ZArith List Lia FinFun Znumtheory.
From Utility Require Import Zpstar.
Import Zpfield.

Import ListNotations.

(*
  An enumeration of the prime field Zp.

  The typed interpretation (CompTyped.interp) and every bound of
  Knowledge.v take a list lf of field elements with NoDup lf and
  ∀ y, In y lf.  For Zp p this file provides one.

  Proved: zp_enum_full, zp_enum_nodup, zp_enum_length (the list has
  exactly p elements), zp_enum_nonempty, zp_enum_ge2.

  The list is a term, not something to compute: at a 255-bit prime
  only its length is ever used.
*)
Section ZpEnum.

  Context {p : Z} {Hp : prime p}.

  Lemma p_pos : (0 < p)%Z.
  Proof.
    destruct Hp as [ha _]; lia.
  Qed.

  Definition zp_of (n : nat) : @Zp p :=
    mk_zp (Z.of_nat n mod p)
      (Z.mod_mod (Z.of_nat n) p ltac:(pose proof p_pos; lia)).

  Definition zp_enum : list (@Zp p) :=
    map zp_of (seq 0 (Z.to_nat p)).

  Lemma zp_enum_length : length zp_enum = Z.to_nat p.
  Proof.
    unfold zp_enum; rewrite length_map, length_seq; reflexivity.
  Qed.

  Lemma zp_enum_full : ∀ y : @Zp p, In y zp_enum.
  Proof.
    intros (u & hu).
    pose proof p_pos as hp.
    pose proof (Z.mod_pos_bound u p hp) as hb.
    rewrite hu in hb.
    eapply in_map_iff.
    exists (Z.to_nat u); split.
    +
      unfold zp_of.
      eapply construct_zp.
      rewrite Z2Nat.id; [exact hu | lia].
    +
      eapply in_seq; lia.
  Qed.

  Lemma zp_enum_nodup : NoDup zp_enum.
  Proof.
    pose proof p_pos as hp.
    eapply Injective_map_NoDup_in; [| eapply seq_NoDup].
    intros a b ha hb hc.
    eapply in_seq in ha, hb.
    eapply (f_equal v) in hc; cbn in hc.
    rewrite !Z.mod_small in hc; lia.
  Qed.

  Lemma zp_enum_nonempty : zp_enum <> [].
  Proof.
    intro ha.
    pose proof zp_enum_length as hb.
    rewrite ha in hb; cbn in hb.
    pose proof p_pos; lia.
  Qed.

  Lemma zp_enum_ge2 : (2 <= length zp_enum)%nat.
  Proof.
    rewrite zp_enum_length.
    destruct Hp as [ha _]; lia.
  Qed.

End ZpEnum.
