From Stdlib Require Import Utf8 List Lia PeanoNat setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Circuit CircuitZK.
From Examples Require Import Range.

Import ListNotations.

(*
  Many range proofs at once (Attema-Cramer, Appendix F.2, Theorem 14).

  A prover shows that s committed values are all in [0, 2^n - 1].  The
  paper's construction is Theorem 13's, with the "Case 2"
  compactification of Section 5.3 applied so that a *single* compact
  commitment carries the ns bits of all s values together with the
  auxiliary data.

  Theorem 14's soundness claim is
  (s+1, 2ns+1, ns+3, 2, 2, k_1, ..., k_mu)-special sound, and every
  number in it now names something that exists:

    s+1      compactifying the s commitments   Join.batch_leaf_sound
    2ns+1    the product identity              TriplesSound.triples_sound
    ns+3     the amortized nullity check       Affine.nullity_sound
    2,2,k_i  the compressed pivot              CompressedPivot

  So relative to Theorem 13 the only new ingredient is the first, and
  that was proved for the amortisation long before range proofs were
  in view.  What this file supplies is the arithmetic that the single
  commitment is enough: the concatenated bit vector determines each of
  the s values separately, so one bit-constraint check over ns
  positions settles all s ranges at once.
*)

Section RangeMany.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field rangemany_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Notation is_bitF := (@is_bit F zero one).
  #[local] Notation valueF := (@value F zero one add mul).
  #[local] Notation ofNatF := (@ofNat F zero one add).

  (* ---------------- one commitment, s vectors ---------------- *)

  (*
    The s bit vectors, laid end to end.  This is what the
    compactification commits to.
  *)
  Definition all_bits (bss : list (list F)) : list F :=
    List.concat bss.

  Lemma all_bits_length :
    ∀ (n : nat) (bss : list (list F)),
    List.Forall (fun b => List.length b = n) bss ->
    List.length (all_bits bss) = (List.length bss * n)%nat.
  Proof.
    intros n; induction bss as [| b bss ih]; intro h;
    cbn [all_bits List.concat List.length]; [reflexivity |].
    pose proof (List.Forall_inv h) as hb; cbv beta in hb.
    rewrite List.length_app, hb.
    unfold all_bits in ih; rewrite (ih (List.Forall_inv_tail h)); lia.
  Qed.

  (*
    The single check suffices.  One bit-constraint over the ns
    concatenated positions gives the constraint on each of the s
    vectors separately -- which is exactly why compactifying costs
    nothing in soundness.
  *)
  Lemma bits_of_all_bits :
    ∀ (bss : list (list F)) (b : list F),
    List.Forall is_bitF (all_bits bss) ->
    List.In b bss ->
    List.Forall is_bitF b.
  Proof.
    intros bss b h hin; unfold all_bits in h.
    rewrite List.Forall_forall in h |- *.
    intros x hx; eapply h.
    eapply List.in_concat; exists b; split; assumption.
  Qed.

  (* ---------------- Theorem 14's arithmetic ---------------- *)

  (*
    All s values are in range, from the one commitment.  Each vector
    keeps its own value, so the batching neither mixes them nor loses
    any of them.
  *)
  Theorem range_many :
    ∀ (n : nat) (bss : list (list F)),
    List.Forall (fun b => List.length b = n) bss ->
    List.Forall is_bitF (all_bits bss) ->
    List.Forall
      (fun b => ∃ m : nat, (m < 2 ^ n)%nat /\ valueF b = ofNatF m) bss.
  Proof.
    intros n bss hlen hbits.
    eapply List.Forall_forall; intros b hb; cbv beta.
    pose proof (bits_of_all_bits bss b hbits hb) as hbb.
    destruct (range_of_bits b hbb) as (m & hm & hv).
    rewrite List.Forall_forall in hlen.
    rewrite (hlen b hb) in hm.
    exists m; split; assumption.
  Qed.

  (*
    ... and the circuit form, which is how the protocol delivers it:
    every position of the concatenated vector satisfies the bit
    circuit.
  *)
  Theorem range_many_of_circuit :
    ∀ (V : Type) (env : V -> F) (n : nat) (vss : list (list V)),
    List.Forall (fun vs => List.length vs = n) vss ->
    List.Forall
      (fun v => @circuit_sat F zero add mul opp V env
                  (@bit_circuit F one V v))
      (List.concat vss) ->
    List.Forall
      (fun vs => ∃ m : nat,
         (m < 2 ^ n)%nat /\ valueF (List.map env vs) = ofNatF m)
      vss.
  Proof.
    intros V env n vss hlen hsat.
    eapply List.Forall_forall; intros vs hvs; cbv beta.
    assert (hb : List.Forall is_bitF (List.map env vs)).
    {
      eapply List.Forall_map, List.Forall_forall.
      intros v hv; cbv beta.
      eapply (bit_circuit_sat (Fdec := Fdec)).
      rewrite List.Forall_forall in hsat; eapply hsat.
      eapply List.in_concat; exists vs; split; assumption.
    }
    destruct (range_of_bits (List.map env vs) hb) as (m & hm & hv).
    rewrite List.length_map in hm.
    rewrite List.Forall_forall in hlen.
    rewrite (hlen vs hvs) in hm.
    exists m; split; assumption.
  Qed.

End RangeMany.
