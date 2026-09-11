From Stdlib Require Import Utf8 List Lia PeanoNat setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Circuit CircuitZK.

Import ListNotations.

(*
  Range proofs (Attema-Cramer, Section 7 and Appendix F).

  The paper's Section 7 is a pointer: range proofs invoke the circuit
  ZK protocol of Section 6 as a black box.  Appendix F gives the
  construction, and the observation it turns on is small and sharp.

  A secret v in [0, 2^n - 1] is committed through its bit vector b,
  since v is a fixed public linear form evaluated at b -- so a compact
  commitment to b is an implicit commitment to v.  Everything then
  reduces to convincing the verifier that b really is a vector of bits,
  and *that* is a circuit:

      C : F^n -> F^n,  x |-> x * (1 - x),     R_r = {(C ; b) : C(b) = 0}

  Run Pi_cs on it and the range proof is done.  So the part that is not
  already Theorem 4 is exactly the arithmetic of bit decomposition, and
  that is what this file proves:

    bit_constraint_iff   x * (1 - x) = 0  iff  x is 0 or 1
    range_of_bits        a vector of bits denotes some m < 2^n
    bits_of_range        and every such m has one

  bit_circuit_sat then connects the two: satisfying the circuit at a
  variable is exactly that variable holding a bit, so
  CircuitZK.circuit_sound carries the protocol's conclusion into
  range_of_bits.
*)

Section Range.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field range_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation aevalF := (@aeval F add mul opp).

  (* ---------------- bits ---------------- *)

  Definition is_bit (x : F) : Prop := x = zero \/ x = one.

  Definition bit_eq (x : F) : Prop := x * (one - x) = zero.

  Lemma bit_constraint_iff : ∀ x : F, bit_eq x <-> is_bit x.
  Proof.
    intro x; unfold bit_eq, is_bit; split.
    +
      intro h.
      destruct (mul_zero_factor (Fdec := Fdec) _ _ h) as [h0 | h1].
      - left; exact h0.
      -
        right.
        replace x with (one - (one - x)) by field; rewrite h1; field.
    +
      intros [h | h]; subst; field.
  Qed.

  (* ---------------- the value a bit vector denotes -------------- *)

  Fixpoint ofNat (n : nat) : F :=
    match n with
    | 0%nat => zero
    | S m => ofNat m + one
    end.

  Lemma ofNat_add :
    ∀ a b : nat, ofNat (a + b)%nat = ofNat a + ofNat b.
  Proof.
    intros a; induction b as [| b ih]; cbn [ofNat].
    + rewrite Nat.add_0_r; field.
    + rewrite Nat.add_succ_r; cbn [ofNat]; rewrite ih; field.
  Qed.

  Lemma ofNat_double :
    ∀ m : nat, ofNat (2 * m)%nat = (one + one) * ofNat m.
  Proof.
    intro m; replace (2 * m)%nat with (m + m)%nat by lia.
    rewrite ofNat_add; field.
  Qed.

  (* little-endian: the head is the least significant bit *)
  Fixpoint value (b : list F) : F :=
    match b with
    | []%list => zero
    | (x :: r)%list => x + (one + one) * value r
    end.

  (*
    A vector of bits denotes a natural number below 2^n.  This is the
    range statement itself: over an abstract field there is no order,
    so "in range" means "equal to the image of a small natural number".
  *)
  Theorem range_of_bits :
    ∀ b : list F,
    List.Forall is_bit b ->
    ∃ m : nat, (m < 2 ^ List.length b)%nat /\ value b = ofNat m.
  Proof.
    induction b as [| x b ih]; intro h; cbn [value List.length].
    + exists 0%nat; cbn [ofNat Nat.pow]; split; [lia | reflexivity].
    +
      pose proof (List.Forall_inv h) as hx; cbv beta in hx.
      destruct (ih (List.Forall_inv_tail h)) as (m & hm & hv).
      destruct hx as [h0 | h1].
      -
        exists (2 * m)%nat; split; [cbn [Nat.pow]; lia |].
        rewrite ofNat_double, hv, h0; field.
      -
        exists (1 + 2 * m)%nat; split; [cbn [Nat.pow]; lia |].
        rewrite ofNat_add, ofNat_double, hv, h1; cbn [ofNat]; field.
  Qed.

  (* ---------------- and back ---------------- *)

  Fixpoint bits (n m : nat) : list F :=
    match n with
    | 0%nat => []%list
    | S k =>
        ((if Nat.odd m then one else zero) :: bits k (Nat.div2 m))%list
    end.

  Lemma bits_length : ∀ n m : nat, List.length (bits n m) = n.
  Proof.
    induction n as [| n ih]; intro m; cbn [bits List.length];
    [reflexivity | rewrite ih; reflexivity].
  Qed.

  Lemma bits_are_bits :
    ∀ n m : nat, List.Forall is_bit (bits n m).
  Proof.
    induction n as [| n ih]; intro m; cbn [bits]; [constructor |].
    constructor; [| eapply ih].
    unfold is_bit; destruct (Nat.odd m); [right | left]; reflexivity.
  Qed.

  (* every natural number below 2^n has a bit vector denoting it *)
  Theorem bits_of_range :
    ∀ (n m : nat),
    (m < 2 ^ n)%nat ->
    List.length (bits n m) = n
    /\ List.Forall is_bit (bits n m)
    /\ value (bits n m) = ofNat m.
  Proof.
    intros n; induction n as [| n ih]; intros m hm.
    +
      cbn [Nat.pow] in hm.
      assert (hm0 : m = 0%nat) by lia; subst m.
      split; [reflexivity |].
      split; [constructor | reflexivity].
    +
      split; [eapply bits_length |].
      split; [eapply bits_are_bits |].
      cbn [bits value].
      assert (hd : (Nat.div2 m < 2 ^ n)%nat).
      {
        pose proof (Nat.div2_odd m) as hs; cbn [Nat.pow] in hm.
        destruct (Nat.odd m); cbn [Nat.b2n] in hs; lia.
      }
      destruct (ih (Nat.div2 m) hd) as (_ & _ & hv).
      rewrite hv.
      assert (hmm : ofNat m
                    = ofNat (2 * Nat.div2 m + Nat.b2n (Nat.odd m))%nat)
        by (rewrite <-Nat.div2_odd; reflexivity).
      rewrite hmm, ofNat_add, ofNat_double.
      destruct (Nat.odd m); cbn [Nat.b2n ofNat]; field.
  Qed.

  (* ---------------- the circuit ---------------- *)

  (* C(x) = x * (1 - x), as an aexpr over one variable *)
  Definition bit_circuit {V : Type} (v : V) : @aexpr F V :=
    AMul V (AVar V v) (AAdd V (AConst V one) (ANeg V (AVar V v))).

  Lemma bit_circuit_eval :
    ∀ (V : Type) (env : V -> F) (v : V),
    aevalF env (bit_circuit v) = env v * (one - env v).
  Proof. intros; cbn [aeval bit_circuit]; field. Qed.

  (*
    The link.  Satisfying the bit circuit at a variable is exactly that
    variable holding a bit, so CircuitZK.circuit_sound -- which is
    Theorem 4's soundness -- carries the protocol's conclusion straight
    into range_of_bits.
  *)
  Theorem bit_circuit_sat :
    ∀ (V : Type) (env : V -> F) (v : V),
    @circuit_sat F zero add mul opp V env (bit_circuit v)
    <-> is_bit (env v).
  Proof.
    intros V env v; unfold circuit_sat.
    rewrite bit_circuit_eval.
    eapply bit_constraint_iff.
  Qed.

  (*
    Theorem 13's arithmetic content, assembled: if every variable of a
    bit vector satisfies the circuit, the value committed is in range.
  *)
  Theorem range_of_circuit :
    ∀ (V : Type) (env : V -> F) (vs : list V),
    List.Forall
      (fun v => @circuit_sat F zero add mul opp V env (bit_circuit v))
      vs ->
    ∃ m : nat,
      (m < 2 ^ List.length vs)%nat
      /\ value (List.map env vs) = ofNat m.
  Proof.
    intros V env vs h.
    assert (hb : List.Forall is_bit (List.map env vs)).
    {
      eapply List.Forall_map, List.Forall_impl; [| exact h].
      intros v hv; cbv beta in hv |- *.
      eapply bit_circuit_sat; exact hv.
    }
    destruct (range_of_bits (List.map env vs) hb) as (m & hm & hv).
    exists m; rewrite List.length_map in hm; split; assumption.
  Qed.

End Range.
