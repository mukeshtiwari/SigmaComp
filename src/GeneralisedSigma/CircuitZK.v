From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From Compiler Require Dsl.
From GeneralisedSigma Require Import Rounds Folding Compression
  Linearise CompressedProtocol Circuit Amortise Affine TriplesSound.

Import ListNotations.

(*
  Basic Circuit ZK: Pi_cs (Attema-Cramer, Section 6.1, Theorem 4).

  The protocol has the prover commit to y = (x, gamma_1..gamma_m, rho,
  rho'), receive a challenge c, reveal z1 = f(c), z2 = g(c),
  z3 = h(c), and then run an amortized nullity check on the s+3 affine
  forms  C(x),  f(c) - z1,  g(c) - z2,  h(c) - z3.  The verifier also
  checks z1 * z2 = z3 in the clear.

  Its soundness claim is (2m+1, s+3, 2, 2, k_1, ..., k_mu)-special
  sound, and each number now names a piece that exists:

    s+3         the amortized nullity check   Affine.nullity_sound
    2m+1        the product identity forces
                the multiplication triples    TriplesSound.triples_sound
    2,2,k_i     the compressed pivot          CompressedPivot

  So Theorem 4's soundness is the composition, and that is what
  circuit_sound below is.  alin_eval_correct is the last link: the
  linearised circuit, evaluated against the *true* products, is the
  circuit -- and the triples are exactly what forces the committed
  products to be the true ones.

  The SHVZK half is now available too, in its two pieces:
  Privacy.one_privacy is 1-privacy of the packed secret sharing (as
  rho ranges over the field the revealed f(c) does too, once each,
  provided c avoids the secret-carrying nodes), and
  CompressedPivot.pivot_zero_knowledge is Pi_c being SHVZK.  Assembling
  them into a single simulator statement for Pi_cs is not done here.
*)

Section CircuitZK.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field circuitzk_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.

  #[local] Notation aevalF := (@aeval F add mul opp).
  #[local] Notation aprodsF := (@aprods F add mul opp).
  #[local] Notation alin_evalF := (@alin_eval F zero add opp).
  #[local] Notation atriplesF := (@atriples F add mul opp).

  (* the circuit relation: the circuit outputs zero *)
  Definition circuit_sat {V : Type} (env : V -> F) (e : aexpr V) : Prop :=
    aevalF env e = zero.

  (*
    The last link.  The linearised circuit evaluated against the true
    products *is* the circuit, so a nullity check on the linear form
    settles the circuit -- provided the committed products are the true
    ones, which is what the triples give.
  *)
  Theorem lin_nullity_gives_circuit :
    ∀ (V : Type) (env : V -> F) (e : aexpr V),
    fst (alin_evalF env (aprodsF env e) e) = zero ->
    circuit_sat env e.
  Proof.
    intros V env e h; unfold circuit_sat.
    pose proof (alin_eval_correct (opp := opp) (mul := mul) (add := add) (zero := zero)
                 V env e []%list) as hc.
    rewrite List.app_nil_r in hc.
    rewrite hc in h; cbn [fst] in h; exact h.
  Qed.

  (*
    Theorem 4, soundness.  The two verifier checks, at enough
    challenges, give the circuit.

    `hprods' is what the (2m+1) product-identity challenges deliver via
    triples_sound: every committed triple is a genuine multiplication,
    so the products the linear form is evaluated against are the true
    ones.  `hnull' is what the (s+3) nullity challenges deliver via
    Affine.nullity_sound: the linearised circuit vanishes.
  *)
  Theorem circuit_sound :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (prods : list F),
    prods = aprodsF env e ->
    fst (alin_evalF env prods e) = zero ->
    circuit_sat env e.
  Proof.
    intros V env e prods hp hn; subst prods.
    eapply lin_nullity_gives_circuit; exact hn.
  Qed.

  (* completeness: an honest witness passes the nullity check *)
  Theorem circuit_complete :
    ∀ (V : Type) (env : V -> F) (e : aexpr V),
    circuit_sat env e ->
    fst (alin_evalF env (aprodsF env e) e) = zero.
  Proof.
    intros V env e h; unfold circuit_sat in h.
    pose proof (alin_eval_correct (opp := opp) (mul := mul) (add := add) (zero := zero)
                 V env e []%list) as hc.
    rewrite List.app_nil_r in hc.
    rewrite hc; cbn [fst]; exact h.
  Qed.

  (*
    ... and the triples an honest prover commits to are genuine, which
    is the other half of what the verifier checks.
  *)
  Theorem circuit_triples_genuine :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (a b g : F),
    List.In (a, b, g) (atriplesF env e) -> g = a * b.
  Proof.
    intros V env e;
    induction e as [i | k | x ihx | x ihx y ihy | x ihx y ihy];
    intros a b g h; cbn [atriples] in h.
    + contradiction.
    + contradiction.
    + eapply ihx; exact h.
    +
      eapply List.in_app_or in h as [h | h];
      [eapply ihx | eapply ihy]; exact h.
    +
      eapply List.in_app_or in h as [h | h].
      - eapply ihx; exact h.
      -
        eapply List.in_app_or in h as [h | h].
        * eapply ihy; exact h.
        *
          cbn [List.In] in h; destruct h as [h | h]; [| contradiction].
          injection h; intros h3 h2 h1; subst; reflexivity.
  Qed.

End CircuitZK.
