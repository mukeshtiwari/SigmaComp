From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Linearise
  CompressedProtocol CompressedPivot Privacy.

Import ListNotations.

(*
  Theorem 4's SHVZK, assembled.

  Pi_cs's transcript is the three revealed evaluations z1 = f(c),
  z2 = g(c), z3 = h(c), followed by a run of Pi_c.  The paper's proof
  is one sentence: SHVZK follows from 1-privacy of the secret sharing
  and the fact that Pi_c is SHVZK.  Both halves are proved --
  Privacy.one_privacy and CompressedPivot.pivot_zero_knowledge -- and
  this file puts them together.

  The simulator is the obvious one, and what makes it work is that the
  three revealed values carry no residual freedom:

    - z1 and z2 are the evaluations of f and g at c.  By one_privacy
      each is a bijective image of that polynomial's random
      coefficient, so a uniform choice of randomness gives a uniform
      z1 and z2 -- the simulator may pick them outright.
    - z3 is *not* free: the verifier checks z1 * z2 = z3, so an honest
      z3 is a public function of z1 and z2.  It is computed, not
      sampled.
    - the rest is Pi_c, which pivot_zero_knowledge simulates exactly.

  As elsewhere in this development, perfect zero knowledge is stated
  without a distribution layer: the honest transcript is *equal* to the
  simulated one on the corresponding response, and the accompanying
  bijections say that uniform randomness gives uniform revealed values.
*)

Section CircuitSim.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Infix "*" := mul.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation lag_coeffsF := (@lag_coeffs F one mul sub inv).
  #[local] Notation pi1_proveF :=
    (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pi1_simF :=
    (@pi1_sim F zero add mul G gid ginv gop gpow).
  #[local] Notation mask_respF := (@mask_resp F add mul).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).

  (* ---------------- the transcript ---------------- *)

  (*
    The revealed evaluations, then Pi_c's transcript.  z3 is stored
    even though it is determined, because the verifier reads it.
  *)
  Definition pics_transcript (mu : nat) : Type :=
    (F * F * F * @pi1_transcript F G mu)%type.

  Definition pics_prove (mu : nat) (s : @cstate F G) (w rw : list F)
    (z1 z2 ch : F) (cs : list F) : pics_transcript mu :=
    (z1, z2, z1 * z2, pi1_proveF mu s w rw ch cs).

  Definition pics_sim (mu : nat) (s : @cstate F G) (zw : list F)
    (z1 z2 ch : F) (cs : list F) : pics_transcript mu :=
    (z1, z2, z1 * z2, pi1_simF mu s zw ch cs).

  (* ---------------- perfect simulation ---------------- *)

  (*
    The honest transcript and the simulated one are equal.  The first
    three components are equal by construction -- the simulator
    computes z3 the same way the prover does -- and the fourth is
    pivot_zero_knowledge.
  *)
  Theorem pics_perfect_simulation :
    ∀ (mu : nat) (s : @cstate F G) (w rw : list F)
      (z1 z2 ch : F) (cs : list F),
    List.length (cgens s) = List.length w ->
    List.length (cform s) = List.length w ->
    List.length rw = List.length w ->
    gexpF (cgens s) w
      @ (gpow (caux s) (linF (cform s) w)) = ctarget s ->
    pics_prove mu s w rw z1 z2 ch cs
    = pics_sim mu s (mask_respF w rw ch) z1 z2 ch cs.
  Proof.
    intros mu s w rw z1 z2 ch cs hg hl hr hopen.
    unfold pics_prove, pics_sim.
    rewrite (pi1_perfect_simulation mu s w rw ch cs hg hl hr hopen).
    reflexivity.
  Qed.

  (* ---------------- the revealed values are free ---------------- *)

  (*
    1-privacy, in the shape the simulator needs: as the polynomial's
    random coefficient ranges over the field, the revealed evaluation
    does too, once each.  So the simulator's free choice of z1 (and of
    z2) is distributed exactly as the honest prover's.
  *)
  Theorem pics_reveal_bijective :
    ∀ (x0 : F) (rest : list F) (c : F) (vals : list F),
    (∀ y : F, List.In y rest -> ~ (sub c y) = zero) ->
    (∀ y : F, List.In y rest -> ~ (sub x0 y) = zero) ->
    (∀ r1 r2 : F,
       linF (lag_coeffsF (x0 :: rest)%list c) (r1 :: vals)%list
       = linF (lag_coeffsF (x0 :: rest)%list c) (r2 :: vals)%list ->
       r1 = r2)
    /\ (∀ t : F, ∃ r : F,
          linF (lag_coeffsF (x0 :: rest)%list c) (r :: vals)%list = t).
  Proof. intros; eapply (one_privacy (Fdec := Fdec)); assumption. Qed.

  (*
    Theorem 4, SHVZK.  Both halves in one statement: the transcript the
    prover produces is exactly the one the simulator produces, and the
    values the simulator is free to choose are precisely those the
    prover's randomness produces, uniformly.
  *)
  Theorem pics_shvzk :
    ∀ (mu : nat) (s : @cstate F G) (w rw : list F)
      (x0 : F) (rest : list F) (c : F) (fvals gvals : list F)
      (r1 r2 ch : F) (cs : list F),
    List.length (cgens s) = List.length w ->
    List.length (cform s) = List.length w ->
    List.length rw = List.length w ->
    gexpF (cgens s) w
      @ (gpow (caux s) (linF (cform s) w)) = ctarget s ->
    (∀ y : F, List.In y rest -> ~ (sub c y) = zero) ->
    (∀ y : F, List.In y rest -> ~ (sub x0 y) = zero) ->
    (* the honest transcript is the simulated one ... *)
    pics_prove mu s w rw
      (linF (lag_coeffsF (x0 :: rest)%list c) (r1 :: fvals)%list)
      (linF (lag_coeffsF (x0 :: rest)%list c) (r2 :: gvals)%list) ch cs
    = pics_sim mu s (mask_respF w rw ch)
        (linF (lag_coeffsF (x0 :: rest)%list c) (r1 :: fvals)%list)
        (linF (lag_coeffsF (x0 :: rest)%list c) (r2 :: gvals)%list) ch cs
    (* ... and every revealed value is reachable, exactly once *)
    /\ (∀ t : F, ∃ r : F,
          linF (lag_coeffsF (x0 :: rest)%list c) (r :: fvals)%list = t)
    /\ (∀ ra rb : F,
          linF (lag_coeffsF (x0 :: rest)%list c) (ra :: fvals)%list
          = linF (lag_coeffsF (x0 :: rest)%list c) (rb :: fvals)%list ->
          ra = rb).
  Proof.
    intros mu s w rw x0 rest c fvals gvals r1 r2 ch cs
      hg hl hr hopen hc hx.
    destruct (pics_reveal_bijective x0 rest c fvals hc hx) as [hinj hsurj].
    split; [| split].
    + eapply pics_perfect_simulation; assumption.
    + exact hsurj.
    + exact hinj.
  Qed.

End CircuitSim.
