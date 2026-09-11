From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Amortise
  CompressedProtocol Binding Reduction.

Import ListNotations.

(*
  The compressed pivot Pi_c = Pi_2 . Pi_1 . Pi_0
  (Attema-Cramer, Section 4.3, Theorem 3).

  The pieces were all in place; this is the composition.

  Reduction.red turns an R_1 instance -- a commitment P with a claimed
  linear-form value y -- into an R_2 instance at challenge c.  An R_2
  instance *is* a cstate: `red_state' below is the same data, and
  red_state_open_iff says its opening is literally r2_holds.  So the
  existing compressed protocol runs on it unchanged, and Theorem 3 is
  what falls out.

  Where the (2, 2, k_1, ..., k_mu) of the special-soundness claim comes
  from is worth naming, since it is visible in the composition:
  the outer 2 is Pi_1's challenge c, the inner 2 is the masking
  round's, and k_1 ... k_mu are the compression rounds -- all 3, by
  cdim.  pi1_special_sound_any_dim already delivers (2, k_1, ..., k_mu);
  this file adds the outer 2, which is exactly red_sound.
*)

Section CompressedPivot.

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
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation copenF := (@copen F zero add mul G gid gop gpow).
  #[local] Notation pi1_verifyF :=
    (@pi1_verify F zero add mul G gid gop gpow Gdec).
  #[local] Notation pi1_proveF :=
    (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pad_stateF := (@pad_state F zero G gid).
  #[local] Notation pad_scalF := (@pad_scal F zero).
  #[local] Notation r1_holdsF := (@r1_holds F zero add mul G gid gop gpow).
  #[local] Notation red_formF := (@red_form F mul).
  #[local] Notation red_targetF := (@red_target F mul G gop gpow).
  #[local] Notation pi1_simF :=
    (@pi1_sim F zero add mul G gid ginv gop gpow).
  #[local] Notation mask_respF := (@mask_resp F add mul).

  (* ---------------- an R_2 instance is a cstate ---------------- *)

  Definition red_state (gs : list G) (k : G) (ls : list F)
    (P : G) (y c : F) : @cstate F G :=
    mkstate gs k (red_formF ls c) (red_targetF P k y c).

  Lemma red_state_gens :
    ∀ gs k ls P y c,
    List.length (cgens (red_state gs k ls P y c)) = List.length gs.
  Proof. reflexivity. Qed.

  Lemma red_state_form :
    ∀ gs k ls P y c,
    List.length (cform (red_state gs k ls P y c)) = List.length ls.
  Proof.
    intros; cbn [cform red_state]; unfold red_form, pscale.
    eapply List.length_map.
  Qed.

  (* opening the state is exactly satisfying the reduced relation *)
  Lemma red_state_open_iff :
    ∀ (gs : list G) (k : G) (ls : list F) (P : G) (y c : F)
      (z : list F),
    (gexpF (cgens (red_state gs k ls P y c)) z
       @ (caux (red_state gs k ls P y c))
         ^ (linF (cform (red_state gs k ls P y c)) z)
     = ctarget (red_state gs k ls P y c))
    <-> @r2_holds F zero add mul G gid gop gpow gs k ls P y c z.
  Proof. intros; cbn [cgens caux cform ctarget red_state]; reflexivity. Qed.

  (* ---------------- completeness (Theorem 3) ---------------- *)

  (*
    An R_1 witness makes the whole compressed pivot accept, at every
    challenge of Pi_1 and every challenge of the compression.
  *)
  Theorem pivot_complete :
    ∀ (gs : list G) (k : G) (ls : list F) (P : G) (y : F)
      (z rw : list F) (c ch : F) (cs : list F),
    List.length ls = List.length gs ->
    List.length z = List.length gs ->
    List.length rw = List.length gs ->
    r1_holdsF gs P ls y z ->
    pi1_verifyF (rounds_for (List.length gs))
      (pad_stateF (Nat.pow 2 (rounds_for (List.length gs)))
        (red_state gs k ls P y c))
      (pi1_proveF (rounds_for (List.length gs))
        (pad_stateF (Nat.pow 2 (rounds_for (List.length gs)))
          (red_state gs k ls P y c))
        (pad_scalF (Nat.pow 2 (rounds_for (List.length gs))) z)
        (pad_scalF (Nat.pow 2 (rounds_for (List.length gs))) rw) ch cs)
    = true.
  Proof.
    intros gs k ls P y z rw c ch cs hls hz hrw h1.
    set (s := red_state gs k ls P y c) in *.
    assert (hg : List.length (cgens s) = List.length gs) by reflexivity.
    rewrite <-hg.
    eapply (pi1_complete_any_dim s z rw ch cs).
    + subst s; rewrite red_state_form, hg; exact hls.
    + rewrite hg; exact hz.
    + rewrite hg; exact hrw.
    +
      subst s; eapply red_state_open_iff.
      eapply red_complete; exact h1.
  Qed.

  (* ---------------- soundness (Theorem 3) ---------------- *)

  (*
    The outer 2 of (2, 2, k_1, ..., k_mu).  Two openings of the reduced
    statement, at distinct Pi_1 challenges, give an R_1 witness -- and
    each opening is what pi1_special_sound_any_dim extracts from a run
    of the compressed protocol.

    As in Lemma 1, no_relation is the hypothesis that rules out the
    prover having found a discrete-log relation instead.
  *)
  Theorem pivot_sound :
    ∀ (gs : list G) (k : G) (ls : list F) (P : G) (y c1 c2 : F),
    @no_relation F zero G gid gop gpow (gs ++ [k])%list ->
    c1 <> c2 ->
    copenF (red_state gs k ls P y c1) ->
    copenF (red_state gs k ls P y c2) ->
    ∃ z : list F, r1_holdsF gs P ls y z.
  Proof.
    intros gs k ls P y c1 c2 hnr hne [z1 [hz1 ho1]] [z2 [hz2 ho2]].
    exists z1.
    eapply (red_sound (Fdec := Fdec) gs k ls P y c1 c2 z1 z2).
    + exact hnr.
    + rewrite red_state_gens in hz1; lia.
    + rewrite red_state_gens in hz1, hz2; lia.
    + exact hne.
    + eapply red_state_open_iff; exact ho1.
    + eapply red_state_open_iff; exact ho2.
  Qed.

  (* zero knowledge: the reduction adds no leakage, since Pi_1's
     message is a public function of the statement and the challenge,
     and pi1_perfect_simulation covers the rest *)
  Theorem pivot_zero_knowledge :
    ∀ (mu : nat) (gs : list G) (k : G) (ls : list F) (P : G)
      (y : F) (z rw : list F) (c ch : F) (cs : list F),
    List.length gs = List.length z ->
    List.length ls = List.length z ->
    List.length rw = List.length z ->
    r1_holdsF gs P ls y z ->
    pi1_proveF mu (red_state gs k ls P y c) z rw ch cs
    = pi1_simF mu (red_state gs k ls P y c)
        (mask_respF z rw ch) ch cs.
  Proof.
    intros mu gs k ls P y z rw c ch cs hg hl hr h1.
    eapply pi1_perfect_simulation.
    + rewrite red_state_gens; exact hg.
    + rewrite red_state_form; exact hl.
    + exact hr.
    + eapply red_state_open_iff; eapply red_complete; exact h1.
  Qed.

End CompressedPivot.
