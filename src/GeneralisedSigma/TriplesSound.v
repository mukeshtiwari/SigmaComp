From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From Compiler Require Dsl.
From GeneralisedSigma Require Import Rounds Folding Compression
  Linearise CompressedProtocol Circuit Flatten.

Import ListNotations.

(*
  From the layout back to the triples.

  Circuit.v proves the linearisation reduction in both directions, but
  the soundness direction lands on *nodes*: cdp_layout_sound concludes
  gamma = alpha * beta for values sitting at a common interpolation
  node.  The flattener speaks a different language -- its obligations
  are DSL expressions, and Flatten.obs_hold is a statement about
  environments.

  This file joins the two vocabularies, which is the step the plan
  recorded as "the layout is done, the compiler is not".  Laying the
  triples out on one shared node list makes the index bookkeeping
  disappear: with fnodes = gnodes = hnodes, the three values a
  cdp_layout_sound instance needs are automatically at the same node,
  and combine_map_snd carries membership through the three projections.

  triples_sound is then the soundness direction for a triple list, and
  obs_hold_of_layout hands it to Flatten in the form the shuffle needs.
*)

Section TriplesSound.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field triples_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation vectorF := (@cdp_vector F).
  #[local] Notation fformF := (@cdp_fform F zero one mul sub inv).
  #[local] Notation gformF := (@cdp_gform F zero one mul sub inv).
  #[local] Notation hformF := (@cdp_hform F zero one mul sub inv).
  #[local] Notation tri_fvalsF := (@tri_fvals F).
  #[local] Notation tri_gvalsF := (@tri_gvals F).

  (* ---------------- membership bookkeeping ---------------- *)

  Lemma combine_map_snd :
    ∀ (A B C : Type) (f : B -> C) (l1 : list A) (l2 : list B),
    List.combine l1 (List.map f l2)
    = List.map (fun p => (fst p, f (snd p))) (List.combine l1 l2).
  Proof.
    intros A B C f; induction l1 as [| x l1 ih]; intros [| y l2];
    cbn [List.combine List.map fst snd]; try reflexivity.
    rewrite ih; reflexivity.
  Qed.

  (* kept as a lemma: cbn turns List.In into a fix and then in_map
     will not unify *)
  Lemma combine_cons :
    ∀ (A B : Type) (x : A) (l1 : list A) (y : B) (l2 : list B),
    List.combine (x :: l1)%list (y :: l2)%list
    = ((x, y) :: List.combine l1 l2)%list.
  Proof. reflexivity. Qed.

  (* proved in isolation, so List.In never gets unfolded into a fix
     where in_map can no longer unify *)
  Lemma in_combine_proj :
    ∀ (A B C : Type) (f : B -> C) (l1 : list A) (l2 : list B)
      (x : A) (y : B),
    List.In (x, y) (List.combine l1 l2) ->
    List.In (x, f y) (List.combine l1 (List.map f l2)).
  Proof.
    intros A B C f l1 l2 x y h.
    rewrite combine_map_snd.
    exact (List.in_map (fun p => (fst p, f (snd p)))
             (List.combine l1 l2) (x, y) h).
  Qed.

  Lemma in_combine_ex :
    ∀ (A B : Type) (l1 : list A) (l2 : list B) (y : B),
    List.length l1 = List.length l2 -> List.In y l2 ->
    ∃ x : A, List.In (x, y) (List.combine l1 l2).
  Proof.
    intros A B; induction l1 as [| x l1 ih]; intros [| b l2] y hlen hin;
    cbn in hlen, hin |- *; try lia; try contradiction.
    destruct hin as [heq | hin].
    + subst b; exists x; left; reflexivity.
    +
      destruct (ih l2 y ltac:(lia) hin) as [x0 hx0].
      exists x0; right; exact hx0.
  Qed.

  (* the h block of the layout: the *claimed* products *)
  Definition tri_hvals (ts : list (F * F * F)) (g0 : F) : list F :=
    (g0 :: List.map snd ts)%list.

  Lemma tri_hvals_length :
    ∀ (ts : list (F * F * F)) (g0 : F),
    List.length (tri_hvals ts g0) = S (List.length ts).
  Proof.
    intros; unfold tri_hvals; cbn [List.length].
    rewrite List.length_map; reflexivity.
  Qed.

  (* ---------------- the soundness direction ---------------- *)

  (*
    The product check on the triple layout, at a challenge c.  All
    three blocks are read off the same committed vector; the forms are
    public, since a verifier who knows the nodes computes them.
  *)
  Definition tri_check (ts : list (F * F * F)) (a0 b0 g0 : F)
    (nodes : list F) (c : F) : Prop :=
    let v := vectorF (tri_fvalsF ts a0) (tri_gvalsF ts b0)
                     (tri_hvals ts g0) in
    let m := S (List.length ts) in
    linF (hformF m m nodes c) v
    = linF (fformF nodes m m c) v * linF (gformF m nodes m c) v.

  (*
    Laid out on one shared node list, the product check at enough
    challenges forces every triple.
  *)
  Theorem triples_sound :
    ∀ (ts : list (F * F * F)) (a0 b0 g0 : F)
      (nodes cs : list F) (n : nat),
    List.length nodes = S (List.length ts) ->
    List.NoDup nodes ->
    (2 * S (List.length ts) <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    (∀ c : F, List.In c cs -> tri_check ts a0 b0 g0 nodes c) ->
    ∀ a b g : F, List.In (a, b, g) ts -> g = a * b.
  Proof.
    intros ts a0 b0 g0 nodes cs n hnl hnd hn hcs hcsnd hchk a b g hin.
    (* every triple sits at some node, and at the *same* node in all
       three blocks, because the three node lists are the same one *)
    assert (hlen : List.length (List.tl nodes) = List.length ts).
    { destruct nodes as [| n0 nodes]; cbn in hnl |- *; lia. }
    destruct (in_combine_ex F (F * F * F) (List.tl nodes) ts
                (a, b, g) hlen hin) as [i hi].
    destruct nodes as [| n0 nodes]; [cbn in hnl; lia |].
    cbn [List.tl] in hi, hlen.
    assert (hf : List.In (i, a)
      (List.combine (n0 :: nodes)%list (tri_fvalsF ts a0))).
    {
      unfold tri_fvals; rewrite combine_cons.
      eapply List.in_cons.
      exact (in_combine_proj _ _ _ (fun t => fst (fst t)) nodes ts i (a, b, g) hi).
    }
    assert (hg : List.In (i, b)
      (List.combine (n0 :: nodes)%list (tri_gvalsF ts b0))).
    {
      unfold tri_gvals; rewrite combine_cons.
      eapply List.in_cons.
      exact (in_combine_proj _ _ _ (fun t => snd (fst t)) nodes ts i (a, b, g) hi).
    }
    assert (hh : List.In (i, g)
      (List.combine (n0 :: nodes)%list (tri_hvals ts g0))).
    {
      unfold tri_hvals; rewrite combine_cons.
      eapply List.in_cons.
      exact (in_combine_proj _ _ _ (fun t : F * F * F => snd t) nodes ts i (a, b, g) hi).
    }
    eapply (cdp_layout_sound (Fdec := Fdec)
              (n0 :: nodes)%list (tri_fvalsF ts a0)
              (n0 :: nodes)%list (tri_gvalsF ts b0)
              (n0 :: nodes)%list (tri_hvals ts g0) cs n).
    all: try assumption.
    all: try (rewrite hnl, tri_fvals_length; reflexivity).
    all: try (rewrite hnl, tri_gvals_length; reflexivity).
    all: try (rewrite hnl, tri_hvals_length; reflexivity).
    all: try (rewrite tri_hvals_length; lia).
    all: try (rewrite tri_fvals_length, tri_gvals_length; lia).
    (* four left: the product check, and the three memberships *)
    + intros c hc; pose proof (hchk c hc) as hk.
      unfold tri_check in hk; cbn zeta in hk.
      rewrite tri_fvals_length, tri_gvals_length, tri_hvals_length.
      exact hk.
    + exact hf.
    + exact hg.
    + exact hh.
  Qed.

  (* ---------------- handing it to the flattener ---------------- *)

  (*
    The form the shuffle needs.  If the flattener's obligations are
    laid out as the triple block and the product check passes at
    enough challenges, then the obligations hold -- which is exactly
    ShuffleStmt.shuffle_flat_sound's hypothesis.
  *)
  Theorem obs_hold_of_layout :
    ∀ (penv wenv : String.string -> F)
      (obs : list (Dsl.sexpr * Dsl.sexpr * String.string))
      (a0 b0 g0 : F) (nodes cs : list F) (n : nat),
    List.length nodes
      = S (List.length (@obs_triples F add mul opp penv wenv obs)) ->
    List.NoDup nodes ->
    (2 * S (List.length
      (@obs_triples F add mul opp penv wenv obs)) <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    (∀ c : F, List.In c cs ->
       tri_check (@obs_triples F add mul opp penv wenv obs)
         a0 b0 g0 nodes c) ->
    @obs_hold F add mul opp penv wenv obs.
  Proof.
    intros penv wenv obs a0 b0 g0 nodes cs n hnl hnd hn hcs hcsnd hchk.
    eapply obs_hold_of_triples.
    intros a b g hin.
    eapply (triples_sound (@obs_triples F add mul opp penv wenv obs)
              a0 b0 g0 nodes cs n);
    try assumption.
  Qed.

End TriplesSound.
