From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From GeneralisedSigma Require Import Compression.

Import ListNotations.

(*
  Binding, and what it rests on.

  Several theorems here carry a "the same witness opens the commitment
  at every challenge" hypothesis -- LeafJoin.leaf_join_sound most
  visibly.  Discharging it is binding of the commitment, which the plan
  files under the computational layer.

  But binding splits into two parts, and only one of them is
  computational.  The algebraic part is that two distinct openings of
  one commitment *are* a nontrivial relation among the generators:

      gexp gs w = gexp gs w'  and  w <> w'   =>   gexp gs (w - w') = gid
                                                  with w - w' <> 0.

  That is unconditional, and it is proved here.  The computational part
  is the assumption that no efficient adversary finds such a relation
  -- equivalently, discrete log is hard -- and that is what needs an
  adversary, a game and a reduction.

  Separating them is worth doing because the algebraic half is where
  the protocol-specific content lives.  `no_relation' below is the
  assumption stated as a predicate on the generator list, so a theorem
  can take it as a hypothesis and say exactly what it depends on; a
  game-based development supplies it, and until then it is visible
  rather than hidden.
*)

Section Binding.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field binding_field : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation map2F := (Compression.map2).

  (* ---------------- the difference of two openings ------------- *)

  Definition dvec (w w' : list F) : list F := map2F sub w w'.

  Lemma dvec_length :
    ∀ (w w' : list F),
    List.length w = List.length w' ->
    List.length (dvec w w') = List.length w.
  Proof. intros; unfold dvec; eapply Compression.map2_length; assumption. Qed.

  (* adding the second opening back recovers the first *)
  Lemma dvec_add_back :
    ∀ (w w' : list F),
    List.length w = List.length w' ->
    map2F add (dvec w w') w' = w.
  Proof.
    unfold dvec; induction w as [| x w ih]; intros [| y w'] h;
    cbn in h |- *; try lia; [reflexivity |].
    rewrite (ih w' ltac:(lia)); f_equal; field.
  Qed.

  Lemma dvec_zero_eq :
    ∀ (w w' : list F),
    List.length w = List.length w' ->
    List.Forall (fun x => x = zero) (dvec w w') -> w = w'.
  Proof.
    unfold dvec; induction w as [| x w ih]; intros [| y w'] h hf;
    cbn in h |- *; try lia; [reflexivity |].
    pose proof (List.Forall_inv hf) as h1; cbv beta in h1.
    f_equal.
    + replace x with ((x - y) + y) by field; rewrite h1; field.
    + eapply ih; [lia | exact (List.Forall_inv_tail hf)].
  Qed.

  Lemma gop_cancel_r : ∀ a b c : G, a @ c = b @ c -> a = b.
  Proof.
    intros a b c h.
    assert (h1 : (a @ c) @ ginv c = (b @ c) @ ginv c)
      by (rewrite h; reflexivity).
    rewrite <-!associative, !right_inverse, !right_identity in h1.
    exact h1.
  Qed.

  (* ---------------- the algebraic half of binding -------------- *)

  (*
    Two distinct openings of one commitment are a nontrivial relation
    among its generators.  Nothing computational here: this is an
    identity plus cancellation.
  *)
  Theorem collision_is_relation :
    ∀ (gs : list G) (w w' : list F),
    List.length gs = List.length w ->
    List.length w = List.length w' ->
    gexpF gs w = gexpF gs w' ->
    gexpF gs (dvec w w') = gid.
  Proof.
    intros gs w w' hg hw hcol.
    assert (hd : List.length (dvec w w') = List.length w)
      by (eapply dvec_length; exact hw).
    assert (hsplit : gexpF gs w
                     = (gexpF gs (dvec w w')) @ (gexpF gs w')).
    {
      rewrite <-(Compression.gexp_add gs (dvec w w') w')
        by (rewrite ?hd; lia).
      rewrite (dvec_add_back w w' hw); reflexivity.
    }
    rewrite hcol in hsplit.
    (* X @ P = P forces X = gid *)
    eapply gop_cancel_r; rewrite left_identity; symmetry; exact hsplit.
  Qed.

  (* ---------------- the computational half, named -------------- *)

  (*
    The assumption.  Stated as a predicate on the generator list, so a
    theorem that needs binding says so in its statement instead of
    assuming it silently.  A game-based development discharges this
    from discrete log; nothing in this file does.
  *)
  Definition no_relation (gs : list G) : Prop :=
    ∀ d : list F,
      List.length d = List.length gs ->
      gexpF gs d = gid ->
      List.Forall (fun x => x = zero) d.

  (* binding, assembled *)
  Theorem opening_unique :
    ∀ (gs : list G) (w w' : list F),
    no_relation gs ->
    List.length gs = List.length w ->
    List.length w = List.length w' ->
    gexpF gs w = gexpF gs w' ->
    w = w'.
  Proof.
    intros gs w w' hnr hg hw hcol.
    eapply dvec_zero_eq; [exact hw |].
    eapply hnr.
    + rewrite (dvec_length w w' hw); lia.
    + eapply collision_is_relation; assumption.
  Qed.

  (* ---------------- the Pedersen case, concretely -------------- *)

  (*
    For two generators this is the textbook statement: two openings of
    g^x h^r with different randomness hand you the discrete log of h
    base g.  Included because it is the form the assumption is usually
    quoted in, and it needs no list machinery.
  *)
  Theorem pedersen_dlog :
    ∀ (g h : G) (x r x' r' : F),
    (g ^ x) @ (h ^ r) = (g ^ x') @ (h ^ r') ->
    r <> r' ->
    h = g ^ (mul (x - x') (inv (r' - r))).
  Proof.
    intros g h x r x' r' hcol hne.
    assert (hnz : ~ (r' - r) = zero).
    {
      intro hz; eapply hne.
      replace r' with ((r' - r) + r) by field; rewrite hz; field.
    }
    (* both sides agree after multiplying by the same element *)
    assert (hstep : h ^ (r' - r) = g ^ (x - x')).
    {
      eapply (gop_cancel_r _ _ ((g ^ x') @ (h ^ r))).
      rewrite !associative.
      assert (e1 : (h ^ (r' - r)) @ (g ^ x') = (g ^ x') @ (h ^ (r' - r)))
        by eapply commutative.
      assert (e2 : (g ^ (x - x')) @ (g ^ x') = g ^ x)
        by (rewrite <-smul_distributive_fadd; f_equal; field).
      rewrite e1, e2, <-associative, <-smul_distributive_fadd.
      assert (e3 : add (r' - r) r = r') by field.
      rewrite e3; symmetry; exact hcol.
    }
    assert (hpow : (h ^ (r' - r)) ^ (inv (r' - r))
                   = (g ^ (x - x')) ^ (inv (r' - r)))
      by (rewrite hstep; reflexivity).
    rewrite <-!smul_associative_fmul in hpow.
    assert (e4 : mul (r' - r) (inv (r' - r)) = one) by (field; exact hnz).
    rewrite e4, field_one in hpow.
    exact hpow.
  Qed.

End Binding.
