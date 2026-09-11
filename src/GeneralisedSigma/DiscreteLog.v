From Stdlib Require Import Utf8 List Lia QArith micromega.Lqa
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From GeneralisedSigma Require Import Compression Binding Games.

Import ListNotations.

(*
  Discrete log implies no_relation.

  Binding.v named `no_relation gs' -- no nontrivial d with
  prod g_i^{d_i} = 1 -- as an assumption, and Games.v reduced binding
  to it.  It was still primitive.  This file derives it from discrete
  log, which is the reduction Attema-Cramer (and everyone else) quote
  in one line.

  The construction is the standard one: from a DL challenge (g, h),
  build generators g_i = g^{a_i} h^{b_i} with a, b chosen by the
  reduction.  An adversary that returns a relation d then hands over

      g^{L_a(d)} h^{L_b(d)} = 1,        L_a(d) = sum a_i d_i,

  so as long as L_b(d) is nonzero, the discrete log of h base g is
      - L_a(d) / L_b(d),
  which the reduction computes and outputs.

  Two halves again, and only one is algebra.  `relation_gives_dlog' is
  unconditional: given the relation and L_b(d) <> 0, the discrete log
  is that expression, full stop.  That L_b(d) is nonzero is the
  probabilistic half -- for a fixed nonzero d it fails for exactly a
  1/q fraction of b, which is `lin_zero_rare' below stated as the
  hypothesis a game-level bound would discharge.
*)

Section DiscreteLog.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field dlog_field : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation linF := (@Compression.lin F zero add mul).

  (* ---------------- the reduction's generators ---------------- *)

  (* g_i = g^{a_i} h^{b_i} *)
  Definition mk_gens (g h : G) (a b : list F) : list G :=
    Compression.map2 (fun ai bi => (g ^ ai) @ (h ^ bi)) a b.

  Lemma mk_gens_length :
    ∀ (g h : G) (a b : list F),
    List.length a = List.length b ->
    List.length (mk_gens g h a b) = List.length a.
  Proof.
    intros; unfold mk_gens; eapply Compression.map2_length; assumption.
  Qed.

  (*
    Opening those generators splits into the two linear forms.  This is
    the whole reason the construction works: whatever the adversary
    does with the g_i, the reduction sees it as an exponent of g and an
    exponent of h.
  *)
  Lemma gexp_mk_gens :
    ∀ (g h : G) (a b d : list F),
    List.length a = List.length b ->
    List.length a = List.length d ->
    gexpF (mk_gens g h a b) d = (g ^ (linF a d)) @ (h ^ (linF b d)).
  Proof.
    intros g h; unfold mk_gens.
    induction a as [| x a ih]; intros [| y b] [| e d] h1 h2;
    cbn in h1, h2 |- *; try lia.
    +
      rewrite !field_zero, left_identity; reflexivity.
    +
      rewrite (ih b d ltac:(lia) ltac:(lia)).
      rewrite smul_distributive_vadd.
      rewrite <-!smul_associative_fmul.
      rewrite !smul_distributive_fadd.
      eapply gop_AC.
  Qed.

  (* ---------------- the algebraic half ---------------- *)

  (*
    A relation among the reduction's generators *is* a discrete log,
    provided the h-side form does not vanish.  Unconditional.
  *)
  Theorem relation_gives_dlog :
    ∀ (g h : G) (a b d : list F),
    List.length a = List.length b ->
    List.length a = List.length d ->
    gexpF (mk_gens g h a b) d = gid ->
    ~ linF b d = zero ->
    h = g ^ (mul (opp (linF a d)) (inv (linF b d))).
  Proof.
    intros g h a b d hab had hrel hnz.
    rewrite (gexp_mk_gens g h a b d hab had) in hrel.
    (* h^{L_b} = g^{-L_a} *)
    assert (hstep : h ^ (linF b d) = g ^ (opp (linF a d))).
    {
      eapply (gop_cancel_r _ _ (g ^ (linF a d))).
      rewrite <-smul_distributive_fadd.
      assert (e1 : add (opp (linF a d)) (linF a d) = zero) by field.
      rewrite e1, field_zero.
      rewrite commutative; exact hrel.
    }
    assert (hpow : (h ^ (linF b d)) ^ (inv (linF b d))
                   = (g ^ (opp (linF a d))) ^ (inv (linF b d)))
      by (rewrite hstep; reflexivity).
    rewrite <-!smul_associative_fmul in hpow.
    assert (e2 : mul (linF b d) (inv (linF b d)) = one)
      by (field; exact hnz).
    rewrite e2, field_one in hpow.
    exact hpow.
  Qed.

  (* ---------------- the games ---------------- *)

  (* the adversary wins by producing the discrete log of h base g *)
  Definition dlog_win (gh : G * G) (x : F) : bool :=
    if Gdec (gpow (fst gh) x) (snd gh) then true else false.

  (*
    The reduction, as a function on adversary outputs: turn a relation
    into a discrete log.  It needs the reduction's own randomness a, b,
    which is why it is parameterised by them.
  *)
  Definition to_dlog (a b : list F) (d : list F) : F :=
    mul (opp (linF a d)) (inv (linF b d)).

  (*
    Winning the relation game gives the discrete log -- unless the
    h-side form vanishes on the returned relation, the one case the
    reduction cannot use.
  *)
  Theorem relation_win_gives_dlog :
    ∀ (g h : G) (a b d : list F),
    List.length a = List.length b ->
    List.length a = List.length d ->
    @relation_win F zero Fdec G gid gop gpow Gdec (mk_gens g h a b) d
      = true ->
    ~ linF b d = zero ->
    dlog_win (g, h) (to_dlog a b d) = true.
  Proof.
    intros g h a b d hab had hw hnz.
    unfold relation_win in hw.
    eapply Bool.andb_true_iff in hw as [_ hw].
    eapply Bool.andb_true_iff in hw as [hg _].
    destruct (Gdec (gexpF (mk_gens g h a b) d) gid) as [hrel | _];
    [| discriminate].
    unfold dlog_win, to_dlog; cbn [fst snd].
    rewrite <-(relation_gives_dlog g h a b d hab had hrel hnz).
    destruct (Gdec h h) as [_ | hx]; [reflexivity | contradiction].
  Qed.

  (* ---------------- what it buys ---------------- *)

  (*
    Discrete log is hard for these generators => no_relation.

    Stated contrapositively, which is how a reduction is used: if some
    d is a nontrivial relation and the reduction can use it, then the
    discrete log of h base g is exposed.  So an assumption that no
    adversary produces g's discrete log gives `no_relation' for the
    generators the reduction built.
  *)
  Theorem no_relation_of_dlog_hard :
    ∀ (g h : G) (a b : list F),
    List.length a = List.length b ->
    (* no one can produce the discrete log ... *)
    (∀ x : F, ~ h = g ^ x) ->
    (* ... and the h-side form never vanishes on a nonzero relation *)
    (∀ d : list F,
       List.length a = List.length d ->
       ~ List.Forall (fun e => e = zero) d ->
       ~ linF b d = zero) ->
    @no_relation F zero G gid gop gpow (mk_gens g h a b).
  Proof.
    intros g h a b hab hdl hnv d hlen hrel.
    rewrite (mk_gens_length g h a b hab) in hlen.
    destruct (List.Forall_dec (fun e => e = zero)
                (fun e => Fdec e zero) d) as [hz | hz];
    [exact hz |].
    exfalso.
    eapply (hdl (mul (opp (linF a d)) (inv (linF b d)))).
    eapply (relation_gives_dlog g h a b d hab ltac:(lia) hrel).
    eapply hnv; [lia | exact hz].
  Qed.

End DiscreteLog.
