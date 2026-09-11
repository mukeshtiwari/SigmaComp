From Stdlib Require Import Utf8 List Lia Permutation
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Amortise.

Import ListNotations.

(*
  A product of linear factors determines its roots as a *multiset*.

  This is the mathematical core of the Bayer-Groth shuffle argument.
  There the prover shows

      prod_i (y*a_i + b_i - z) = prod_i (y*i + x^i - z),

  and the whole force of it is that two monic polynomials which split
  into linear factors and are equal must have the same roots with the
  same multiplicities -- so the a_i and b_i are a permutation of the
  intended values rather than merely summing or multiplying to the
  right thing.  Nothing in the amortisation or the join supplies this.

  Working with *coefficient lists* rather than evaluations is what
  makes it come out.  Over a small field a polynomial identity cannot
  be recovered from pointwise agreement (x^q - x vanishes everywhere),
  and the peeling step -- divide both sides by (X - u) -- is exact on
  coefficients but only holds away from u on evaluations, which is
  precisely the hypothesis the induction would need to carry.

  Two facts about `mulXa a' (multiplication by X - a) do all the work:

    mulXa_inj   -- it is injective, so a common factor cancels.  The
                   short proof is that `quot a' inverts it exactly.
    mulXa_swap  -- factors commute, so a root can be pulled out of the
                   middle of the list.  Proved coefficientwise, since
                   the coefficients of (X-a)(X-b)p are visibly
                   symmetric in a and b while the list recursion is
                   not.
*)

Section RootsMultiset.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field rootsfield : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation polyF := (@poly F).
  #[local] Notation pevalF := (@peval F zero add mul).
  #[local] Notation paddF := (@padd F add).
  #[local] Notation pscaleF := (@pscale F mul).
  #[local] Notation quotF := (@quot F zero add mul).
  #[local] Notation mulXaF := (@mulXa F zero add mul opp).

  (* ---------------- mulXa is injective ---------------- *)

  Lemma quot_cons_ne :
    ∀ (a x : F) (T : polyF),
    T <> []%list -> quotF a (x :: T)%list = (pevalF T a :: quotF a T)%list.
  Proof. intros a x [| t0 T] h; [contradiction | reflexivity]. Qed.

  (* quot never looks at the head, so adding to it changes nothing *)
  Lemma quot_padd_head :
    ∀ (a c : F) (Q : polyF),
    Q <> []%list -> quotF a (paddF [c]%list Q) = quotF a Q.
  Proof.
    intros a c [| q0 Q] h; [contradiction |].
    cbn [padd]; destruct Q as [| q1 Q]; reflexivity.
  Qed.

  (* one layer of mulXa, with the constant term moved out front *)
  Lemma mulXa_cons2 :
    ∀ (a v : F) (Q : polyF),
    mulXaF a (v :: Q)%list
    = ((opp a * v) :: paddF [v]%list (mulXaF a Q))%list.
  Proof.
    intros a v Q.
    rewrite mulXa_cons; unfold mulXa; rewrite padd_shift.
    f_equal; try field; try reflexivity.
  Qed.

  (* division by (X - a) undoes multiplication by it, on the nose *)
  Lemma quot_mulXa :
    ∀ (a : F) (p : polyF), quotF a (mulXaF a p) = p.
  Proof.
    intros a; induction p as [| c p ih].
    + unfold mulXa, pscale; cbn [List.map padd quot]; reflexivity.
    +
      assert (hne : paddF [c]%list (mulXaF a p) <> []%list).
      {
        destruct (mulXaF a p) as [| m0 M] eqn:hm.
        - exfalso; eapply (mulXa_nonempty a p); exact hm.
        - cbn [padd]; discriminate.
      }
      rewrite mulXa_cons2, (quot_cons_ne a (opp a * c) _ hne).
      f_equal.
      -
        rewrite padd_eval, mulXa_eval; cbn [peval]; field.
      -
        rewrite quot_padd_head by (eapply mulXa_nonempty); exact ih.
  Qed.

  Lemma mulXa_inj :
    ∀ (a : F) (p q : polyF), mulXaF a p = mulXaF a q -> p = q.
  Proof.
    intros a p q h.
    rewrite <-(quot_mulXa a p), <-(quot_mulXa a q), h; reflexivity.
  Qed.

  (* ---------------- factors commute ---------------- *)

  Lemma padd_length_max :
    ∀ (p q : polyF),
    List.length (paddF p q)
    = Nat.max (List.length p) (List.length q).
  Proof.
    induction p as [| c p ih]; intros [| d q]; cbn [padd List.length];
    try lia.
    rewrite ih; lia.
  Qed.

  Lemma mulXa_length :
    ∀ (a : F) (p : polyF),
    List.length (mulXaF a p) = S (List.length p).
  Proof.
    intros a p; unfold mulXa.
    rewrite padd_length_max, pscale_length; cbn [List.length]; lia.
  Qed.

  Lemma padd_nth :
    ∀ (p q : polyF) (k : nat),
    List.nth k (paddF p q) zero
    = List.nth k p zero + List.nth k q zero.
  Proof.
    induction p as [| c p ih]; intros [| d q] [| k];
    cbn [padd List.nth]; try field.
    eapply ih.
  Qed.

  Lemma pscale_nth :
    ∀ (c : F) (p : polyF) (k : nat),
    List.nth k (pscaleF c p) zero = c * List.nth k p zero.
  Proof.
    intros c; induction p as [| x p ih]; intros [| k];
    unfold pscale in *; cbn [List.map List.nth]; try field.
    eapply ih.
  Qed.

  Lemma mulXa_nth0 :
    ∀ (a : F) (p : polyF),
    List.nth 0 (mulXaF a p) zero = opp a * List.nth 0 p zero.
  Proof.
    intros a p; unfold mulXa.
    rewrite padd_nth, pscale_nth; cbn [List.nth]; field.
  Qed.

  Lemma mulXa_nthS :
    ∀ (a : F) (p : polyF) (k : nat),
    List.nth (S k) (mulXaF a p) zero
    = opp a * List.nth (S k) p zero + List.nth k p zero.
  Proof.
    intros a p k; unfold mulXa.
    rewrite padd_nth, pscale_nth; cbn [List.nth]; field.
  Qed.

  (*
    (X-a)(X-b)p = (X-b)(X-a)p.  Coefficientwise the two sides are
    visibly the same -- coefficient k is
    a*b*p_k - (a+b)*p_{k-1} + p_{k-2} -- while the list recursion
    hides that symmetry, so nth_ext is the right tool.
  *)
  Lemma mulXa_swap :
    ∀ (a b : F) (p : polyF),
    mulXaF a (mulXaF b p) = mulXaF b (mulXaF a p).
  Proof.
    intros a b p.
    eapply (List.nth_ext _ _ zero zero).
    + rewrite !mulXa_length; reflexivity.
    +
      intros k _; destruct k as [| [| k]].
      - rewrite !mulXa_nth0; field.
      - rewrite !mulXa_nthS, !mulXa_nth0; field.
      - rewrite !mulXa_nthS; field.
  Qed.

  (* ---------------- the product of linear factors -------------- *)

  Fixpoint roots_prod (us : list F) : polyF :=
    match us with
    | []%list => [one]%list
    | (u :: us')%list => mulXaF u (roots_prod us')
    end.

  Lemma roots_prod_length :
    ∀ (us : list F),
    List.length (roots_prod us) = S (List.length us).
  Proof.
    induction us as [| u us ih]; cbn [roots_prod List.length].
    + reflexivity.
    + rewrite mulXa_length, ih; reflexivity.
  Qed.

  Lemma roots_prod_eval :
    ∀ (us : list F) (z : F),
    pevalF (roots_prod us) z
    = List.fold_right (fun u acc => (z - u) * acc) one us.
  Proof.
    induction us as [| u us ih]; intro z;
    cbn [roots_prod List.fold_right].
    + cbn [peval]; field.
    + rewrite mulXa_eval, ih; reflexivity.
  Qed.

  (* a root may be pulled out of the middle *)
  Lemma roots_prod_move :
    ∀ (vs1 : list F) (u : F) (vs2 : list F),
    roots_prod (vs1 ++ u :: vs2)%list
    = mulXaF u (roots_prod (vs1 ++ vs2)%list).
  Proof.
    induction vs1 as [| v vs1 ih]; intros u vs2; cbn [List.app roots_prod].
    + reflexivity.
    + rewrite ih, mulXa_swap; reflexivity.
  Qed.

  (* over an integral domain a vanishing product has a vanishing factor *)
  Lemma prod_zero_in :
    ∀ (vs : list F) (u : F),
    List.fold_right (fun v acc => (u - v) * acc) one vs = zero ->
    List.In u vs.
  Proof.
    induction vs as [| v vs ih]; intros u h; cbn [List.fold_right] in h.
    + exfalso; eapply (zero_neq_one (eq := @eq F)); symmetry; exact h.
    +
      destruct (mul_zero_factor (Fdec := Fdec) _ _ h) as [hl | hr].
      - left; replace u with ((u - v) + v) by field.
        rewrite hl; field.
      - right; eapply ih; exact hr.
  Qed.

  (*
    The theorem.  Two products of linear factors are equal only if
    their roots agree as multisets.
  *)
  Theorem roots_prod_multiset :
    ∀ (us vs : list F),
    List.length us = List.length vs ->
    roots_prod us = roots_prod vs ->
    Permutation us vs.
  Proof.
    induction us as [| u us ih]; intros vs hlen h.
    + destruct vs as [| v vs]; [constructor | cbn in hlen; lia].
    +
      (* u is a root on the left, hence a root on the right *)
      assert (hz : pevalF (roots_prod vs) u = zero).
      {
        rewrite <-h; cbn [roots_prod]; rewrite mulXa_eval; field.
      }
      rewrite roots_prod_eval in hz.
      destruct (List.in_split u vs (prod_zero_in vs u hz))
        as [vs1 [vs2 hvs]].
      subst vs.
      rewrite roots_prod_move in h; cbn [roots_prod] in h.
      pose proof (mulXa_inj u _ _ h) as h'.
      eapply Permutation_trans; [| eapply Permutation_middle].
      constructor.
      eapply ih; [| exact h'].
      rewrite List.length_app in hlen |- *.
      cbn [List.length] in hlen; lia.
  Qed.

End RootsMultiset.
