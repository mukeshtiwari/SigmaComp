From Stdlib Require Import Utf8 List Lia Permutation
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Amortise RootsMultiset.

Import ListNotations.

(*
  The Bayer-Groth shuffle argument.

  The prover commits to vectors a and b and convinces the verifier that

      prod_i (y*a_i + b_i - z) = prod_i (y*c_i + d_i - z)

  for challenges y and z, where (c, d) is the public intended list --
  in the shuffle itself c_i = i and d_i = x^i.  The claim is that this
  forces (a_i, b_i) to be a *permutation* of (c_i, d_i).

  The argument separates cleanly into the two challenges.

  In z, the identity says two products of linear factors agree, and
  `roots_prod_multiset' turns that into a multiset equality of the
  values y*a_i + b_i.  That is the hard half and it lives in
  RootsMultiset.v.

  In y, the multiset equality of *values* must be upgraded to a
  multiset equality of *pairs*.  That is exactly the statement that
  p |-> y*p1 + p2 is injective on the pairs in play, and
  `perm_map_inj' does the rest.

  Where the probability enters is therefore isolated to one place:
  whether y separates the pairs.  `bad_y_unique' pins that down --
  each pair of distinct pairs rules out at most one y -- so among n
  claimed and n intended pairs at most n^2 choices of y are bad, and
  the soundness error of this step is at most n^2/|F|.  No probability
  is used here; the condition is a hypothesis, as elsewhere in this
  development.
*)

Section Shuffle.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field shufflefield : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation roots_prodF :=
    (@roots_prod F zero one add mul opp).

  (* ---------------- pairs from values ---------------- *)

  (*
    A permutation of images lifts to a permutation of sources, as soon
    as the map is injective on the elements actually present.
  *)
  Lemma perm_map_inj :
    ∀ (A B : Type) (f : A -> B) (P Q : list A),
    (∀ p q, List.In p P -> List.In q Q -> f p = f q -> p = q) ->
    Permutation (List.map f P) (List.map f Q) ->
    Permutation P Q.
  Proof.
    intros A B f P; induction P as [| p P ih]; intros Q hinj hperm.
    +
      destruct Q as [| q Q]; [constructor |].
      exfalso; cbn [List.map] in hperm.
      eapply Permutation_nil_cons; exact hperm.
    +
      assert (hin : List.In (f p) (List.map f Q)).
      {
        eapply Permutation_in; [exact hperm |].
        cbn [List.map]; left; reflexivity.
      }
      eapply List.in_map_iff in hin as [q [hfq hq]].
      assert (hpq : p = q).
      {
        eapply hinj;
        [ cbn [List.In]; left; reflexivity | exact hq
        | symmetry; exact hfq].
      }
      subst q.
      destruct (List.in_split p Q hq) as [Q1 [Q2 hQ]]; subst Q.
      eapply Permutation_trans; [| eapply Permutation_middle].
      constructor.
      eapply ih.
      -
        intros u v hu hv; eapply hinj; [cbn [List.In]; right; exact hu |].
        eapply List.in_or_app.
        eapply List.in_app_or in hv as [hv | hv];
        [left; exact hv | right; cbn [List.In]; right; exact hv].
      -
        rewrite List.map_app.
        eapply (Permutation_cons_inv (a := f p)).
        eapply Permutation_trans; [exact hperm |].
        rewrite List.map_app; cbn [List.map].
        symmetry; eapply Permutation_middle.
  Qed.

  (* ---------------- the separating challenge ---------------- *)

  Definition lift (y : F) (p : F * F) : F := y * fst p + snd p.

  (*
    Two distinct pairs are confused by at most one y.  This is the
    whole quantitative content of the y challenge: with n claimed and
    n intended pairs there are at most n^2 bad values.
  *)
  Lemma bad_y_unique :
    ∀ (p q : F * F) (y1 y2 : F),
    y1 <> y2 -> lift y1 p = lift y1 q -> lift y2 p = lift y2 q -> p = q.
  Proof.
    intros [p1 p2] [q1 q2] y1 y2 hy h1 h2.
    unfold lift in h1, h2; cbn [fst snd] in h1, h2.
    assert (hd : (y1 - y2) * (p1 - q1)
      = ((y1 * p1 + p2) - (y1 * q1 + q2))
        - ((y2 * p1 + p2) - (y2 * q1 + q2))) by field.
    rewrite h1, h2 in hd.
    assert (hz : (y1 - y2) * (p1 - q1) = zero) by (rewrite hd; field).
    destruct (mul_zero_factor (Fdec := Fdec) _ _ hz) as [hl | hr].
    +
      exfalso; eapply hy.
      replace y1 with ((y1 - y2) + y2) by field; rewrite hl; field.
    +
      assert (hp1 : p1 = q1)
        by (replace p1 with ((p1 - q1) + q1) by field;
            rewrite hr; field).
      subst p1.
      assert (hp2 : p2 = q2)
        by (replace p2 with ((y1 * q1 + p2) - y1 * q1) by field;
            rewrite h1; field).
      subst p2; reflexivity.
  Qed.

  (*
    The separation condition, decided.  It quantifies over two finite
    lists, so for a concrete instance it is a computation; making that
    computation available is what lets an example discharge the
    hypothesis by `reflexivity' instead of by case analysis.
  *)
  Definition pair_eqb (p q : F * F) : bool :=
    if Fdec (fst p) (fst q)
    then (if Fdec (snd p) (snd q) then true else false)
    else false.

  Lemma pair_eqb_true : ∀ (p q : F * F), pair_eqb p q = true -> p = q.
  Proof.
    intros [p1 p2] [q1 q2]; unfold pair_eqb; cbn [fst snd].
    destruct (Fdec p1 q1) as [h1 | h1]; [| discriminate].
    destruct (Fdec p2 q2) as [h2 | h2]; [| discriminate].
    intros _; subst; reflexivity.
  Qed.

  Definition sep_check (y : F) (P Q : list (F * F)) : bool :=
    List.forallb (fun p => List.forallb (fun q =>
      if Fdec (lift y p) (lift y q) then pair_eqb p q else true) Q) P.

  Lemma sep_check_sound :
    ∀ (y : F) (P Q : list (F * F)),
    sep_check y P Q = true ->
    ∀ p q, List.In p P -> List.In q Q -> lift y p = lift y q -> p = q.
  Proof.
    intros y P Q h p q hp hq he; unfold sep_check in h.
    rewrite List.forallb_forall in h.
    specialize (h p hp); rewrite List.forallb_forall in h.
    specialize (h q hq).
    destruct (Fdec (lift y p) (lift y q)) as [_ | hn]; [| contradiction].
    eapply pair_eqb_true; exact h.
  Qed.

  (* the other two finite side conditions, likewise decided *)
  Fixpoint nodup_check (l : list F) : bool :=
    match l with
    | []%list => true
    | (x :: r)%list =>
        andb (negb (List.existsb
                (fun y => if Fdec x y then true else false) r))
             (nodup_check r)
    end.

  Lemma nodup_check_sound :
    ∀ (l : list F), nodup_check l = true -> List.NoDup l.
  Proof.
    induction l as [| x l ih]; intro h; [constructor |].
    cbn [nodup_check] in h.
    eapply Bool.andb_true_iff in h as [h1 h2].
    constructor; [| eapply ih; exact h2].
    intro hin.
    eapply Bool.negb_true_iff, Bool.not_true_iff_false in h1.
    eapply h1, List.existsb_exists.
    exists x; split; [exact hin |].
    destruct (Fdec x x) as [_ | hn]; [reflexivity | contradiction].
  Qed.

  Lemma forallb_dec_sound :
    ∀ (l : list F) (f g : F -> F),
    List.forallb (fun z => if Fdec (f z) (g z) then true else false) l
    = true ->
    ∀ z : F, List.In z l -> f z = g z.
  Proof.
    intros l f g h z hz.
    rewrite List.forallb_forall in h; specialize (h z hz).
    destruct (Fdec (f z) (g z)) as [he | _]; [exact he | discriminate].
  Qed.

  (* ---------------- the shuffle soundness lemma ---------------- *)

  (*
    The claimed pairs are a permutation of the intended ones.

    The two hypotheses are exactly the two challenges: `hsep' is that
    y separates the pairs in play, and `hz' is the product identity in
    z, read as an identity of coefficient lists.
  *)
  Theorem shuffle_pairs_sound :
    ∀ (P Q : list (F * F)) (y : F),
    List.length P = List.length Q ->
    (∀ p q, List.In p P -> List.In q Q -> lift y p = lift y q -> p = q) ->
    roots_prodF (List.map (lift y) P)
    = roots_prodF (List.map (lift y) Q) ->
    Permutation P Q.
  Proof.
    intros P Q y hlen hsep hz.
    eapply (perm_map_inj (F * F) F (lift y) P Q hsep).
    eapply (roots_prod_multiset (Fdec := Fdec));
    [rewrite !List.length_map; exact hlen | exact hz].
  Qed.

  (*
    The same statement in the shape the shuffle uses it: the committed
    vectors a, b against the public intended vectors c, d.  For the
    Bayer-Groth shuffle c is (1,...,n) and d is (x^1,...,x^n), but
    nothing here depends on that.
  *)
  Corollary shuffle_sound :
    ∀ (a b c d : list F) (y : F),
    List.length a = List.length b ->
    List.length c = List.length d ->
    List.length a = List.length c ->
    (∀ p q, List.In p (List.combine a b) -> List.In q (List.combine c d) ->
       lift y p = lift y q -> p = q) ->
    roots_prodF (List.map (lift y) (List.combine a b))
    = roots_prodF (List.map (lift y) (List.combine c d)) ->
    Permutation (List.combine a b) (List.combine c d).
  Proof.
    intros a b c d y hab hcd hac hsep hz.
    eapply (shuffle_pairs_sound _ _ y); try assumption.
    rewrite !List.length_combine; lia.
  Qed.

  (* ---------------- what an extractor actually gets -------------- *)

  (*
    The bridge.  `shuffle_pairs_sound' consumes an equality of
    *coefficient lists*, but a prover proves the product identity at
    *challenges*: one scalar equation per transcript.  Rewinding
    supplies n+1 distinct z, and that is enough, because the
    difference of the two products has degree at most n and
    poly_coeffs_zero turns n+1 distinct roots into vanishing
    coefficients.

    (Both products are monic, so their difference actually has degree
    below n and n distinct challenges would do.  Exploiting that saves
    one transcript at the cost of carrying the leading coefficient
    through the argument, which is not worth it here.)
  *)
  Theorem shuffle_prod_to_coeffs :
    ∀ (us vs zs : list F),
    List.length us = List.length vs ->
    List.length zs = S (List.length us) ->
    List.NoDup zs ->
    (∀ z : F, List.In z zs ->
       List.fold_right (fun u acc => (z - u) * acc) one us
       = List.fold_right (fun v acc => (z - v) * acc) one vs) ->
    roots_prodF us = roots_prodF vs.
  Proof.
    intros us vs zs hlen hzs hnd h.
    eapply psub_zero_eq;
    [rewrite !roots_prod_length, hlen; reflexivity |].
    eapply (poly_coeffs_zero (Fdec := Fdec)
              (S (List.length us)) _ zs hzs hnd).
    +
      pose proof (psub_length (sub := sub) (opp := opp) (roots_prodF us) (roots_prodF vs)) as hl.
      rewrite !roots_prod_length, hlen in hl; lia.
    +
      intros r hr.
      rewrite psub_eval, !roots_prod_eval, (h r hr); field.
  Qed.

  (*
    The shuffle lemma in the shape special soundness delivers it: n+1
    transcripts at distinct z, and one y that separates the pairs.
  *)
  Theorem shuffle_extract_sound :
    ∀ (P Q : list (F * F)) (y : F) (zs : list F),
    List.length P = List.length Q ->
    (∀ p q, List.In p P -> List.In q Q -> lift y p = lift y q -> p = q) ->
    List.length zs = S (List.length P) ->
    List.NoDup zs ->
    (∀ z : F, List.In z zs ->
       List.fold_right (fun u acc => (z - u) * acc) one
         (List.map (lift y) P)
       = List.fold_right (fun u acc => (z - u) * acc) one
         (List.map (lift y) Q)) ->
    Permutation P Q.
  Proof.
    intros P Q y zs hlen hsep hzs hnd h.
    eapply (shuffle_pairs_sound P Q y hlen hsep).
    eapply (shuffle_prod_to_coeffs _ _ zs);
    [ rewrite !List.length_map; exact hlen
    | rewrite List.length_map; exact hzs
    | exact hnd | exact h].
  Qed.

End Shuffle.
