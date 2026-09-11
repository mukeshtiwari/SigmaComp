From Stdlib Require Import Utf8 List Lia
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression.

Import ListNotations.

(*
  Stage 5: linearising nonlinear relations.

  This is the half of Attema-Cramer that lets a *linear* pivot prove
  arbitrary circuits, adapting Cramer-Damgard-Pastro.  To certify m
  multiplication triples (alpha_i, beta_i, gamma_i = alpha_i*beta_i) the
  prover packs the alphas and betas into polynomials f and g of degree
  <= m by Shamir sharing, sets h := f*g (degree <= 2m), commits to
  everything in one compact commitment -- note gamma_i = h(i) -- and the
  verifier picks a random c and checks

      h(c) = f(c) * g(c)

  where each of f(c), g(c), h(c) is a *public linear form* on the
  committed vector, by Lagrange interpolation.

  The essential point, and the reason the linear pivot suffices: the
  only multiplication is between three scalars that have been opened in
  the clear.  Nothing proved about the secrets is nonlinear.

  What needs proving is that this random-evaluation check is sound, and
  that reduces to the classical root bound: if h and f*g agree on
  enough distinct points, they agree everywhere.  Lagrange.v already
  supplies roots_bound, padd, psub, pscale and their evaluation and
  length lemmas; the piece it lacks is polynomial multiplication, added
  here.
*)

Section Linearise.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.

  #[local] Notation polyF := (@poly F).
  #[local] Notation pevalF := (@peval F zero add mul).
  #[local] Notation paddF := (@padd F add).
  #[local] Notation psubF := (@psub F sub opp).
  #[local] Notation pscaleF := (@pscale F mul).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation lag_basisF := (@lag_basis F one mul sub inv).
  #[local] Notation lag_interpF := (@lag_interp F zero one add mul sub inv).
  #[local] Notation lag_polyF :=
    (@lag_poly F zero one add mul sub opp inv).
  #[local] Notation lag_poly_lengthF :=
    (@lag_poly_length F zero one add mul sub opp inv).

  (* Polynomial multiplication, in the little-endian (Horner) layout
     that peval uses: peval (c :: p) x = c + x * peval p x. *)
  Fixpoint pmul (p q : polyF) : polyF :=
    match p with
    | []%list => []%list
    | (a :: p')%list => paddF (pscaleF a q) (zero :: pmul p' q)%list
    end.

  Lemma pmul_eval :
    ∀ (p q : polyF) (x : F),
    pevalF (pmul p q) x = pevalF p x * pevalF q x.
  Proof.
    induction p as [| a p ih]; intros q x; cbn [pmul].
    + cbn; field.
    +
      rewrite padd_eval, pscale_eval.
      cbn [peval].
      rewrite ih.
      field.
  Qed.

  Lemma pmul_length :
    ∀ (p q : polyF),
    (List.length (pmul p q) <= List.length p + List.length q)%nat.
  Proof.
    induction p as [| a p ih]; intros q; cbn [pmul].
    + cbn; lia.
    +
      pose proof (@padd_length F add (pscaleF a q) (zero :: pmul p q)%list) as hb.
      pose proof (@pscale_length F mul q a) as hs.
      specialize (ih q).
      cbn [List.length] in hb |- *.
      lia.
  Qed.

  (*
    Soundness of the random-evaluation product check.

    If h agrees with f*g on n distinct points, and both h and f*g have
    degree bounded by n, then h = f*g everywhere.  Contrapositively, a
    prover who committed to an h that is *not* the product is caught
    unless every one of the n challenges lands on a root of the
    difference -- which is the "at most 2m out of q - m" bound of the
    paper, with n = 2m.
  *)
  Theorem product_check_sound :
    ∀ (f g h : polyF) (cs : list F) (n : nat),
    (List.length h <= n)%nat ->
    (List.length f + List.length g <= n)%nat ->
    List.length cs = n ->
    List.NoDup cs ->
    (∀ c, List.In c cs -> pevalF h c = pevalF f c * pevalF g c) ->
    ∀ x, pevalF h x = pevalF f x * pevalF g x.
  Proof.
    intros f g h cs n hh hfg hlen hnd hall x.
    (* the difference polynomial vanishes on all of cs *)
    pose proof (@roots_bound F zero one add mul sub div opp inv Fdec Hfield
      n (psubF h (pmul f g)) cs) as hroots.
    assert (hdiff : ∀ y, pevalF (psubF h (pmul f g)) y = zero).
    {
      eapply hroots.
      +
        pose proof (@psub_length F sub opp h (pmul f g)) as hl.
        pose proof (pmul_length f g) as hm.
        lia.
      + exact hlen.
      + exact hnd.
      +
        intros r hr.
        rewrite psub_eval, pmul_eval.
        rewrite (hall r hr).
        field.
    }
    specialize (hdiff x).
    rewrite psub_eval, pmul_eval in hdiff.
    (* hdiff : h(x) - f(x)*g(x) = 0 *)
    replace (pevalF h x) with
      (add (sub (pevalF h x) (mul (pevalF f x) (pevalF g x)))
           (mul (pevalF f x) (pevalF g x))) by field.
    rewrite hdiff.
    field.
  Qed.

  (*
    The triples are then correct: gamma_i = h(i) and alpha_i = f(i),
    beta_i = g(i), so the identity gives gamma_i = alpha_i * beta_i.
  *)
  Corollary triples_correct :
    ∀ (f g h : polyF) (pts : list F),
    (∀ x, pevalF h x = pevalF f x * pevalF g x) ->
    ∀ i, List.In i pts ->
    pevalF h i = pevalF f i * pevalF g i.
  Proof. intros f g h pts hid i _; exact (hid i). Qed.


  (*
    Evaluation from committed *values* is a public linear form.

    Circuit.eval_is_linear_form reads a polynomial evaluation off a
    committed block of *coefficients*, using the monomial coefficients
    (1, c, c^2, ...).  The layout the linearisation actually wants
    commits to the evaluations alpha_i = f(i) instead, because those
    are the wire values of the circuit.  Reading f(c) from them is
    still a linear form, but with Lagrange rather than monomial
    coefficients -- and, crucially, coefficients determined by the
    *nodes alone*, which is what makes them public.

    That is `lag_interp_linear_form' below.  The shape of the statement
    carries the publicness: lag_coeffs takes the node list, not the
    node-value pairs, so a verifier who knows the interpolation points
    can compute the whole coefficient vector.
  *)

  (* select commutes with map: renaming the entries renames the
     pairing, leaving the combinatorial structure alone *)
  Lemma select_map :
    ∀ (A B : Type) (f : A -> B) (l : list A),
    select (List.map f l)
    = List.map (fun p => (f (fst p), List.map f (snd p))) (select l).
  Proof.
    intros A B f; induction l as [| x l ih]; cbn [List.map select];
    [reflexivity |].
    rewrite ih, !List.map_map; cbn [fst snd]; reflexivity.
  Qed.

  Lemma select_fst :
    ∀ (A : Type) (l : list A), List.map fst (select l) = l.
  Proof.
    intros A; induction l as [| x l ih]; cbn [select List.map];
    [reflexivity |].
    rewrite List.map_map; cbn [fst].
    rewrite <-ih at 2; reflexivity.
  Qed.

  (* a fold of products is a linear form *)
  Lemma fold_is_lin :
    ∀ (A : Type) (f g : A -> F) (l : list A),
    List.fold_right (fun p acc => f p * g p + acc) zero l
    = linF (List.map g l) (List.map f l).
  Proof.
    intros A f g; induction l as [| x l ih]; cbn [List.fold_right List.map];
    [reflexivity |].
    cbn [Compression.lin]; rewrite ih; field.
  Qed.

  (* the Lagrange coefficient vector for a set of nodes, at a point *)
  Definition lag_coeffs (xs : list F) (c : F) : list F :=
    List.map (fun p => lag_basisF (fst p) (snd p) c) (select xs).

  Lemma lag_coeffs_length :
    ∀ (xs : list F) (c : F), List.length (lag_coeffs xs c) = List.length xs.
  Proof.
    intros xs c; unfold lag_coeffs.
    rewrite List.length_map.
    rewrite <-(select_fst F xs) at 2.
    rewrite List.length_map; reflexivity.
  Qed.

  Theorem lag_interp_linear_form :
    ∀ (pts : list (F * F)) (c : F),
    lag_interpF pts c
    = linF (lag_coeffs (List.map fst pts) c) (List.map snd pts).
  Proof.
    intros pts c; unfold lag_interp, lag_coeffs.
    rewrite (select_map (F * F) F fst pts), List.map_map; cbn [fst snd].
    rewrite <-(select_fst (F * F) pts) at 3.
    rewrite List.map_map.
    eapply (fold_is_lin (F * F * list (F * F))
              (fun p => snd (fst p))
              (fun p => lag_basisF (fst (fst p))
                          (List.map fst (snd p)) c)).
  Qed.


  (*
    The product check, on the committed values.

    The prover commits to the evaluations alpha_i, beta_i, gamma_i --
    the wire values -- not to polynomial coefficients.  The verifier
    reads f(c), g(c), h(c) off them as the Lagrange linear forms above
    and checks w = u*v at enough distinct challenges.  Passing forces
    the interpolant of the h-values to be the product of the
    interpolants of the f- and g-values, and hence every multiplication
    triple to be correct.
  *)
  Theorem values_product_check_sound :
    ∀ (fpts gpts hpts : list (F * F)) (cs : list F) (n : nat),
    (List.length hpts <= n)%nat ->
    (List.length fpts + List.length gpts <= n)%nat ->
    List.length cs = n ->
    List.NoDup cs ->
    (∀ c, List.In c cs ->
       linF (lag_coeffs (List.map fst hpts) c) (List.map snd hpts)
       = linF (lag_coeffs (List.map fst fpts) c) (List.map snd fpts)
         * linF (lag_coeffs (List.map fst gpts) c) (List.map snd gpts)) ->
    ∀ x, lag_interpF hpts x = lag_interpF fpts x * lag_interpF gpts x.
  Proof.
    intros fpts gpts hpts cs n hh hfg hlen hnd hall x.
    rewrite <-!lag_poly_eval.
    (* product_check_sound lives in this same section, so its context
       arguments are not yet discharged *)
    eapply (product_check_sound (lag_polyF fpts) (lag_polyF gpts)
              (lag_polyF hpts) cs n).
    + pose proof (lag_poly_lengthF hpts); lia.
    + pose proof (lag_poly_lengthF fpts);
      pose proof (lag_poly_lengthF gpts); lia.
    + exact hlen.
    + exact hnd.
    +
      intros c hc.
      rewrite !lag_poly_eval, !lag_interp_linear_form.
      eapply hall; exact hc.
  Qed.

  (* and so the triples are correct at every interpolation node *)
  Corollary values_triples_correct :
    ∀ (fpts gpts hpts : list (F * F)) (cs : list F) (n : nat),
    (List.length hpts <= n)%nat ->
    (List.length fpts + List.length gpts <= n)%nat ->
    List.length cs = n ->
    List.NoDup cs ->
    List.NoDup (List.map fst fpts) ->
    List.NoDup (List.map fst gpts) ->
    List.NoDup (List.map fst hpts) ->
    (∀ c, List.In c cs ->
       linF (lag_coeffs (List.map fst hpts) c) (List.map snd hpts)
       = linF (lag_coeffs (List.map fst fpts) c) (List.map snd fpts)
         * linF (lag_coeffs (List.map fst gpts) c) (List.map snd gpts)) ->
    ∀ (i alpha beta gamma : F),
    List.In (i, alpha) fpts -> List.In (i, beta) gpts ->
    List.In (i, gamma) hpts ->
    gamma = alpha * beta.
  Proof.
    intros fpts gpts hpts cs n hh hfg hlen hnd hf hg hhn hall
           i alpha beta gamma hif hig hih.
    pose proof (values_product_check_sound fpts gpts hpts cs n
                  hh hfg hlen hnd hall i) as hprod.
    rewrite (lag_interp_eval hpts i gamma hhn hih) in hprod.
    rewrite (lag_interp_eval fpts i alpha hf hif) in hprod.
    rewrite (lag_interp_eval gpts i beta hg hig) in hprod.
    exact hprod.
  Qed.


  (*
    The other direction: an honest prover's h-values really do
    interpolate the product.

    If the committed h-values are the products of the f- and
    g-interpolants at h's own nodes, and there are enough nodes to pin
    the degree, then h's interpolant *is* the product everywhere.  This
    is what makes the reduction complete: the honest layout passes the
    check at every challenge, not merely at the ones sampled.
  *)
  Theorem interp_of_products :
    ∀ (fpts gpts hpts : list (F * F)),
    List.NoDup (List.map fst hpts) ->
    (List.length fpts + List.length gpts <= List.length hpts)%nat ->
    (∀ x y, List.In (x, y) hpts ->
       y = lag_interpF fpts x * lag_interpF gpts x) ->
    ∀ c, lag_interpF hpts c = lag_interpF fpts c * lag_interpF gpts c.
  Proof.
    intros fpts gpts hpts hnd hlen hval c.
    rewrite <-!lag_poly_eval.
    rewrite <-(pmul_eval (lag_polyF fpts) (lag_polyF gpts) c).
    eapply (@poly_unique F zero one add mul sub div opp inv Fdec Hfield
              (lag_polyF hpts)
              (pmul (lag_polyF fpts) (lag_polyF gpts))
              (List.map fst hpts) hnd).
    + pose proof (lag_poly_lengthF hpts); rewrite List.length_map; lia.
    +
      pose proof (pmul_length (lag_polyF fpts) (lag_polyF gpts));
      pose proof (lag_poly_lengthF fpts);
      pose proof (lag_poly_lengthF gpts);
      rewrite List.length_map; lia.
    +
      intros r hr.
      eapply List.in_map_iff in hr.
      destruct hr as ((x, y) & hx & hin); cbn in hx; subst x.
      rewrite pmul_eval, !lag_poly_eval.
      rewrite (lag_interp_eval hpts r y hnd hin).
      eapply hval; exact hin.
  Qed.

End Linearise.
