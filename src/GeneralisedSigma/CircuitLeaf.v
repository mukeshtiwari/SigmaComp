From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Amortise Circuit
  Linearise CompressedProtocol Join AmortiseGroup CircuitSim.

Import ListNotations.

(*
  Pi_cs on a joined leaf: the product check, actually runnable.

  LeafJoin puts a statement's group equations into one commitment, but
  the state it builds has `cform' = 0: a leaf makes no scalar claim, so
  nothing in it constrains the *multiplicative* structure of the
  committed vector.  For a compiled circuit that is the whole content
  -- the flattener's triples are exactly the claim f_i * g_i = h_i --
  and so a leaf alone proves the commitment opens, not that what it
  opens to computes anything.

  This file supplies the missing half.  The three Lagrange forms of
  Circuit.v evaluate the committed blocks at a challenge c, and they
  are *linear*, so they fit in `cform' unchanged.  Batching them under
  a second challenge rho folds the three claims into the single scalar
  claim a cstate can carry, and Pi_1 then settles all three at once.

  Two things make this work and both are already proved:

    - `batch_lin' says the batched form opens to the polynomial whose
      coefficients are the individual openings, so one scalar claim is
      three;
    - `cdp_build_complete' says that when the h-block is built on a
      node list at least as long as the f- and g-blocks together, the
      product check holds at *every* c, not merely at the interpolation
      nodes.

  That length condition is the reason this file exists rather than
  reusing Pipeline's layout directly.  With three equal blocks -- what
  `compile_arith' produces -- f and g have degree m and their product
  has degree 2m, while h interpolates only m+1 points; the check then
  holds exactly on the nodes and fails everywhere else, so an honest
  prover cannot answer a random challenge.  `cs_vector' gives the
  h-block its own longer node list, which is what Attema-Cramer's
  Section 6.1 does and what makes Pi_cs complete.
*)

Section CircuitLeaf.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field circuitleaf_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "@" := gop (at level 40).

  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation pevalF := (@peval F zero add mul).
  #[local] Notation batchF := (@batch F zero add mul).
  #[local] Notation bgensF := (@bgens F G gid gop gpow).
  #[local] Notation gpevalF := (@gpeval F G gid gop gpow).
  #[local] Notation leaf_holdsF := (@leaf_holds F G gid gop gpow).
  #[local] Notation copenF := (@copen F zero add mul G gid gop gpow).
  #[local] Notation pi1_verifyF :=
    (@pi1_verify F zero add mul G gid gop gpow Gdec).
  #[local] Notation pi1_proveF := (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pad_stateF := (@pad_state F zero G gid).
  #[local] Notation pad_scalF := (@pad_scal F zero).
  #[local] Notation cdp_vectorF := (@cdp_vector F).
  #[local] Notation cdp_fformF := (@cdp_fform F zero one mul sub inv).
  #[local] Notation cdp_gformF := (@cdp_gform F zero one mul sub inv).
  #[local] Notation cdp_hformF := (@cdp_hform F zero one mul sub inv).
  #[local] Notation cdp_hvalsF := (@cdp_hvals F zero one add mul sub inv).
  #[local] Notation pics_proveF :=
    (@pics_prove F zero add mul G gid gop gpow).
  #[local] Notation pics_transcriptF := (@pics_transcript F G).

  (* ---------------- forms over a wider vector ---------------- *)

  (*
    The committed vector carries more than the circuit's wires -- the
    mix-net's exponent vector, for one -- so a form that speaks about
    the wires must ignore the rest.  Zeros do that.
  *)
  Definition pad_form (l : list F) (k : nat) : list F :=
    (l ++ List.repeat zero k)%list.

  Lemma pad_form_length :
    ∀ (l : list F) (k : nat),
    List.length (pad_form l k) = (List.length l + k)%nat.
  Proof.
    intros l k; unfold pad_form.
    rewrite List.length_app, List.repeat_length; reflexivity.
  Qed.

  Lemma lin_pad_form :
    ∀ (l w e : list F) (k : nat),
    List.length l = List.length w ->
    linF (pad_form l k) (w ++ e)%list = linF l w.
  Proof.
    intros l w e k h; unfold pad_form.
    rewrite lin_app_F by exact h.
    rewrite lin_zeros; field.
  Qed.

  (* ---------------- the three circuit forms ---------------- *)

  Lemma cdp_fform_length :
    ∀ (fnodes : list F) (ng nh : nat) (c : F),
    List.length (cdp_fformF fnodes ng nh c)
    = (List.length fnodes + ng + nh)%nat.
  Proof.
    intros; unfold cdp_fform.
    rewrite !List.length_app, lag_coeffs_length, !List.repeat_length; lia.
  Qed.

  Lemma cdp_gform_length :
    ∀ (gnodes : list F) (nf nh : nat) (c : F),
    List.length (cdp_gformF nf gnodes nh c)
    = (nf + List.length gnodes + nh)%nat.
  Proof.
    intros; unfold cdp_gform.
    rewrite !List.length_app, lag_coeffs_length, !List.repeat_length; lia.
  Qed.

  Lemma cdp_hform_length :
    ∀ (hnodes : list F) (nf ng : nat) (c : F),
    List.length (cdp_hformF nf ng hnodes c)
    = (nf + ng + List.length hnodes)%nat.
  Proof.
    intros; unfold cdp_hform.
    rewrite !List.length_app, lag_coeffs_length, !List.repeat_length; lia.
  Qed.

  Definition cs_forms (fnodes gnodes hnodes : list F)
    (nf ng nh k : nat) (c : F) : list (list F) :=
    [pad_form (cdp_fformF fnodes ng nh c) k;
     pad_form (cdp_gformF nf gnodes nh c) k;
     pad_form (cdp_hformF nf ng hnodes c) k]%list.

  (* ---------------- the committed vector ---------------- *)

  (*
    The layout, with the h-block built on its own node list so that it
    can carry the product polynomial's full degree, followed by the
    statement's other committed values.
  *)
  Definition cs_vector (fnodes fvals gnodes gvals hnodes extra : list F)
    : list F :=
    (cdp_vectorF fvals gvals
       (cdp_hvalsF fnodes fvals gnodes gvals hnodes) ++ extra)%list.

  Lemma cs_vector_length :
    ∀ (fnodes fvals gnodes gvals hnodes extra : list F),
    List.length (cs_vector fnodes fvals gnodes gvals hnodes extra)
    = (List.length fvals + List.length gvals
       + List.length hnodes + List.length extra)%nat.
  Proof.
    intros; unfold cs_vector, cdp_vector.
    rewrite !List.length_app, cdp_hvals_length; lia.
  Qed.

  (* ---------------- the product check, padded ---------------- *)

  (*
    cdp_build_complete, but over the wider committed vector: the three
    forms are padded to ignore the statement's other values, and the
    identity survives unchanged because the padding contributes zero.

    This is the form an instance wants -- it says the h-form opens to
    the product of what the f- and g-forms open to, at *every*
    challenge, which is what makes the cleartext check z1 * z2 = z3
    something an honest prover can always answer.
  *)
  Theorem cs_product_check :
    ∀ (fnodes fvals gnodes gvals hnodes extra : list F) (c : F),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.NoDup hnodes ->
    (List.length fvals + List.length gvals <= List.length hnodes)%nat ->
    linF (pad_form (cdp_hformF (List.length fvals) (List.length gvals)
                      hnodes c) (List.length extra))
         (cs_vector fnodes fvals gnodes gvals hnodes extra)
    = linF (pad_form (cdp_fformF fnodes (List.length gvals)
                        (List.length hnodes) c) (List.length extra))
           (cs_vector fnodes fvals gnodes gvals hnodes extra)
      * linF (pad_form (cdp_gformF (List.length fvals) gnodes
                          (List.length hnodes) c) (List.length extra))
             (cs_vector fnodes fvals gnodes gvals hnodes extra).
  Proof.
    intros fnodes fvals gnodes gvals hnodes extra c hf hg hnd hle.
    set (base := cdp_vectorF fvals gvals
                   (cdp_hvalsF fnodes fvals gnodes gvals hnodes)).
    assert (hbase : List.length base
                    = (List.length fvals + List.length gvals
                       + List.length hnodes)%nat).
    { subst base; unfold cdp_vector.
      rewrite !List.length_app, cdp_hvals_length; lia. }
    assert (hv : cs_vector fnodes fvals gnodes gvals hnodes extra
                 = (base ++ extra)%list) by reflexivity.
    assert (hfl : List.length (cdp_fformF fnodes (List.length gvals)
                                 (List.length hnodes) c)
                  = List.length base)
      by (rewrite hbase, cdp_fform_length; lia).
    assert (hgl : List.length (cdp_gformF (List.length fvals) gnodes
                                 (List.length hnodes) c)
                  = List.length base)
      by (rewrite hbase, cdp_gform_length; lia).
    assert (hhl : List.length (cdp_hformF (List.length fvals)
                                 (List.length gvals) hnodes c)
                  = List.length base)
      by (rewrite hbase, cdp_hform_length; lia).
    rewrite hv.
    rewrite (lin_pad_form _ base extra (List.length extra) hfl).
    rewrite (lin_pad_form _ base extra (List.length extra) hgl).
    rewrite (lin_pad_form _ base extra (List.length extra) hhl).
    subst base.
    eapply (cdp_build_complete (Fdec := Fdec) fnodes fvals gnodes gvals
              hnodes c hf hg hnd hle).
  Qed.

  (* ---------------- the batched form's value ---------------- *)

  (*
    The payoff.  The batched form, opened at the honest witness, is the
    polynomial whose coefficients are f(c), g(c) and h(c) -- and the
    third is the product of the first two, which is exactly what the
    verifier checks in the clear.
  *)
  Theorem cs_form_value :
    ∀ (fnodes fvals gnodes gvals hnodes extra : list F) (c rho : F),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.NoDup hnodes ->
    (List.length fvals + List.length gvals <= List.length hnodes)%nat ->
    linF (batchF (List.length
                    (cs_vector fnodes fvals gnodes gvals hnodes extra)) rho
            (cs_forms fnodes gnodes hnodes
               (List.length fvals) (List.length gvals)
               (List.length hnodes) (List.length extra) c))
         (cs_vector fnodes fvals gnodes gvals hnodes extra)
    = pevalF
        [linF (pad_form (cdp_fformF fnodes (List.length gvals)
                           (List.length hnodes) c) (List.length extra))
              (cs_vector fnodes fvals gnodes gvals hnodes extra);
         linF (pad_form (cdp_gformF (List.length fvals) gnodes
                           (List.length hnodes) c) (List.length extra))
              (cs_vector fnodes fvals gnodes gvals hnodes extra);
         linF (pad_form (cdp_fformF fnodes (List.length gvals)
                           (List.length hnodes) c) (List.length extra))
              (cs_vector fnodes fvals gnodes gvals hnodes extra)
         * linF (pad_form (cdp_gformF (List.length fvals) gnodes
                             (List.length hnodes) c) (List.length extra))
                (cs_vector fnodes fvals gnodes gvals hnodes extra)]%list
        rho.
  Proof.
    intros fnodes fvals gnodes gvals hnodes extra c rho hf hg hnd hle.
    set (base := cdp_vectorF fvals gvals
                   (cdp_hvalsF fnodes fvals gnodes gvals hnodes)).
    assert (hbase : List.length base
                    = (List.length fvals + List.length gvals
                       + List.length hnodes)%nat).
    { subst base; unfold cdp_vector.
      rewrite !List.length_app, cdp_hvals_length; lia. }
    assert (hv : cs_vector fnodes fvals gnodes gvals hnodes extra
                 = (base ++ extra)%list) by reflexivity.
    (* every form has the committed width *)
    assert (hlen : List.Forall
              (fun l => List.length l
                        = List.length
                            (cs_vector fnodes fvals gnodes gvals hnodes extra))
              (cs_forms fnodes gnodes hnodes (List.length fvals)
                 (List.length gvals) (List.length hnodes)
                 (List.length extra) c)).
    { rewrite cs_vector_length; unfold cs_forms.
      repeat constructor; rewrite pad_form_length;
      [ rewrite cdp_fform_length; lia
      | rewrite cdp_gform_length; lia
      | rewrite cdp_hform_length; lia ]. }
    rewrite (batch_lin _ rho _ _ hlen).
    unfold cs_forms; cbn [List.map].
    (* the h-form opens to the product of the other two *)
    rewrite hv.
    assert (hfl : List.length (cdp_fformF fnodes (List.length gvals)
                                 (List.length hnodes) c)
                  = List.length base)
      by (rewrite hbase, cdp_fform_length; lia).
    assert (hgl : List.length (cdp_gformF (List.length fvals) gnodes
                                 (List.length hnodes) c)
                  = List.length base)
      by (rewrite hbase, cdp_gform_length; lia).
    assert (hhl : List.length (cdp_hformF (List.length fvals)
                                 (List.length gvals) hnodes c)
                  = List.length base)
      by (rewrite hbase, cdp_hform_length; lia).
    rewrite (lin_pad_form _ base extra (List.length extra) hfl).
    rewrite (lin_pad_form _ base extra (List.length extra) hgl).
    rewrite (lin_pad_form _ base extra (List.length extra) hhl).
    subst base.
    rewrite (cdp_build_complete (Fdec := Fdec) fnodes fvals gnodes gvals
               hnodes c hf hg hnd hle).
    reflexivity.
  Qed.

  (* ---------------- the state ---------------- *)

  (*
    A cstate whose scalar claim is the batched circuit form.  The
    target carries the claimed value in the auxiliary base, so opening
    the state proves both that the commitment opens *and* that the form
    takes the claimed value there.
  *)
  Definition cs_state (gens : list G) (k P : G)
    (form : list F) (y : F) : @cstate F G :=
    mkstate gens k form (P @ gpow k y).

  Theorem cs_state_opens :
    ∀ (gens : list G) (k P : G) (form w : list F) (y : F),
    List.length w = List.length gens ->
    P = gexpF gens w ->
    linF form w = y ->
    copenF (cs_state gens k P form y).
  Proof.
    intros gens k P form w y hw hP hy.
    unfold copen, cs_state; cbn [cgens caux cform ctarget].
    exists w; split; [exact hw |].
    rewrite hy, hP; reflexivity.
  Qed.

  (* ---------------- the run ---------------- *)

  Definition cs_run (s : @cstate F G) (w rw : list F)
    (c : F) (cs : list F) : bool :=
    pi1_verifyF (rounds_for (List.length (cgens s)))
      (pad_stateF (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
      (pi1_proveF (rounds_for (List.length (cgens s)))
         (pad_stateF (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
         (pad_scalF (Nat.pow 2 (rounds_for (List.length (cgens s)))) w)
         (pad_scalF (Nat.pow 2 (rounds_for (List.length (cgens s)))) rw)
         c cs).

  Theorem cs_run_true :
    ∀ (gens : list G) (k P : G) (form w rw : list F)
      (y c : F) (cs : list F),
    List.length form = List.length gens ->
    List.length w = List.length gens ->
    List.length rw = List.length gens ->
    P = gexpF gens w ->
    linF form w = y ->
    cs_run (cs_state gens k P form y) w rw c cs = true.
  Proof.
    intros gens k P form w rw y c cs hf hw hr hP hy.
    unfold cs_run, cs_state.
    eapply (pi1_complete_any_dim (mkstate gens k form (P @ gpow k y)));
    cbn [cgens caux cform ctarget].
    + exact hf.
    + exact hw.
    + exact hr.
    + rewrite hy, hP; reflexivity.
  Qed.

  (* ---------------- Pi_cs, verifier included ---------------- *)

  (*
    The verifier CircuitSim never wrote.  Pi_cs's transcript is the
    three revealed evaluations followed by a Pi_1 run; the verifier
    checks z1 * z2 = z3 in the clear and hands the rest to Pi_1.  That
    cleartext multiplication is the only one in the whole protocol.
  *)
  Definition pics_verify (mu : nat) (s : @cstate F G)
    (t : pics_transcriptF mu) : bool :=
    let '(z1, z2, z3, p) := t in
    if Fdec (z1 * z2) z3 then pi1_verifyF mu s p else false.

  Theorem pics_complete :
    ∀ (mu : nat) (s : @cstate F G) (w rw : list F)
      (z1 z2 ch : F) (cs : list F),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length (cform s) = Nat.pow 2 mu ->
    List.length w = Nat.pow 2 mu ->
    List.length rw = Nat.pow 2 mu ->
    gexpF (cgens s) w @ gpow (caux s) (linF (cform s) w) = ctarget s ->
    pics_verify mu s (pics_proveF mu s w rw z1 z2 ch cs) = true.
  Proof.
    intros mu s w rw z1 z2 ch cs hg hl hw hr hopen.
    unfold pics_verify, pics_prove.
    destruct (Fdec (z1 * z2) (z1 * z2)) as [_ | hne]; [| congruence].
    eapply pi1_complete; assumption.
  Qed.

  (* ---------------- the leaf and the circuit, joined ------------ *)

  (*
    The whole statement in one commitment: the group equations batched
    into the generator vector by `bgens', and the circuit's product
    check batched into the scalar form.  One Pi_1 run settles both.
  *)
  Definition csleaf_state (n : nat) (rhol : F) (rows : list (list G))
    (pubs : list G) (k : G) (form : list F) (y : F) : @cstate F G :=
    cs_state (bgensF n rhol rows) k (gpevalF pubs rhol) form y.

  Theorem csleaf_run_true :
    ∀ (n : nat) (rhol : F) (rows : list (list G)) (pubs : list G)
      (k : G) (form w rw : list F) (y c : F) (cs : list F),
    List.Forall (fun r => List.length r = n) rows ->
    List.length form = n ->
    List.length w = n -> List.length rw = n ->
    leaf_holdsF rows pubs w ->
    linF form w = y ->
    cs_run (csleaf_state n rhol rows pubs k form y) w rw c cs = true.
  Proof.
    intros n rhol rows pubs k form w rw y c cs hrows hf hw hr hh hy.
    assert (hg : List.length (bgensF n rhol rows) = n)
      by (eapply bgens_length; exact hrows).
    unfold csleaf_state.
    eapply cs_run_true;
    [ rewrite hg; exact hf
    | rewrite hg; exact hw
    | rewrite hg; exact hr
    | | exact hy ].
    symmetry; eapply (batch_leaf_complete n rows pubs w hrows hh).
  Qed.

End CircuitLeaf.
