From Stdlib Require Import Utf8 List Lia String setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From Compiler Require Dsl.
From GeneralisedSigma Require Import Compression CompressedProtocol
  Circuit Flatten TriplesSound Join LeafJoin LayoutLeaf CircuitLeaf.

Import ListNotations.

(*
  The pipeline, as a function.

  Every stage from an arithmetic statement to a compact commitment was
  already a computable function -- flatten, obs_triples, the CDP
  layout, layout_rows, leaf_state -- and the stages were connected by
  theorems.  What did not exist was anything that *composed* them, so
  "an arbitrary arithmetic statement, compiled" was a chain of results
  rather than something you could run.

  compile_arith is that composition.  Given generators, a batching
  challenge, and an environment, it takes a surface expression to the
  cstate the compressed protocol consumes, together with the witness
  that opens it:

    flatten       the products of secrets become triples
    obs_triples   the triples, evaluated at the witness
    layout_vec    laid out as the three contiguous CDP blocks
    layout_rows   committed as one leaf row
    leaf_state    which is a cstate

  compile_arith_opens is the completeness statement: the witness it
  returns really does open the commitment it returns, so Pi_1 runs on
  the pair with no further obligation.
*)

Section Pipeline.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation copenF := (@copen F zero add mul G gid gop gpow).
  #[local] Notation obs_triplesF := (@obs_triples F add mul opp).
  #[local] Notation flattenF := (@flatten F).
  #[local] Notation layout_vecF := (@layout_vec F).
  #[local] Notation layout_rowsF := (@layout_rows G).
  #[local] Notation layout_pubsF := (@layout_pubs F G gid gop gpow).
  #[local] Notation leaf_stateF := (@leaf_state F zero G gid gop gpow).
  #[local] Notation tri_fvalsF := (@tri_fvals F).
  #[local] Notation tri_gvalsF := (@tri_gvals F).
  #[local] Notation cs_vectorF := (@cs_vector F zero one add mul sub inv).

  (*
    The witness the layout commits to: the flattened statement's
    triples, evaluated at the prover's environment and laid out in
    three blocks.  a0, b0, g0 are the layout's padding slots.
  *)
  Definition arith_witness (a0 b0 g0 : F) (used : list string)
    (penv wenv : string -> F) (e : Dsl.sexpr) : list F :=
    layout_vecF (obs_triplesF penv wenv
                   (snd (fst (flattenF used e)))) a0 b0 g0.

  (* the compact commitment, and the witness that opens it *)
  Definition compile_arith (gs : list G) (rho : F) (a0 b0 g0 : F)
    (used : list string) (penv wenv : string -> F) (e : Dsl.sexpr)
    : (@cstate F G * list F) :=
    let v := arith_witness a0 b0 g0 used penv wenv e in
    (leaf_stateF (List.length gs) rho
       (layout_rowsF gs) (layout_pubsF gs v), v).

  (* the linear residue the flattening leaves behind *)
  Definition arith_residue (used : list string) (e : Dsl.sexpr)
    : Dsl.sexpr :=
    fst (fst (flattenF used e)).

  (* how many multiplication gates the statement needed *)
  Definition arith_gates (used : list string) (e : Dsl.sexpr) : nat :=
    List.length (snd (fst (flattenF used e))).

  Lemma arith_witness_length :
    ∀ (a0 b0 g0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr),
    List.length (arith_witness a0 b0 g0 used penv wenv e)
    = (3 * S (arith_gates used e))%nat.
  Proof.
    intros; unfold arith_witness, arith_gates.
    rewrite layout_vec_length, obs_triples_length; reflexivity.
  Qed.

  (*
    Completeness of the pipeline: the witness it hands back opens the
    commitment it hands back.  The only obligation on the caller is
    that the generator list matches the layout's dimension, which
    arith_witness_length computes.
  *)
  Theorem compile_arith_opens :
    ∀ (gs : list G) (rho : F) (a0 b0 g0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr),
    List.length gs = (3 * S (arith_gates used e))%nat ->
    copenF (fst (compile_arith gs rho a0 b0 g0 used penv wenv e)).
  Proof.
    intros gs rho a0 b0 g0 used penv wenv e hlen.
    unfold compile_arith; cbn [fst].
    eapply (leaf_join_copen (List.length gs) rho _ _
              (arith_witness a0 b0 g0 used penv wenv e)).
    + eapply layout_rows_width; reflexivity.
    + rewrite arith_witness_length; symmetry; exact hlen.
    + eapply layout_leaf_holds.
  Qed.

  (* ---------------- committing the free variables too ---------- *)

  (*
    compile_arith commits the circuit's *wires* -- the CDP layout of
    gate inputs and outputs.  That is everything an arithmetic
    statement needs on its own, but not everything an application
    needs: Bayer-Groth's mix-net, for instance, proves a product
    identity about committed values a and b and then a
    multi-exponentiation using *the same* b as exponents.  If b is not
    in the committed vector there is nothing forcing the two halves to
    speak about the same b, which is precisely the gap join_two_leaves
    exists to close.

    So this variant appends chosen extra values -- the statement's free
    variables, typically -- to the committed vector.  Group equations
    over those positions are then ordinary leaf rows, and
    join_two_leaves binds them to the circuit in one commitment.
  *)
  Definition arith_witness_ext (a0 b0 g0 : F) (used : list string)
    (penv wenv : string -> F) (e : Dsl.sexpr) (extra : list F)
    : list F :=
    (arith_witness a0 b0 g0 used penv wenv e ++ extra)%list.

  Definition compile_arith_ext (gs : list G) (rho : F) (a0 b0 g0 : F)
    (used : list string) (penv wenv : string -> F) (e : Dsl.sexpr)
    (extra : list F) : (@cstate F G * list F) :=
    let v := arith_witness_ext a0 b0 g0 used penv wenv e extra in
    (leaf_stateF (List.length gs) rho
       (layout_rowsF gs) (layout_pubsF gs v), v).

  Lemma arith_witness_ext_length :
    ∀ (a0 b0 g0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr) (extra : list F),
    List.length (arith_witness_ext a0 b0 g0 used penv wenv e extra)
    = (3 * S (arith_gates used e) + List.length extra)%nat.
  Proof.
    intros; unfold arith_witness_ext.
    rewrite List.length_app, arith_witness_length; reflexivity.
  Qed.

  Theorem compile_arith_ext_opens :
    ∀ (gs : list G) (rho : F) (a0 b0 g0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr) (extra : list F),
    List.length gs
      = (3 * S (arith_gates used e) + List.length extra)%nat ->
    copenF (fst (compile_arith_ext gs rho a0 b0 g0 used penv wenv e extra)).
  Proof.
    intros gs rho a0 b0 g0 used penv wenv e extra hlen.
    unfold compile_arith_ext; cbn [fst].
    eapply (leaf_join_copen (List.length gs) rho _ _
              (arith_witness_ext a0 b0 g0 used penv wenv e extra)).
    + eapply layout_rows_width; reflexivity.
    + rewrite arith_witness_ext_length; symmetry; exact hlen.
    + eapply layout_leaf_holds.
  Qed.

  (* ---------------- the layout the product check needs --------- *)

  (*
    compile_arith lays the triples out in three equal blocks.  That is
    the shape Theorem 4's *soundness* is stated over -- triples_sound
    asks for the product check at 2m+2 challenges and concludes the
    triples are genuine -- but it is not a shape an honest prover can
    answer in.

    The reason is degree.  With m gates the f- and g-blocks interpolate
    m+1 points, so f and g have degree m and f*g has degree 2m; an
    h-block of m+1 entries interpolates a polynomial of degree m, which
    agrees with f*g at the m+1 nodes and nowhere else.  Asked for
    h(c) = f(c)*g(c) at a random c, the honest prover fails.

    So the h-block gets its own node list, at least as long as the f-
    and g-blocks together, and cdp_hvals fills it with the true
    products there.  cdp_build_complete then gives the check at *every*
    challenge, which is what makes Pi_cs runnable.  The f- and g-blocks
    are untouched, so the gate values are still read off the shared
    nodes exactly as before.
  *)
  Definition arith_fvals (a0 : F) (used : list string)
    (penv wenv : string -> F) (e : Dsl.sexpr) : list F :=
    tri_fvalsF (obs_triplesF penv wenv (snd (fst (flattenF used e)))) a0.

  Definition arith_gvals (b0 : F) (used : list string)
    (penv wenv : string -> F) (e : Dsl.sexpr) : list F :=
    tri_gvalsF (obs_triplesF penv wenv (snd (fst (flattenF used e)))) b0.

  Definition arith_witness_cs (a0 b0 : F) (used : list string)
    (penv wenv : string -> F) (e : Dsl.sexpr)
    (fnodes gnodes hnodes extra : list F) : list F :=
    cs_vectorF fnodes (arith_fvals a0 used penv wenv e)
               gnodes (arith_gvals b0 used penv wenv e) hnodes extra.

  Lemma arith_fvals_length :
    forall (a0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr),
    List.length (arith_fvals a0 used penv wenv e)
    = S (arith_gates used e).
  Proof.
    intros; unfold arith_fvals, arith_gates.
    rewrite tri_fvals_length, obs_triples_length; reflexivity.
  Qed.

  Lemma arith_gvals_length :
    forall (b0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr),
    List.length (arith_gvals b0 used penv wenv e)
    = S (arith_gates used e).
  Proof.
    intros; unfold arith_gvals, arith_gates.
    rewrite tri_gvals_length, obs_triples_length; reflexivity.
  Qed.

  Lemma arith_witness_cs_length :
    forall (a0 b0 : F) (used : list string)
      (penv wenv : string -> F) (e : Dsl.sexpr)
      (fnodes gnodes hnodes extra : list F),
    List.length (arith_witness_cs a0 b0 used penv wenv e
                   fnodes gnodes hnodes extra)
    = (2 * S (arith_gates used e)
       + List.length hnodes + List.length extra)%nat.
  Proof.
    intros; unfold arith_witness_cs.
    rewrite cs_vector_length, arith_fvals_length, arith_gvals_length; lia.
  Qed.

End Pipeline.
