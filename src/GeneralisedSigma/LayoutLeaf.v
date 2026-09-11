From Stdlib Require Import Utf8 List Lia PeanoNat setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From Compiler Require Dsl.
From GeneralisedSigma Require Import Rounds Folding Compression
  Linearise CompressedProtocol Circuit Flatten TriplesSound
  Join LeafJoin Binding.

Import ListNotations.

(*
  The CDP layout as a committed leaf.

  TriplesSound.triples_sound takes the layout's three value blocks as
  given.  In a protocol they are not given: they are what a commitment
  opens to.  This file supplies the packaging between the two --
  arranging the layout as leaf rows, and reading an opening back as
  three blocks.

  There is no new mathematics here, and that is the point.  The blocks
  are contiguous (`cdp_vector' is fvals ++ gvals ++ hvals), so
  recovering them from an opening is firstn/skipn, and the widths line
  up so that Join/LeafJoin and Pi_1 apply unchanged.  What it buys is
  that `tri_check' can be stated about a vector the prover is committed
  to rather than about one the theorem assumes.
*)

Section LayoutLeaf.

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
  #[local] Notation gexpC := (@Compression.gexp F G gid gop gpow).
  #[local] Notation leaf_holdsC := (@leaf_holds F G gid gop gpow).
  #[local] Notation vectorC := (@cdp_vector F).
  #[local] Notation tri_fvalsC := (@tri_fvals F).
  #[local] Notation tri_gvalsC := (@tri_gvals F).
  #[local] Notation tri_hvalsC := (@tri_hvals F).

  (* ---------------- reading an opening as three blocks ---------- *)

  Definition blkf (m : nat) (v : list F) : list F := List.firstn m v.
  Definition blkg (m : nat) (v : list F) : list F :=
    List.firstn m (List.skipn m v).
  Definition blkh (m : nat) (v : list F) : list F :=
    List.skipn m (List.skipn m v).

  (*
    The layout's blocks are contiguous, so an opening splits back into
    exactly the three lists it was built from.
  *)
  Lemma firstn_app_exact :
    ∀ (f l : list F), List.firstn (List.length f) (f ++ l)%list = f.
  Proof.
    induction f as [| x f ih]; intro l;
    cbn [List.length List.app List.firstn];
    [reflexivity | rewrite ih; reflexivity].
  Qed.

  Lemma skipn_app_exact :
    ∀ (f l : list F), List.skipn (List.length f) (f ++ l)%list = l.
  Proof.
    induction f as [| x f ih]; intro l;
    cbn [List.length List.app List.skipn];
    [reflexivity | eapply ih].
  Qed.

  Lemma blocks_of_vector :
    ∀ (m : nat) (f g h : list F),
    List.length f = m -> List.length g = m ->
    blkf m (vectorC f g h) = f
    /\ blkg m (vectorC f g h) = g
    /\ blkh m (vectorC f g h) = h.
  Proof.
    intros m f g h hf hg; subst m.
    unfold blkf, blkg, blkh, cdp_vector.
    repeat split.
    + eapply firstn_app_exact.
    + rewrite skipn_app_exact, <-hg; eapply firstn_app_exact.
    + rewrite skipn_app_exact, <-hg; eapply skipn_app_exact.
  Qed.

  (* ---------------- the layout vector ---------------- *)

  Definition layout_vec (ts : list (F * F * F)) (a0 b0 g0 : F) : list F :=
    vectorC (tri_fvalsC ts a0) (tri_gvalsC ts b0) (tri_hvalsC ts g0).

  Lemma layout_vec_length :
    ∀ (ts : list (F * F * F)) (a0 b0 g0 : F),
    List.length (layout_vec ts a0 b0 g0) = (3 * S (List.length ts))%nat.
  Proof.
    intros; unfold layout_vec, cdp_vector.
    rewrite !List.length_app, tri_fvals_length, tri_gvals_length,
      tri_hvals_length; lia.
  Qed.

  Lemma layout_vec_blocks :
    ∀ (ts : list (F * F * F)) (a0 b0 g0 : F),
    blkf (S (List.length ts)) (layout_vec ts a0 b0 g0) = tri_fvalsC ts a0
    /\ blkg (S (List.length ts)) (layout_vec ts a0 b0 g0)
       = tri_gvalsC ts b0
    /\ blkh (S (List.length ts)) (layout_vec ts a0 b0 g0)
       = tri_hvalsC ts g0.
  Proof.
    intros; unfold layout_vec.
    eapply blocks_of_vector;
    [eapply tri_fvals_length | eapply tri_gvals_length].
  Qed.

  (* ---------------- the layout as leaf rows ---------------- *)

  (*
    One commitment to the whole layout vector: a single row of
    generators, one per coordinate.  Being a leaf row is what lets
    join_two_leaves put it in the same cstate as anything else over the
    same secrets.
  *)
  Definition layout_rows (gs : list G) : list (list G) := [gs]%list.

  Definition layout_pubs (gs : list G) (v : list F) : list G :=
    [gexpC gs v]%list.

  Lemma layout_rows_width :
    ∀ (gs : list G) (n : nat),
    List.length gs = n ->
    List.Forall (fun r => List.length r = n) (layout_rows gs).
  Proof. intros gs n h; unfold layout_rows; repeat constructor; exact h. Qed.

  Lemma layout_rows_count :
    ∀ (gs : list G) (v : list F),
    List.length (layout_rows gs) = List.length (layout_pubs gs v).
  Proof. reflexivity. Qed.

  (* the commitment is, by construction, what the layout vector opens *)
  Lemma layout_leaf_holds :
    ∀ (gs : list G) (v : list F),
    leaf_holdsC (layout_rows gs) (layout_pubs gs v) v.
  Proof. reflexivity. Qed.

  (* ---------------- what an opening gives ---------------- *)

  (*
    The packaging theorem.  A witness that opens the layout commitment
    and passes the product check at enough challenges satisfies every
    triple laid out in it.  `tri_check' is now a statement about the
    committed vector: the prover is bound to the blocks it is checked
    on, not merely assumed to be.
  *)
  Theorem layout_triples_of_opening :
    ∀ (ts : list (F * F * F)) (a0 b0 g0 : F) (nodes cs : list F)
      (n : nat) (gs : list G) (w : list F),
    w = layout_vec ts a0 b0 g0 ->
    leaf_holdsC (layout_rows gs) (layout_pubs gs w) w ->
    List.length nodes = S (List.length ts) -> List.NoDup nodes ->
    (2 * S (List.length ts) <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    (∀ c : F, List.In c cs ->
       @tri_check F zero one add mul sub inv ts a0 b0 g0 nodes c) ->
    ∀ a b g : F, List.In (a, b, g) ts -> g = a * b.
  Proof.
    intros ts a0 b0 g0 nodes cs n gs w hw hopen hnl hnd hn hcs hcsnd hchk.
    eapply (triples_sound (Fdec := Fdec) ts a0 b0 g0 nodes cs n);
    assumption.
  Qed.

  (* and hence the flattener's obligations, from a commitment *)
  Theorem obs_hold_of_commitment :
    ∀ (penv wenv : String.string -> F)
      (obs : list (Dsl.sexpr * Dsl.sexpr * String.string))
      (a0 b0 g0 : F) (nodes cs : list F) (n : nat)
      (gs : list G) (w : list F),
    w = layout_vec (@obs_triples F add mul opp penv wenv obs) a0 b0 g0 ->
    leaf_holdsC (layout_rows gs) (layout_pubs gs w) w ->
    List.length nodes = S (List.length obs) -> List.NoDup nodes ->
    (2 * S (List.length obs) <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    (∀ c : F, List.In c cs ->
       @tri_check F zero one add mul sub inv
         (@obs_triples F add mul opp penv wenv obs) a0 b0 g0 nodes c) ->
    @obs_hold F add mul opp penv wenv obs.
  Proof.
    intros penv wenv obs a0 b0 g0 nodes cs n gs w hw hopen
      hnl hnd hn hcs hcsnd hchk.
    eapply (obs_hold_of_layout (Fdec := Fdec) penv wenv obs
              a0 b0 g0 nodes cs n);
    try assumption.
    + rewrite obs_triples_length; exact hnl.
    + rewrite obs_triples_length; exact hn.
  Qed.

  (* ---------------- binding, applied ---------------- *)

  (*
    What binding buys, concretely.  The layout commitment has *fixed*
    generators -- unlike the per-challenge batched generators of
    leaf_state -- so two witnesses opening it are two openings of one
    commitment, and Binding.opening_unique makes them equal.

    This is the hypothesis that theorems like leaf_join_sound carry
    explicitly.  It is now discharged from `no_relation gs' rather than
    assumed: the dependence is on one named assumption about the
    generators, which is exactly what a discrete-log reduction supplies.
  *)
  Theorem layout_opening_unique :
    ∀ (gs : list G) (w w' : list F),
    @no_relation F zero G gid gop gpow gs ->
    List.length gs = List.length w ->
    List.length w = List.length w' ->
    leaf_holdsC (layout_rows gs) (layout_pubs gs w) w ->
    leaf_holdsC (layout_rows gs) (layout_pubs gs w) w' ->
    w = w'.
  Proof.
    intros gs w w' hnr hg hw h1 h2.
    eapply (opening_unique gs w w' hnr hg hw).
    unfold leaf_holds, layout_rows, layout_pubs in h2.
    cbn [List.map] in h2.
    injection h2; intro he; symmetry; exact he.
  Qed.

End LayoutLeaf.
