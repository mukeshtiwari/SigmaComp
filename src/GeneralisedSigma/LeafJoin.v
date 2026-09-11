From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange LinearRelation.
From GeneralisedSigma Require Import
  Compression AmortiseGroup Join CompressedProtocol.
From Stdlib Require Import Vector VectorSpec.

Import ListNotations.

(*
  The single-commitment join.

  Join.v showed that a leaf's m equations become one batched equation.
  This file packages that batched equation as a `cstate' -- the object
  the compressed protocol actually runs on -- so that everything a
  compiled relation asserts travels inside *one* commitment.

  That is the point.  Before this, the linear residue of a flattened
  statement and its triple obligations were two protocols over two
  commitments, with nothing forcing them to speak about the same
  witness.  A cstate has a single target, and `leaf_join_copen' puts
  all m equations into it, so the same z opens all of them or none.
*)

Section LeafJoin.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpC := (@Compression.gexp F G gid gop gpow).
  #[local] Notation linC := (@Compression.lin F zero add mul).
  #[local] Notation bgensC := (@bgens F G gid gop gpow).
  #[local] Notation gpevalC := (@gpeval F G gid gop gpow).
  #[local] Notation leaf_holdsC := (@leaf_holds F G gid gop gpow).
  #[local] Notation batched_holdsC := (@batched_holds F G gid gop gpow).
  #[local] Notation copenC := (@copen F zero add mul G gid gop gpow).
  #[local] Notation pi1_verifyC :=
    (@pi1_verify F zero add mul G gid gop gpow Gdec).
  #[local] Notation pi1_proveC :=
    (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pad_stateC := (@pad_state F zero G gid).
  #[local] Notation pad_scalC := (@pad_scal F zero).

  (* ---------------- the leaf as a single commitment ------------- *)

  (*
    The batched generators, no auxiliary base, and the zero linear
    form: a leaf makes no masked claim, so the `caux ^ lin' factor is
    inert.  The compression rounds still fold this state exactly as
    they fold any other.
  *)
  Definition leaf_state (n : nat) (rho : F)
    (rows : list (list G)) (pubs : list G) : @cstate F G :=
    mkstate (bgensC n rho rows) gid (List.repeat zero n)
            (gpevalC pubs rho).

  Lemma leaf_state_gens :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G),
    List.Forall (fun r => List.length r = n) rows ->
    List.length (cgens (leaf_state n rho rows pubs)) = n.
  Proof.
    intros n rho rows pubs h; cbn [cgens leaf_state].
    eapply bgens_length; exact h.
  Qed.

  Lemma leaf_state_form :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G),
    List.length (cform (leaf_state n rho rows pubs)) = n.
  Proof.
    intros; cbn [cform leaf_state]; eapply List.repeat_length.
  Qed.

  (* the auxiliary factor of a leaf state is the identity *)
  Lemma leaf_state_check :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G)
      (z : list F),
    gexpC (cgens (leaf_state n rho rows pubs)) z
      @ (caux (leaf_state n rho rows pubs))
        ^ (linC (cform (leaf_state n rho rows pubs)) z)
    = gexpC (bgensC n rho rows) z.
  Proof.
    intros; cbn [cgens caux cform leaf_state].
    rewrite vid_identity, right_identity; reflexivity.
  Qed.

  (* opening the leaf state is exactly satisfying the batched equation *)
  Theorem leaf_state_open_iff :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G),
    List.Forall (fun r => List.length r = n) rows ->
    copenC (leaf_state n rho rows pubs)
    <-> (∃ w : list F,
          List.length w = n /\ batched_holdsC n rows pubs rho w).
  Proof.
    intros n rho rows pubs hl; unfold copen, batched_holds.
    rewrite (leaf_state_gens n rho rows pubs hl).
    split; intros [w [hw hop]]; exists w; split; try exact hw.
    + rewrite <-(leaf_state_check n rho rows pubs w); exact hop.
    + rewrite (leaf_state_check n rho rows pubs w); exact hop.
  Qed.

  (* ---------------- completeness ---------------- *)

  (* every equation of the leaf ends up inside the one commitment *)
  Theorem leaf_join_copen :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G)
      (w : list F),
    List.Forall (fun r => List.length r = n) rows ->
    List.length w = n ->
    leaf_holdsC rows pubs w ->
    copenC (leaf_state n rho rows pubs).
  Proof.
    intros n rho rows pubs w hl hw hh.
    eapply (leaf_state_open_iff n rho rows pubs hl).
    exists w; split; [exact hw |].
    eapply batch_leaf_complete; assumption.
  Qed.

  (*
    ... and therefore the compressed protocol runs on it.  The leaf's
    m equations over n secrets are proved by a single Pi_1 execution
    with ceil(log2 n) rounds over one commitment.
  *)
  Corollary leaf_join_complete :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (pubs : list G)
      (w rw : list F) (c : F) (cs : list F),
    List.Forall (fun r => List.length r = n) rows ->
    List.length w = n -> List.length rw = n ->
    leaf_holdsC rows pubs w ->
    pi1_verifyC (rounds_for n)
      (pad_stateC (Nat.pow 2 (rounds_for n)) (leaf_state n rho rows pubs))
      (pi1_proveC (rounds_for n)
        (pad_stateC (Nat.pow 2 (rounds_for n)) (leaf_state n rho rows pubs))
        (pad_scalC (Nat.pow 2 (rounds_for n)) w)
        (pad_scalC (Nat.pow 2 (rounds_for n)) rw) c cs)
    = true.
  Proof.
    intros n rho rows pubs w rw c cs hl hw hr hh.
    pose proof (leaf_join_copen n rho rows pubs w hl hw hh) as [z [hz hop]].
    set (s := leaf_state n rho rows pubs) in *.
    assert (hg : List.length (cgens s) = n)
      by (subst s; eapply leaf_state_gens; exact hl).
    rewrite <-hg.
    eapply (pi1_complete_any_dim s w rw c cs).
    + subst s; rewrite leaf_state_form, hg; reflexivity.
    + rewrite hg; exact hw.
    + rewrite hg; exact hr.
    +
      subst s; rewrite (leaf_state_check n rho rows pubs w).
      eapply batch_leaf_complete; assumption.
  Qed.

  (* ---------------- soundness ---------------- *)

  (*
    The other direction.  A witness that opens the one commitment at m
    distinct challenges satisfies every one of the m equations, so
    nothing was lost by merging them.

    The hypothesis is that the *same* w opens each of the m states.
    Extraction supplies one w per challenge; that they agree is
    binding of the commitment, which lives in the computational layer.
  *)
  Theorem leaf_join_sound :
    ∀ (n m : nat) (rows : list (list G)) (pubs : list G)
      (w : list F) (rhos : list F),
    List.Forall (fun r => List.length r = n) rows ->
    List.length rows = m -> List.length pubs = m ->
    List.length rhos = m -> List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos ->
       gexpC (cgens (leaf_state n rho rows pubs)) w
         @ (caux (leaf_state n rho rows pubs))
           ^ (linC (cform (leaf_state n rho rows pubs)) w)
       = ctarget (leaf_state n rho rows pubs)) ->
    leaf_holdsC rows pubs w.
  Proof.
    intros n m rows pubs w rhos hl hrows hpubs hrhos hnd hop.
    eapply (batch_leaf_sound n m rows pubs w rhos);
    try assumption.
    intros rho hr; unfold batched_holds.
    rewrite <-(leaf_state_check n rho rows pubs w).
    exact (hop rho hr).
  Qed.

  (* the same conclusion about the compiled relation itself *)
  Corollary leaf_join_sound_vector :
    ∀ (m n : nat) (mat : Vector.t (Vector.t G n) m)
      (pub : Vector.t G m) (xs : Vector.t F n) (rhos : list F),
    List.length rhos = m -> List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos ->
       gexpC (cgens (leaf_state n rho (leaf_rows mat)
                       (Vector.to_list pub))) (Vector.to_list xs)
         @ (caux (leaf_state n rho (leaf_rows mat) (Vector.to_list pub)))
           ^ (linC (cform (leaf_state n rho (leaf_rows mat)
                             (Vector.to_list pub))) (Vector.to_list xs))
       = ctarget (leaf_state n rho (leaf_rows mat)
                    (Vector.to_list pub))) ->
    @mat_eval F G gid gop gpow m n mat xs = pub.
  Proof.
    intros m n mat pub xs rhos hrhos hnd hop.
    eapply (leaf_holds_iff m n mat pub xs).
    eapply (leaf_join_sound n m (leaf_rows mat) (Vector.to_list pub)
              (Vector.to_list xs) rhos);
    try assumption.
    + eapply leaf_rows_length.
    + eapply leaf_rows_count.
    + eapply VectorSpec.length_to_list.
  Qed.

  (* ---------------- joining two leaves ---------------- *)

  (*
    This is what the compiler actually needs.  A flattened statement
    splits into two families of equations over the *same* secrets: the
    linear residue, and the multiplication triples the flattening
    introduced.  Compiled separately they are two protocols over two
    commitments, and nothing makes them speak about the same witness.

    Concatenating the rows and batching them together fixes that, and
    costs nothing: `bgens_gexp' never cared how the rows arose.  The
    hypothesis that both families have width n *is* the binding --
    one witness list of length n serves both.
  *)

  Lemma app_split_eq :
    ∀ (A : Type) (l1 l2 r1 r2 : list A),
    List.length l1 = List.length r1 ->
    (l1 ++ l2)%list = (r1 ++ r2)%list -> l1 = r1 /\ l2 = r2.
  Proof.
    induction l1 as [| x l1 ih]; intros l2 [| y r1] r2 hlen h;
    cbn in hlen |- *; try lia.
    + split; [reflexivity | exact h].
    +
      injection h; intros h2 h1; subst y.
      destruct (ih l2 r1 r2 ltac:(lia) h2) as [ha hb]; subst.
      split; reflexivity.
  Qed.

  Theorem leaf_holds_app :
    ∀ (rows1 : list (list G)) (pubs1 : list G)
      (rows2 : list (list G)) (pubs2 : list G) (w : list F),
    List.length rows1 = List.length pubs1 ->
    (leaf_holdsC (rows1 ++ rows2)%list (pubs1 ++ pubs2)%list w
     <-> leaf_holdsC rows1 pubs1 w /\ leaf_holdsC rows2 pubs2 w).
  Proof.
    intros rows1 pubs1 rows2 pubs2 w hlen; unfold leaf_holds.
    rewrite List.map_app; split.
    +
      intro h; eapply app_split_eq; [| exact h].
      rewrite List.length_map; exact hlen.
    + intros [h1 h2]; rewrite h1, h2; reflexivity.
  Qed.

  Lemma forall_width_app :
    ∀ (n : nat) (rows1 rows2 : list (list G)),
    List.Forall (fun r => List.length r = n) rows1 ->
    List.Forall (fun r => List.length r = n) rows2 ->
    List.Forall (fun r => List.length r = n) (rows1 ++ rows2)%list.
  Proof. intros; eapply List.Forall_app; split; assumption. Qed.

  (*
    Both families of equations inside one commitment.  This is the
    statement the compiled shuffle needs: the multi-exponentiation
    rows and the triple rows are proved together or not at all.
  *)
  Theorem join_two_leaves :
    ∀ (n : nat) (rho : F) (rows1 : list (list G)) (pubs1 : list G)
      (rows2 : list (list G)) (pubs2 : list G) (w : list F),
    List.Forall (fun r => List.length r = n) rows1 ->
    List.Forall (fun r => List.length r = n) rows2 ->
    List.length rows1 = List.length pubs1 ->
    List.length w = n ->
    leaf_holdsC rows1 pubs1 w ->
    leaf_holdsC rows2 pubs2 w ->
    copenC (leaf_state n rho (rows1 ++ rows2)%list (pubs1 ++ pubs2)%list).
  Proof.
    intros n rho rows1 pubs1 rows2 pubs2 w h1 h2 hlen hw hh1 hh2.
    eapply (leaf_join_copen n rho _ _ w);
    [eapply forall_width_app; assumption | exact hw |].
    eapply (leaf_holds_app rows1 pubs1 rows2 pubs2 w hlen); split;
    assumption.
  Qed.

  (* one Pi_1 execution, one commitment, both families of equations *)
  Corollary join_two_leaves_complete :
    ∀ (n : nat) (rho : F) (rows1 : list (list G)) (pubs1 : list G)
      (rows2 : list (list G)) (pubs2 : list G) (w rw : list F)
      (c : F) (cs : list F),
    List.Forall (fun r => List.length r = n) rows1 ->
    List.Forall (fun r => List.length r = n) rows2 ->
    List.length rows1 = List.length pubs1 ->
    List.length w = n -> List.length rw = n ->
    leaf_holdsC rows1 pubs1 w ->
    leaf_holdsC rows2 pubs2 w ->
    pi1_verifyC (rounds_for n)
      (pad_stateC (Nat.pow 2 (rounds_for n))
        (leaf_state n rho (rows1 ++ rows2)%list (pubs1 ++ pubs2)%list))
      (pi1_proveC (rounds_for n)
        (pad_stateC (Nat.pow 2 (rounds_for n))
          (leaf_state n rho (rows1 ++ rows2)%list (pubs1 ++ pubs2)%list))
        (pad_scalC (Nat.pow 2 (rounds_for n)) w)
        (pad_scalC (Nat.pow 2 (rounds_for n)) rw) c cs)
    = true.
  Proof.
    intros n rho rows1 pubs1 rows2 pubs2 w rw c cs h1 h2 hlen hw hr hh1 hh2.
    eapply (leaf_join_complete n rho _ _ w rw c cs);
    [eapply forall_width_app; assumption | exact hw | exact hr |].
    eapply (leaf_holds_app rows1 pubs1 rows2 pubs2 w hlen); split;
    assumption.
  Qed.

  (*
    And the converse, which is the point.  A witness opening the single
    commitment at m distinct challenges satisfies *both* families.
    There is no way to satisfy the residue with one witness and the
    triples with another: the commitment admits only one z.
  *)
  Theorem join_two_leaves_sound :
    ∀ (n m : nat) (rows1 : list (list G)) (pubs1 : list G)
      (rows2 : list (list G)) (pubs2 : list G)
      (w : list F) (rhos : list F),
    List.Forall (fun r => List.length r = n) rows1 ->
    List.Forall (fun r => List.length r = n) rows2 ->
    List.length rows1 = List.length pubs1 ->
    List.length (rows1 ++ rows2)%list = m ->
    List.length (pubs1 ++ pubs2)%list = m ->
    List.length rhos = m -> List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos ->
       gexpC (cgens (leaf_state n rho (rows1 ++ rows2)%list
                       (pubs1 ++ pubs2)%list)) w
         @ (caux (leaf_state n rho (rows1 ++ rows2)%list
                    (pubs1 ++ pubs2)%list))
           ^ (linC (cform (leaf_state n rho (rows1 ++ rows2)%list
                             (pubs1 ++ pubs2)%list)) w)
       = ctarget (leaf_state n rho (rows1 ++ rows2)%list
                    (pubs1 ++ pubs2)%list)) ->
    leaf_holdsC rows1 pubs1 w /\ leaf_holdsC rows2 pubs2 w.
  Proof.
    intros n m rows1 pubs1 rows2 pubs2 w rhos h1 h2 hlen hrm hpm hrhos
      hnd hop.
    eapply (leaf_holds_app rows1 pubs1 rows2 pubs2 w hlen).
    eapply (leaf_join_sound n m _ _ w rhos);
    try assumption.
    eapply forall_width_app; assumption.
  Qed.

End LeafJoin.
