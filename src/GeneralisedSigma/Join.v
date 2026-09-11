From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange LinearRelation.
From Stdlib Require Import Vector VectorSpec.
From GeneralisedSigma Require Import Compression AmortiseGroup.

Import ListNotations.

(*
  The single-commitment join, core step.

  A leaf of the compiled relation carries m equations over n secrets,

      pub_j = prod_i mat_ji ^ w_i        (j = 1..m),

  while a compact commitment has one target.  Batching under a
  challenge rho collapses them: the generators become the column-wise
  products  ghat_i = prod_j mat_ji ^ rho^j,  and the target becomes
  prod_j pub_j ^ rho^j.

  The step that makes this work is `bgens_gexp': *batching commutes
  with opening*.  Opening the batched generators at w gives the group
  polynomial whose coefficients are the individual openings, evaluated
  at rho -- the exact analogue of Amortise.batch_lin, and the reason
  AmortiseGroup.gpoly_coeffs_id then pins every equation.
*)

Section Join.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field joinfield : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "*" := mul.
  #[local] Infix "+" := add.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation map2F := (Compression.map2).
  #[local] Notation gpevalF := (@gpeval F G gid gop gpow).

  (* ---------------- three facts about multi-exponentiation ------- *)

  Lemma gexp_repeat_gid :
    ∀ (n : nat) (w : list F), gexpF (List.repeat gid n) w = gid.
  Proof.
    induction n as [| n ih]; intros [| x w];
    cbn [List.repeat Compression.gexp]; try reflexivity.
    rewrite vid_identity, ih, left_identity; reflexivity.
  Qed.

  (* opening a pointwise product of generator vectors *)
  Lemma gexp_map2_gop :
    ∀ (a b : list G) (w : list F),
    List.length a = List.length b ->
    gexpF (map2F gop a b) w = (gexpF a w) @ (gexpF b w).
  Proof.
    induction a as [| x a ih]; intros [| y b] [| z w] h;
    cbn in h |- *; try lia;
    try (rewrite left_identity; reflexivity).
    rewrite ih by lia.
    rewrite smul_distributive_vadd.
    eapply gop_AC.
  Qed.

  (* opening a scaled generator vector *)
  Lemma gexp_map_pow :
    ∀ (b : list G) (w : list F) (c : F),
    gexpF (List.map (fun E => E ^ c) b) w = (gexpF b w) ^ c.
  Proof.
    induction b as [| x b ih]; intros [| z w] c;
    cbn [List.map Compression.gexp]; try (rewrite vid_identity; reflexivity).
    rewrite ih.
    rewrite smul_distributive_vadd.
    f_equal.
    rewrite <-!smul_associative_fmul.
    f_equal; field.
  Qed.

  (* ---------------- the batched generators ---------------- *)

  Fixpoint bgens (n : nat) (rho : F) (rows : list (list G)) : list G :=
    match rows with
    | []%list => List.repeat gid n
    | (r :: rows')%list =>
        map2F gop r (List.map (fun E => E ^ rho) (bgens n rho rows'))
    end.

  Lemma bgens_length :
    ∀ (n : nat) (rho : F) (rows : list (list G)),
    List.Forall (fun r => List.length r = n) rows ->
    List.length (bgens n rho rows) = n.
  Proof.
    intros n rho; induction rows as [| r rows ih]; intro h; cbn [bgens].
    + eapply List.repeat_length.
    +
      pose proof (List.Forall_inv h) as hr; cbv beta in hr.
      pose proof (List.Forall_inv_tail h) as hrs.
      rewrite Compression.map2_length
        by (rewrite List.length_map, (ih hrs); lia).
      exact hr.
  Qed.

  (* batching commutes with opening *)
  Theorem bgens_gexp :
    ∀ (n : nat) (rho : F) (rows : list (list G)) (w : list F),
    List.Forall (fun r => List.length r = n) rows ->
    gexpF (bgens n rho rows) w
    = gpevalF (List.map (fun r => gexpF r w) rows) rho.
  Proof.
    intros n rho; induction rows as [| r rows ih]; intros w h;
    cbn [bgens List.map gpeval].
    + eapply gexp_repeat_gid.
    +
      pose proof (List.Forall_inv h) as hr; cbv beta in hr.
      pose proof (List.Forall_inv_tail h) as hrs.
      rewrite gexp_map2_gop
        by (rewrite List.length_map, (bgens_length n rho rows hrs); lia).
      rewrite gexp_map_pow, (ih w hrs); reflexivity.
  Qed.

  (* ---------------- discrepancies ---------------- *)

  Lemma ginv_unique : ∀ a b : G, a @ b = gid -> b = ginv a.
  Proof.
    intros a b h.
    assert (hh : (ginv a) @ (a @ b) = (ginv a) @ gid)
      by (rewrite h; reflexivity).
    rewrite associative, left_inverse, left_identity, right_identity in hh.
    exact hh.
  Qed.

  Lemma ginv_gid : ginv gid = gid.
  Proof. symmetry; eapply ginv_unique, left_identity. Qed.

  Lemma ginv_gpow : ∀ (Q : G) (x : F), (ginv Q) ^ x = ginv (Q ^ x).
  Proof.
    intros Q x; eapply ginv_unique.
    rewrite <-smul_distributive_vadd, right_inverse, vid_identity; reflexivity.
  Qed.

  Lemma ginv_gop : ∀ a b : G, (ginv a) @ (ginv b) = ginv (a @ b).
  Proof.
    intros a b; eapply ginv_unique.
    rewrite gop_AC, !right_inverse, left_identity; reflexivity.
  Qed.

  Lemma gop_ginv_gid : ∀ a b : G, a @ ginv b = gid -> a = b.
  Proof.
    intros a b h.
    assert (hh : (a @ ginv b) @ b = gid @ b) by (rewrite h; reflexivity).
    rewrite <-associative, left_inverse, right_identity, left_identity in hh.
    exact hh.
  Qed.

  (* the coefficientwise discrepancy of two group polynomials *)
  Definition gpsub (A B : list G) : list G :=
    map2F (fun a b => a @ ginv b) A B.

  Lemma gpeval_gpsub :
    ∀ (A B : list G) (x : F), List.length A = List.length B ->
    gpevalF (gpsub A B) x = (gpevalF A x) @ ginv (gpevalF B x).
  Proof.
    unfold gpsub; induction A as [| a A ih]; intros [| b B] x h;
    cbn in h |- *; try lia.
    + rewrite ginv_gid, left_identity; reflexivity.
    +
      rewrite ih by lia.
      rewrite smul_distributive_vadd, ginv_gpow, gop_AC, ginv_gop.
      reflexivity.
  Qed.

  Lemma gpsub_gid_eq :
    ∀ (A B : list G), List.length A = List.length B ->
    List.Forall (fun E => E = gid) (gpsub A B) -> A = B.
  Proof.
    unfold gpsub; induction A as [| a A ih]; intros [| b B] h hf;
    cbn in h |- *; try lia; try reflexivity.
    pose proof (List.Forall_inv hf) as ha; cbv beta in ha.
    rewrite (gop_ginv_gid a b ha),
      (ih B ltac:(lia) (List.Forall_inv_tail hf)); reflexivity.
  Qed.

  (* ---------------- the join ---------------- *)

  (*
    A leaf: m equations pub_j = prod_i mat_ji ^ w_i, as lists.  This is
    exactly Composition.comp_rel_holds on a Leaf, read through
    Vector.to_list.
  *)
  Definition leaf_holds
    (rows : list (list G)) (pubs : list G) (w : list F) : Prop :=
    List.map (fun r => gexpF r w) rows = pubs.

  (* the same claim after batching under rho: one equation *)
  Definition batched_holds (n : nat)
    (rows : list (list G)) (pubs : list G) (rho : F) (w : list F) : Prop :=
    gexpF (bgens n rho rows) w = gpevalF pubs rho.

  (* an honest witness passes the batched check at every challenge *)
  Theorem batch_leaf_complete :
    ∀ (n : nat) (rows : list (list G)) (pubs : list G) (w : list F),
    List.Forall (fun r => List.length r = n) rows ->
    leaf_holds rows pubs w ->
    ∀ rho : F, batched_holds n rows pubs rho w.
  Proof.
    intros n rows pubs w hl hh rho; unfold batched_holds.
    rewrite (bgens_gexp n rho rows w hl).
    unfold leaf_holds in hh; rewrite hh; reflexivity.
  Qed.

  (*
    ... and passing it at m distinct challenges forces every one of the
    m equations.  The batched generators hide no freedom: by
    bgens_gexp the batched opening *is* the group polynomial whose
    coefficients are the individual openings, so agreeing with the
    target polynomial at m points pins the coefficients.
  *)
  Theorem batch_leaf_sound :
    ∀ (n m : nat) (rows : list (list G)) (pubs : list G)
      (w : list F) (rhos : list F),
    List.Forall (fun r => List.length r = n) rows ->
    List.length rows = m -> List.length pubs = m ->
    List.length rhos = m -> List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos -> batched_holds n rows pubs rho w) ->
    leaf_holds rows pubs w.
  Proof.
    intros n m rows pubs w rhos hl hrows hpubs hrhos hnd hb.
    unfold leaf_holds.
    set (A := List.map (fun r => gexpF r w) rows).
    assert (hA : List.length A = m)
      by (subst A; rewrite List.length_map; exact hrows).
    eapply gpsub_gid_eq; [rewrite hA, hpubs; reflexivity |].
    eapply (gpoly_coeffs_id m (gpsub A pubs) rhos hrhos hnd).
    +
      unfold gpsub; rewrite Compression.map2_length
        by (rewrite hA, hpubs; reflexivity); lia.
    +
      intros r hr.
      rewrite gpeval_gpsub by (rewrite hA, hpubs; reflexivity).
      pose proof (hb r hr) as hbr; unfold batched_holds in hbr.
      rewrite (bgens_gexp n r rows w hl) in hbr.
      fold A in hbr; rewrite hbr, right_inverse; reflexivity.
  Qed.

End Join.


(*
  The bridge: `leaf_holds' above is literally the leaf of a compiled
  relation.  Composition.comp_rel_holds on `Leaf m n mat pub' unfolds
  to `mat_eval mat xs = pub', and that vector equation is the list
  statement read through Vector.to_list.
*)
Section JoinVector.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation row_evalC := (@row_eval F G gid gop gpow _).
  #[local] Notation mat_evalC := (@mat_eval F G gid gop gpow _ _).

  (* one layer of row_eval, kept as a lemma because zip_with's
     dependent match does not survive cbn *)
  Lemma row_eval_cons :
    ∀ (k : nat) (a : G) (v1 : Vector.t G k) (b : F) (v2 : Vector.t F k),
    row_evalC (Vector.cons _ a _ v1) (Vector.cons _ b _ v2)
    = (gpow a b) @ (row_evalC v1 v2).
  Proof. intros; reflexivity. Qed.

  Lemma row_eval_gexp :
    ∀ (n : nat) (row : Vector.t G n) (xs : Vector.t F n),
    row_evalC row xs
    = gexpF (Vector.to_list row) (Vector.to_list xs).
  Proof.
    intros n row xs; revert n row xs.
    eapply (Vector.rect2 (fun n row xs =>
      row_evalC row xs
      = gexpF (Vector.to_list row) (Vector.to_list xs))).
    + reflexivity.
    + intros k v1 v2 ih a b.
      rewrite row_eval_cons, ih; reflexivity.
  Qed.

  (* the leaf's rows and target, as lists *)
  Definition leaf_rows {m n : nat} (mat : Vector.t (Vector.t G n) m)
    : list (list G) :=
    List.map (@Vector.to_list G n) (Vector.to_list mat).

  Lemma leaf_rows_length :
    ∀ (m n : nat) (mat : Vector.t (Vector.t G n) m),
    List.Forall (fun r => List.length r = n) (leaf_rows mat).
  Proof.
    intros m n mat; unfold leaf_rows.
    eapply List.Forall_map, List.Forall_forall.
    intros v _; cbv beta.
    eapply VectorSpec.length_to_list.
  Qed.

  Lemma leaf_rows_count :
    ∀ (m n : nat) (mat : Vector.t (Vector.t G n) m),
    List.length (leaf_rows mat) = m.
  Proof.
    intros m n mat; unfold leaf_rows.
    rewrite List.length_map; eapply VectorSpec.length_to_list.
  Qed.

  (* the vector statement and the list statement are the same claim *)
  Theorem leaf_holds_iff :
    ∀ (m n : nat) (mat : Vector.t (Vector.t G n) m)
      (pub : Vector.t G m) (xs : Vector.t F n),
    mat_evalC mat xs = pub
    <-> @leaf_holds F G gid gop gpow
          (leaf_rows mat) (Vector.to_list pub) (Vector.to_list xs).
  Proof.
    intros m n mat pub xs; unfold leaf_holds, leaf_rows.
    rewrite List.map_map.
    assert (hmap : List.map
        (fun r : Vector.t G n => gexpF (Vector.to_list r)
          (Vector.to_list xs)) (Vector.to_list mat)
      = Vector.to_list (mat_evalC mat xs)).
    {
      unfold mat_eval; rewrite VectorSpec.to_list_map.
      eapply List.map_ext; intro r; symmetry; eapply row_eval_gexp.
    }
    rewrite hmap; split; intro h.
    + rewrite h; reflexivity.
    + eapply VectorSpec.to_list_inj; exact h.
  Qed.

End JoinVector.
