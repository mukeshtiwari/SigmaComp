From Stdlib Require Import Utf8 List Lia Vector.
From Algebra Require Import Hierarchy.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl Nizk.
From GeneralisedSigma Require Import Rounds.

Import ListNotations.

(*
  The existing compiler, viewed inside the multi-round framework.

  Rounds.v shows abstractly that ordinary special soundness is the
  (2)-instance of (k1,...,kmu)-special soundness.  This file discharges
  that for the concrete protocol of Compiler/Composition.v: the
  compiled protocol, read as a mu = 1 protocol whose first message is
  the announcement and whose final message is the transcript, is
  (2)-special sound in the sense of Rounds.k_special_sound.

  Two small pieces of glue are needed.

  First, Composition.v expresses "these two transcripts share an
  announcement" with the structural relation comp_same_announcement,
  whereas the tree framework expresses it by the two paths carrying the
  same first message.  ann_eq_iff_same_announcement proves the two
  agree, via Nizk.transcript_ann.

  Second, nothing in a bare tree forces its leaves to be transcripts of
  the announcement labelling the root; ann_consistent says so, and the
  bridge theorem takes it as a hypothesis.  Requiring it inside the
  verifier instead would need decidable equality on announcements,
  which is avoidable.
*)

Section AnnEq.

  Context {F G : Type}.

  (* The structural relation of Composition.v is exactly equality of
     the announcements extracted by Nizk.transcript_ann. *)
  Lemma ann_eq_iff_same_announcement :
    ∀ (r : @comp_rel G) (t t' : @comp_transcript F G r),
    transcript_ann r t = transcript_ann r t'
    <-> @comp_same_announcement F G r t t'.
  Proof.
    induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr];
    intros t t'; cbn.
    + split; intro h; exact h.
    + split.
      ++ intro h; injection h as h1 h2; split;
         [eapply ihl; exact h1 | eapply ihr; exact h2].
      ++ intros (h1 & h2); f_equal;
         [eapply ihl; exact h1 | eapply ihr; exact h2].
    + split.
      ++ intro h; injection h as h1 h2; split;
         [eapply ihl; exact h1 | eapply ihr; exact h2].
      ++ intros (h1 & h2); f_equal;
         [eapply ihl; exact h1 | eapply ihr; exact h2].
  Qed.

End AnnEq.

Section Bridge.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.
  Context
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  (* The instantiation: first message = announcement, challenge = field
     element, final message = the transcript. *)
  Notation Ann r := (@comp_ann_t G r).
  Notation Trs r := (@comp_transcript F G r).

  (* Every leaf of the tree is a transcript of the root's announcement. *)
  Definition ann_consistent (r : @comp_rel G)
    (t : @ttree (Ann r) F (Trs r) [2]%list) : Prop :=
    List.Forall (fun ct => transcript_ann r (snd ct) = fst t) (snd t).

  Definition verify1 (r : @comp_rel G)
    (p : @transcript (Ann r) F (Trs r) 1) : bool :=
    @comp_verify F sub G gid gop gpow Gdec r (snd (fst p)) (snd p).

  (* The compiled protocol is (2)-special sound in the sense of
     Rounds.v, so the existing soundness result is an instance of the
     generalised one rather than something separate. *)
  Theorem comp_is_two_special_sound :
    ∀ (r : @comp_rel G) (t : @ttree (Ann r) F (Trs r) [2]%list),
    wf_tree [2]%list t ->
    ann_consistent r t ->
    tree_accepting [2]%list (verify1 r) t ->
    ∃ w : @comp_witness F G r, @comp_rel_holds F G gid gop gpow r w.
  Proof.
    intros r [a l] (hlen & hnd & _) hcons hacc.
    cbn in hlen.
    destruct l as [| [c z] [| [c' z'] [| ? ?]]]; cbn in hlen; try lia.
    assert (hne : c <> c').
    {
      cbn in hnd.
      inversion hnd as [| ? ? hnin ?]; subst.
      intro heq; eapply hnin; left; symmetry; exact heq.
    }
    unfold tree_accepting in hacc; cbn in hacc.
    inversion hacc as [| ? ? h1 hrest]; subst.
    inversion hrest as [| ? ? h2 hnil]; subst.
    unfold verify1 in h1, h2; cbn in h1, h2.
    cbn in hcons.
    inversion hcons as [| ? ? ha1 hcr]; subst.
    inversion hcr as [| ? ? ha2 hcn]; subst.
    cbn in ha1, ha2.
    eapply (@comp_special_soundness F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Gdec Hvec r c c' z z' hne).
    + eapply ann_eq_iff_same_announcement; rewrite ha1, ha2; reflexivity.
    + exact h1.
    + exact h2.
  Qed.

  (* Note on packaging.  comp_is_two_special_sound is the
     announcement-consistent form of Rounds.k_special_sound: the
     framework's k_special_sound quantifies over *all* well-formed
     accepting trees, whereas a tree whose leaves are transcripts of
     unrelated announcements carries no information here.  Folding the
     consistency check into the verifier, which would let us write
     k_special_sound verbatim, needs decidable equality on
     comp_ann_t r; that is routine but not needed for anything yet. *)

End Bridge.
