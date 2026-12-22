From Stdlib Require Import Setoid
  Lia Vector Utf8 Bool Permutation.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Utility Require Import
  Util.
From Crypto Require Import
  Sigma.
From Compiler Require Import
  LinearRelation Composition TranscriptZK Dsl Nizk.
From GeneralisedSigma Require Import
  Rounds SigmaInstance.
From Typed Require Import
  Session Package.

(*
  The compiled protocols of Compiler/Composition.v as typed packages.

  Composition.comp_transcript mixes announcement and response.  A
  package (Package.sigma_pkg) needs them apart: the announcement is
  the first message, the response the third.  The split uses what
  Nizk.v already has,

      announcement   comp_ann_t r   via transcript_ann r
      response       compact_t r    via compact_proj r

  and the join that Nizk.v does not have: comp_join r a z rebuilds a
  transcript from a *given* announcement and response
  (Nizk.compact_fill instead recomputes the announcement from the
  challenge).  comp_join_split, transcript_ann_join and
  compact_proj_join say the split is a bijection.

  Defined: comp_join, comp_split, interp — the package of a
  statement tree, for a sample list lf that enumerates the field
  without repetition.

  Proved:
  - interp is total: all four laws of sigma_pkg are discharged
    (interp_complete, interp_sim_accepts, interp_sound,
    interp_shvzk), with no admits.  interp_shvzk is
    TranscriptZK.comp_shvzk_transcript pushed through the split; it
    is the reason interp needs NoDup lf and full support, which the
    older accept-bit ZK theorems did not.
  - interp_verify: the typed verifier is the old verifier.
  - interp_accept: the same, read through Session.accept.
  - interp_two_special_sound: the package sits in the multi-round
    framework of GeneralisedSigma/Rounds.v at arity [2].

  Note on interp_two_special_sound.  Unlike
  SigmaInstance.comp_is_two_special_sound it needs no ann_consistent
  hypothesis.  There the final message of a path was the whole
  transcript, so nothing forced a leaf to be a transcript of the
  announcement labelling the root.  Here the transcript is split:
  the announcement really is the first message and the final message
  is only the response, so every path of a (2)-tree shares the
  root's announcement by construction, and Rounds.k_special_sound
  holds verbatim.

  Not proved: any composition rule over arbitrary packages (step 2),
  anything about knowledge error or extraction cost (step 3).
*)

Section CompTyped.

  (* Underlying Field of Vector Space *)
  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  (* Vector Element *)
  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  #[local] Notation comp_witnessC :=
    (@comp_witness F G).
  #[local] Notation comp_randC :=
    (@comp_rand F G).
  #[local] Notation comp_transcriptC :=
    (@comp_transcript F G).
  #[local] Notation comp_ann_tC :=
    (@comp_ann_t G).
  #[local] Notation compact_tC :=
    (@compact_t F G).
  #[local] Notation transcript_annC :=
    (@transcript_ann F G).
  #[local] Notation compact_projC :=
    (@compact_proj F G).
  #[local] Notation comp_rel_holdsC :=
    (@comp_rel_holds F G gid gop gpow).
  #[local] Notation comp_proveC :=
    (@comp_prove F add mul sub opp G gid gop gpow).
  #[local] Notation comp_simulateC :=
    (@comp_simulate F sub opp G gid gop gpow).
  #[local] Notation comp_verifyC :=
    (@comp_verify F sub G gid gop gpow Gdec).
  #[local] Notation comp_rand_distributionC :=
    (@comp_rand_distribution F G).

  Section Def.

    (* Rebuild a transcript from its announcement and its response
       (with the challenges stored at OR nodes). *)
    Fixpoint comp_join (r : @comp_rel G) :
      comp_ann_tC r -> compact_tC r -> comp_transcriptC r :=
      match r with
      | Leaf m n _ _ => fun a z => (a, z)
      | CAnd rl rr => fun a z =>
          (comp_join rl (fst a) (fst z), comp_join rr (snd a) (snd z))
      | COr rl rr => fun a z =>
          (comp_join rl (fst a) (fst (fst z)),
           comp_join rr (snd a) (snd (fst z)),
           snd z)
      end.

    Definition comp_split (r : @comp_rel G) (t : comp_transcriptC r) :
      comp_ann_tC r * compact_tC r :=
      (transcript_annC r t, compact_projC r t).

  End Def.

  Section Proofs.

    (* ---------- T1.2: split and join are inverse ---------- *)

    Lemma comp_join_split :
      ∀ (r : @comp_rel G) (t : comp_transcriptC r),
      comp_join r (transcript_annC r t) (compact_projC r t) = t.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros (a & z); reflexivity.
      +
        intros (tl & tr); cbn.
        rewrite ihl, ihr; reflexivity.
      +
        intros ((tl & tr) & e); cbn.
        rewrite ihl, ihr; reflexivity.
    Qed.

    Lemma transcript_ann_join :
      ∀ (r : @comp_rel G) (a : comp_ann_tC r) (z : compact_tC r),
      transcript_annC r (comp_join r a z) = a.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros *; reflexivity.
      +
        intros (al & ar) (zl & zr); cbn.
        rewrite ihl, ihr; reflexivity.
      +
        intros (al & ar) ((zl & zr) & e); cbn.
        rewrite ihl, ihr; reflexivity.
    Qed.

    Lemma compact_proj_join :
      ∀ (r : @comp_rel G) (a : comp_ann_tC r) (z : compact_tC r),
      compact_projC r (comp_join r a z) = z.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros *; reflexivity.
      +
        intros (al & ar) (zl & zr); cbn.
        rewrite ihl, ihr; reflexivity.
      +
        intros (al & ar) ((zl & zr) & e); cbn.
        rewrite ihl, ihr; reflexivity.
    Qed.

    Context
      {Hvec : @vector_space F (@eq F) zero one add mul sub
        div opp inv G (@eq G) gid ginv gop gpow}.

    (* ---------- T1.3: the four laws ---------- *)

    Lemma interp_complete :
      ∀ (r : @comp_rel G) (w : comp_witnessC r)
        (s : comp_randC r) (c : F),
      comp_rel_holdsC r w ->
      comp_verifyC r c
        (comp_join r (transcript_annC r (comp_proveC r w s zero))
          (compact_projC r (comp_proveC r w s c))) = true.
    Proof.
      intros * ha.
      rewrite (prove_ann_independent r w s zero c).
      rewrite comp_join_split.
      eapply comp_completeness.
      exact ha.
    Qed.

    Lemma interp_sim_accepts :
      ∀ (r : @comp_rel G) (s : comp_randC r) (c : F),
      comp_verifyC r c
        (comp_join r (fst (comp_split r (comp_simulateC r s c)))
          (snd (comp_split r (comp_simulateC r s c)))) = true.
    Proof.
      intros *; cbn.
      rewrite comp_join_split.
      eapply comp_simulate_completeness.
    Qed.

    Lemma interp_sound :
      ∀ (r : @comp_rel G) (a : comp_ann_tC r) (c c' : F)
        (z z' : compact_tC r),
      c <> c' ->
      comp_verifyC r c (comp_join r a z) = true ->
      comp_verifyC r c' (comp_join r a z') = true ->
      ∃ w : comp_witnessC r, comp_rel_holdsC r w.
    Proof.
      intros * ha hb hc.
      eapply (@comp_special_soundness F zero one add mul sub div
        opp inv Fdec G gid ginv gop gpow Gdec Hvec r c c'
        (comp_join r a z) (comp_join r a z') ha).
      +
        eapply ann_eq_iff_same_announcement.
        rewrite !transcript_ann_join; reflexivity.
      +
        exact hb.
      +
        exact hc.
    Qed.

    Lemma interp_shvzk :
      ∀ (lf : list F) (Hlfn : lf <> List.nil),
      List.NoDup lf -> (∀ x : F, List.In x lf) ->
      ∀ (r : @comp_rel G) (w : comp_witnessC r) (c : F),
      comp_rel_holdsC r w ->
      dist_equiv
        (Bind (comp_rand_distributionC lf Hlfn r) (fun s =>
          Ret (transcript_annC r (comp_proveC r w s zero),
               compact_projC r (comp_proveC r w s c))))
        (Bind (comp_rand_distributionC lf Hlfn r) (fun s =>
          Ret (comp_split r (comp_simulateC r s c)))).
    Proof.
      intros * ha hb * hc.
      unfold dist_equiv.
      rewrite bind_ret_ext with
        (g := fun s => comp_split r (comp_proveC r w s c)).
      2: {
        intro s; unfold comp_split.
        rewrite (prove_ann_independent r w s zero c).
        reflexivity.
      }
      rewrite (bind_ret_post _ (fun s => comp_proveC r w s c)
        (comp_split r)).
      rewrite (bind_ret_post _ (fun s => comp_simulateC r s c)
        (comp_split r)).
      eapply Permutation_map.
      eapply (comp_shvzk_transcript r lf Hlfn w c ha hb hc).
    Qed.

    (* ---------- The interpretation ---------- *)

    Definition interp (lf : list F) (Hlfn : lf <> List.nil)
      (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf)
      (r : @comp_rel G) : sigma_pkg :=
      {|
        pk_wit := comp_witnessC r;
        pk_ann := comp_ann_tC r;
        pk_chal := F;
        pk_resp := compact_tC r;
        pk_rand := comp_randC r;
        pk_rel := comp_rel_holdsC r;
        pk_commit := fun w s =>
          transcript_annC r (comp_proveC r w s zero);
        pk_respond := fun w s c =>
          compact_projC r (comp_proveC r w s c);
        pk_sim := fun s c => comp_split r (comp_simulateC r s c);
        pk_verify := fun a c z => comp_verifyC r c (comp_join r a z);
        pk_rdist := comp_rand_distributionC lf Hlfn r;
        pk_complete := interp_complete r;
        pk_sim_accepts := interp_sim_accepts r;
        pk_sound := interp_sound r;
        pk_shvzk := interp_shvzk lf Hlfn Hnd Hall r
      |}.

    (* ---------- T1.4: the typed verifier is the old one ---------- *)

    Theorem interp_verify :
      ∀ (lf : list F) (Hlfn : lf <> List.nil)
        (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf)
        (r : @comp_rel G) (c : F) (t : comp_transcriptC r),
      pk_verify (interp lf Hlfn Hnd Hall r)
        (transcript_annC r t) c (compact_projC r t) =
      comp_verifyC r c t.
    Proof.
      intros *; cbn.
      rewrite comp_join_split; reflexivity.
    Qed.

    (* The same through the session type: the verdict of the
       package's protocol shape on a split transcript. *)
    Corollary interp_accept :
      ∀ (lf : list F) (Hlfn : lf <> List.nil)
        (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf)
        (r : @comp_rel G) (c : F) (t : comp_transcriptC r),
      accept (pkg_proto (interp lf Hlfn Hnd Hall r))
        (existT _ (transcript_annC r t)
          (existT _ c (existT _ (compact_projC r t) tt))) =
      comp_verifyC r c t.
    Proof.
      intros *.
      rewrite accept_pkg_proto.
      eapply interp_verify.
    Qed.

    (* ---------- T1.5: arity [2] in the multi-round framework ----- *)

    Theorem interp_two_special_sound :
      ∀ (lf : list F) (Hlfn : lf <> List.nil)
        (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf)
        (r : @comp_rel G),
      k_special_sound (2 :: List.nil)%list
        (fun p : @Rounds.transcript (comp_ann_tC r) F (compact_tC r) 1 =>
          let '(a, c, z) := p in
          pk_verify (interp lf Hlfn Hnd Hall r) a c z)
        (∃ w : comp_witnessC r, comp_rel_holdsC r w).
    Proof.
      intros *.
      eapply (proj1 (special_sound_iff_k_special_sound_2 _ _)).
      intros a c c' z z' ha hb hc.
      exact (pk_sound (interp lf Hlfn Hnd Hall r) a c c' z z' ha hb hc).
    Qed.

  End Proofs.
End CompTyped.
