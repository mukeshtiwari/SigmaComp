From Stdlib Require Import Utf8 List Bool Permutation.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  The OR rule (Cramer-Damgård-Schoenmakers), as a branch-hiding
  choice between two packages over the same challenge type.

      pkg_or lc … P Q : sigma_pkg C

  The witness is a witness for one side.  The prover simulates the
  other side at a challenge e drawn in advance and answers its own
  side at c - e; the response stores the left sub-challenge, and the
  verifier checks the left at the stored challenge and the right at
  the difference.  This is Composition.comp_prove / comp_simulate /
  comp_verify at a COr node with the children abstracted.

  Structure on the challenge type: chal_sub, a subtraction with
  decidable equality and the two laws the proofs use,

      c - (c - e) = e            (csub_cancel)
      c - e = c' - e -> c = c'   (csub_inj).

  Every abelian group gives one.  The sample list lc must enumerate
  C without repetition, as in TranscriptZK.v.

  Proved, for arbitrary packages P and Q:
  - pkg_or is total (pkg_or_complete, pkg_or_sim_accepts,
    pkg_or_sound, pkg_or_shvzk).  pkg_or_shvzk is the typing rule for
    simulation at an OR node; with a left witness it re-indexes the
    pre-drawn challenge by e ↦ c - e, which is where NoDup lc and
    full support are used.
  - pkg_or_branch_hiding: the honest transcript distribution with a
    left witness equals the one with a right witness (witness
    indistinguishability).  The verifier's view does not depend on
    which branch was proved.

  Not proved here: agreement with Composition.COr (CompRules.v).
*)

Class chal_sub (C : Type) : Type := {
  csub : C -> C -> C;
  cdec : ∀ x y : C, {x = y} + {x <> y};
  csub_cancel : ∀ c e : C, csub c (csub c e) = e;
  csub_inj : ∀ c c' e : C, csub c e = csub c' e -> c = c'
}.

Section RuleOr.

  Context {C : Type} {HC : chal_sub C}.
  Context (lc : list C) (Hlc : lc <> [])
    (Hnd : NoDup lc) (Hall : ∀ x : C, In x lc).
  Context (P Q : sigma_pkg C).

  #[local] Infix "-" := csub.

  #[local] Notation U := (uniform_with_replacement lc Hlc).

  Definition or_rdist : dist (pk_rand P * pk_rand Q * C) :=
    Bind (pk_rdist P) (fun sP =>
    Bind (pk_rdist Q) (fun sQ =>
    Bind U (fun e => Ret (sP, sQ, e)))).

  (* Assemble the two (announcement, response) pairs and the stored
     left challenge. *)
  Definition or_zip
    (x : pk_ann P * pk_resp P) (y : pk_ann Q * pk_resp Q) (e : C) :
    (pk_ann P * pk_ann Q) * (pk_resp P * pk_resp Q * C) :=
    ((fst x, fst y), (snd x, snd y, e)).

  Definition or_commit (w : pk_wit P + pk_wit Q)
    (s : pk_rand P * pk_rand Q * C) : pk_ann P * pk_ann Q :=
    match w with
    | inl wl =>
        (pk_commit P wl (fst (fst s)),
         fst (pk_sim Q (snd (fst s)) (snd s)))
    | inr wr =>
        (fst (pk_sim P (fst (fst s)) (snd s)),
         pk_commit Q wr (snd (fst s)))
    end.

  Definition or_respond (w : pk_wit P + pk_wit Q)
    (s : pk_rand P * pk_rand Q * C) (c : C) :
    pk_resp P * pk_resp Q * C :=
    match w with
    | inl wl =>
        (pk_respond P wl (fst (fst s)) (c - snd s),
         snd (pk_sim Q (snd (fst s)) (snd s)),
         c - snd s)
    | inr wr =>
        (snd (pk_sim P (fst (fst s)) (snd s)),
         pk_respond Q wr (snd (fst s)) (c - snd s),
         snd s)
    end.

  Definition or_sim (s : pk_rand P * pk_rand Q * C) (c : C) :
    (pk_ann P * pk_ann Q) * (pk_resp P * pk_resp Q * C) :=
    or_zip (pk_sim P (fst (fst s)) (snd s))
      (pk_sim Q (snd (fst s)) (c - snd s)) (snd s).

  Definition or_verify (a : pk_ann P * pk_ann Q) (c : C)
    (z : pk_resp P * pk_resp Q * C) : bool :=
    pk_verify P (fst a) (snd z) (fst (fst z)) &&
    pk_verify Q (snd a) (c - snd z) (snd (fst z)).

  Definition or_rel (w : pk_wit P + pk_wit Q) : Prop :=
    match w with
    | inl wl => pk_rel P wl
    | inr wr => pk_rel Q wr
    end.

  Lemma pkg_or_complete :
    ∀ (w : pk_wit P + pk_wit Q) (s : pk_rand P * pk_rand Q * C)
      (c : C),
    or_rel w ->
    or_verify (or_commit w s) c (or_respond w s c) = true.
  Proof.
    intros [wl | wr] ((sP & sQ) & e) c ha;
    unfold or_verify; cbn in ha |- *.
    +
      eapply andb_true_iff; split.
      eapply pk_complete; exact ha.
      rewrite csub_cancel.
      eapply pk_sim_accepts.
    +
      eapply andb_true_iff; split.
      eapply pk_sim_accepts.
      eapply pk_complete; exact ha.
  Qed.

  Lemma pkg_or_sim_accepts :
    ∀ (s : pk_rand P * pk_rand Q * C) (c : C),
    or_verify (fst (or_sim s c)) c (snd (or_sim s c)) = true.
  Proof.
    intros ((sP & sQ) & e) c.
    unfold or_verify; cbn.
    eapply andb_true_iff; split.
    eapply pk_sim_accepts.
    eapply pk_sim_accepts.
  Qed.

  Lemma pkg_or_sound :
    ∀ (a : pk_ann P * pk_ann Q) (c c' : C)
      (z z' : pk_resp P * pk_resp Q * C),
    c <> c' ->
    or_verify a c z = true -> or_verify a c' z' = true ->
    ∃ w : pk_wit P + pk_wit Q, or_rel w.
  Proof.
    intros (aP & aQ) c c' ((zP & zQ) & e) ((zP' & zQ') & e') ha hb hc.
    unfold or_verify in hb, hc; cbn in hb, hc.
    eapply andb_true_iff in hb, hc.
    destruct hb as (hbl & hbr).
    destruct hc as (hcl & hcr).
    destruct (cdec e e') as [hd | hd].
    +
      (* left challenges equal, so right challenges differ *)
      subst e'.
      assert (he : c - e <> c' - e).
      intro he; eapply ha; eapply csub_inj; exact he.
      destruct (pk_sound Q _ _ _ _ _ he hbr hcr) as (wr & hwr).
      exists (inr wr); exact hwr.
    +
      destruct (pk_sound P _ _ _ _ _ hd hbl hcl) as (wl & hwl).
      exists (inl wl); exact hwl.
  Qed.

  (* Re-indexing the pre-drawn challenge by e ↦ c - e. *)
  Lemma uniform_reindex {X : Type} :
    ∀ (k : C -> dist X) (c : C),
    Permutation (Bind U (fun e => k (c - e))) (Bind U k).
  Proof.
    intros *.
    eapply (bind_cont_perm U U (fun e => c - e) (fun e => e) k).
    rewrite !bind_ret_map_id.
    assert (ha : map (fun '(a, p) => (a, p)) U = U).
    {
      erewrite map_ext.
      eapply map_id.
      intros (a, p); reflexivity.
    }
    rewrite ha.
    eapply (uniform_perm_bij lc Hlc (csub c) (csub c) Hnd Hall).
    intro x; eapply csub_cancel.
  Qed.

  Lemma pkg_or_shvzk :
    ∀ (w : pk_wit P + pk_wit Q) (c : C),
    or_rel w ->
    dist_equiv
      (Bind or_rdist (fun s => Ret (or_commit w s, or_respond w s c)))
      (Bind or_rdist (fun s => Ret (or_sim s c))).
  Proof.
    intros [wl | wr] c ha;
    unfold dist_equiv, or_rdist; cbn in ha;
    rewrite !bind_prod3.
    +
      (* left witness: bring the Q randomness outermost on both sides *)
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      eapply bind_perm_r.
      intros sQ q hb.
      (* and the pre-drawn challenge next *)
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      (* replace the honest P, at its sub-challenge c - e *)
      eapply Permutation_trans with (l' :=
        Bind U (fun e => Bind (pk_rdist P) (fun sP =>
          Ret (or_zip (pk_sim P sP (c - e)) (pk_sim Q sQ e) (c - e))))).
      {
        eapply bind_perm_r.
        intros e p hc.
        eapply (bind_cont_perm (pk_rdist P) (pk_rdist P)
          (fun sP => (pk_commit P wl sP, pk_respond P wl sP (c - e)))
          (fun sP => pk_sim P sP (c - e))
          (fun x => Ret (or_zip x (pk_sim Q sQ e) (c - e)))).
        eapply pk_shvzk; exact ha.
      }
      (* re-index e ↦ c - e *)
      rewrite (bind_ext U _ (fun e =>
        (fun e' => Bind (pk_rdist P) (fun sP =>
          Ret (or_zip (pk_sim P sP e') (pk_sim Q sQ (c - e')) e')))
        (c - e))).
      2: {
        intro e; cbn beta.
        rewrite csub_cancel; reflexivity.
      }
      eapply (uniform_reindex (fun e' =>
        Bind (pk_rdist P) (fun sP =>
          Ret (or_zip (pk_sim P sP e') (pk_sim Q sQ (c - e')) e'))) c).
    +
      (* right witness: replace the honest Q at c - e; no re-indexing *)
      eapply bind_perm_r.
      intros sP p hb.
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      eapply Permutation_trans.
      eapply bind_comm.
      eapply Permutation_sym.
      eapply bind_perm_r.
      intros e q hc.
      eapply (bind_cont_perm (pk_rdist Q) (pk_rdist Q)
        (fun sQ => (pk_commit Q wr sQ, pk_respond Q wr sQ (c - e)))
        (fun sQ => pk_sim Q sQ (c - e))
        (fun y => Ret (or_zip (pk_sim P sP e) y e))).
      eapply pk_shvzk; exact ha.
  Qed.

  Definition pkg_or : sigma_pkg C :=
    {|
      pk_wit := pk_wit P + pk_wit Q;
      pk_ann := pk_ann P * pk_ann Q;
      pk_resp := pk_resp P * pk_resp Q * C;
      pk_rand := pk_rand P * pk_rand Q * C;
      pk_rel := or_rel;
      pk_commit := or_commit;
      pk_respond := or_respond;
      pk_sim := or_sim;
      pk_verify := or_verify;
      pk_rdist := or_rdist;
      pk_complete := pkg_or_complete;
      pk_sim_accepts := pkg_or_sim_accepts;
      pk_sound := pkg_or_sound;
      pk_shvzk := pkg_or_shvzk
    |}.

  (* T2.4: branch hiding.  The honest transcript distribution does
     not depend on which side the prover holds a witness for. *)
  Theorem pkg_or_branch_hiding :
    ∀ (wl : pk_wit P) (wr : pk_wit Q) (c : C),
    pk_rel P wl -> pk_rel Q wr ->
    dist_equiv
      (Bind or_rdist (fun s =>
        Ret (or_commit (inl wl) s, or_respond (inl wl) s c)))
      (Bind or_rdist (fun s =>
        Ret (or_commit (inr wr) s, or_respond (inr wr) s c))).
  Proof.
    intros * ha hb.
    eapply Permutation_trans.
    eapply (pkg_or_shvzk (inl wl) c ha).
    eapply Permutation_sym.
    eapply (pkg_or_shvzk (inr wr) c hb).
  Qed.

  Lemma pkg_or_rdist_ne :
    pk_rdist P <> [] -> pk_rdist Q <> [] -> pk_rdist pkg_or <> [].
  Proof.
    intros ha hb; cbn; unfold or_rdist.
    eapply bind_ne; [exact ha | intros sP].
    eapply bind_ne; [exact hb | intros sQ].
    eapply bind_ne; [eapply uniform_ne | intros e; eapply ret_ne].
  Qed.

End RuleOr.
