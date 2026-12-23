From Stdlib Require Import Utf8 List Bool Permutation.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  The AND rule: two packages over the same challenge type, run in
  parallel on one shared coin.

      pkg_and P Q : sigma_pkg C

  Witness, announcement, response and randomness are pairs; prover,
  simulator and verifier act componentwise at the same challenge, and
  the verdict is the conjunction.

  Proved, for arbitrary packages P and Q:
  - pkg_and is total: completeness, simulator acceptance, special
    soundness and transcript-level SHVZK follow from the laws of P and
    Q (pkg_and_complete, pkg_and_sim_accepts, pkg_and_sound,
    pkg_and_shvzk).  The SHVZK law is the typing rule for simulation
    at an AND node: the simulator of the pair is the pair of
    simulators.
  - accept_pkg_and: the verdict of the pair's protocol shape is the
    conjunction of the two verdicts.

  No hypothesis on the challenge type is needed: no group structure,
  no sample list.

  Not proved here: agreement with Composition.CAnd (CompRules.v).
*)
Section RuleAnd.

  Context {C : Type} (P Q : sigma_pkg C).

  Definition and_rdist : dist (pk_rand P * pk_rand Q) :=
    Bind (pk_rdist P) (fun sP =>
    Bind (pk_rdist Q) (fun sQ => Ret (sP, sQ))).

  (* Pair two (announcement, response) pairs componentwise. *)
  Definition and_zip
    (x : pk_ann P * pk_resp P) (y : pk_ann Q * pk_resp Q) :
    (pk_ann P * pk_ann Q) * (pk_resp P * pk_resp Q) :=
    ((fst x, fst y), (snd x, snd y)).

  Lemma pkg_and_complete :
    ∀ (w : pk_wit P * pk_wit Q) (s : pk_rand P * pk_rand Q) (c : C),
    pk_rel P (fst w) ∧ pk_rel Q (snd w) ->
    pk_verify P (pk_commit P (fst w) (fst s)) c
      (pk_respond P (fst w) (fst s) c) &&
    pk_verify Q (pk_commit Q (snd w) (snd s)) c
      (pk_respond Q (snd w) (snd s) c) = true.
  Proof.
    intros * (ha & hb).
    eapply andb_true_iff; split.
    eapply pk_complete; exact ha.
    eapply pk_complete; exact hb.
  Qed.

  Lemma pkg_and_sim_accepts :
    ∀ (s : pk_rand P * pk_rand Q) (c : C),
    pk_verify P
      (fst (fst (and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c)))) c
      (fst (snd (and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c)))) &&
    pk_verify Q
      (snd (fst (and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c)))) c
      (snd (snd (and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c))))
    = true.
  Proof.
    intros *; cbn.
    eapply andb_true_iff; split.
    eapply pk_sim_accepts.
    eapply pk_sim_accepts.
  Qed.

  Lemma pkg_and_sound :
    ∀ (a : pk_ann P * pk_ann Q) (c c' : C)
      (z z' : pk_resp P * pk_resp Q),
    c <> c' ->
    pk_verify P (fst a) c (fst z) && pk_verify Q (snd a) c (snd z)
      = true ->
    pk_verify P (fst a) c' (fst z') && pk_verify Q (snd a) c' (snd z')
      = true ->
    ∃ w : pk_wit P * pk_wit Q, pk_rel P (fst w) ∧ pk_rel Q (snd w).
  Proof.
    intros * ha hb hc.
    eapply andb_true_iff in hb, hc.
    destruct hb as (hbl & hbr).
    destruct hc as (hcl & hcr).
    destruct (pk_sound P _ _ _ _ _ ha hbl hcl) as (wl & hwl).
    destruct (pk_sound Q _ _ _ _ _ ha hbr hcr) as (wr & hwr).
    exists (wl, wr); cbn.
    exact (conj hwl hwr).
  Qed.

  Lemma pkg_and_shvzk :
    ∀ (w : pk_wit P * pk_wit Q) (c : C),
    pk_rel P (fst w) ∧ pk_rel Q (snd w) ->
    dist_equiv
      (Bind and_rdist (fun s => Ret
        ((pk_commit P (fst w) (fst s), pk_commit Q (snd w) (snd s)),
         (pk_respond P (fst w) (fst s) c,
          pk_respond Q (snd w) (snd s) c))))
      (Bind and_rdist (fun s => Ret
        (and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c)))).
  Proof.
    intros * (ha & hb).
    unfold dist_equiv, and_rdist.
    rewrite !bind_prod.
    (* replace the honest P by its simulator *)
    eapply Permutation_trans.
    eapply (bind_cont_perm (pk_rdist P) (pk_rdist P)
      (fun sP => (pk_commit P (fst w) sP, pk_respond P (fst w) sP c))
      (fun sP => pk_sim P sP c)
      (fun x => Bind (pk_rdist Q) (fun sQ => Ret (and_zip x
        (pk_commit Q (snd w) sQ, pk_respond Q (snd w) sQ c))))).
    eapply pk_shvzk; exact ha.
    (* then the honest Q, for each P randomness *)
    eapply bind_perm_r.
    intros sP p hc.
    eapply (bind_cont_perm (pk_rdist Q) (pk_rdist Q)
      (fun sQ => (pk_commit Q (snd w) sQ, pk_respond Q (snd w) sQ c))
      (fun sQ => pk_sim Q sQ c)
      (fun y => Ret (and_zip (pk_sim P sP c) y))).
    eapply pk_shvzk; exact hb.
  Qed.

  Definition pkg_and : sigma_pkg C :=
    {|
      pk_wit := pk_wit P * pk_wit Q;
      pk_ann := pk_ann P * pk_ann Q;
      pk_resp := pk_resp P * pk_resp Q;
      pk_rand := pk_rand P * pk_rand Q;
      pk_rel := fun w => pk_rel P (fst w) ∧ pk_rel Q (snd w);
      pk_commit := fun w s =>
        (pk_commit P (fst w) (fst s), pk_commit Q (snd w) (snd s));
      pk_respond := fun w s c =>
        (pk_respond P (fst w) (fst s) c,
         pk_respond Q (snd w) (snd s) c);
      pk_sim := fun s c =>
        and_zip (pk_sim P (fst s) c) (pk_sim Q (snd s) c);
      pk_verify := fun a c z =>
        pk_verify P (fst a) c (fst z) && pk_verify Q (snd a) c (snd z);
      pk_rdist := and_rdist;
      pk_complete := pkg_and_complete;
      pk_sim_accepts := pkg_and_sim_accepts;
      pk_sound := pkg_and_sound;
      pk_shvzk := pkg_and_shvzk
    |}.

  (* T2.2 *)
  Lemma accept_pkg_and :
    ∀ (lc : list C) (aP : pk_ann P) (aQ : pk_ann Q) (c : C)
      (zP : pk_resp P) (zQ : pk_resp Q),
    accept (pkg_proto lc pkg_and)
      (existT _ (aP, aQ) (existT _ c (existT _ (zP, zQ) tt))) =
    accept (pkg_proto lc P) (existT _ aP (existT _ c (existT _ zP tt))) &&
    accept (pkg_proto lc Q) (existT _ aQ (existT _ c (existT _ zQ tt))).
  Proof.
    intros *; reflexivity.
  Qed.

  Lemma pkg_and_rdist_ne :
    pk_rdist P <> [] -> pk_rdist Q <> [] -> pk_rdist pkg_and <> [].
  Proof.
    intros ha hb; cbn; unfold and_rdist.
    eapply bind_ne; [exact ha | intros sP].
    eapply bind_ne; [exact hb | intros sQ; eapply ret_ne].
  Qed.

End RuleAnd.
