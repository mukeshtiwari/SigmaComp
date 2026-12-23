From Stdlib Require Import Utf8 List Lia Arith Bool.
From GeneralisedSigma Require Import
  Rounds Folding.
From Typed Require Import
  Session Package Tree Knowledge.

Import ListNotations.

(*
  Folding protocols as shapes.

  GeneralisedSigma/Folding.v describes a multi-round protocol by a
  statement type St, a round function step : St -> Msg -> Chal -> St
  and a final check base : St -> Fin -> bool; its trees are
  Rounds.ttree, with one message type for all rounds.

      fold_proto ks s : uproto Chal (dirs ks)

  is the same protocol as a shape: per round a message and a coin,
  then the final message, the verdict being base at the folded
  statement.  The arity list only fixes the number of rounds.

  Proved:
  - coins_dirs: the shape has one coin per arity.
  - ttree_dtree, dtree_ttree (T5.9): a well-formed accepting
    Rounds.ttree is a well-formed accepting tree of runs of the
    shape, and conversely.
  - fold_proto_sound (T5.10): hence (k_1,...,k_mu)-special soundness
    in Folding's sense is Tree.proto_sound of the shape.  This is
    the converse of Tree.proto_sound_k_special_sound, for constant
    message types.

  - fold_tr, accept_fold_tr: a Rounds.transcript is a run of the
    shape, and the shape's verdict on it is Folding.verify_fold.

  Not proved here: anything about a particular protocol
  (PivotTyped.v).  The two tree lemmas are existence
  statements, not a pair of inverse functions.
*)
Section FoldProto.

  Context {St Msg Chal Fin : Type}.
  Context (step : St -> Msg -> Chal -> St) (base : St -> Fin -> bool).
  Context (cs : list Chal).

  Fixpoint dirs (ks : list nat) : list dir :=
    match ks with
    | [] => [P2V]
    | _ :: ks' => P2V :: V2P :: dirs ks'
    end.

  Lemma coins_dirs : ∀ ks : list nat, coins (dirs ks) = length ks.
  Proof.
    induction ks as [|k ks ih]; cbn; [reflexivity | rewrite ih; reflexivity].
  Qed.

  Fixpoint fold_proto (ks : list nat) (s : St) :
    uproto Chal (dirs ks) :=
    match ks with
    | [] => USend Fin (fun z => UDone (base s z))
    | _ :: ks' =>
        USend Msg (fun a => UCoin (fun c =>
          fold_proto ks' (step s a c)))
    end.

  Lemma list_sig_pair {X : Type} (Y : Chal -> Type)
    (Pre : ∀ c, Y c -> Prop) (Post : Chal -> X -> Prop) :
    (∀ c y, Pre c y -> ∃ x, Post c x) ->
    ∀ l : list {c : Chal & Y c},
    (∀ ct, In ct l -> Pre (projT1 ct) (projT2 ct)) ->
    ∃ l' : list (Chal * X),
      map fst l' = map (@projT1 Chal Y) l ∧
      (∀ cx, In cx l' -> Post (fst cx) (snd cx)).
  Proof.
    intros ha.
    induction l as [|(c & y) l ihl]; intros hb.
    +
      exists []; split; [reflexivity | intros cx []].
    +
      destruct (ha c y (hb _ (or_introl eq_refl))) as (x & hc).
      destruct (ihl (fun ct hd => hb ct (or_intror hd)))
        as (l' & hd & he).
      exists ((c, x) :: l'); split.
      cbn; rewrite hd; reflexivity.
      intros cx [hf | hf].
      subst cx; exact hc.
      eapply he; exact hf.
  Qed.

  (* T5.9 *)
  Lemma ttree_dtree :
    ∀ (ks : list nat) (s : St) (t : @ttree Msg Chal Fin ks),
    wf_tree ks t -> tree_accepting_at step base ks s t ->
    ∃ t' : dtree (erase cs (fold_proto ks s)) ks,
      dwf (erase cs (fold_proto ks s)) ks t' ∧
      daccept (erase cs (fold_proto ks s)) ks t'.
  Proof.
    induction ks as [|k ks ih]; intros s t ha hb.
    +
      cbn in t, hb |- *.
      exists (existT _ t tt); split; [exact I | exact hb].
    +
      destruct t as (a & l).
      cbn in ha, hb.
      destruct ha as (ha & hc & hd).
      rewrite Forall_forall in hd, hb.
      destruct (list_pair_sig
        (fun c => dtree (erase cs (fold_proto ks (step s a c))) ks)
        (fun c x => wf_tree ks x ∧
          tree_accepting_at step base ks (step s a c) x)
        (fun c y => dwf (erase cs (fold_proto ks (step s a c))) ks y ∧
                    daccept (erase cs (fold_proto ks (step s a c))) ks y)
        (fun c x he => ih (step s a c) x (proj1 he) (proj2 he))
        l (fun cx he => conj (hd cx he) (hb cx he))) as (l' & he & hf).
      exists (existT _ a l'); cbn; split; [split; [| split] |].
      ++
        pose proof (f_equal (@length Chal) he) as hl.
        rewrite !length_map in hl; exact (eq_trans hl ha).
      ++
        refine (eq_ind_r (fun m => NoDup m) hc _); exact he.
      ++
        intros ct hg; exact (proj1 (hf ct hg)).
      ++
        intros ct hg; exact (proj2 (hf ct hg)).
  Qed.

  Lemma dtree_ttree :
    ∀ (ks : list nat) (s : St)
      (t' : dtree (erase cs (fold_proto ks s)) ks),
    dwf (erase cs (fold_proto ks s)) ks t' ->
    daccept (erase cs (fold_proto ks s)) ks t' ->
    ∃ t : @ttree Msg Chal Fin ks,
      wf_tree ks t ∧ tree_accepting_at step base ks s t.
  Proof.
    induction ks as [|k ks ih]; intros s t' ha hb.
    +
      cbn in t', hb |- *.
      exists (projT1 t'); split; [exact I | exact hb].
    +
      destruct t' as (a & l).
      cbn in ha, hb.
      destruct ha as (ha & hc & hd).
      destruct (list_sig_pair (X := @ttree Msg Chal Fin ks)
        (fun c => dtree (erase cs (fold_proto ks (step s a c))) ks)
        (fun c y => dwf (erase cs (fold_proto ks (step s a c))) ks y ∧
                    daccept (erase cs (fold_proto ks (step s a c))) ks y)
        (fun c x => wf_tree ks x ∧
          tree_accepting_at step base ks (step s a c) x)
        (fun c y he => ih (step s a c) y (proj1 he) (proj2 he))
        l (fun ct he => conj (hd ct he) (hb ct he))) as (l' & he & hf).
      exists (a, l'); cbn; split; [split; [| split] |].
      ++
        pose proof (f_equal (@length Chal) he) as hl.
        rewrite !length_map in hl; exact (eq_trans hl ha).
      ++
        refine (eq_ind_r (fun m => NoDup m) hc _); exact he.
      ++
        eapply Forall_forall; intros cx hg; exact (proj1 (hf cx hg)).
      ++
        eapply Forall_forall; intros cx hg; exact (proj2 (hf cx hg)).
  Qed.

  (* T5.10 *)
  Theorem fold_proto_sound :
    ∀ (ks : list nat) (s : St) (R : Prop),
    (∀ t : @ttree Msg Chal Fin ks,
      wf_tree ks t -> tree_accepting_at step base ks s t -> R) <->
    proto_sound (erase cs (fold_proto ks s)) ks R.
  Proof.
    intros ks s R; split.
    +
      intros ha t' hb hc.
      destruct (dtree_ttree ks s t' hb hc) as (t & hd & he).
      eapply (ha t hd he).
    +
      intros ha t hb hc.
      destruct (ttree_dtree ks s t hb hc) as (t' & hd & he).
      eapply (ha t' hd he).
  Qed.

  (* A Rounds transcript, as a run of the shape; the shape's
     verdict on it is Folding.verify_fold. *)
  Fixpoint fold_tr (ks : list nat) (s : St) :
    @Rounds.transcript Msg Chal Fin (length ks) ->
    Session.transcript (erase cs (fold_proto ks s)) :=
    match ks as ks0 return
      @Rounds.transcript Msg Chal Fin (length ks0) ->
      Session.transcript (erase cs (fold_proto ks0 s)) with
    | [] => fun z => existT _ z tt
    | _ :: ks' => fun p =>
        existT _ (fst (fst p)) (existT _ (snd (fst p))
          (fold_tr ks' (step s (fst (fst p)) (snd (fst p))) (snd p)))
    end.

  Lemma accept_fold_tr :
    ∀ (ks : list nat) (s : St)
      (p : @Rounds.transcript Msg Chal Fin (length ks)),
    accept (erase cs (fold_proto ks s)) (fold_tr ks s p) =
    verify_fold step base (length ks) s p.
  Proof.
    induction ks as [|k ks ih]; intros s p.
    +
      reflexivity.
    +
      cbn; eapply ih.
  Qed.

End FoldProto.
