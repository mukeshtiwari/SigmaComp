From Stdlib Require Import Utf8 List Lia Arith Bool.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  Rounds Extractor.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  Trees of runs: what a rewinding extractor collects.

  An arity list ks gives one arity per coin of a protocol shape.  A
  ks-tree of runs of p (dtree p ks) has one branch per prover message
  and k_i branches, at pairwise distinct challenges, at the i-th
  coin.  The prover's continuation after a coin of arity k is used k
  times: rewinding is a bounded exponential on the prover.

  Unlike GeneralisedSigma/Rounds.ttree, a dtree is dependent: the
  type of a later message may depend on earlier messages and
  challenges, as it does in RuleSeq.seq_proto.

  Defined: dtree, dwf (well-formed), daccept (every leaf accepts),
  dleaves (number of leaves, i.e. of complete prover runs), and

      proto_sound p ks R  :=  every well-formed accepting ks-tree of
                              p yields R

  — (k_1,...,k_mu)-special soundness for a shape.

  Proved:
  - pkg_proto_sound (T3.1): a package's shape is sound at [2], with
    R := ∃ w, pk_rel P w.  This is the axiom rule for rewinding.
  - dleaves_eq_K (T3.3): a well-formed ks-tree has exactly
    K = ∏ ks leaves, so the extractor runs the prover K times.
  - pkg_tree, pkg_tree_wf, pkg_tree_accepting and
    proto_sound_k_special_sound (T3.2): for a package, a dtree at [2]
    carries the same data as a Rounds.ttree at [2], and proto_sound
    implies Rounds.k_special_sound.

  Not proved here: sequencing (RuleRewind.v); knowledge error and
  extractor success (Knowledge.v).  dwf does not ask the challenges
  to lie in the coin's sample list, matching Rounds.wf_tree.
*)

Fixpoint dtree {s : list dir} (p : proto s) : list nat -> Type :=
  match p with
  | Send A k => fun ks => {a : A & dtree (k a) ks}
  | Coin C _ k => fun ks =>
      match ks with
      | [] => False
      | _ :: ks' => list {c : C & dtree (k c) ks'}
      end
  | Done _ => fun _ => unit
  end.

Fixpoint dwf {s : list dir} (p : proto s) :
  ∀ ks : list nat, dtree p ks -> Prop :=
  match p as p' return ∀ ks : list nat, dtree p' ks -> Prop with
  | Send A k => fun ks t => dwf (k (projT1 t)) ks (projT2 t)
  | Coin C _ k => fun ks =>
      match ks as ks0 return dtree (Coin C _ k) ks0 -> Prop with
      | [] => fun _ => False
      | k₁ :: ks' => fun t =>
          length t = k₁ ∧
          NoDup (map (@projT1 C _) t) ∧
          (∀ ct, In ct t -> dwf (k (projT1 ct)) ks' (projT2 ct))
      end
  | Done _ => fun _ _ => True
  end.

Fixpoint daccept {s : list dir} (p : proto s) :
  ∀ ks : list nat, dtree p ks -> Prop :=
  match p as p' return ∀ ks : list nat, dtree p' ks -> Prop with
  | Send A k => fun ks t => daccept (k (projT1 t)) ks (projT2 t)
  | Coin C _ k => fun ks =>
      match ks as ks0 return dtree (Coin C _ k) ks0 -> Prop with
      | [] => fun _ => False
      | _ :: ks' => fun t =>
          ∀ ct, In ct t -> daccept (k (projT1 ct)) ks' (projT2 ct)
      end
  | Done ok => fun _ _ => ok = true
  end.

Fixpoint dleaves {s : list dir} (p : proto s) :
  ∀ ks : list nat, dtree p ks -> nat :=
  match p as p' return ∀ ks : list nat, dtree p' ks -> nat with
  | Send A k => fun ks t => dleaves (k (projT1 t)) ks (projT2 t)
  | Coin C _ k => fun ks =>
      match ks as ks0 return dtree (Coin C _ k) ks0 -> nat with
      | [] => fun _ => 0
      | _ :: ks' => fun t =>
          list_sum (map (fun ct =>
            dleaves (k (projT1 ct)) ks' (projT2 ct)) t)
      end
  | Done _ => fun _ _ => 1
  end.

(* (k_1,...,k_mu)-special soundness of a shape. *)
Definition proto_sound {s : list dir} (p : proto s) (ks : list nat)
  (R : Prop) : Prop :=
  ∀ t : dtree p ks, dwf p ks t -> daccept p ks t -> R.

Lemma list_sum_const {X : Type} :
  ∀ (f : X -> nat) (m : nat) (l : list X),
  (∀ y, In y l -> f y = m) -> list_sum (map f l) = (length l * m)%nat.
Proof.
  induction l as [|y l ihl]; intros ha.
  +
    reflexivity.
  +
    change (list_sum (map f (y :: l))) with
      (f y + list_sum (map f l))%nat.
    cbn [length Nat.mul].
    rewrite (ha y (or_introl eq_refl)), ihl.
    reflexivity.
    intros y' hb; eapply ha; right; exact hb.
Qed.

(* T3.3: the cost of a tree. *)
Theorem dleaves_eq_K :
  ∀ (s : list dir) (p : proto s) (ks : list nat) (t : dtree p ks),
  length ks = coins s -> dwf p ks t -> dleaves p ks t = Kprod ks.
Proof.
  induction p as [s A k ih | s C cs k ih | ok]; intros ks t ha hb.
  +
    cbn in ha, hb |- *.
    eapply ih; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in ha, hb |- *.
    contradiction.
    destruct hb as (hb & hc & hd).
    rewrite <-hb.
    assert (he : ∀ ct, In ct t ->
      dleaves (k (projT1 ct)) ks (projT2 ct) = Kprod ks).
    intros ct hf; eapply ih; [lia | eapply hd; exact hf].
    eapply list_sum_const; exact he.
  +
    destruct ks; cbn in ha |- *; [reflexivity | discriminate].
Qed.

Section PkgTree.

  Context {C : Type} (lc : list C) (P : sigma_pkg C).

  (* T3.1: the axiom rule.  Two accepting responses to distinct
     challenges on one announcement. *)
  Theorem pkg_proto_sound :
    proto_sound (pkg_proto lc P) [2] (∃ w : pk_wit P, pk_rel P w).
  Proof.
    intros (a & l) ha hb.
    cbn in ha, hb.
    destruct ha as (ha & hc & _).
    destruct l as [|(c & z & u) [|(c' & z' & u') [|? ?]]];
    cbn in ha; try lia.
    cbn in hc.
    assert (hd : c <> c').
    inversion hc as [|? ? he hf]; subst.
    intro hg; eapply he; left; symmetry; exact hg.
    pose proof (hb _ (or_introl eq_refl)) as he.
    pose proof (hb _ (or_intror (or_introl eq_refl))) as hf.
    cbn in he, hf.
    eapply (pk_sound P a c c' z z' hd he hf).
  Qed.

  (* T3.2: a Rounds.ttree at [2], read as a tree of runs. *)
  Definition pkg_tree
    (t : @ttree (pk_ann P) C (pk_resp P) [2]) :
    dtree (pkg_proto lc P) [2] :=
    existT _ (fst t)
      (map (fun cz => existT _ (fst cz) (existT _ (snd cz) tt)) (snd t)).

  Lemma pkg_tree_wf :
    ∀ t : @ttree (pk_ann P) C (pk_resp P) [2],
    wf_tree [2] t -> dwf (pkg_proto lc P) [2] (pkg_tree t).
  Proof.
    intros (a & l) (ha & hb & _); cbn in ha, hb |- *.
    split; [| split].
    +
      rewrite length_map; exact ha.
    +
      rewrite map_map; cbn.
      exact hb.
    +
      intros ct hc; exact I.
  Qed.

  Lemma pkg_tree_accepting :
    ∀ t : @ttree (pk_ann P) C (pk_resp P) [2],
    tree_accepting [2]
      (fun p : @Rounds.transcript (pk_ann P) C (pk_resp P) 1 =>
        let '(a, c, z) := p in pk_verify P a c z) t ->
    daccept (pkg_proto lc P) [2] (pkg_tree t).
  Proof.
    intros (a & l) ha; cbn.
    intros ct hb.
    eapply in_map_iff in hb.
    destruct hb as ((c & z) & hb & hc).
    subst ct; cbn.
    unfold tree_accepting in ha; cbn in ha.
    rewrite Forall_forall in ha.
    eapply (ha (a, c, z)).
    eapply in_flat_map.
    exists (c, z); split; [exact hc | left; reflexivity].
  Qed.

  (* Soundness of the shape is special soundness in Rounds' sense. *)
  Theorem proto_sound_k_special_sound :
    ∀ R : Prop,
    proto_sound (pkg_proto lc P) [2] R ->
    k_special_sound [2]
      (fun p : @Rounds.transcript (pk_ann P) C (pk_resp P) 1 =>
        let '(a, c, z) := p in pk_verify P a c z) R.
  Proof.
    intros R ha t hb hc.
    eapply (ha (pkg_tree t)).
    eapply pkg_tree_wf; exact hb.
    eapply pkg_tree_accepting; exact hc.
  Qed.

End PkgTree.
