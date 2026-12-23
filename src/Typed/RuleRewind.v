From Stdlib Require Import Utf8 List Lia Arith Bool.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session Package Tree RuleSeq.

Import ListNotations.

(*
  Rewinding rules: soundness of sequential composition.

      pseq p q   run p, then the shape q selects at p's transcript;
                 accept when both do

  The rule (pseq_sound, T3.4): if p is sound at arities ks and every
  q t (at an accepting t) is sound at ks', then pseq p q is sound at
  ks ++ ks'.  A (ks ++ ks')-tree of pseq p q is a ks-tree of p with a
  ks'-tree of some q t hanging at each leaf; the rule cuts it at
  p's leaves (pseq_trunc) and follows one branch down to a leaf
  (pseq_leaf).

  Proved:
  - pseq_sound (T3.4).
  - seq_proto_sound (T3.5): RuleSeq.seq_proto is sound at [2; 2].
    seq_proto *is* pseq of two package shapes (seq_proto_pseq, by
    reflexivity), so this is the rule applied to the axiom
    Tree.pkg_proto_sound twice.
  - accept_pseq_done, pguard_accept, pguard_unguard: the verdict
    guard used at the junction.

  Side conditions.  length ks = coins s places the junction at the
  leaves of the p-tree.  Every arity is at least 1: with an arity
  0 the tree has no leaves, is vacuously accepting, and yields
  nothing.

  The conclusion of pseq_sound gives R for p and R' t for *some*
  accepting transcript t of p — the one on the branch followed —
  not for a t of the caller's choice.

  Parallel composition needs no rule here: RuleAnd, RuleOr and
  PkgThresh produce packages, and Tree.pkg_proto_sound applies to
  them, at the same arity [2].
*)

(* And a boolean into the verdict of a shape. *)
Fixpoint pguard {s : list dir} (b : bool) (p : proto s) : proto s :=
  match p with
  | Send A k => Send A (fun a => pguard b (k a))
  | Coin C cs k => Coin C cs (fun c => pguard b (k c))
  | Done ok => Done (b && ok)
  end.

Fixpoint pseq {s s' : list dir} (p : proto s) :
  (transcript p -> proto s') -> proto (s ++ s') :=
  match p in proto s0
    return (transcript p -> proto s') -> proto (s0 ++ s') with
  | Send A k => fun q =>
      Send A (fun a => pseq (k a) (fun t => q (existT _ a t)))
  | Coin C cs k => fun q =>
      Coin C cs (fun c => pseq (k c) (fun t => q (existT _ c t)))
  | Done ok => fun q => pguard ok (q tt)
  end.

Lemma accept_pseq_done :
  ∀ (s' : list dir) (ok : bool) (q : unit -> proto s'),
  pseq (Done ok) q = pguard ok (q tt).
Proof.
  intros *; reflexivity.
Qed.

(* Rebuild the children of a coin node, one by one. *)
Lemma list_sig_map {C : Type} (X Y : C -> Type)
  (Pre : ∀ c, X c -> Prop) (Post : ∀ c, Y c -> Prop) :
  (∀ c x, Pre c x -> ∃ y, Post c y) ->
  ∀ l : list {c : C & X c},
  (∀ ct, In ct l -> Pre (projT1 ct) (projT2 ct)) ->
  ∃ l' : list {c : C & Y c},
    map (@projT1 C Y) l' = map (@projT1 C X) l ∧
    (∀ ct, In ct l' -> Post (projT1 ct) (projT2 ct)).
Proof.
  intros ha.
  induction l as [|(c & x) l ihl]; intros hb.
  +
    exists []; split; [reflexivity | intros ct []].
  +
    destruct (ha c x (hb _ (or_introl eq_refl))) as (y & hc).
    destruct (ihl (fun ct hd => hb ct (or_intror hd))) as (l' & hd & he).
    exists (existT _ c y :: l'); split.
    cbn; rewrite hd; reflexivity.
    intros ct [hf | hf].
    subst ct; exact hc.
    eapply he; exact hf.
Qed.

(* An accepting guarded tree with a leaf has a true guard. *)
Lemma pguard_accept :
  ∀ (s : list dir) (p : proto s) (b : bool) (ks : list nat)
    (t : dtree (pguard b p) ks),
  Forall (fun k => 1 <= k) ks ->
  dwf (pguard b p) ks t -> daccept (pguard b p) ks t -> b = true.
Proof.
  induction p as [s A k ih | s C cs k ih | ok]; intros b ks t ha hb hc.
  +
    cbn in t, hb, hc.
    eapply (ih (projT1 t) b ks (projT2 t)); assumption.
  +
    destruct ks as [|k₁ ks]; cbn in t, hb, hc.
    contradiction.
    destruct hb as (hb & _ & hd).
    inversion ha as [|? ? he hf]; subst.
    destruct t as [|ct t]; cbn in he; [lia |].
    eapply (ih (projT1 ct) b ks (projT2 ct) hf).
    eapply hd; left; reflexivity.
    eapply hc; left; reflexivity.
  +
    cbn in hc.
    eapply andb_true_iff in hc; exact (proj1 hc).
Qed.

(* Dropping the guard keeps a tree well-formed and accepting. *)
Lemma pguard_unguard :
  ∀ (s : list dir) (p : proto s) (b : bool) (ks : list nat)
    (t : dtree (pguard b p) ks),
  dwf (pguard b p) ks t -> daccept (pguard b p) ks t ->
  ∃ t' : dtree p ks, dwf p ks t' ∧ daccept p ks t'.
Proof.
  induction p as [s A k ih | s C cs k ih | ok]; intros b ks t hb hc.
  +
    cbn in t, hb, hc.
    destruct (ih (projT1 t) b ks (projT2 t) hb hc) as (t' & hd & he).
    exists (existT _ (projT1 t) t'); split; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in t, hb, hc.
    contradiction.
    destruct hb as (hb & hd & he).
    destruct (list_sig_map
      (fun c => dtree (pguard b (k c)) ks) (fun c => dtree (k c) ks)
      (fun c x => dwf (pguard b (k c)) ks x ∧
                  daccept (pguard b (k c)) ks x)
      (fun c y => dwf (k c) ks y ∧ daccept (k c) ks y)
      (fun c x hf => ih c b ks x (proj1 hf) (proj2 hf)) t
      (fun ct hf => conj (he ct hf) (hc ct hf))) as (l & hf & hg).
    exists l; cbn; split; [split; [| split] |].
    ++
      pose proof (f_equal (@length C) hf) as hl.
      rewrite !length_map in hl; exact (eq_trans hl hb).
    ++
      refine (eq_ind_r (fun m => NoDup m) hd _); exact hf.
    ++
      intros ct hh; exact (proj1 (hg ct hh)).
    ++
      intros ct hh; exact (proj2 (hg ct hh)).
  +
    cbn in hc |- *.
    exists tt; split; [exact I |].
    eapply andb_true_iff in hc; exact (proj2 hc).
Qed.

(* Cut a tree of pseq p q at the leaves of p. *)
Lemma pseq_trunc :
  ∀ (s : list dir) (p : proto s) (s' : list dir)
    (q : transcript p -> proto s') (ks ks' : list nat)
    (t : dtree (pseq p q) (ks ++ ks')),
  length ks = coins s -> Forall (fun k => 1 <= k) ks' ->
  dwf (pseq p q) (ks ++ ks') t -> daccept (pseq p q) (ks ++ ks') t ->
  ∃ t' : dtree p ks, dwf p ks t' ∧ daccept p ks t'.
Proof.
  induction p as [s A k ih | s C cs k ih | ok];
  intros s' q ks ks' t ha hb hc hd.
  +
    cbn in t, ha, hc, hd.
    destruct (ih (projT1 t) s' _ ks ks' (projT2 t) ha hb hc hd)
      as (t' & he & hf).
    exists (existT _ (projT1 t) t'); split; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in ha; [discriminate |].
    cbn in t, hc, hd.
    destruct hc as (hc & he & hf).
    destruct (list_sig_map
      (fun c => dtree (pseq (k c) (fun t => q (existT _ c t)))
        (ks ++ ks'))
      (fun c => dtree (k c) ks)
      (fun c x =>
        dwf (pseq (k c) (fun t => q (existT _ c t))) (ks ++ ks') x ∧
        daccept (pseq (k c) (fun t => q (existT _ c t))) (ks ++ ks') x)
      (fun c y => dwf (k c) ks y ∧ daccept (k c) ks y)
      (fun c x hg => ih c s' _ ks ks' x ltac:(lia) hb
        (proj1 hg) (proj2 hg)) t
      (fun ct hg => conj (hf ct hg) (hd ct hg))) as (l & hg & hh).
    exists l; cbn; split; [split; [| split] |].
    ++
      pose proof (f_equal (@length C) hg) as hl.
      rewrite !length_map in hl; exact (eq_trans hl hc).
    ++
      refine (eq_ind_r (fun m => NoDup m) he _); exact hg.
    ++
      intros ct hi; exact (proj1 (hh ct hi)).
    ++
      intros ct hi; exact (proj2 (hh ct hi)).
  +
    destruct ks as [|k₁ ks]; cbn in ha; [| discriminate].
    cbn in t, hc, hd |- *.
    exists tt; split; [exact I |].
    eapply (pguard_accept _ (q tt) ok ks' t hb hc hd).
Qed.

(* Follow one branch of a tree of pseq p q down to a leaf of p. *)
Lemma pseq_leaf :
  ∀ (s : list dir) (p : proto s) (s' : list dir)
    (q : transcript p -> proto s') (ks ks' : list nat)
    (t : dtree (pseq p q) (ks ++ ks')),
  length ks = coins s ->
  Forall (fun k => 1 <= k) ks -> Forall (fun k => 1 <= k) ks' ->
  dwf (pseq p q) (ks ++ ks') t -> daccept (pseq p q) (ks ++ ks') t ->
  ∃ (r : transcript p), accept p r = true ∧
  ∃ t' : dtree (q r) ks', dwf (q r) ks' t' ∧ daccept (q r) ks' t'.
Proof.
  induction p as [s A k ih | s C cs k ih | ok];
  intros s' q ks ks' t ha hb hb' hc hd.
  +
    cbn in t, ha, hc, hd.
    destruct (ih (projT1 t) s' _ ks ks' (projT2 t) ha hb hb' hc hd)
      as (r & he & hf).
    exists (existT _ (projT1 t) r); split; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in ha; [discriminate |].
    cbn in t, hc, hd.
    destruct hc as (hc & _ & hf).
    inversion hb as [|? ? hg hh]; subst.
    destruct t as [|ct t]; cbn in hg; [lia |].
    destruct (ih (projT1 ct) s' _ ks ks' (projT2 ct) ltac:(lia) hh hb'
      (hf ct (or_introl eq_refl)) (hd ct (or_introl eq_refl)))
      as (r & he & hi).
    exists (existT _ (projT1 ct) r); split; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in ha; [| discriminate].
    cbn in t, hc, hd.
    exists tt; split.
    cbn; eapply (pguard_accept _ (q tt) ok ks' t hb' hc hd).
    eapply (pguard_unguard _ (q tt) ok ks' t hc hd).
Qed.

(* T3.4: the rewinding rule for sequencing. *)
Theorem pseq_sound :
  ∀ (s s' : list dir) (p : proto s) (q : transcript p -> proto s')
    (ks ks' : list nat) (R : Prop) (R' : transcript p -> Prop),
  length ks = coins s ->
  Forall (fun k => 1 <= k) ks -> Forall (fun k => 1 <= k) ks' ->
  proto_sound p ks R ->
  (∀ r, accept p r = true -> proto_sound (q r) ks' (R' r)) ->
  proto_sound (pseq p q) (ks ++ ks')
    (R ∧ ∃ r, accept p r = true ∧ R' r).
Proof.
  intros * ha hb hc hd he t hf hg.
  split.
  +
    destruct (pseq_trunc s p s' q ks ks' t ha hc hf hg) as (t' & hh & hi).
    eapply (hd t' hh hi).
  +
    destruct (pseq_leaf s p s' q ks ks' t ha hb hc hf hg)
      as (r & hh & t' & hi & hj).
    exists r; split; [exact hh |].
    eapply (he r hh t' hi hj).
Qed.

Section SeqSound.

  Context {C D : Type} (P : sigma_pkg C).
  Context (Q : pk_ann P * C * pk_resp P -> sigma_pkg D).
  Context (lc : list C) (ld : list D).

  (* P's transcript, as the triple Q is indexed by. *)
  Definition pkg_run (r : transcript (pkg_proto lc P)) :
    pk_ann P * C * pk_resp P :=
    (projT1 r, projT1 (projT2 r), projT1 (projT2 (projT2 r))).

  (* The six-move shape is the sequencing of two package shapes. *)
  Lemma seq_proto_pseq :
    seq_proto P Q lc ld =
    pseq (pkg_proto lc P) (fun r => pkg_proto ld (Q (pkg_run r))).
  Proof.
    reflexivity.
  Qed.

  (* T3.5: sequential composition is sound at [2; 2]. *)
  Theorem seq_proto_sound :
    proto_sound (seq_proto P Q lc ld) [2; 2]
      ((∃ w : pk_wit P, pk_rel P w) ∧
       ∃ (a : pk_ann P) (c : C) (z : pk_resp P),
         pk_verify P a c z = true ∧
         ∃ w' : pk_wit (Q (a, c, z)), pk_rel (Q (a, c, z)) w').
  Proof.
    intros t ha hb.
    destruct (pseq_sound _ _ (pkg_proto lc P)
      (fun r => pkg_proto ld (Q (pkg_run r))) [2] [2]
      (∃ w : pk_wit P, pk_rel P w)
      (fun r => ∃ w' : pk_wit (Q (pkg_run r)), pk_rel (Q (pkg_run r)) w')
      eq_refl
      ltac:(repeat constructor) ltac:(repeat constructor)
      (pkg_proto_sound lc P)
      (fun r _ => pkg_proto_sound ld (Q (pkg_run r))) t ha hb)
      as (hc & r & hd & he).
    split; [exact hc |].
    destruct r as (a & c & z & []).
    exists a, c, z; split; [exact hd | exact he].
  Qed.

End SeqSound.
