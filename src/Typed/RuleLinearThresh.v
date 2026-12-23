From Stdlib Require Import Utf8 List Bool Lia Arith.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session Package PkgThresh RuleLinear.

Import ListNotations.

(*
  The threshold rule over linear contexts (T6.13, package level).

      Δᵢ ⊢ Pᵢ ⊨ Sᵢ   (i < n)      the Δᵢ pairwise disjoint, all ⊆ Δ
      ---------------------------------------------------------------
      Δ ⊢ pkg_thresh P x n thr ⊨ "at least thr of the Sᵢ hold"

  The conclusion is about one environment:

      thr_sat thr n S e  :=  ∃ m : nat -> bool,
                               thr <= cnt m n ∧
                               ∀ i < n, m i = true -> S i e.

  Proved:
  - cnt_ext, cnt_trim: counting a mask; a mask with at least t
    marks contains one with exactly t.
  - realises_thresh: the rule.  Completeness trims the satisfied
    set to exactly thr children (the package's relation asks for
    exactly thr witnesses); soundness glues the thr extracted
    environments along the disjoint contexts.

  The contexts must be disjoint, as for ⊗ and unlike ⊕: for
  thr >= 2 the extractor returns one environment per satisfied
  child, and they are only one environment if they do not overlap.
  The side condition is not shown necessary here.
*)

Fixpoint cnt (m : nat -> bool) (k : nat) : nat :=
  match k with
  | 0 => 0
  | S j => (if m j then 1 else 0) + cnt m j
  end.

Lemma cnt_ext :
  ∀ (k : nat) (m m' : nat -> bool),
  (∀ i, i < k -> m i = m' i) -> cnt m k = cnt m' k.
Proof.
  induction k as [|k ih]; intros m m' ha; cbn.
  +
    reflexivity.
  +
    rewrite (ha k (Nat.lt_succ_diag_r k)), (ih m m');
    [reflexivity | intros i hb; eapply ha; lia].
Qed.

Lemma cnt_false : ∀ k : nat, cnt (fun _ => false) k = 0.
Proof.
  induction k as [|k ih]; cbn; [reflexivity | exact ih].
Qed.

Lemma cnt_trim :
  ∀ (k t : nat) (m : nat -> bool),
  t <= cnt m k ->
  ∃ m' : nat -> bool, cnt m' k = t ∧
    ∀ i, i < k -> m' i = true -> m i = true.
Proof.
  induction k as [|k ih]; intros t m ha.
  +
    cbn in ha.
    exists m; split; [cbn; lia | intros i hb; lia].
  +
    destruct t as [|t].
    {
      exists (fun _ => false); split;
      [eapply cnt_false | intros i _ hb; discriminate].
    }
    cbn in ha.
    destruct (m k) eqn:hb.
    ++
      destruct (ih t m ltac:(lia)) as (m' & hc & hd).
      exists (fun i => if Nat.eqb i k then true else m' i); split.
      +++
        cbn; rewrite Nat.eqb_refl.
        rewrite (cnt_ext k _ m'); [rewrite hc; reflexivity |].
        intros i he.
        destruct (Nat.eqb_spec i k); [lia | reflexivity].
      +++
        intros i he hf.
        destruct (Nat.eqb_spec i k) as [hg | hg];
        [subst i; exact hb | eapply hd; [lia | exact hf]].
    ++
      destruct (ih (S t) m ltac:(lia)) as (m' & hc & hd).
      exists (fun i => if Nat.eqb i k then false else m' i); split.
      +++
        cbn; rewrite Nat.eqb_refl.
        rewrite (cnt_ext k _ m'); [rewrite hc; reflexivity |].
        intros i he.
        destruct (Nat.eqb_spec i k); [lia | reflexivity].
      +++
        intros i he hf.
        destruct (Nat.eqb_spec i k) as [hg | hg];
        [discriminate | eapply hd; [lia | exact hf]].
Qed.

Section RuleLinearThresh.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Context {V : Type} (Vdec : ∀ x y : V, {x = y} + {x <> y}).

  Context (P : nat -> sigma_pkg F) (x : nat -> F) (n thr : nat).
  Context (Hthr : thr <= n).
  Context (x_inj : ∀ i j, i < n -> j < n -> x i = x j -> i = j).
  Context (x_nz : ∀ i, i < n -> x i <> zero).
  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  #[local] Notation env := (V -> F).
  #[local] Notation W := (hp (fun i => option (pk_wit (P i)))).

  Definition thr_sat (t k : nat) (S : nat -> env -> Prop) (e : env) :
    Prop :=
    ∃ m : nat -> bool, t <= cnt m k ∧ ∀ i, i < k -> m i = true -> S i e.

  Context (Δf : nat -> list V) (S : nat -> env -> Prop) (Brk : Prop)
    (Δ : list V).
  Context (hr : ∀ i, i < n -> @realises V F F (Δf i) (P i) (S i) Brk).
  Context (hin : ∀ i, i < n -> incl (Δf i) Δ).
  Context (hdis : ∀ i j, i < n -> j < n -> i <> j ->
    ∀ v, In v (Δf i) -> ¬ In v (Δf j)).

  (* witnesses for the marked children *)
  Lemma build_wit :
    ∀ (k : nat) (m : nat -> bool), k <= n ->
    (∀ i, i < k -> m i = true -> ∃ v, pk_rel (P i) v) ->
    ∃ w : W k, valid P k w ∧ somes P k w = cnt m k.
  Proof.
    induction k as [|k ih]; intros m ha hb.
    +
      exists tt; split; [exact I | reflexivity].
    +
      destruct (ih m ltac:(lia) (fun i hc => hb i ltac:(lia)))
        as (w & hc & hd).
      destruct (m k) eqn:he.
      ++
        destruct (hb k ltac:(lia) he) as (v & hf).
        exists (w, Some v); cbn; rewrite he, hd.
        split; [split; assumption | reflexivity].
      ++
        exists (w, None); cbn; rewrite he, hd.
        split; [split; [assumption | exact I] | reflexivity].
  Qed.

  (* one environment for the children that have a witness *)
  Lemma extract_env :
    ∀ (k : nat) (w : W k), k <= n -> valid P k w ->
    Brk ∨ ∃ (e : env) (m : nat -> bool),
      cnt m k = somes P k w ∧ ∀ i, i < k -> m i = true -> S i e.
  Proof.
    induction k as [|k ih]; intros w ha hb.
    +
      right; exists (fun _ => zero), (fun _ => false).
      split; [reflexivity | intros i hc; lia].
    +
      destruct w as (w & o); cbn in hb; destruct hb as (hb & hc).
      destruct (ih w ltac:(lia) hb) as [hd | (e & m & hd & he)];
      [left; exact hd |].
      destruct o as [v |].
      ++
        destruct (rl_sound _ _ _ _ (hr k ltac:(lia))
          (ex_intro _ v hc)) as [(ek & hf) | hf]; [| left; exact hf].
        right.
        exists (fun y => if in_dec Vdec y (Δf k) then ek y else e y),
          (fun i => if Nat.eqb i k then true else m i).
        split.
        +++
          cbn; rewrite Nat.eqb_refl, <-hd.
          rewrite (cnt_ext k _ m); [reflexivity |].
          intros i hg.
          destruct (Nat.eqb_spec i k); [lia | reflexivity].
        +++
          intros i hg hh.
          destruct (Nat.eqb_spec i k) as [hi | hi].
          *
            subst i.
            eapply (rl_supp _ _ _ _ (hr k ltac:(lia)) ek); [| exact hf].
            intros y hj.
            destruct (in_dec Vdec y (Δf k)); [reflexivity | contradiction].
          *
            eapply (rl_supp _ _ _ _ (hr i ltac:(lia)) e);
            [| eapply he; [lia | exact hh]].
            intros y hj.
            destruct (in_dec Vdec y (Δf k)) as [hk | hk]; [| reflexivity].
            exfalso.
            eapply (hdis i k ltac:(lia) ltac:(lia) hi y hj hk).
      ++
        right.
        exists e, (fun i => if Nat.eqb i k then false else m i).
        split.
        +++
          cbn; rewrite Nat.eqb_refl, <-hd.
          rewrite (cnt_ext k _ m); [reflexivity |].
          intros i hg.
          destruct (Nat.eqb_spec i k); [lia | reflexivity].
        +++
          intros i hg hh.
          destruct (Nat.eqb_spec i k) as [hi | hi];
          [discriminate | eapply he; [lia | exact hh]].
  Qed.

  Theorem realises_thresh :
    @realises V F F Δ
      (pkg_thresh (Fdec := Fdec) (Hfield := Hfield)
        P x n thr Hthr x_inj x_nz lf Hlfn Hnd Hall)
      (thr_sat thr n S) Brk.
  Proof.
    constructor.
    +
      intros e e' ha (m & hb & hc).
      exists m; split; [exact hb |].
      intros i hd he.
      eapply (rl_supp _ _ _ _ (hr i hd) e); [| eapply hc; assumption].
      intros y hf; eapply ha, (hin i hd); exact hf.
    +
      intros (e & m & ha & hb).
      destruct (cnt_trim n thr m ha) as (m' & hc & hd).
      destruct (build_wit n m' (Nat.le_refl n)) as (w & he & hf).
      {
        intros i hg hh.
        eapply (rl_complete _ _ _ _ (hr i hg)).
        exists e; eapply hb; [exact hg | eapply hd; assumption].
      }
      exists w; split; [| exact he].
      pose proof (sims_somes P x n thr Hthr n w) as hg.
      rewrite hf, hc in hg; lia.
    +
      intros (w & ha & hb).
      destruct (extract_env n w (Nat.le_refl n) hb)
        as [hc | (e & m & hc & hd)]; [right; exact hc |].
      left; exists e, m; split; [| exact hd].
      pose proof (sims_somes P x n thr Hthr n w) as he.
      cbn in ha; lia.
  Qed.

End RuleLinearThresh.
