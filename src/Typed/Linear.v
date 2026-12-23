From Stdlib Require Import Utf8 List Bool String Lia.
From Compiler Require Import
  Dsl.

Import ListNotations.

(*
  Linear witness contexts, on DSL statements.

      wt Δ s      statement s is well typed in the context Δ of
                  private variables

  A variable is a resource.

      wt_pure   a pure AND-tree of leaves is one leaf after
                compilation: one witness vector, variables used
                freely
      wt_and    AND splits the context: its two sides get disjoint
                parts.  The compiled sides have independent
                witnesses, so a variable on both sides would not be
                forced to one value
      wt_or     OR shares the context: only one branch is proved
      wt_weak   a statement need not use all of its context (the
                discipline is affine)

  Proved:
  - wt_vars: a well-typed statement only mentions variables of its
    context.
  - wt_iff_disj_inv: Dsl.disj_inv is type checking — a statement
    passes the checker exactly when it has a typing derivation — and
    wt_principal: stmt_vars s is then a context for it.
  - not_wt: a statement the checker rejects has no derivation in any
    context.
  - disjointb_spec, pure_disj_inv: the two facts about the checker
    the equivalence rests on.

  Not proved here: anything semantic.  What a derivation buys — the
  compiled package realises the statement's denotation — is
  DslTyped.wt_realises.  Contraction (sharing a variable across an
  AND, licensed by a commitment) is not a rule of this judgement; it
  is RuleLinear.realises_contract and DslTyped.repair_realises.
*)
Section Linear.

  Context {F : Type}.

  #[local] Notation stmt := (@stmt F).

  Inductive wt : list string -> stmt -> Prop :=
  | wt_pure (Δ : list string) (s : stmt) :
      pureb s = true -> incl (stmt_vars s) Δ -> wt Δ s
  | wt_and (Δ₁ Δ₂ : list string) (a b : stmt) :
      wt Δ₁ a -> wt Δ₂ b -> disjointb Δ₁ Δ₂ = true ->
      wt (Δ₁ ++ Δ₂) (SAnd a b)
  | wt_or (Δ : list string) (a b : stmt) :
      wt Δ a -> wt Δ b -> wt Δ (SOr a b)
  | wt_weak (Δ Δ' : list string) (s : stmt) :
      wt Δ s -> incl Δ Δ' -> wt Δ' s.

  (* T4.1 *)
  Lemma wt_vars :
    ∀ (Δ : list string) (s : stmt), wt Δ s -> incl (stmt_vars s) Δ.
  Proof.
    induction 1 as [Δ s ha hb | Δ₁ Δ₂ a b ha iha hb ihb hc |
      Δ a b ha iha hb ihb | Δ Δ' s ha iha hb].
    +
      exact hb.
    +
      cbn; eapply incl_app.
      eapply incl_appl; exact iha.
      eapply incl_appr; exact ihb.
    +
      cbn; eapply incl_app; assumption.
    +
      eapply incl_tran; eassumption.
  Qed.

  Lemma existsb_eqb_in :
    ∀ (l : list string) (x : string),
    existsb (String.eqb x) l = true <-> In x l.
  Proof.
    intros l x; rewrite existsb_exists; split.
    +
      intros (y & ha & hb).
      eapply String.eqb_eq in hb; subst; exact ha.
    +
      intro ha; exists x; split; [exact ha | eapply String.eqb_refl].
  Qed.

  Lemma disjointb_spec :
    ∀ l₁ l₂ : list string,
    disjointb l₁ l₂ = true <-> (∀ x, In x l₁ -> ¬ In x l₂).
  Proof.
    intros l₁ l₂; unfold disjointb.
    rewrite forallb_forall; split.
    +
      intros ha x hb hc.
      pose proof (ha x hb) as hd.
      eapply negb_true_iff in hd.
      eapply existsb_eqb_in in hc.
      rewrite hc in hd; discriminate.
    +
      intros ha x hb.
      eapply negb_true_iff.
      destruct (existsb (String.eqb x) l₂) eqn:hc; [| reflexivity].
      eapply existsb_eqb_in in hc.
      exfalso; eapply ha; eassumption.
  Qed.

  Lemma disjointb_incl :
    ∀ l₁ l₂ m₁ m₂ : list string,
    disjointb l₁ l₂ = true -> incl m₁ l₁ -> incl m₂ l₂ ->
    disjointb m₁ m₂ = true.
  Proof.
    intros * ha hb hc.
    eapply disjointb_spec.
    intros x hd he.
    eapply (proj1 (disjointb_spec l₁ l₂) ha x); [eapply hb | eapply hc];
    assumption.
  Qed.

  Lemma pureb_and :
    ∀ a b : stmt, pureb (SAnd a b) = pureb a && pureb b.
  Proof.
    intros a b; unfold pureb; cbn.
    destruct (leaves_only a); [| reflexivity].
    destruct (leaves_only b); reflexivity.
  Qed.

  (* A pure statement passes the checker. *)
  Lemma pure_disj_inv :
    ∀ s : stmt, pureb s = true -> disj_inv s = true.
  Proof.
    destruct s as [eqs | a b | a b]; intros ha.
    +
      reflexivity.
    +
      rewrite pureb_and in ha.
      cbn; rewrite ha; reflexivity.
    +
      discriminate ha.
  Qed.

  Lemma wt_disj_inv :
    ∀ (Δ : list string) (s : stmt), wt Δ s -> disj_inv s = true.
  Proof.
    induction 1 as [Δ s ha hb | Δ₁ Δ₂ a b ha iha hb ihb hc |
      Δ a b ha iha hb ihb | Δ Δ' s ha iha hb].
    +
      eapply pure_disj_inv; exact ha.
    +
      cbn; rewrite iha, ihb.
      rewrite (disjointb_incl Δ₁ Δ₂ _ _ hc (wt_vars _ _ ha)
        (wt_vars _ _ hb)).
      cbn; eapply orb_true_r.
    +
      cbn; rewrite iha, ihb; reflexivity.
    +
      exact iha.
  Qed.

  (* The principal context. *)
  Lemma wt_principal :
    ∀ s : stmt, disj_inv s = true -> wt (stmt_vars s) s.
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb]; intros ha.
    +
      eapply wt_pure; [reflexivity | eapply incl_refl].
    +
      cbn in ha.
      destruct (pureb a && pureb b) eqn:hb.
      ++
        eapply wt_pure.
        rewrite pureb_and; exact hb.
        eapply incl_refl.
      ++
        cbn in ha.
        eapply andb_true_iff in ha; destruct ha as (ha & hc).
        eapply andb_true_iff in ha; destruct ha as (ha & hd).
        cbn; eapply wt_and; [eapply iha | eapply ihb |]; assumption.
    +
      cbn in ha.
      eapply andb_true_iff in ha; destruct ha as (ha & hc).
      cbn; eapply wt_or.
      eapply wt_weak; [eapply iha; exact ha | eapply incl_appl, incl_refl].
      eapply wt_weak; [eapply ihb; exact hc | eapply incl_appr, incl_refl].
  Qed.

  (* T4.2: the checker is type checking. *)
  Theorem wt_iff_disj_inv :
    ∀ s : stmt, (∃ Δ : list string, wt Δ s) <-> disj_inv s = true.
  Proof.
    intros s; split.
    +
      intros (Δ & ha); eapply wt_disj_inv; exact ha.
    +
      intros ha; exists (stmt_vars s); eapply wt_principal; exact ha.
  Qed.

  (* T4.3, in general form: rejected statements are ill typed. *)
  Corollary not_wt :
    ∀ s : stmt, disj_inv s = false -> ¬ ∃ Δ : list string, wt Δ s.
  Proof.
    intros s ha hb.
    eapply wt_iff_disj_inv in hb.
    rewrite hb in ha; discriminate.
  Qed.

End Linear.
