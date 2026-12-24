From Stdlib Require Import Setoid setoid_ring.Field
  Utf8 List Bool String Lia.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  KnowledgeError.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package CompTyped Knowledge Linear RuleLinear.

Import ListNotations.

(*
  DSL statements as typed packages.

  Proved:
  - wt_realises (T4.10, headline): for a well-typed statement s
    (Linear.wt Δ s), the package of its compiled relation realises
    its denotation over Δ, with no escape.  The side condition
    disj_inv of Dsl.compile_protocol_soundness is a typing
    derivation.
  - wt_knowledge_error: hence a well-typed statement that no
    environment satisfies is accepted with probability ≤ 1/|lf|.
  - log_leaf_denote: the denotation of a one-term leaf.
  - repair_disj_inv, repair_wt (T4.11): the Pedersen repair of
    AND(sc, OR(sa, sb)) is well typed, when sc, sa, sb are pure and
    share exactly one variable x.
  - repair_realises (T4.12): the package of the *repaired* statement
    realises the *original*, ill-typed statement — together with
    "the published commitment opens to x" — up to a discrete-log
    relation between the commitment bases.  Contraction on x, paid
    for by the commitment.
  - repaired_knowledge_error (T4.13): the end-to-end bound.

  Restrictions, all inherited from Dsl.v:
  - one shared variable (shared_vars sc sa sb = [x]):
    Dsl.auto_repair_complete is proved for that case only;
  - sc, sa, sb pure: the repair puts each renamed branch in an AND
    with a commitment leaf mentioning the same copy, which the
    checker accepts only when both sides merge into one leaf;
  - the '#'-generated names are assumed fresh and distinct
    (hypotheses, true by computation on concrete statements);
  - the realised statement includes
    genv (c_name x) = A ^ x · B ^ (r_name x): the commitment is a
    public input, and Dsl.auto_repair_complete assumes it is well
    formed.

  Not proved here: several shared variables; non-pure branches.
  That the commitment alone hides x, when dl_break holds, is
  PedersenHiding.pedersen_hiding; that a run of the repaired
  protocol hides x is not proved.
*)
Section DslTyped.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  (* A duplicate-free enumeration of the field. *)
  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).

  #[local] Notation stmt := (@stmt F).
  #[local] Notation compileC :=
    (@compile F add mul opp G gid ginv gop gpow n privs genv penv).
  #[local] Notation denoteC :=
    (@stmt_denote F add mul opp G gid gop gpow genv penv).
  #[local] Notation pkgC s :=
    (@interp F zero one add mul sub div opp inv Fdec G gid ginv gop
      gpow Gdec Hvec lf Hlfn Hnd Hall (compileC s)).
  #[local] Notation realisesC :=
    (@realises string F F).

  (* T4.10 *)
  Theorem wt_realises :
    ∀ (Δ : list string) (s : stmt),
    wf_stmt privs s = true ->
    nodupb (Vector.to_list privs) = true ->
    wt Δ s ->
    realisesC Δ (pkgC s) (fun e => denoteC e s) False.
  Proof.
    intros * ha hb hc.
    constructor.
    +
      intros e e' hd he.
      eapply (stmt_denote_ext genv penv s e e'); [| exact he].
      intros y hy; eapply hd, (wt_vars Δ s hc); exact hy.
    +
      intros (e & hd).
      exact (@compile_stmt_sound F zero one add mul sub div opp inv
        G gid ginv gop gpow n privs genv penv Hvec s e ha hb hd).
    +
      intros (w & hd); left.
      eapply (@compile_stmt_reflect F zero one add mul sub div opp inv
        G gid ginv gop gpow n privs genv penv Hvec s ha hb
        (wt_disj_inv Δ s hc) w hd).
  Qed.

  Theorem wt_knowledge_error :
    ∀ (Δ : list string) (s : stmt) (hne : cvectors lf 1 <> []),
    wf_stmt privs s = true ->
    nodupb (Vector.to_list privs) = true ->
    wt Δ s -> 2 <= List.length lf ->
    ¬ (∃ e, denoteC e s) ->
    ∀ σ : strategy (upkg (pkgC s)),
    leq (prob_of_an_event (run (upkg (pkgC s)) σ)
          (uniform_with_replacement (cvectors lf 1) hne))
        {| num := 1; denum := BinPos.Pos.of_nat (List.length lf) |} = true.
  Proof.
    intros * ha hb hc hd he σ.
    eapply (realises_knowledge_error lf Δ (pkgC s)
      (fun e => denoteC e s) False hne
      (wt_realises Δ s ha hb hc) Hnd hd he (fun hf => hf)).
  Qed.

  Add Field field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div vector_space_field).

  (* A one-term leaf says: the point Pn is Bn to the power v. *)
  Lemma log_leaf_denote :
    ∀ (Pn v Bn : string) (e : string -> F),
    denoteC e (SLeaf [@simple_eq F one Pn [mkterm (PConst one) v Bn]])
    <-> genv Pn = gpow (genv Bn) (e v).
  Proof.
    intros *.
    assert (ha : mul one (e v) = e v). field.
    assert (hb : @eq_denote F add mul opp G gid gop gpow genv penv e
      (@simple_eq F one Pn [mkterm (PConst one) v Bn]) <->
      genv Pn = gpow (genv Bn) (e v)).
    {
      rewrite (@simple_eq_denote F zero one add mul sub div opp inv
        G gid ginv gop gpow genv penv Hvec).
      unfold terms_fold, term_denote; cbn.
      rewrite ha, right_identity; reflexivity.
    }
    cbn [stmt_denote]; split; intro hc.
    +
      inversion hc as [| ? ? hd he]; subst.
      eapply hb; exact hd.
    +
      constructor; [eapply hb; exact hc | constructor].
  Qed.

  (* ---------------- The repair is well typed ---------------- *)

  Lemma leaves_only_rename :
    ∀ (x x' : string) (s : stmt),
    leaves_only (rename_stmt x x' s) =
    option_map (map (rename_eq x x')) (leaves_only s).
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb]; cbn.
    +
      reflexivity.
    +
      rewrite iha, ihb.
      destruct (leaves_only a); [| reflexivity].
      destruct (leaves_only b); [| reflexivity].
      cbn; rewrite map_app; reflexivity.
    +
      reflexivity.
  Qed.

  Lemma pureb_rename :
    ∀ (x x' : string) (s : stmt),
    pureb (rename_stmt x x' s) = pureb s.
  Proof.
    intros *; unfold pureb.
    rewrite leaves_only_rename.
    destruct (leaves_only s); reflexivity.
  Qed.

  (* A variable of a renamed statement is the new name, or an old
     variable other than the renamed one. *)
  Lemma rename_vars :
    ∀ (x x' y : string) (s : stmt),
    In y (stmt_vars (rename_stmt x x' s)) ->
    y = x' ∨ (In y (stmt_vars s) ∧ y <> x).
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb]; cbn; intros ha.
    +
      eapply in_flat_map in ha.
      destruct ha as (e & ha & hb).
      eapply in_map_iff in ha.
      destruct ha as (e₀ & ha & hc); subst e.
      cbn in hb.
      rewrite map_map in hb.
      eapply in_map_iff in hb.
      destruct hb as (t & hb & hd).
      cbn in hb.
      destruct (String.eqb (t_var t) x) eqn:he.
      ++
        left; symmetry; exact hb.
      ++
        right; split.
        eapply in_flat_map; exists e₀; split; [exact hc |].
        eapply in_map_iff; exists t; split; assumption.
        intro hf; subst y.
        rewrite hf, String.eqb_refl in he; discriminate.
    +
      eapply in_app_or in ha.
      destruct ha as [ha | ha];
      [destruct (iha ha) as [hb | (hb & hc)] |
       destruct (ihb ha) as [hb | (hb & hc)]];
      try (left; exact hb); right; split; try exact hc;
      eapply in_or_app; [left | right]; exact hb.
    +
      eapply in_app_or in ha.
      destruct ha as [ha | ha];
      [destruct (iha ha) as [hb | (hb & hc)] |
       destruct (ihb ha) as [hb | (hb & hc)]];
      try (left; exact hb); right; split; try exact hc;
      eapply in_or_app; [left | right]; exact hb.
  Qed.

  Lemma dedup_in :
    ∀ (l : list string) (y : string), In y l -> In y (dedup l).
  Proof.
    induction l as [|a l ihl]; intros y ha; cbn in ha |- *.
    +
      contradiction.
    +
      destruct (existsb (String.eqb a) l) eqn:hb.
      ++
        destruct ha as [ha | ha]; [| eapply ihl; exact ha].
        subst y; eapply ihl, existsb_eqb_in; exact hb.
      ++
        destruct ha as [ha | ha]; [left; exact ha | right].
        eapply ihl; exact ha.
  Qed.

  Lemma nodup6 {X : Type} :
    ∀ a b c d e f : X, NoDup [a; b; c; d; e; f] ->
    (a <> b ∧ a <> c ∧ a <> d ∧ a <> e ∧ a <> f) ∧
    (b <> c ∧ b <> d ∧ b <> e ∧ b <> f).
  Proof.
    intros * ha.
    eapply NoDup_cons_iff in ha; destruct ha as (ha & hb).
    eapply NoDup_cons_iff in hb; destruct hb as (hb & _).
    cbn in ha, hb.
    repeat split; intro; subst; intuition congruence.
  Qed.

  Section Repair.

    Context (An Bn x : string) (sc sa sb : stmt).

    (* exactly one variable is shared between the root and the
       branches *)
    Context (Hsh : shared_vars sc sa sb = [x]).
    Context (Hpc : pureb sc = true) (Hpa : pureb sa = true)
      (Hpb : pureb sb = true).
    (* the generated names are distinct and fresh *)
    Context (Hnd6 : NoDup [x; r_name x; l_name x; lr_name x;
      rn_name x; rr_name x]).
    Context (Hfresh : ∀ y, In y [r_name x; l_name x; lr_name x;
      rn_name x; rr_name x] ->
      ¬ In y (stmt_vars sa ++ stmt_vars sb ++ stmt_vars sc)).

    #[local] Notation commitC := (@commit_eq F one).
    #[local] Notation repaired :=
      (@auto_repair F one An Bn sc sa sb).

    Lemma repair_with_one :
      repaired =
      SAnd (SAnd sc (SLeaf [commitC (c_name x) An Bn x (r_name x)]))
        (SOr
          (SAnd (rename_stmt x (l_name x) sa)
            (SLeaf [commitC (c_name x) An Bn (l_name x) (lr_name x)]))
          (SAnd (rename_stmt x (rn_name x) sb)
            (SLeaf [commitC (c_name x) An Bn (rn_name x)
              (rr_name x)]))).
    Proof.
      unfold auto_repair; rewrite Hsh; reflexivity.
    Qed.

    Lemma shared_only :
      ∀ y, In y (stmt_vars sc) ->
      In y (stmt_vars sa ++ stmt_vars sb) -> y = x.
    Proof.
      intros y ha hb.
      assert (hc : In y (shared_vars sc sa sb)).
      {
        unfold shared_vars.
        eapply dedup_in, filter_In; split; [exact ha |].
        eapply existsb_eqb_in; exact hb.
      }
      rewrite Hsh in hc.
      destruct hc as [hc | []]; symmetry; exact hc.
    Qed.

    (* T4.11 *)
    Theorem repair_disj_inv : disj_inv repaired = true.
    Proof.
      rewrite repair_with_one.
      destruct (nodup6 _ _ _ _ _ _ Hnd6) as
        ((hxr & hxl & hxlr & hxrn & hxrr) & (hrl & hrlr & hrrn & hrrr)).
      assert (hfa : ∀ y, In y [r_name x; l_name x; lr_name x;
        rn_name x; rr_name x] -> ¬ In y (stmt_vars sa)).
      intros y ha hb; eapply (Hfresh y ha), in_or_app; left; exact hb.
      assert (hfb : ∀ y, In y [r_name x; l_name x; lr_name x;
        rn_name x; rr_name x] -> ¬ In y (stmt_vars sb)).
      intros y ha hb; eapply (Hfresh y ha), in_or_app; right;
      eapply in_or_app; left; exact hb.
      assert (hfc : ∀ y, In y [r_name x; l_name x; lr_name x;
        rn_name x; rr_name x] -> ¬ In y (stmt_vars sc)).
      intros y ha hb; eapply (Hfresh y ha), in_or_app; right;
      eapply in_or_app; right; exact hb.
      assert (hpl : pureb (SAnd sc
        (SLeaf [commitC (c_name x) An Bn x (r_name x)])) = true).
      rewrite pureb_and, Hpc; reflexivity.
      assert (hpa : pureb (SAnd (rename_stmt x (l_name x) sa)
        (SLeaf [commitC (c_name x) An Bn (l_name x) (lr_name x)]))
        = true).
      rewrite pureb_and, pureb_rename, Hpa; reflexivity.
      assert (hpb : pureb (SAnd (rename_stmt x (rn_name x) sb)
        (SLeaf [commitC (c_name x) An Bn (rn_name x) (rr_name x)]))
        = true).
      rewrite pureb_and, pureb_rename, Hpb; reflexivity.
      change (disj_inv (SAnd ?a ?b)) with
        ((pureb a && pureb b) ||
         (disjointb (stmt_vars a) (stmt_vars b) &&
          disj_inv a && disj_inv b)).
      rewrite (pure_disj_inv _ hpl).
      change (disj_inv (SOr ?a ?b)) with (disj_inv a && disj_inv b).
      rewrite (pure_disj_inv _ hpa), (pure_disj_inv _ hpb).
      rewrite !andb_true_r.
      eapply orb_true_iff; right.
      eapply disjointb_spec.
      intros y ha hb.
      (* y on the root side *)
      assert (hy : In y (stmt_vars sc) ∨ y = x ∨ y = r_name x).
      {
        cbn in ha; eapply in_app_or in ha.
        destruct ha as [ha | ha]; [left; exact ha |].
        cbn in ha; intuition.
      }
      (* y on the branch side *)
      assert (hz : (y = l_name x ∨ y = lr_name x ∨
                    y = rn_name x ∨ y = rr_name x) ∨
                   ((In y (stmt_vars sa) ∨ In y (stmt_vars sb)) ∧
                    y <> x)).
      {
        cbn in hb.
        eapply in_app_or in hb; destruct hb as [hb | hb];
        eapply in_app_or in hb; destruct hb as [hb | hb].
        +
          destruct (rename_vars _ _ _ _ hb) as [hc | (hc & hd)];
          [left; left; exact hc | right; split; [left |]; assumption].
        +
          cbn in hb; left; intuition.
        +
          destruct (rename_vars _ _ _ _ hb) as [hc | (hc & hd)];
          [left; right; right; left; exact hc |
           right; split; [right |]; assumption].
        +
          cbn in hb; left; intuition.
      }
      clear ha hb.
      destruct hy as [hy | [hy | hy]].
      +
        destruct hz as [hz | ([hz | hz] & hw)].
        ++
          eapply (hfc y); [| exact hy].
          cbn; intuition.
        ++
          eapply hw, shared_only; [exact hy |].
          eapply in_or_app; left; exact hz.
        ++
          eapply hw, shared_only; [exact hy |].
          eapply in_or_app; right; exact hz.
      +
        subst y.
        destruct hz as [hz | (_ & hw)]; [| eapply hw; reflexivity].
        intuition.
      +
        subst y.
        destruct hz as [hz | ([hz | hz] & _)].
        ++
          intuition.
        ++
          eapply (hfa (r_name x)); [left; reflexivity | exact hz].
        ++
          eapply (hfb (r_name x)); [left; reflexivity | exact hz].
    Qed.

    Corollary repair_wt : wt (stmt_vars repaired) repaired.
    Proof.
      eapply wt_principal, repair_disj_inv.
    Qed.

    (* ------------- The repaired package, at the original type ------- *)

    (* The original statement, with the commitment to x well formed. *)
    Definition shared_stmt (e : string -> F) : Prop :=
      denoteC e (SAnd sc (SOr sa sb)) ∧
      genv (c_name x) =
        gop (gpow (genv An) (e x)) (gpow (genv Bn) (e (r_name x))).

    Definition dl_break : Prop := ∃ d : F, genv An = gpow (genv Bn) d.

    Context (Hwf : wf_stmt privs repaired = true).
    Context (Hpn : nodupb (Vector.to_list privs) = true).

    Lemma fresh_existsb :
      ∀ y, In y [r_name x; l_name x; lr_name x; rn_name x; rr_name x] ->
      existsb (String.eqb y)
        (stmt_vars sa ++ stmt_vars sb ++ stmt_vars sc) = false.
    Proof.
      intros y ha.
      destruct (existsb (String.eqb y)
        (stmt_vars sa ++ stmt_vars sb ++ stmt_vars sc)) eqn:hb;
      [| reflexivity].
      eapply existsb_eqb_in in hb.
      exfalso; eapply Hfresh; eassumption.
    Qed.

    (* T4.12 *)
    Theorem repair_realises :
      realisesC
        (stmt_vars (SAnd sc (SOr sa sb)) ++ [x; r_name x])
        (pkgC repaired) shared_stmt dl_break.
    Proof.
      constructor.
      +
        intros e e' ha (hb & hc); split.
        ++
          eapply (stmt_denote_ext genv penv _ e e'); [| exact hb].
          intros y hy; eapply ha, in_or_app; left; exact hy.
        ++
          rewrite <-(ha x), <-(ha (r_name x)).
          exact hc.
          eapply in_or_app; right; right; left; reflexivity.
          eapply in_or_app; right; left; reflexivity.
      +
        intros (e & (ha & hb) & hc).
        destruct (@auto_repair_complete F zero one add mul sub div opp
          inv G gid ginv gop gpow genv penv Hvec An Bn x sc sa sb e
          Hnd6
          (fresh_existsb (l_name x) ltac:(cbn; intuition))
          (fresh_existsb (lr_name x) ltac:(cbn; intuition))
          (fresh_existsb (rn_name x) ltac:(cbn; intuition))
          (fresh_existsb (rr_name x) ltac:(cbn; intuition))
          hc ha hb) as (e' & hd).
        eapply (@compile_stmt_sound F zero one add mul sub div opp inv
          G gid ginv gop gpow n privs genv penv Hvec repaired e' Hwf Hpn).
        unfold auto_repair; rewrite Hsh; exact hd.
      +
        intros (w & ha).
        destruct (@compile_stmt_reflect F zero one add mul sub div opp
          inv G gid ginv gop gpow n privs genv penv Hvec repaired Hwf Hpn
          repair_disj_inv w ha) as (e & hb).
        destruct (@auto_repair_sound F zero one add mul sub div opp inv
          Fdec G gid ginv gop gpow genv penv Hvec An Bn sc sa sb e
          ltac:(rewrite Hsh; reflexivity)
          ltac:(rewrite Hsh; reflexivity) hb) as [hc | hc];
        [| right; exact hc].
        left; exists e; split; [exact hc |].
        rewrite repair_with_one in hb.
        destruct hb as ((_ & hb) & _).
        inversion hb as [| ? ? hd he]; subst.
        eapply (@commit_eq_denote F zero one add mul sub div opp inv
          G gid ginv gop gpow genv penv Hvec) in hd.
        exact hd.
    Qed.

    (* T4.13 *)
    Theorem repaired_knowledge_error :
      ∀ (hne : cvectors lf 1 <> []),
      2 <= List.length lf ->
      ¬ (∃ e, shared_stmt e) -> ¬ dl_break ->
      ∀ σ : strategy (upkg (pkgC repaired)),
      leq (prob_of_an_event (run (upkg (pkgC repaired)) σ)
            (uniform_with_replacement (cvectors lf 1) hne))
          {| num := 1; denum := BinPos.Pos.of_nat (List.length lf) |} = true.
    Proof.
      intros * ha hb hc σ.
      eapply (realises_knowledge_error lf _ (pkgC repaired)
        shared_stmt dl_break hne repair_realises Hnd ha hb hc).
    Qed.

  End Repair.

End DslTyped.
