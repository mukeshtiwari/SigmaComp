From Stdlib Require Import Utf8 List Bool String Lia Arith.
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
  Session Package CompTyped RuleAnd RuleOr CompRules Knowledge
  Linear RuleLinear DslTyped PkgThresh RuleLinearThresh.

Import ListNotations.

(*
  Σ-expressions: the three-move fragment of the calculus.

      e ::= ELeaf eqs            a list of DSL equations
          | EAnd e e             ⊗, splits the context
          | EOr e e              ⊕, shares the context
          | EShare … e e         ⊗ with one variable shared, licensed
                                 by a commitment both sides open
          | EThr t [e; …; e]     at least t of the listed expressions

  An expression has
      sden e : env -> Prop       the statement it proves
      sbrk e                     the base pairs its soundness
                                 depends on
      spkg e : sigma_pkg F       its protocol: prover, simulator,
                                 verifier, by the rules of step 2
  and a typing judgement  sty Δ e  over a linear context Δ of
  private variables.  The public context Γ is the section's
  (privs, genv, penv).

  There is no separate language of proof terms.  The prover and the
  simulator are both read off the expression (spkg), which is how
  "simulation is an inhabitant of the same type" is rendered here.

  Proved:
  - sty_adequate (T6.1): a well-typed expression's package realises
    its statement over its context, up to a discrete-log relation
    between one of its base pairs.  One induction; its cases are
    DslTyped.wt_realises and the rules realises_and, realises_or,
    realises_contract, realises_weaken of RuleLinear.v.
  - sty_complete, spkg_shvzk, sty_knowledge_error (T6.2): what
    adequacy gives on the judgement.
  - sty_thr (T6.13): the threshold node.  Its children split the
    context, like ⊗; its package is PkgThresh.pkg_thresh at the
    interpolation nodes tnode 0, tnode 1, … (the nonzero field
    elements in the order of lf); its rule is
    RuleLinearThresh.realises_thresh.  A typed node has at most
    tcap = q − 1 children.
  - opens_leaf, opens_and_l, opens_and_r, opens_or (T6.3): syntactic
    ways to discharge the side condition of sty_share.
  - of_stmt, of_stmt_den, of_stmt_sty, sty_of_stmt (T6.4): the
    compiler's statements embed (merging pure AND-trees exactly as
    Dsl.compile does), with the same denotation, and are typable
    exactly when Dsl.disj_inv accepts them.
  - share_example_sty, unsound_untypable (T6.5): the classic unsound
    pattern C = G^x ∧ (H1 = G^x ∨ H2 = G^x) is typable as an EShare
    and, for any statement the checker rejects, not otherwise.

  Not proved: that spkg (of_stmt s) agrees componentwise with
  interp (compile s) — both realise the same statement, which is
  what sty_adequate and DslTyped.wt_realises say; the agreement is
  Agree.v.  `opens' is a semantic side condition, not a decidable
  one.  echeck records no constraint for a threshold node (of_stmt
  never produces one).
*)
Section Syntax.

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

  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  (* Γ *)
  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).
  Context (Hpn : nodupb (Vector.to_list privs) = true).

  #[local] Notation stmt := (@stmt F).
  #[local] Notation equation := (@equation F).
  #[local] Notation env := (string -> F).
  #[local] Notation compileC :=
    (@compile F add mul opp G gid ginv gop gpow n privs genv penv).
  #[local] Notation denoteC :=
    (@stmt_denote F add mul opp G gid gop gpow genv penv).
  #[local] Notation interpC r :=
    (@interp F zero one add mul sub div opp inv Fdec G gid ginv gop
      gpow Gdec Hvec lf Hlfn Hnd Hall r).
  #[local] Notation HCF :=
    (@field_chal_sub F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Hvec).
  #[local] Notation realisesC := (@realises string F F).
  #[local] Notation ComC An Bn v r :=
    (gop (gpow (genv An) v) (gpow (genv Bn) r)).

  (* interpolation nodes for threshold: the nonzero field elements *)
  Definition tnodes : list F :=
    filter (fun y => if Fdec y zero then false else true) lf.
  Definition tcap : nat := List.length tnodes.
  Definition tnode (i : nat) : F := nth i tnodes one.

  Lemma tnode_inj :
    ∀ k i j : nat, i < Nat.min k tcap -> j < Nat.min k tcap ->
    tnode i = tnode j -> i = j.
  Proof.
    intros k i j ha hb hc.
    eapply (proj1 (NoDup_nth tnodes one));
    [eapply NoDup_filter; exact Hnd | unfold tcap in ha; lia |
     unfold tcap in hb; lia | exact hc].
  Qed.

  Lemma tnode_nz :
    ∀ k i : nat, i < Nat.min k tcap -> tnode i <> zero.
  Proof.
    intros k i ha.
    assert (hb : In (tnode i) tnodes).
    eapply nth_In; unfold tcap in ha; lia.
    eapply filter_In in hb; destruct hb as (_ & hb).
    destruct (Fdec (tnode i) zero); [discriminate | assumption].
  Qed.

  Inductive sexp : Type :=
  | ELeaf (eqs : list equation)
  | EAnd (a b : sexp)
  | EOr (a b : sexp)
  | EShare (An Bn Cn x₁ r₁ x₂ r₂ : string) (a b : sexp)
  | EThr (thr : nat) (es : sexps)
  with sexps : Type :=
  | ENil
  | ECons (e : sexp) (es : sexps).

  Fixpoint elen (es : sexps) : nat :=
    match es with
    | ENil => 0
    | ECons _ es' => S (elen es')
    end.

  (* the statement *)
  Fixpoint sden (e : sexp) (w : env) {struct e} : Prop :=
    match e with
    | ELeaf eqs => denoteC w (SLeaf eqs)
    | EAnd a b => sden a w ∧ sden b w
    | EOr a b => sden a w ∨ sden b w
    | EShare _ _ _ x₁ _ x₂ _ a b => sden a w ∧ sden b w ∧ w x₁ = w x₂
    | EThr thr es =>
        ∃ m : nat -> bool, thr <= cnt m (elen es) ∧
          ∀ i, i < elen es -> m i = true -> sdens es i w
    end
  with sdens (es : sexps) (i : nat) (w : env) {struct es} : Prop :=
    match es with
    | ENil => True
    | ECons e es' =>
        match i with
        | 0 => sden e w
        | S j => sdens es' j w
        end
    end.

  (* the base pairs used by sharing *)
  Fixpoint sbrk (e : sexp) : list (string * string) :=
    match e with
    | ELeaf _ => []
    | EAnd a b => sbrk a ++ sbrk b
    | EOr a b => sbrk a ++ sbrk b
    | EShare An Bn _ _ _ _ _ a b => (An, Bn) :: sbrk a ++ sbrk b
    | EThr _ es => sbrks es
    end
  with sbrks (es : sexps) : list (string * string) :=
    match es with
    | ENil => []
    | ECons e es' => sbrk e ++ sbrks es'
    end.

  Definition brk_holds (l : list (string * string)) : Prop :=
    ∃ ab, In ab l ∧ ∃ d : F, genv (fst ab) = gpow (genv (snd ab)) d.

  (* the protocol *)
  Fixpoint spkg (e : sexp) : sigma_pkg F :=
    match e with
    | ELeaf eqs => interpC (compileC (SLeaf eqs))
    | EAnd a b => pkg_and (spkg a) (spkg b)
    | EOr a b => @pkg_or F HCF lf Hlfn Hnd Hall (spkg a) (spkg b)
    | EShare _ _ _ _ _ _ _ a b => pkg_and (spkg a) (spkg b)
    | EThr thr es =>
        pkg_thresh (Fdec := Fdec) (spkgs es) tnode
          (Nat.min (elen es) tcap)
          (Nat.min thr (Nat.min (elen es) tcap))
          (Nat.le_min_r thr (Nat.min (elen es) tcap))
          (tnode_inj (elen es)) (tnode_nz (elen es))
          lf Hlfn Hnd Hall
    end
  with spkgs (es : sexps) (i : nat) {struct es} : sigma_pkg F :=
    match es with
    | ENil => interpC (compileC (SLeaf []))
    | ECons e es' =>
        match i with
        | 0 => spkg e
        | S j => spkgs es' j
        end
    end.

  (* every package of the calculus has some randomness *)
  Lemma interp_rdist_ne :
    ∀ r : @comp_rel G, pk_rdist (interpC r) <> [].
  Proof.
    induction r as [m k mat pub | rl ihl rr ihr | rl ihl rr ihr];
    cbn in *.
    +
      eapply repeat_dist_ntimes_nonempty_vec, uniform_ne.
    +
      eapply bind_ne; [exact ihl | intros sl].
      eapply bind_ne; [exact ihr | intros sr; eapply ret_ne].
    +
      eapply bind_ne; [exact ihl | intros sl].
      eapply bind_ne; [exact ihr | intros sr].
      eapply bind_ne; [eapply uniform_ne | intros c; eapply ret_ne].
  Qed.

  Fixpoint spkg_rdist_ne (e : sexp) : pk_rdist (spkg e) <> []
  with spkgs_rdist_ne (es : sexps) (i : nat) {struct es} :
    pk_rdist (spkgs es i) <> [].
  Proof.
    +
      destruct e as [eqs | a b | a b | ? ? ? ? ? ? ? a b | thr es];
      cbn [spkg].
      ++
        eapply interp_rdist_ne.
      ++
        eapply pkg_and_rdist_ne; eapply spkg_rdist_ne.
      ++
        eapply pkg_or_rdist_ne; eapply spkg_rdist_ne.
      ++
        eapply pkg_and_rdist_ne; eapply spkg_rdist_ne.
      ++
        eapply pkg_thresh_rdist_ne.
        intros j; eapply spkgs_rdist_ne.
    +
      destruct es as [|e es']; cbn [spkgs].
      ++
        eapply interp_rdist_ne.
      ++
        destruct i as [|j];
        [eapply spkg_rdist_ne | eapply spkgs_rdist_ne].
  Qed.

  Fixpoint evars (e : sexp) : list string :=
    match e with
    | ELeaf eqs => stmt_vars (SLeaf eqs)
    | EAnd a b => evars a ++ evars b
    | EOr a b => evars a ++ evars b
    | EShare _ _ _ _ _ _ _ a b => evars a ++ evars b
    | EThr _ es => evarss es
    end
  with evarss (es : sexps) : list string :=
    match es with
    | ENil => []
    | ECons e es' => evars e ++ evarss es'
    end.

  (* e forces the point Cn to be a commitment to x with randomness r *)
  Definition opens (e : sexp) (Cn An Bn x r : string) : Prop :=
    ∀ w, sden e w -> genv Cn = ComC An Bn (w x) (w r).

  Inductive sty : list string -> sexp -> Prop :=
  | sty_leaf (Δ : list string) (eqs : list equation) :
      wf_stmt privs (SLeaf eqs) = true ->
      incl (stmt_vars (SLeaf eqs)) Δ -> sty Δ (ELeaf eqs)
  | sty_and (Δ₁ Δ₂ : list string) (a b : sexp) :
      sty Δ₁ a -> sty Δ₂ b -> disjointb Δ₁ Δ₂ = true ->
      sty (Δ₁ ++ Δ₂) (EAnd a b)
  | sty_or (Δ : list string) (a b : sexp) :
      sty Δ a -> sty Δ b -> sty Δ (EOr a b)
  | sty_share (Δ₁ Δ₂ : list string) (An Bn Cn x₁ r₁ x₂ r₂ : string)
      (a b : sexp) :
      sty Δ₁ a -> sty Δ₂ b -> disjointb Δ₁ Δ₂ = true ->
      In x₁ Δ₁ -> In x₂ Δ₂ ->
      opens a Cn An Bn x₁ r₁ -> opens b Cn An Bn x₂ r₂ ->
      sty (Δ₁ ++ Δ₂) (EShare An Bn Cn x₁ r₁ x₂ r₂ a b)
  | sty_weak (Δ Δ' : list string) (e : sexp) :
      sty Δ e -> incl Δ Δ' -> sty Δ' e
  | sty_thr (Δ : list string) (thr : nat) (es : sexps) :
      stys Δ es -> thr <= elen es -> elen es <= tcap ->
      sty Δ (EThr thr es)
  (* the children of a threshold node split the context *)
  with stys : list string -> sexps -> Prop :=
  | stys_nil : stys [] ENil
  | stys_cons (Δ₁ Δ₂ : list string) (e : sexp) (es : sexps) :
      sty Δ₁ e -> stys Δ₂ es -> disjointb Δ₁ Δ₂ = true ->
      stys (Δ₁ ++ Δ₂) (ECons e es).

  Scheme sty_mut := Minimality for sty Sort Prop
  with stys_mut := Minimality for stys Sort Prop.
  Combined Scheme sty_stys_ind from sty_mut, stys_mut.

  Lemma brk_holds_incl :
    ∀ l l' : list (string * string),
    incl l l' -> brk_holds l -> brk_holds l'.
  Proof.
    intros * ha (ab & hb & hc).
    exists ab; split; [eapply ha; exact hb | exact hc].
  Qed.

  (* T6.1: adequacy for Σ-expressions, with the statement for the
     children of a threshold node. *)
  Lemma sty_adequate_mut :
    (∀ (Δ : list string) (e : sexp),
      sty Δ e -> realisesC Δ (spkg e) (sden e) (brk_holds (sbrk e))) ∧
    (∀ (Δ : list string) (es : sexps),
      stys Δ es ->
      ∃ Δf : nat -> list string,
        (∀ i, i < elen es ->
          realisesC (Δf i) (spkgs es i) (sdens es i)
            (brk_holds (sbrks es)) ∧ incl (Δf i) Δ) ∧
        (∀ i j, i < elen es -> j < elen es -> i <> j ->
          ∀ v, In v (Δf i) -> ¬ In v (Δf j))).
  Proof.
    eapply sty_stys_ind.
    1: intros Δ eqs ha hb.
    2: intros Δ₁ Δ₂ a b ha iha hb ihb hc.
    3: intros Δ a b ha iha hb ihb.
    4: intros Δ₁ Δ₂ An Bn Cn x₁ r₁ x₂ r₂ a b ha iha hb ihb hc hx₁ hx₂
         hoa hob.
    5: intros Δ Δ' e ha iha hb.
    6: intros Δ thr es ha (Δf & iha & hdis) hb hc.
    8: intros Δ₁ Δ₂ e es ha iha hb (Δf & ihb & hdis) hc.
    +
      eapply realises_brk with (Brk := False); [| intros []].
      eapply (@wt_realises F zero one add mul sub div opp inv Fdec
        G gid ginv gop gpow Gdec Hvec lf Hlfn Hnd Hall n privs genv
        penv Δ (SLeaf eqs) ha Hpn).
      eapply wt_pure; [reflexivity | exact hb].
    +
      eapply realises_and.
      exact String.string_dec.
      eapply realises_brk; [exact iha |].
      eapply brk_holds_incl, incl_appl, incl_refl.
      eapply realises_brk; [exact ihb |].
      eapply brk_holds_incl, incl_appr, incl_refl.
      eapply disjointb_spec; exact hc.
    +
      eapply realises_weaken with (Δ := Δ ++ Δ).
      2: { eapply incl_app; eapply incl_refl. }
      eapply realises_or.
      eapply realises_brk; [exact iha |].
      eapply brk_holds_incl, incl_appl, incl_refl.
      eapply realises_brk; [exact ihb |].
      eapply brk_holds_incl, incl_appr, incl_refl.
    +
      eapply realises_brk with
        (Brk := brk_holds (sbrk a ++ sbrk b) ∨
                ∃ d : F, genv An = gpow (genv Bn) d).
      2: {
        intros [hd | hd].
        eapply brk_holds_incl; [| exact hd].
        eapply incl_tl, incl_refl.
        exists (An, Bn); split; [left; reflexivity | exact hd].
      }
      eapply (@realises_contract F zero one add mul sub div opp inv
        Fdec G gid ginv gop gpow Hvec string F (genv An) (genv Bn)
        (Δ₁ ++ Δ₂) (pkg_and (spkg a) (spkg b)) (sden a) (sden b)
        _ x₁ x₂ r₁ r₂ (genv Cn)).
      ++
        eapply in_or_app; left; exact hx₁.
      ++
        eapply in_or_app; right; exact hx₂.
      ++
        exact hoa.
      ++
        exact hob.
      ++
        eapply realises_and.
        exact String.string_dec.
        eapply realises_brk; [exact iha |].
        eapply brk_holds_incl, incl_appl, incl_refl.
        eapply realises_brk; [exact ihb |].
        eapply brk_holds_incl, incl_appr, incl_refl.
        eapply disjointb_spec; exact hc.
    +
      eapply realises_weaken; eassumption.
    +
      cbn [spkg sden sbrk].
      eapply realises_iff with
        (S := thr_sat (Nat.min thr (Nat.min (elen es) tcap))
                (Nat.min (elen es) tcap) (sdens es)).
      {
        intros w; unfold thr_sat.
        rewrite (Nat.min_l (elen es) tcap hc), (Nat.min_l thr _ hb).
        reflexivity.
      }
      eapply (realises_thresh String.string_dec) with (Δf := Δf).
      ++
        intros i hd; eapply iha; lia.
      ++
        intros i hd; eapply iha; lia.
      ++
        intros i j hd he; eapply hdis; lia.
    +
      exists (fun _ => []); split; [intros i hd; cbn in hd; lia |].
      intros i j hd; cbn in hd; lia.
    +
      exists (fun i => match i with 0 => Δ₁ | S j => Δf j end); split.
      ++
        intros [|i] hd; cbn [spkgs sdens sbrks].
        +++
          split; [| eapply incl_appl, incl_refl].
          eapply realises_brk; [exact iha |].
          eapply brk_holds_incl, incl_appl, incl_refl.
        +++
          cbn in hd.
          destruct (ihb i ltac:(lia)) as (he & hf).
          split; [| eapply incl_appr; exact hf].
          eapply realises_brk; [exact he |].
          eapply brk_holds_incl, incl_appr, incl_refl.
      ++
        pose proof (proj1 (disjointb_spec Δ₁ Δ₂) hc) as hd.
        intros [|i] [|j] he hf hg v hh hi; cbn in he, hf.
        +++
          congruence.
        +++
          eapply (hd v hh), (proj2 (ihb j ltac:(lia))); exact hi.
        +++
          eapply (hd v hi), (proj2 (ihb i ltac:(lia))); exact hh.
        +++
          eapply (hdis i j ltac:(lia) ltac:(lia) ltac:(lia) v hh hi).
  Qed.

  Theorem sty_adequate :
    ∀ (Δ : list string) (e : sexp),
    sty Δ e -> realisesC Δ (spkg e) (sden e) (brk_holds (sbrk e)).
  Proof.
    exact (proj1 sty_adequate_mut).
  Qed.

  (* ---------------- T6.2: consequences ---------------- *)

  (* a satisfying environment gives an honest prover, whose proofs
     are accepted *)
  Corollary sty_complete :
    ∀ (Δ : list string) (e : sexp) (w : env),
    sty Δ e -> sden e w ->
    ∃ v : pk_wit (spkg e), pk_rel (spkg e) v ∧
      ∀ (s : pk_rand (spkg e)) (c : F),
      pk_verify (spkg e) (pk_commit (spkg e) v s) c
        (pk_respond (spkg e) v s c) = true.
  Proof.
    intros * ha hb.
    destruct (rl_complete _ _ _ _ (sty_adequate Δ e ha)
      (ex_intro _ w hb)) as (v & hc).
    exists v; split; [exact hc |].
    intros s c; eapply pk_complete; exact hc.
  Qed.

  (* the simulator read off the expression is indistinguishable from
     the prover read off the expression *)
  Corollary spkg_shvzk :
    ∀ (e : sexp) (v : pk_wit (spkg e)) (c : F),
    pk_rel (spkg e) v ->
    dist_equiv
      (Bind (pk_rdist (spkg e)) (fun s =>
        Ret (pk_commit (spkg e) v s, pk_respond (spkg e) v s c)))
      (Bind (pk_rdist (spkg e)) (fun s => Ret (pk_sim (spkg e) s c))).
  Proof.
    intros * ha; eapply pk_shvzk; exact ha.
  Qed.

  Corollary sty_knowledge_error :
    ∀ (Δ : list string) (e : sexp) (hne : cvectors lf 1 <> []),
    sty Δ e -> 2 <= List.length lf ->
    ¬ (∃ w, sden e w) -> ¬ brk_holds (sbrk e) ->
    ∀ σ : strategy (upkg (spkg e)),
    leq (prob_of_an_event (run (upkg (spkg e)) σ)
          (uniform_with_replacement (cvectors lf 1) hne))
        {| num := 1; denum := BinPos.Pos.of_nat (List.length lf) |}
      = true.
  Proof.
    intros * ha hb hc hd σ.
    eapply (realises_knowledge_error lf Δ (spkg e) (sden e) _ hne
      (sty_adequate Δ e ha) Hnd hb hc hd).
  Qed.

  (* ---------------- T6.3: discharging `opens' ---------------- *)

  Lemma opens_leaf :
    ∀ (eqs : list equation) (Cn An Bn x r : string),
    In (@commit_eq F one Cn An Bn x r) eqs ->
    opens (ELeaf eqs) Cn An Bn x r.
  Proof.
    intros * ha w hb.
    cbn in hb.
    rewrite Forall_forall in hb.
    eapply (@commit_eq_denote F zero one add mul sub div opp inv
      G gid ginv gop gpow genv penv Hvec).
    eapply hb; exact ha.
  Qed.

  Lemma opens_and_l :
    ∀ (a b : sexp) (Cn An Bn x r : string),
    opens a Cn An Bn x r -> opens (EAnd a b) Cn An Bn x r.
  Proof.
    intros * ha w (hb & _); eapply ha; exact hb.
  Qed.

  Lemma opens_and_r :
    ∀ (a b : sexp) (Cn An Bn x r : string),
    opens b Cn An Bn x r -> opens (EAnd a b) Cn An Bn x r.
  Proof.
    intros * ha w (_ & hb); eapply ha; exact hb.
  Qed.

  Lemma opens_or :
    ∀ (a b : sexp) (Cn An Bn x r : string),
    opens a Cn An Bn x r -> opens b Cn An Bn x r ->
    opens (EOr a b) Cn An Bn x r.
  Proof.
    intros * ha hb w [hc | hc]; [eapply ha | eapply hb]; exact hc.
  Qed.

  (* ---------------- T6.4: the compiler's statements ---------------- *)

  (* merge pure AND-trees into leaves, as Dsl.compile does *)
  Fixpoint of_stmt (s : stmt) : sexp :=
    match leaves_only s with
    | Some eqs => ELeaf eqs
    | None =>
        match s with
        | SLeaf eqs => ELeaf eqs
        | SAnd a b => EAnd (of_stmt a) (of_stmt b)
        | SOr a b => EOr (of_stmt a) (of_stmt b)
        end
    end.

  Lemma of_stmt_den :
    ∀ (s : stmt) (w : env), sden (of_stmt s) w <-> denoteC w s.
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb]; intros w.
    +
      reflexivity.
    +
      cbn [of_stmt].
      destruct (leaves_only (SAnd a b)) as [eqs |] eqn:ha.
      ++
        cbn [sden stmt_denote].
        symmetry.
        eapply (leaves_only_denote genv penv (SAnd a b) eqs w ha).
      ++
        cbn [sden stmt_denote]; rewrite iha, ihb; reflexivity.
    +
      cbn [of_stmt leaves_only sden stmt_denote].
      rewrite iha, ihb; reflexivity.
  Qed.

  Lemma leaves_only_vars :
    ∀ (s : stmt) (eqs : list equation),
    leaves_only s = Some eqs -> stmt_vars (SLeaf eqs) = stmt_vars s.
  Proof.
    induction s as [leqs | a iha b ihb | a iha b ihb]; intros eqs ha;
    cbn in ha.
    +
      inversion ha; reflexivity.
    +
      destruct (leaves_only a) as [la |]; [| discriminate].
      destruct (leaves_only b) as [lb |]; [| discriminate].
      inversion ha; subst.
      cbn [stmt_vars].
      rewrite <-(iha la eq_refl), <-(ihb lb eq_refl).
      cbn [stmt_vars]; eapply flat_map_app.
    +
      discriminate.
  Qed.

  Lemma evars_of_stmt :
    ∀ s : stmt, evars (of_stmt s) = stmt_vars s.
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb].
    +
      reflexivity.
    +
      cbn [of_stmt].
      destruct (leaves_only (SAnd a b)) as [eqs |] eqn:ha.
      eapply leaves_only_vars; exact ha.
      cbn [evars stmt_vars]; rewrite iha, ihb; reflexivity.
    +
      cbn [of_stmt leaves_only evars stmt_vars].
      rewrite iha, ihb; reflexivity.
  Qed.

  (* accepted statements are typable, in their principal context *)
  Theorem of_stmt_sty :
    ∀ s : stmt,
    wf_stmt privs s = true -> disj_inv s = true ->
    sty (stmt_vars s) (of_stmt s).
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb]; intros ha hb.
    +
      eapply sty_leaf; [exact ha | eapply incl_refl].
    +
      cbn [of_stmt].
      destruct (leaves_only (SAnd a b)) as [eqs |] eqn:hc.
      ++
        eapply sty_leaf.
        eapply (leaves_only_wf privs (SAnd a b) eqs hc ha).
        rewrite (leaves_only_vars _ _ hc); eapply incl_refl.
      ++
        cbn in ha, hb.
        eapply andb_true_iff in ha; destruct ha as (ha₁ & ha₂).
        assert (hd : pureb a && pureb b = false).
        {
          unfold pureb; cbn in hc.
          destruct (leaves_only a); [| reflexivity].
          destruct (leaves_only b); [discriminate | reflexivity].
        }
        rewrite hd in hb; cbn in hb.
        eapply andb_true_iff in hb; destruct hb as (hb & hb₂).
        eapply andb_true_iff in hb; destruct hb as (hb & hb₁).
        cbn [stmt_vars].
        eapply sty_and; [eapply iha | eapply ihb |]; assumption.
    +
      cbn in ha, hb.
      eapply andb_true_iff in ha; destruct ha as (ha₁ & ha₂).
      eapply andb_true_iff in hb; destruct hb as (hb₁ & hb₂).
      cbn [of_stmt leaves_only stmt_vars].
      eapply sty_or.
      eapply sty_weak; [eapply iha; assumption |
        eapply incl_appl, incl_refl].
      eapply sty_weak; [eapply ihb; assumption |
        eapply incl_appr, incl_refl].
  Qed.

  (* a boolean reading of the typing rules *)
  Fixpoint echeck (e : sexp) : bool :=
    match e with
    | ELeaf _ => true
    | EAnd a b =>
        disjointb (evars a) (evars b) && echeck a && echeck b
    | EOr a b => echeck a && echeck b
    | EShare _ _ _ _ _ _ _ a b =>
        disjointb (evars a) (evars b) && echeck a && echeck b
    | EThr _ _ => true
    end.

  Lemma sty_vars_mut :
    (∀ (Δ : list string) (e : sexp), sty Δ e -> incl (evars e) Δ) ∧
    (∀ (Δ : list string) (es : sexps),
      stys Δ es -> incl (evarss es) Δ).
  Proof.
    eapply sty_stys_ind.
    1: intros Δ eqs ha hb.
    2: intros Δ₁ Δ₂ a b ha iha hb ihb hc.
    3: intros Δ a b ha iha hb ihb.
    4: intros Δ₁ Δ₂ An Bn Cn x₁ r₁ x₂ r₂ a b ha iha hb ihb hc hx₁ hx₂
         hoa hob.
    5: intros Δ Δ' e ha iha hb.
    6: intros Δ thr es ha iha hb hc.
    8: intros Δ₁ Δ₂ e es ha iha hb ihb hc.
    +
      exact hb.
    +
      cbn; eapply incl_app;
      [eapply incl_appl; exact iha | eapply incl_appr; exact ihb].
    +
      cbn; eapply incl_app; assumption.
    +
      cbn; eapply incl_app;
      [eapply incl_appl; exact iha | eapply incl_appr; exact ihb].
    +
      eapply incl_tran; eassumption.
    +
      exact iha.
    +
      eapply incl_refl.
    +
      cbn; eapply incl_app;
      [eapply incl_appl; exact iha | eapply incl_appr; exact ihb].
  Qed.

  Lemma sty_vars :
    ∀ (Δ : list string) (e : sexp), sty Δ e -> incl (evars e) Δ.
  Proof.
    exact (proj1 sty_vars_mut).
  Qed.

  Lemma sty_echeck :
    ∀ (Δ : list string) (e : sexp), sty Δ e -> echeck e = true.
  Proof.
    induction 1 as [Δ eqs ha hb | Δ₁ Δ₂ a b ha iha hb ihb hc |
      Δ a b ha iha hb ihb |
      Δ₁ Δ₂ An Bn Cn x₁ r₁ x₂ r₂ a b ha iha hb ihb hc hx₁ hx₂ hoa hob |
      Δ Δ' e ha iha hb | Δ thr es ha hb hc].
    6: reflexivity.
    +
      reflexivity.
    +
      cbn; rewrite iha, ihb.
      rewrite (disjointb_incl Δ₁ Δ₂ _ _ hc (sty_vars _ _ ha)
        (sty_vars _ _ hb)); reflexivity.
    +
      cbn; rewrite iha, ihb; reflexivity.
    +
      cbn; rewrite iha, ihb.
      rewrite (disjointb_incl Δ₁ Δ₂ _ _ hc (sty_vars _ _ ha)
        (sty_vars _ _ hb)); reflexivity.
    +
      exact iha.
  Qed.

  Lemma echeck_of_stmt :
    ∀ s : stmt, echeck (of_stmt s) = disj_inv s.
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb].
    +
      reflexivity.
    +
      cbn [of_stmt].
      destruct (leaves_only (SAnd a b)) as [eqs |] eqn:hc.
      ++
        symmetry; eapply pure_disj_inv.
        unfold pureb; rewrite hc; reflexivity.
      ++
        assert (hd : pureb a && pureb b = false).
        {
          unfold pureb; cbn in hc.
          destruct (leaves_only a); [| reflexivity].
          destruct (leaves_only b); [discriminate | reflexivity].
        }
        cbn [echeck disj_inv].
        rewrite hd, iha, ihb, !evars_of_stmt; reflexivity.
    +
      cbn [of_stmt leaves_only echeck disj_inv].
      rewrite iha, ihb; reflexivity.
  Qed.

  (* typable embedded statements are accepted *)
  Theorem sty_of_stmt :
    ∀ (Δ : list string) (s : stmt),
    sty Δ (of_stmt s) -> disj_inv s = true.
  Proof.
    intros * ha.
    rewrite <-echeck_of_stmt.
    eapply sty_echeck; exact ha.
  Qed.

  (* T6.5: a rejected statement is not typable as it stands *)
  Corollary unsound_untypable :
    ∀ s : stmt, disj_inv s = false ->
    ¬ ∃ Δ : list string, sty Δ (of_stmt s).
  Proof.
    intros s ha (Δ & hb).
    rewrite (sty_of_stmt Δ s hb) in ha; discriminate.
  Qed.

End Syntax.
