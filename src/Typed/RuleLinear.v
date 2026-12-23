From Stdlib Require Import Utf8 List Bool Lia.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  KnowledgeError.
From Compiler Require Import
  Dsl.
From Typed Require Import
  Session Package RuleAnd RuleOr Tree Knowledge.

Import ListNotations.

(*
  Linear witness contexts, on packages.

  A statement is a predicate on environments (V -> F).  A package
  realises it over a context Δ, up to an escape Brk:

      realises Δ P S Brk  :=
        S depends only on the variables in Δ,
        (∃ e, S e)  ->  P's relation has a witness,
        P's relation has a witness  ->  (∃ e, S e) ∨ Brk.

  Brk := False for the structural rules.  Contraction introduces a
  discrete-log relation between the commitment bases.

  Proved, for arbitrary packages:
  - exists_and_disjoint (T4.7): with disjoint supports, ∃ distributes
    over ∧.  This is the semantic content of splitting: pkg_and's
    witness is a pair, i.e. two environments, and they glue exactly
    when no variable is on both sides.
  - realises_and (T4.4): AND splits the context.
  - realises_or (T4.5): OR shares it; no side condition.
  - realises_weaken, realises_brk, realises_iff (T4.6).
  - realises_contract (T4.8): if both conjuncts open one commitment,
    to x₁ and to x₂, the same package realises the statement with
    x₁ = x₂ added, up to A = B ^ d.  The package does not change;
    its type does.
  - realises_knowledge_error: a realised statement with no
    satisfying environment (and no escape) is accepted with
    probability at most 1/|lc|, by Knowledge.pkg_knowledge_error.

  Not proved here: that the side condition of realises_and cannot be
  dropped (Examples/LinearNecessity.v); the instance for compiled
  DSL statements (DslTyped.v).  The escape is a proposition, not a
  reduction: there is no hardness model in this development.
*)

Section Realises.

  Context {V F C : Type}.
  Context (Vdec : ∀ x y : V, {x = y} + {x <> y}).

  #[local] Notation env := (V -> F).

  Definition supported (Δ : list V) (S : env -> Prop) : Prop :=
    ∀ e e' : env, (∀ x, In x Δ -> e x = e' x) -> S e -> S e'.

  Record realises (Δ : list V) (P : sigma_pkg C) (S : env -> Prop)
    (Brk : Prop) : Prop :=
    {
      rl_supp : supported Δ S;
      rl_complete : (∃ e, S e) -> ∃ w : pk_wit P, pk_rel P w;
      rl_sound : (∃ w : pk_wit P, pk_rel P w) -> (∃ e, S e) ∨ Brk
    }.

  (* Glue two environments along a context. *)
  Definition glue (Δ : list V) (e₁ e₂ : env) : env :=
    fun x => if in_dec Vdec x Δ then e₁ x else e₂ x.

  (* T4.7 *)
  Lemma exists_and_disjoint :
    ∀ (Δ₁ Δ₂ : list V) (S₁ S₂ : env -> Prop),
    supported Δ₁ S₁ -> supported Δ₂ S₂ ->
    (∀ x, In x Δ₁ -> ¬ In x Δ₂) ->
    ((∃ e, S₁ e) ∧ (∃ e, S₂ e)) <-> (∃ e, S₁ e ∧ S₂ e).
  Proof.
    intros * ha hb hc; split.
    +
      intros ((e₁ & hd) & (e₂ & he)).
      exists (glue Δ₁ e₁ e₂); split.
      ++
        eapply (ha e₁); [| exact hd].
        intros x hf; unfold glue.
        destruct (in_dec Vdec x Δ₁); [reflexivity | contradiction].
      ++
        eapply (hb e₂); [| exact he].
        intros x hf; unfold glue.
        destruct (in_dec Vdec x Δ₁) as [hg | hg]; [| reflexivity].
        exfalso; eapply hc; eassumption.
    +
      intros (e & hd & he).
      split; exists e; assumption.
  Qed.

  Lemma supported_weaken :
    ∀ (Δ Δ' : list V) (S : env -> Prop),
    supported Δ S -> incl Δ Δ' -> supported Δ' S.
  Proof.
    intros * ha hb e e' hc hd.
    eapply (ha e); [| exact hd].
    intros x he; eapply hc, hb; exact he.
  Qed.

  (* T4.6 *)
  Lemma realises_weaken :
    ∀ (Δ Δ' : list V) (P : sigma_pkg C) (S : env -> Prop) (Brk : Prop),
    realises Δ P S Brk -> incl Δ Δ' -> realises Δ' P S Brk.
  Proof.
    intros * [ha hb hc] hd.
    constructor; [eapply supported_weaken; eassumption | exact hb |
      exact hc].
  Qed.

  Lemma realises_brk :
    ∀ (Δ : list V) (P : sigma_pkg C) (S : env -> Prop)
      (Brk Brk' : Prop),
    realises Δ P S Brk -> (Brk -> Brk') -> realises Δ P S Brk'.
  Proof.
    intros * [ha hb hc] hd.
    constructor; [exact ha | exact hb |].
    intro he; destruct (hc he) as [hf | hf];
    [left; exact hf | right; eapply hd; exact hf].
  Qed.

  (* Realisation only depends on the statement up to equivalence. *)
  Lemma realises_iff :
    ∀ (Δ : list V) (P : sigma_pkg C) (S S' : env -> Prop) (Brk : Prop),
    (∀ e, S e <-> S' e) -> realises Δ P S Brk -> realises Δ P S' Brk.
  Proof.
    intros * ha [hb hc hd].
    constructor.
    +
      intros e e' he hf.
      eapply ha, (hb e e' he), ha; exact hf.
    +
      intros (e & he); eapply hc; exists e; eapply ha; exact he.
    +
      intros he; destruct (hd he) as [(e & hf) | hf];
      [left; exists e; eapply ha; exact hf | right; exact hf].
  Qed.

  (* T4.4: AND splits the context. *)
  Theorem realises_and :
    ∀ (Δ₁ Δ₂ : list V) (P Q : sigma_pkg C) (S₁ S₂ : env -> Prop)
      (Brk : Prop),
    realises Δ₁ P S₁ Brk -> realises Δ₂ Q S₂ Brk ->
    (∀ x, In x Δ₁ -> ¬ In x Δ₂) ->
    realises (Δ₁ ++ Δ₂) (pkg_and P Q) (fun e => S₁ e ∧ S₂ e) Brk.
  Proof.
    intros * [ha hb hc] [hd he hf] hg.
    constructor.
    +
      intros e e' hh (hi & hj); split.
      eapply (ha e); [| exact hi].
      intros x hk; eapply hh, in_or_app; left; exact hk.
      eapply (hd e); [| exact hj].
      intros x hk; eapply hh, in_or_app; right; exact hk.
    +
      intros (e & hh & hi).
      destruct (hb (ex_intro _ e hh)) as (w₁ & hj).
      destruct (he (ex_intro _ e hi)) as (w₂ & hk).
      exists (w₁, w₂); split; assumption.
    +
      intros ((w₁ & w₂) & hh & hi); cbn in hh, hi.
      destruct (hc (ex_intro _ w₁ hh)) as [hj | hj]; [| right; exact hj].
      destruct (hf (ex_intro _ w₂ hi)) as [hk | hk]; [| right; exact hk].
      left.
      eapply (exists_and_disjoint Δ₁ Δ₂ S₁ S₂ ha hd hg).
      split; assumption.
  Qed.

  (* T4.5: OR shares the context. *)
  Theorem realises_or :
    ∀ (HC : chal_sub C) (lc : list C) (Hlc : lc <> [])
      (Hnd : NoDup lc) (Hall : ∀ c : C, In c lc)
      (Δ₁ Δ₂ : list V) (P Q : sigma_pkg C) (S₁ S₂ : env -> Prop)
      (Brk : Prop),
    realises Δ₁ P S₁ Brk -> realises Δ₂ Q S₂ Brk ->
    realises (Δ₁ ++ Δ₂) (pkg_or lc Hlc Hnd Hall P Q)
      (fun e => S₁ e ∨ S₂ e) Brk.
  Proof.
    intros * [ha hb hc] [hd he hf].
    constructor.
    +
      intros e e' hh [hi | hi]; [left | right].
      eapply (ha e); [| exact hi].
      intros x hk; eapply hh, in_or_app; left; exact hk.
      eapply (hd e); [| exact hi].
      intros x hk; eapply hh, in_or_app; right; exact hk.
    +
      intros (e & [hh | hh]).
      destruct (hb (ex_intro _ e hh)) as (w & hi).
      exists (inl w); exact hi.
      destruct (he (ex_intro _ e hh)) as (w & hi).
      exists (inr w); exact hi.
    +
      intros ([w | w] & hh); cbn in hh.
      destruct (hc (ex_intro _ w hh)) as [(e & hi) | hi];
      [left; exists e; left; exact hi | right; exact hi].
      destruct (hf (ex_intro _ w hh)) as [(e & hi) | hi];
      [left; exists e; right; exact hi | right; exact hi].
  Qed.

  (* With no satisfying environment and no escape, a cheating
     prover wins on at most one challenge in |lc|. *)
  Theorem realises_knowledge_error :
    ∀ (lc : list C) (Δ : list V) (P : sigma_pkg C) (S : env -> Prop)
      (Brk : Prop) (hne : cvectors lc 1 <> []),
    realises Δ P S Brk ->
    NoDup lc -> 2 <= length lc ->
    ¬ (∃ e, S e) -> ¬ Brk ->
    ∀ σ : strategy (upkg P),
    leq (prob_of_an_event (run (upkg P) σ)
          (uniform_with_replacement (cvectors lc 1) hne))
        {| num := 1; denum := BinPos.Pos.of_nat (length lc) |} = true.
  Proof.
    intros * [ha hb hc] hd he hf hg σ.
    eapply pkg_knowledge_error; try assumption.
    intro hh.
    destruct (hc hh) as [hi | hi]; [eapply hf | eapply hg]; exact hi.
  Qed.

End Realises.

(* Contraction: a commitment licenses sharing. *)
Section Contract.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  Context {V C : Type}.

  (* Pedersen commitment over bases A, B. *)
  Context (A B : G).

  Definition Com (v r : F) : G := gop (gpow A v) (gpow B r).

  (* T4.8 *)
  Theorem realises_contract :
    ∀ (Δ : list V) (P : sigma_pkg C) (S₁ S₂ : (V -> F) -> Prop)
      (Brk : Prop) (x₁ x₂ r₁ r₂ : V) (Cm : G),
    In x₁ Δ -> In x₂ Δ ->
    (∀ e, S₁ e -> Cm = Com (e x₁) (e r₁)) ->
    (∀ e, S₂ e -> Cm = Com (e x₂) (e r₂)) ->
    realises Δ P (fun e => S₁ e ∧ S₂ e) Brk ->
    realises Δ P (fun e => S₁ e ∧ S₂ e ∧ e x₁ = e x₂)
      (Brk ∨ ∃ d : F, A = gpow B d).
  Proof.
    intros * hx₁ hx₂ ha hb [hc hd he].
    constructor.
    +
      intros e e' hf (hg & hh & hi).
      destruct (hc e e' hf (conj hg hh)) as (hj & hk).
      split; [exact hj | split; [exact hk |]].
      rewrite <-(hf x₁ hx₁), <-(hf x₂ hx₂); exact hi.
    +
      intros (e & hf & hg & hh).
      eapply hd; exists e; split; assumption.
    +
      intros hf.
      destruct (he hf) as [(e & hg & hh) | hg]; [| right; left; exact hg].
      pose proof (ha e hg) as hi.
      pose proof (hb e hh) as hj.
      rewrite hi in hj; unfold Com in hj.
      destruct (@pedersen_binding_dichotomy F zero one add mul sub div
        opp inv Fdec G gid ginv gop gpow Hvec A B _ _ _ _ hj)
        as [hk | hk].
      left; exists e; split; [exact hg | split; [exact hh | exact hk]].
      right; right; exact hk.
  Qed.

End Contract.
