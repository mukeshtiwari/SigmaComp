From Stdlib Require Import Utf8 List Bool String Lia.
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
  Session Package CompTyped Knowledge Linear RuleLinear DslTyped.

Import ListNotations.

(*
  Case study: not-equals.

  Dsl.neq_stmt lowers  coeff·x + off ≠ 0  to a linear statement:
  commit to L(x) = coeff·x + off as  C = A^L(x) · B^r, and prove
  knowledge of j, s with  A = C^j · B^s.

  Proved:
  - neq_wt: the lowered statement is one leaf, hence well typed;
    there is no sharing and no contraction.
  - neq_realises (T5.7): its compiled package realises the
    *intended* statement
        L(x) ≠ 0  ∧  C = A^L(x) · B^r
    over the context [x; r], up to A = B ^ d.  The auxiliary
    variables j, s are in the package's witness but not in the
    context: they are existentially hidden.
  - neq_knowledge_error (T5.8): if no (x, r) opens C to a non-zero
    value and A is not a power of B, a prover is accepted with
    probability at most 1/|lf|.

  The escape here does not come from contraction.  As a DSL
  statement neq_stmt realises its own denotation with no escape
  (DslTyped.wt_realises); the discrete-log relation appears when
  the denotation is related to the intended inequality
  (Dsl.neq_sound).

  Hypotheses: the lowered statement type checks against the
  declared private variables (wf_stmt), and j, s are distinct from
  x, r and from each other.
*)
Section NeqTyped.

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

  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).

  Context (Cn An Bn x j s r : string) (coeff off : @pexpr F).

  #[local] Notation neq := (@neq_stmt F one Cn An Bn x j s r coeff off).
  #[local] Notation compileC :=
    (@compile F add mul opp G gid ginv gop gpow n privs genv penv).
  #[local] Notation denoteC :=
    (@stmt_denote F add mul opp G gid gop gpow genv penv).
  #[local] Notation pkgC st :=
    (@interp F zero one add mul sub div opp inv Fdec G gid ginv gop
      gpow Gdec Hvec lf Hlfn Hnd Hall (compileC st)).
  #[local] Notation L e :=
    (add (mul (@peval F add mul opp penv coeff) (e x))
      (@peval F add mul opp penv off)).

  Context (Hwf : wf_stmt privs neq = true).
  Context (Hpn : nodupb (Vector.to_list privs) = true).
  Context (Hjx : String.eqb j x = false) (Hjr : String.eqb j r = false)
    (Hsx : String.eqb s x = false) (Hsr : String.eqb s r = false)
    (Hsj : String.eqb s j = false).

  Lemma neq_wt : wt (stmt_vars neq) neq.
  Proof.
    eapply wt_principal; reflexivity.
  Qed.

  (* what the prover claims *)
  Definition neq_intended (e : string -> F) : Prop :=
    L e <> zero ∧
    genv Cn = gop (gpow (genv An) (L e)) (gpow (genv Bn) (e r)).

  Definition neq_break : Prop := ∃ d : F, genv An = gpow (genv Bn) d.

  (* T5.7 *)
  Theorem neq_realises :
    @realises string F F [x; r] (pkgC neq) neq_intended neq_break.
  Proof.
    constructor.
    +
      intros e e' ha (hb & hc).
      unfold neq_intended.
      rewrite <-(ha x (or_introl eq_refl)).
      rewrite <-(ha r (or_intror (or_introl eq_refl))).
      split; assumption.
    +
      intros (e & ha & hb).
      destruct (@neq_complete F zero one add mul sub div opp inv
        G gid ginv gop gpow genv penv Hvec Cn An Bn x j s r coeff off
        e Hjx Hjr Hsx Hsr Hsj ha hb) as (e' & hc).
      eapply (@compile_stmt_sound F zero one add mul sub div opp inv
        G gid ginv gop gpow n privs genv penv Hvec neq e' Hwf Hpn hc).
    +
      intros (w & ha).
      destruct (@compile_stmt_reflect F zero one add mul sub div opp
        inv G gid ginv gop gpow n privs genv penv Hvec neq Hwf Hpn
        eq_refl w ha) as (e & hb).
      destruct (@neq_sound F zero one add mul sub div opp inv Fdec
        G gid ginv gop gpow genv penv Hvec Cn An Bn x j s r coeff off
        e hb) as [hc | hc]; [| right; exact hc].
      left; exists e; split; [exact hc |].
      inversion hb as [| ? ? hd he]; subst.
      eapply (@neq_commit_denote F zero one add mul sub div opp inv
        G gid ginv gop gpow genv penv Hvec) in hd.
      exact hd.
  Qed.

  (* T5.8 *)
  Theorem neq_knowledge_error :
    ∀ (hne : cvectors lf 1 <> []),
    2 <= List.length lf ->
    ¬ (∃ e, neq_intended e) -> ¬ neq_break ->
    ∀ σ : strategy (upkg (pkgC neq)),
    leq (prob_of_an_event (run (upkg (pkgC neq)) σ)
          (uniform_with_replacement (cvectors lf 1) hne))
        {| num := 1; denum := BinPos.Pos.of_nat (List.length lf) |}
      = true.
  Proof.
    intros * ha hb hc σ.
    eapply (realises_knowledge_error lf _ (pkgC neq)
      neq_intended neq_break hne neq_realises Hnd ha hb hc).
  Qed.

End NeqTyped.
