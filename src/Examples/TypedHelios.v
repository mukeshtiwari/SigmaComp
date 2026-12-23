From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  KnowledgeError Extractor.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package CompTyped RuleOr CompRules Tree Knowledge
  Linear RuleLinear DslTyped ZpEnum.
From Examples Require Import primeP primeQ CompilerHelios.
Import Vspace Schnorr Zpfield.

(*
  Case study: the Helios disjunction, read through the calculus.

  CompilerHelios.or_stmtI is  H1 = G^x  ∨  H2 = G^y  over the
  2048-bit Helios group.  The two branches use different variables:
  there is no sharing and no repair.

  The field has about 2^255 elements, so its enumeration lf is a
  hypothesis of this section and is never computed; so is
  decidable equality on the field.

  Proved:
  - helios_wt (T5.2): the statement is well typed.
  - helios_or_agree (T5.3): its package is the OR rule applied to
    the packages of the two Schnorr leaves (instance of
    CompRules.interp_or_agree).
  - helios_realises (T5.4): the package realises
        H1 = G ^ x  ∨  H2 = G ^ y
    over [x; y], with no escape.
  - helios_branch_hiding (T5.5): for the rule's package, the
    transcript distribution does not depend on which branch was
    proved (instance of RuleOr.pkg_or_branch_hiding).
  - helios_knowledge_error, helios_cost (T5.6): the instance of the
    1/|lf| bound, and two prover runs for extraction;
    helios_knowledge_error_q is the same bound at ZpEnum.zp_enum,
    where it reads 1/q.

  helios_knowledge_error is vacuous on this statement: the group is
  cyclic, so both logarithms exist and its hypothesis cannot hold.
  It is here as the instance of the general bound, not as a
  security claim about Helios.  Nothing in this file computes with
  2048-bit numbers.

  Assumptions.  The theorems of this file are not closed under the
  global context: they inherit the standard library's primitive
  63-bit integer axioms (Uint63Axioms, PrimInt63) from the primality
  certificates behind CompilerHelios.prime_p and prime_q.  This file
  adds none.
*)
Section TypedHelios.

  #[local] Open Scope string_scope.

  Context (Fdec : ∀ x y : F, {x = y} + {x <> y}).
  Context (lf : list F) (Hlfn : lf <> nil)
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  Definition HvecH : Hierarchy.vector_space :=
    @Vspace.pow_vspace k p q safe_prime prime_p prime_q.

  #[local] Notation interpH r :=
    (@interp F fzero fone fadd fmul fsub (@Zpfield.zp_div q) fopp
      (@Zpfield.zp_inv q) Fdec G gone ginv_g gmul gpow gdec HvecH
      lf Hlfn Hnd Hall r).
  #[local] Notation compileH s :=
    (@compile F fadd fmul fopp G gone ginv_g gmul gpow 2
      privsI genvI penvI s).
  #[local] Notation denoteH :=
    (@stmt_denote F fadd fmul fopp G gone gmul gpow genvI penvI).

  Definition helios_pkg : sigma_pkg F := interpH or_relI.

  Definition leafL : @stmt F :=
    SLeaf (List.cons (@simple_eq F fone "H1"
      (List.cons (mkterm (PConst fone) "x" "G") List.nil)) List.nil).
  Definition leafR : @stmt F :=
    SLeaf (List.cons (@simple_eq F fone "H2"
      (List.cons (mkterm (PConst fone) "y" "G") List.nil)) List.nil).

  (* T5.2 *)
  Lemma helios_wt : wt (stmt_vars or_stmtI) or_stmtI.
  Proof.
    eapply wt_principal; exact or_disj.
  Qed.

  (* T5.3 *)
  Definition helios_or_agree :=
    interp_or_agree (Fdec := Fdec) (Gdec := gdec) (Hvec := HvecH)
      lf Hlfn Hnd Hall (compileH leafL) (compileH leafR).

  (* T5.4 *)
  Theorem helios_realises :
    @realises string F F (stmt_vars or_stmtI) helios_pkg
      (fun e => h1 = gpow gen (e "x") ∨ h2 = gpow gen (e "y")) False.
  Proof.
    eapply (realises_iff _ _ (fun e => denoteH e or_stmtI)).
    +
      intro e.
      change (denoteH e or_stmtI) with
        (denoteH e leafL ∨ denoteH e leafR).
      unfold leafL, leafR.
      rewrite !(@log_leaf_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g
        gmul gpow HvecH genvI penvI).
      reflexivity.
    +
      eapply (@wt_realises F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) Fdec G gone
        ginv_g gmul gpow gdec HvecH lf Hlfn Hnd Hall 2 privsI genvI
        penvI _ or_stmtI or_wf or_nodup helios_wt).
  Qed.

  (* T5.5 *)
  Definition helios_branch_hiding :=
    pkg_or_branch_hiding
      (HC := field_chal_sub (Fdec := Fdec) (Hvec := HvecH))
      lf Hlfn Hnd Hall
      (interpH (compileH leafL)) (interpH (compileH leafR)).

  (* T5.6 *)
  Theorem helios_knowledge_error :
    ∀ (hne : cvectors lf 1 <> nil),
    2 <= List.length lf ->
    ¬ (∃ e : string -> F,
        h1 = gpow gen (e "x") ∨ h2 = gpow gen (e "y")) ->
    ∀ σ : strategy (upkg helios_pkg),
    leq (prob_of_an_event (run (upkg helios_pkg) σ)
          (uniform_with_replacement (cvectors lf 1) hne))
        {| num := 1; denum := BinPos.Pos.of_nat (List.length lf) |}
      = true.
  Proof.
    intros * ha hb σ.
    eapply (realises_knowledge_error lf _ helios_pkg _ False hne
      helios_realises Hnd ha hb (fun hc => hc)).
  Qed.

  Theorem helios_cost :
    ∀ t : dtree (pkg_proto lf helios_pkg) (2 :: nil)%list,
    dwf _ _ t -> dleaves _ _ t = 2.
  Proof.
    intros t ha.
    eapply (dleaves_eq_K _ (pkg_proto lf helios_pkg) (2 :: nil)%list t
      eq_refl ha).
  Qed.

End TypedHelios.

(* The same bound with the field enumerated: 1/q. *)
Definition helios_pkg_q : sigma_pkg F :=
  helios_pkg (@zp_dec q) (@zp_enum q prime_q)
    (@zp_enum_nonempty q prime_q) (@zp_enum_nodup q prime_q)
    (@zp_enum_full q prime_q).

Corollary helios_knowledge_error_q :
  ∀ (hne : cvectors (@zp_enum q prime_q) 1 <> nil),
  ¬ (∃ e : string -> F,
      h1 = gpow gen (e "x"%string) ∨ h2 = gpow gen (e "y"%string)) ->
  ∀ σ : strategy (upkg helios_pkg_q),
  leq (prob_of_an_event (run (upkg helios_pkg_q) σ)
        (uniform_with_replacement
          (cvectors (@zp_enum q prime_q) 1) hne))
      {| num := 1; denum := BinPos.Pos.of_nat (Z.to_nat q) |} = true.
Proof.
  intros * ha σ.
  rewrite <-(@zp_enum_length q prime_q).
  eapply helios_knowledge_error;
  [eapply (@zp_enum_ge2 q prime_q) | exact ha].
Qed.
