From Stdlib Require Import Setoid
  setoid_ring.Field Lia Vector Utf8
  Psatz Bool String List.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl.

Import ListNotations.

(*
  The sigma-compiler notequals.rs example, in our surface language:

      sigma_compiler! { proof,
        (x, rand r),
        (C, const cind A, const cind B),
        C = (3*x+1)*A + r*B,
        2*x-5 != 1,
      }

  i.e. prove knowledge of (x, r) such that
    C = (3x+1)·A + r·B   AND   2x - 5 ≠ 1   (equivalently x ≠ 3).

  We show (a) the statement is expressible as an `sstmt`, (b) its
  denotation is exactly those two conditions, (c) elaboration into
  the compiler pipeline succeeds, and (d) at x = 3 the statement is
  unsatisfiable — matching the Rust test's `#[should_panic]` case.
*)
Section NotEqualsExample.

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
    {gpow : G -> F -> G}.
  Context
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  Add Field field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "^" := gpow.
  #[local] Open Scope string_scope.

  (* small field constants *)
  Definition c2 : F := one + one.
  Definition c3 : F := one + one + one.
  Definition c5 : F := one + one + one + one + one.

  (* the two surface statements *)
  Definition nq_eq : @sstmt F :=
    SSEq (GPointV "C")
      (GAddE
        (GSmulE (SAddE (SMulE (SConst c3) (SPrivV "x")) (SConst one))
          (GPointV "A"))
        (GSmulE (SPrivV "r") (GPointV "B"))).

  Definition nq_neq : @sstmt F :=
    SSNeq (SAddE (SMulE (SConst c2) (SPrivV "x")) (SOppE (SConst c5)))
      (SConst one).

  Definition nq_stmt : @sstmt F := SSAndS nq_eq nq_neq.

  (* (b) the denotation is exactly the Rust test's two conditions *)
  Theorem nq_denote :
    ∀ (genv : string -> G) (penv wenv : string -> F),
    @sstmt_denote F add mul opp G gid ginv gop gpow
      genv penv wenv nq_stmt <->
    ( genv "C" =
        gop ((genv "A") ^ (c3 * wenv "x" + one))
            ((genv "B") ^ (wenv "r")) ) ∧
    ( c2 * wenv "x" + opp c5 <> one ).
  Proof.
    intros *; cbn.
    reflexivity.
  Qed.

  (* (c) elaboration into the compiler pipeline succeeds *)
  Theorem nq_elaborates :
    ∃ s, @elab F zero one "A" "B" nq_stmt = Some s.
  Proof.
    eexists; reflexivity.
  Qed.

  (* (d) at x = 3 the statement is unsatisfiable: 2·3 - 5 = 1, so the
     not-equals fails — matching do_test(3)'s #[should_panic]. *)
  Theorem nq_x3_unsat :
    ∀ (genv : string -> G) (penv wenv : string -> F),
    wenv "x" = c3 ->
    ~ @sstmt_denote F add mul opp G gid ginv gop gpow
        genv penv wenv nq_stmt.
  Proof.
    intros * hx3 (hcomm & hneq).
    eapply hneq.
    cbn.
    rewrite hx3.
    unfold c2, c3, c5.
    field.
  Qed.

  (* (e) soundness for this concrete statement: from a witness of
     the compiled relation, either the surface statement holds (so
     C opens to (3x+1)·A + r·B and 2x-5 ≠ 1), or a discrete-log
     relation between the cind bases A and B is exposed — the
     extractor dichotomy of the not-equals lowering. *)
  Theorem nq_sound :
    ∀ (genv : string -> G) (penv wenv : string -> F) (s : @stmt F),
    @elab F zero one "A" "B" nq_stmt = Some s ->
    @stmt_denote F add mul opp G gid gop gpow
      genv penv wenv s ->
    @sstmt_denote F add mul opp G gid ginv gop gpow
      genv penv wenv nq_stmt \/
    (∃ d : F, genv "A" = (genv "B") ^ d).
  Proof.
    intros * he hd.
    exact (@elab_sound F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow genv penv Hvec "A" "B" nq_stmt s wenv he hd).
  Qed.

End NotEqualsExample.
