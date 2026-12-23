From Stdlib Require Import Utf8 List Bool String Lia Arith.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package Linear RuleLinear DslTyped Syntax Calculus.

Import ListNotations.

(*
  The classic unsound pattern, as a term.

      C = G^x  ∧  (H1 = G^x  ∨  H2 = G^x)

  shares x across an AND with an OR below it, and is rejected by
  Dsl.disj_inv (Syntax.unsound_untypable).  With a commitment
  K = A^x · B^r opened on both sides it is the Σ-expression

      share_example :=
        EShare A B K x1 r1 x2 r2
          (C = G^x1 ∧ K = A^x1·B^r1)
          ((H1 = G^x2 ∧ K = A^x2·B^r2) ∨ (H2 = G^x2 ∧ K = A^x2·B^r2))

  Proved, for any field, group and public environment:
  - share_example_sty: it is well typed over [x1; r1; x2; r2].
  - share_example_realises: so its package realises its statement —
    which includes x1 = x2 — up to A = B ^ d.
  - share_example_term: PSig share_example is a term of the
    calculus, and Calculus.adequacy applies to it.

  A threshold term:

      thr_example := EThr 2 [H1 = G^x1; H2 = G^x2; H3 = G^x3]

  - thr_example_sty: well typed over [x1; x2; x3] when the field
    has at least three nonzero elements (3 <= tcap lf).
  - thr_example_adequate: Calculus.adequacy at PSig thr_example.

  Nothing else: no concrete group, no numbers.
*)
Section SyntaxExamples.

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
  Context (genv : string -> G) (penv : string -> F).

  #[local] Open Scope string_scope.

  Definition privsS : Vector.t string 4 :=
    Vector.cons _ "x1" _ (Vector.cons _ "r1" _
      (Vector.cons _ "x2" _ (Vector.cons _ "r2" _ (Vector.nil _)))).

  #[local] Notation log P v :=
    (@simple_eq F one P [mkterm (PConst one) v "G"]).
  #[local] Notation com v r := (@commit_eq F one "K" "A" "B" v r).
  #[local] Notation styS :=
    (@sty F zero add mul opp Fdec G gid gop gpow lf 4 privsS genv penv).
  #[local] Notation opensS :=
    (@opens F add mul opp G gid gop gpow genv penv).

  Definition share_root : @sexp F := ELeaf [log "C" "x1"; com "x1" "r1"].
  Definition share_left : @sexp F := ELeaf [log "H1" "x2"; com "x2" "r2"].
  Definition share_right : @sexp F := ELeaf [log "H2" "x2"; com "x2" "r2"].

  Definition share_example : @sexp F :=
    EShare "A" "B" "K" "x1" "r1" "x2" "r2"
      share_root (EOr share_left share_right).

  Lemma share_root_opens : opensS share_root "K" "A" "B" "x1" "r1".
  Proof.
    eapply (@opens_leaf F zero one add mul sub div opp inv G gid ginv
      gop gpow Hvec genv penv).
    right; left; reflexivity.
  Qed.

  Lemma share_branch_opens :
    opensS (EOr share_left share_right) "K" "A" "B" "x2" "r2".
  Proof.
    eapply opens_or;
    eapply (@opens_leaf F zero one add mul sub div opp inv G gid ginv
      gop gpow Hvec genv penv);
    right; left; reflexivity.
  Qed.

  Theorem share_example_sty :
    styS (["x1"; "r1"] ++ ["x2"; "r2"]) share_example.
  Proof.
    eapply sty_share.
    +
      eapply sty_leaf; [reflexivity |].
      intros y hy; cbn in hy |- *; intuition.
    +
      eapply sty_or; (eapply sty_leaf; [reflexivity |]);
      intros y hy; cbn in hy |- *; intuition.
    +
      reflexivity.
    +
      left; reflexivity.
    +
      left; reflexivity.
    +
      exact share_root_opens.
    +
      exact share_branch_opens.
  Qed.

  Definition share_example_realises :=
    sty_adequate (Fdec := Fdec) (Gdec := Gdec) (Hvec := Hvec)
      lf Hlfn Hnd Hall privsS genv penv eq_refl _ _ share_example_sty.

  Definition share_example_term :=
    pty_sig (Fdec := Fdec) (Gdec := Gdec) (Hvec := Hvec)
      lf Hlfn Hnd Hall privsS genv penv _ _ share_example_sty.

  Definition share_example_adequate :=
    adequacy (Fdec := Fdec) (Gdec := Gdec) (Hvec := Hvec)
      lf Hlfn Hnd Hall privsS genv penv eq_refl _ _ _ _ _
      share_example_term.

  (* ---------------- two of three ---------------- *)

  Definition privsT : Vector.t string 3 :=
    Vector.cons _ "x1" _ (Vector.cons _ "x2" _
      (Vector.cons _ "x3" _ (Vector.nil _))).

  #[local] Notation styT :=
    (@sty F zero add mul opp Fdec G gid gop gpow lf 3 privsT genv penv).

  Definition thr_example : @sexp F :=
    EThr 2
      (ECons (ELeaf [log "H1" "x1"])
      (ECons (ELeaf [log "H2" "x2"])
      (ECons (ELeaf [log "H3" "x3"]) ENil))).

  Theorem thr_example_sty :
    3 <= tcap (zero := zero) (Fdec := Fdec) lf ->
    styT (["x1"] ++ ["x2"] ++ ["x3"] ++ []) thr_example.
  Proof.
    intros ha.
    eapply sty_thr; [| cbn; lia | exact ha].
    eapply stys_cons; [| | reflexivity].
    eapply sty_leaf; [reflexivity | intros y hy; exact hy].
    eapply stys_cons; [| | reflexivity].
    eapply sty_leaf; [reflexivity | intros y hy; exact hy].
    eapply stys_cons; [| | reflexivity].
    eapply sty_leaf; [reflexivity | intros y hy; exact hy].
    eapply stys_nil.
  Qed.

  Definition thr_example_adequate
    (ha : 3 <= tcap (zero := zero) (Fdec := Fdec) lf) :=
    adequacy (Fdec := Fdec) (Gdec := Gdec) (Hvec := Hvec)
      lf Hlfn Hnd Hall privsT genv penv eq_refl _ _ _ _ _
      (pty_sig (Fdec := Fdec) (Gdec := Gdec) (Hvec := Hvec)
        lf Hlfn Hnd Hall privsT genv penv _ _ (thr_example_sty ha)).

End SyntaxExamples.
