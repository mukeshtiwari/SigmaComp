From Stdlib Require Import Setoid
  setoid_ring.Field Lia Vector Utf8 Bool Permutation.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Utility Require Import
  Util.
From Compiler Require Import
  LinearRelation Composition TranscriptZK Nizk.
From Typed Require Import
  Session Package CompTyped RuleAnd RuleOr.

(*
  The rules are the compiler's.

  RuleAnd.pkg_and and RuleOr.pkg_or are stated for arbitrary
  packages.  This file checks that, applied to the interpretations of
  the children, they are the interpretation of the compiled node:

      interp (CAnd rl rr)   vs   pkg_and (interp rl) (interp rr)
      interp (COr rl rr)    vs   pkg_or lf … (interp rl) (interp rr)

  A package carries proofs, so two packages are compared on their
  data: the carrier types, relation, prover (commit / respond),
  simulator, verifier and randomness distribution.

  Proved:
  - field_chal_sub: the field F, with its subtraction, is a chal_sub.
  - interp_and_agree: all components agree.  Every conjunct is by
    reflexivity.
  - interp_or_agree: all components agree.  Every conjunct is by
    reflexivity (after case analysis on the witness) except the
    commitment, which uses Nizk.prove_ann_independent: the
    compiler's prover computes the honest branch's announcement at
    sub-challenge zero - e, the rule's at zero.
  - interp_or_shvzk_by_rule: transcript-level SHVZK at a COr node
    obtained from the OR rule applied to the children's packages —
    the step-0 theorem at that node, recovered as a typing rule.

  Not proved: anything about threshold nodes (the compiler has none).
*)
Section CompRules.

  (* Underlying Field of Vector Space *)
  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  (* Vector Element *)
  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  Context
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.
  Add Field field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div vector_space_field).

  Context
    (lf : list F) (Hlfn : lf <> List.nil)
    (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf).

  #[local] Notation interpC :=
    (@interp F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Gdec Hvec lf Hlfn Hnd Hall).
  #[local] Notation comp_proveC :=
    (@comp_prove F add mul sub opp G gid gop gpow).
  #[local] Notation comp_simulateC :=
    (@comp_simulate F sub opp G gid gop gpow).
  #[local] Notation comp_rel_holdsC :=
    (@comp_rel_holds F G gid gop gpow).

  (* The field is a challenge type with subtraction. *)
  #[refine] Instance field_chal_sub : chal_sub F :=
    {| csub := sub; cdec := Fdec |}.
  Proof.
    +
      intros c e; field.
    +
      intros c c' e ha.
      eapply f_equal with (f := fun x => add x e) in ha.
      assert (hb : ∀ a : F, add (sub a e) e = a). intros; field.
      rewrite !hb in ha; exact ha.
  Defined.

  (* ---------------- AND ---------------- *)

  Theorem interp_and_agree :
    ∀ (rl rr : @comp_rel G),
    let I := interpC (CAnd rl rr) in
    let A := pkg_and (interpC rl) (interpC rr) in
    pk_wit I = pk_wit A ∧
    pk_ann I = pk_ann A ∧
    pk_resp I = pk_resp A ∧
    pk_rand I = pk_rand A ∧
    (∀ w, pk_rel I w = pk_rel A w) ∧
    (∀ w s, pk_commit I w s = pk_commit A w s) ∧
    (∀ w s c, pk_respond I w s c = pk_respond A w s c) ∧
    (∀ s c, pk_sim I s c = pk_sim A s c) ∧
    (∀ a c z, pk_verify I a c z = pk_verify A a c z) ∧
    pk_rdist I = pk_rdist A.
  Proof.
    intros *; cbn.
    repeat split.
  Qed.

  (* ---------------- OR ---------------- *)

  Theorem interp_or_agree :
    ∀ (rl rr : @comp_rel G),
    let I := interpC (COr rl rr) in
    let O := pkg_or lf Hlfn Hnd Hall (interpC rl) (interpC rr) in
    pk_wit I = pk_wit O ∧
    pk_ann I = pk_ann O ∧
    pk_resp I = pk_resp O ∧
    pk_rand I = pk_rand O ∧
    (∀ w, pk_rel I w = pk_rel O w) ∧
    (∀ w s, pk_commit I w s = pk_commit O w s) ∧
    (∀ w s c, pk_respond I w s c = pk_respond O w s c) ∧
    (∀ s c, pk_sim I s c = pk_sim O s c) ∧
    (∀ a c z, pk_verify I a c z = pk_verify O a c z) ∧
    pk_rdist I = pk_rdist O.
  Proof.
    intros *; cbn.
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [reflexivity |].
    split; [intros [wl | wr]; reflexivity |].
    split.
    {
      intros [wl | wr] s.
      +
        unfold or_commit; cbn.
        f_equal.
        eapply prove_ann_independent.
      +
        unfold or_commit; cbn.
        f_equal.
        eapply prove_ann_independent.
    }
    split; [intros [wl | wr] s c; reflexivity |].
    split; [intros s c; reflexivity |].
    split; [intros a c z; reflexivity | reflexivity].
  Qed.

  (* Transcript-level SHVZK at an OR node, from the OR rule applied
     to the children's packages. *)
  Corollary interp_or_shvzk_by_rule :
    ∀ (rl rr : @comp_rel G)
      (w : @comp_witness F G (COr rl rr)) (c : F),
    comp_rel_holdsC (COr rl rr) w ->
    dist_equiv
      (Bind (pk_rdist (interpC (COr rl rr))) (fun s =>
        Ret (pk_commit (interpC (COr rl rr)) w s,
             pk_respond (interpC (COr rl rr)) w s c)))
      (Bind (pk_rdist (interpC (COr rl rr))) (fun s =>
        Ret (pk_sim (interpC (COr rl rr)) s c))).
  Proof.
    intros * ha.
    destruct (interp_or_agree rl rr)
      as (_ & _ & _ & _ & hrel & hcom & hres & hsim & _ & hrd).
    cbn zeta in hrel, hcom, hres, hsim, hrd.
    rewrite hrd.
    rewrite (bind_ret_ext _ _ (fun s =>
      (pk_commit (pkg_or lf Hlfn Hnd Hall (interpC rl) (interpC rr)) w s,
       pk_respond (pkg_or lf Hlfn Hnd Hall (interpC rl) (interpC rr))
         w s c))).
    2: { intro s. rewrite hcom, hres; reflexivity. }
    rewrite (bind_ret_ext _ (fun s => pk_sim (interpC (COr rl rr)) s c)
      (fun s =>
        pk_sim (pkg_or lf Hlfn Hnd Hall (interpC rl) (interpC rr)) s c)).
    2: { intro s. rewrite hsim; reflexivity. }
    eapply (pk_shvzk
      (pkg_or lf Hlfn Hnd Hall (interpC rl) (interpC rr)) w c).
    rewrite <-hrel; exact ha.
  Qed.

End CompRules.
