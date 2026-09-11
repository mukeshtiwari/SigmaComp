From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar Sha256.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Examples Require Import Prime CompilerIns.
Import Vspace Schnorr Zpfield
  ListNotations VectorNotations.

(*
  What the compiler protects you from: a machine-checked proof that
  the disjunction-invariant checker (Dsl.disj_inv) is *necessary* —
  i.e. that the hypothesis `disj_inv s = true` cannot be dropped from
  the soundness-reflection theorem Dsl.compile_stmt_reflect.

  The statement (over the same small Schnorr group as CompilerIns.v,
  p = 5927, q = 2963, G = 4) is the classic unsound pattern of
  sharing a private variable between an AND root and the branches of
  an OR:

      "C = G^x  AND  (H1 = G^x  OR  H2 = G^x)"

  — read: "C commits to x, and that same x is the discrete log of H1
  or of H2".  The naive compilation gives the root and the
  disjunction independent witness vectors, so nothing ties the two
  occurrences of x together.  Concretely, with

      C = G^3,  H1 = G^5,  H2 = G^7,

  a cheating prover holding the *unrelated* exponents 3 and 5
  satisfies the compiled relation (cheat_holds) and, by the proven
  completeness theorem, convinces the verifier for every challenge
  and every choice of randomness (cheat_transcripts_accepted).  Yet
  the claimed statement is false: a single witness environment would
  force C = H1 or C = H2, both refuted by computation (no_witness).
  disj_inv rejects exactly this statement (disj_inv_necessary
  packages all five facts).

  The Rust sigma-compiler silently repairs this pattern with Pedersen
  commitments; here the automated repair pass does the same
  (repaired_accepted), and this file is the proof that some such
  intervention is not optional.  The remaining examples show the
  cheaper rejections: an undeclared private variable fails the
  typechecker, and a duplicate declaration fails the
  no-duplicates check.
*)
Section CheckerNecessity.

  #[local] Open Scope string_scope.

  (* One declared private scalar. *)
  Definition privsN : Vector.t string 1 := ["x"].

  (* The instance: C, H1, H2 have pairwise distinct discrete logs. *)
  Definition pC : G := Eval compute in gpow gen (mk_field 3).
  Definition pH1 : G := Eval compute in gpow gen (mk_field 5).
  Definition pH2 : G := Eval compute in gpow gen (mk_field 7).

  Definition genvN : string -> G :=
    fun s =>
      if String.eqb s "G" then gen
      else if String.eqb s "C" then pC
      else if String.eqb s "H1" then pH1
      else if String.eqb s "H2" then pH2
      else gone.

  Definition penvN : string -> F := fun _ => fone.

  (* The three leaves, all over the same private variable x. *)
  Definition ceqN : @equation F :=
    @simple_eq F fone "C" [mkterm (PConst fone) "x" "G"]%list.
  Definition rootN : @stmt F := SLeaf [ceqN]%list.
  Definition branchH1 : @stmt F :=
    SLeaf [(@simple_eq F fone "H1"
      [mkterm (PConst fone) "x" "G"]%list)]%list.
  Definition branchH2 : @stmt F :=
    SLeaf [(@simple_eq F fone "H2"
      [mkterm (PConst fone) "x" "G"]%list)]%list.

  (*  C = G^x ∧ (H1 = G^x ∨ H2 = G^x)  *)
  Definition unsound_stmt : @stmt F :=
    SAnd rootN (SOr branchH1 branchH2).

  (* It typechecks — the flaw is semantic, not syntactic … *)
  Example unsound_wf : wf_stmt privsN unsound_stmt = true := eq_refl.
  Example unsound_nodup :
    nodupb (Vector.to_list privsN) = true := eq_refl.

  (* … and the disjunction-invariant checker rejects it. *)
  Example unsound_rejected : disj_inv unsound_stmt = false := eq_refl.

  (* The vector-space instance of the small Schnorr group. *)
  Definition HvecN : Hierarchy.vector_space :=
    @Vspace.pow_vspace 2 p q safe_prime prime_p prime_q.

  (* The naive compilation: the root Leaf and the COr get
     independent witness vectors. *)
  Definition unsound_rel : @comp_rel G :=
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 1
      privsN genvN penvN unsound_stmt.

  (* The cheating witness: x = 3 for the commitment C, and the
     *unrelated* x = 5 for the left OR branch. *)
  Definition cheat_witness : @comp_witness F G unsound_rel :=
    ([mk_field 3], inl [mk_field 5]).

  (* A single unit-coefficient term folds to base ^ x. *)
  Lemma terms_fold_single :
    ∀ (wenv : string -> F) (base : string),
    @terms_fold F fadd fmul fopp G gone gmul gpow genvN penvN wenv
      [mkterm (PConst fone) "x" base]%list =
    gpow (genvN base) (wenv "x").
  Proof.
    intros *.
    unfold terms_fold; cbn [List.fold_right].
    unfold term_denote; cbn [peval t_coeff t_var t_base].
    rewrite (@one_is_right_identity p q prime_p prime_q).
    unfold fmul, fone.
    rewrite (@zp_mul_one_left_id q prime_q).
    reflexivity.
  Qed.

  (* The cheating witness satisfies the compiled relation: the two
     occurrences of x are bound by independent vectors. *)
  Lemma cheat_holds :
    @comp_rel_holds F G gone gmul gpow unsound_rel cheat_witness.
  Proof.
    split.
    +
      eapply (proj2 (@compile_leaf_correct F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        1 privsN genvN penvN HvecN [ceqN]%list
        (fun _ => mk_field 3) eq_refl eq_refl)).
      constructor; [| constructor].
      eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        genvN penvN HvecN "C" _ _)).
      rewrite terms_fold_single.
      reflexivity.
    +
      eapply (proj2 (@compile_leaf_correct F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        1 privsN genvN penvN HvecN
        [(@simple_eq F fone "H1"
          [mkterm (PConst fone) "x" "G"]%list)]%list
        (fun _ => mk_field 5) eq_refl eq_refl)).
      constructor; [| constructor].
      eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        genvN penvN HvecN "H1" _ _)).
      rewrite terms_fold_single.
      reflexivity.
  Qed.

  (* By completeness, the cheating witness convinces the verifier at
     every challenge and every randomness — the "proof" verifies. *)
  Theorem cheat_transcripts_accepted :
    ∀ (rnd : @comp_rand F G unsound_rel) (c : F),
    @comp_verify F fsub G gone gmul gpow gdec unsound_rel c
      (@comp_prove F fadd fmul fsub fopp G gone gmul gpow
        unsound_rel cheat_witness rnd c) = true.
  Proof.
    intros *.
    eapply (@comp_completeness F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      gdec HvecN).
    exact cheat_holds.
  Qed.

  (* Yet the claimed statement is false: a single environment would
     force C = H1 or C = H2, refuted by computing the group
     elements (64 vs 1024 vs 4530 mod 5927). *)
  Lemma no_witness :
    ¬ (∃ wenv : string -> F,
        @stmt_denote F fadd fmul fopp G gone gmul gpow
          genvN penvN wenv unsound_stmt).
  Proof.
    intros (wenv & hc & hor).
    inversion hc as [| ? ? hceq hnil]; subst.
    eapply (proj1 (@simple_eq_denote F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      genvN penvN HvecN "C" _ _)) in hceq.
    rewrite terms_fold_single in hceq.
    destruct hor as [hb | hb];
    inversion hb as [| ? ? hbeq hbnil]; subst;
    eapply (proj1 (@simple_eq_denote F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      genvN penvN HvecN _ _ _)) in hbeq;
    rewrite terms_fold_single in hbeq;
    (assert (hf : Schnorr.v (genvN "C") = Schnorr.v (genvN _)) by
      (rewrite hceq, hbeq; reflexivity)).
    all: vm_compute in hf; discriminate hf.
  Qed.

  (* The packaged counterexample: remove `disj_inv s = true` from
     compile_stmt_reflect and the theorem is false — unsound_stmt
     satisfies every remaining hypothesis, the compiled relation has
     a witness, and the conclusion fails. *)
  Theorem disj_inv_necessary :
    wf_stmt privsN unsound_stmt = true
    ∧ nodupb (Vector.to_list privsN) = true
    ∧ disj_inv unsound_stmt = false
    ∧ @comp_rel_holds F G gone gmul gpow unsound_rel cheat_witness
    ∧ ¬ (∃ wenv : string -> F,
          @stmt_denote F fadd fmul fopp G gone gmul gpow
            genvN penvN wenv unsound_stmt).
  Proof.
    exact (conj eq_refl (conj eq_refl (conj eq_refl
      (conj cheat_holds no_witness)))).
  Qed.

  (* The automated Pedersen repair pass rewrites the rejected
     statement into one the checker accepts (soundness and
     completeness of the pass are Dsl.auto_repair_sound and
     Dsl.auto_repair_complete). *)
  Example repaired_accepted :
    disj_inv (@auto_repair F fone "A" "B" rootN branchH1 branchH2)
    = true := eq_refl.
  Example repaired_pairs_left :
    pairs_ok (left_pairs (shared_vars rootN branchH1 branchH2))
    = true := eq_refl.
  Example repaired_pairs_right :
    pairs_ok (right_pairs (shared_vars rootN branchH1 branchH2))
    = true := eq_refl.

  (* The cheaper rejections: an undeclared private variable fails
     the typechecker; a duplicate declaration fails nodupb. *)
  Example undeclared_var_rejected :
    wf_stmt privsN (SLeaf [(@simple_eq F fone "H1"
      [mkterm (PConst fone) "z" "G"]%list)]%list)
    = false := eq_refl.
  Example duplicate_declaration_rejected :
    nodupb (Vector.to_list (Vector.cons _ "x" _ privsN))
    = false := eq_refl.

End CheckerNecessity.
