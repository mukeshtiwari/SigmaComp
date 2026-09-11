From Stdlib Require Import Utf8 ZArith
  Vector String List Lia.
From Utility Require Import Zpstar Sha256.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl ConcreteSecurity.
From Probability Require Import Prob Distr.
From Examples Require Import Prime CompilerIns CheckerNecessity.
Import Vspace Schnorr Zpfield
  ListNotations VectorNotations.
Import Compiler.Dsl Compiler.Composition
  Compiler.ConcreteSecurity.

(*
  The concrete security bounds of Compiler/ConcreteSecurity.v,
  instantiated at the small Schnorr group of CompilerIns.v
  (p = 5927, q = 2963, G = 4), and contrasted with the unchecked
  statement of CheckerNecessity.v.

  Both statements used here are *false* over this instance —
  C = G^3, H1 = G^5, H2 = G^7 have pairwise different discrete logs —
  and they differ in exactly one respect: whether the
  disjunction-invariant checker accepts them.

    checked_false_stmt = C = G^x  AND  H1 = G^x
        disj_inv = true   (a pure AND-tree: one merged Leaf, so the
                           two occurrences of x share one witness)
        ⟹ every committed-announcement prover is accepted with
          probability at most 1/2963  (checked_false_knowledge_error_q)

    unsound_stmt       = C = G^x  AND  (H1 = G^x OR H2 = G^x)
        disj_inv = false  (the root and the disjunction get
                           independent witness vectors)
        ⟹ there is a committed-announcement prover accepted at
          *every* challenge — probability 1
          (cheat_respond_committed, cheat_respond_always_accepted)

  So on this development's own numbers, the checker is precisely what
  separates a soundness error of 1/q from a soundness error of 1.
  That is the quantitative form of CheckerNecessity.disj_inv_necessary.
*)
Section ConcreteBounds.

  #[local] Open Scope string_scope.

  (* ---- a false statement that passes every checker ---- *)

  (* C = G^x AND H1 = G^x, reusing CheckerNecessity's leaves *)
  Definition checked_false_stmt : @stmt F := SAnd rootN branchH1.

  Example checked_false_wf :
    wf_stmt privsN checked_false_stmt = true := eq_refl.
  Example checked_false_nodup :
    nodupb (Vector.to_list privsN) = true := eq_refl.
  (* the disjunction-invariant checker accepts this one *)
  Example checked_false_disj :
    disj_inv checked_false_stmt = true := eq_refl.

  (* … and yet it is false: a single x cannot be the discrete log of
     both C = G^3 and H1 = G^5 *)
  Lemma no_witness_checked :
    ¬ (∃ wenv : string -> F,
        @stmt_denote F fadd fmul fopp G gone gmul gpow genvN penvN wenv
          checked_false_stmt).
  Proof.
    intros (wenv & hc & hb).
    inversion hc as [| ? ? hceq hnil]; subst.
    eapply (proj1 (@simple_eq_denote F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      genvN penvN HvecN "C" _ _)) in hceq.
    rewrite terms_fold_single in hceq.
    inversion hb as [| ? ? hbeq hbnil]; subst.
    eapply (proj1 (@simple_eq_denote F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      genvN penvN HvecN "H1" _ _)) in hbeq.
    rewrite terms_fold_single in hbeq.
    assert (hf : Schnorr.v (genvN "C") = Schnorr.v (genvN "H1")) by
      (rewrite hceq, hbeq; reflexivity).
    vm_compute in hf; discriminate hf.
  Qed.

  Definition checked_false_rel : @comp_rel G :=
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 1
      privsN genvN penvN checked_false_stmt.

  (* The knowledge error at this instance: any prover that commits to
     an announcement and then answers a uniformly drawn challenge from
     a duplicate-free list lf is accepted with probability ≤ 1/|lf|. *)
  Theorem checked_false_knowledge_error :
    ∀ (respond : F -> @comp_transcript F G checked_false_rel)
      (lf : list F) (hne : lf <> []%list),
    List.NoDup lf ->
    (∀ c c', @comp_same_announcement F G checked_false_rel
       (respond c) (respond c')) ->
    leq (prob_of_an_event
          (fun c => @comp_verify F fsub G gone gmul gpow gdec
             checked_false_rel c (respond c))
          (uniform_with_replacement lf hne))
        {| num := 1;
           denum := BinPos.Pos.of_nat (List.length lf) |} = true.
  Proof.
    intros respond lf hne hnd hsame.
    exact (@dsl_knowledge_error F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) (@Zpfield.zp_dec q)
      G gone ginv_g gmul gpow gdec HvecN
      1 privsN genvN penvN checked_false_stmt respond lf hne
      eq_refl eq_refl eq_refl hnd hsame no_witness_checked).
  Qed.

  (* Drawing the challenge from the whole field — q = 2963 distinct
     values — the bound is the literal 1/2963.  At the 2048-bit Helios
     group of CompilerHelios.v the same corollary reads 1/q for its
     77-digit q, i.e. below 2^-255. *)
  Corollary checked_false_knowledge_error_q :
    ∀ (respond : F -> @comp_transcript F G checked_false_rel)
      (lf : list F) (hne : lf <> []%list),
    List.NoDup lf ->
    List.length lf = 2963%nat ->
    (∀ c c', @comp_same_announcement F G checked_false_rel
       (respond c) (respond c')) ->
    leq (prob_of_an_event
          (fun c => @comp_verify F fsub G gone gmul gpow gdec
             checked_false_rel c (respond c))
          (uniform_with_replacement lf hne))
        {| num := 1; denum := 2963%positive |} = true.
  Proof.
    intros respond lf hne hnd hlen hsame.
    pose proof (checked_false_knowledge_error respond lf hne hnd hsame) as hb.
    rewrite hlen in hb.
    exact hb.
  Qed.

  (* ---- the contrast: no such bound without the checker ---- *)

  (* The cheating prover of CheckerNecessity.v, packaged as a strategy:
     fixed randomness, answer whatever challenge arrives. *)
  Definition cheat_respond (rnd : @comp_rand F G unsound_rel) :
    F -> @comp_transcript F G unsound_rel :=
    fun c => @comp_prove F fadd fmul fsub fopp G gone gmul gpow
               unsound_rel cheat_witness rnd c.

  (* It satisfies the very same committed-announcement hypothesis … *)
  Theorem cheat_respond_committed :
    ∀ (rnd : @comp_rand F G unsound_rel) (c c' : F),
    @comp_same_announcement F G unsound_rel
      (cheat_respond rnd c) (cheat_respond rnd c').
  Proof.
    intros rnd c c'.
    eapply comp_prove_same_announcement.
  Qed.

  (* … and is accepted at *every* challenge, on a statement that is
     just as false.  Its success probability is 1, so no 1/|lf| bound
     can hold: the disj_inv hypothesis of dsl_knowledge_error is
     tight. *)
  Theorem cheat_respond_always_accepted :
    ∀ (rnd : @comp_rand F G unsound_rel) (c : F),
    @comp_verify F fsub G gone gmul gpow gdec unsound_rel c
      (cheat_respond rnd c) = true.
  Proof.
    intros rnd c.
    eapply cheat_transcripts_accepted.
  Qed.

End ConcreteBounds.
