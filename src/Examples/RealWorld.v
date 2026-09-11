From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar Sha256.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Examples Require Import Prime CompilerIns.
Import Vspace Schnorr Zpfield
  ListNotations VectorNotations.
Import Compiler.Dsl Compiler.Composition.

(*
  Deployed statements, written in the statement language.

  The theorems elsewhere in this development quantify over all
  statements the compiler accepts; this file answers the complementary
  question of whether the statements people actually deploy are among
  them.  Three are encoded here, over the small Schnorr group of
  CompilerIns.v:

  1. Chaum-Pedersen (DLEQ): two equations sharing one secret.  This is
     the decryption-proof primitive of Helios and Belenios and the
     DLEQ proof of Privacy Pass and VOPRF-based protocols.  We do not
     merely show the checkers accept it: cp_denote_correct proves its
     denotation is exactly the textbook statement, so the encoding is
     right rather than only well formed.

  2. Helios ballot validity: an ElGamal ciphertext (alpha, beta) =
     (g^r, y^r * g^m) with m in {0,1}, as a disjunction of two
     two-equation leaves.  The m=1 branch needs a public offset, which
     the equation form carries natively, so no encoding trick is
     required.  helios_ballot_verifies runs the whole pipeline on a
     concrete ciphertext: the compiled protocol accepts at every
     challenge and every choice of prover randomness.

  3. A two-option ballot: an AND of two ORs, which is the shape the
     disjunction-invariant checker constrains.  It is accepted when
     each option carries its own randomness, and *rejected* when the
     two options reuse one randomness (ballot2_reuse_rejected).  That
     is not an artificial limitation: the rejected statement is
     precisely the shape whose unsoundness CheckerNecessity.v refutes,
     so here the checker's condition coincides with a real
     protocol-design requirement.

  A short section at the end records how the statement tree maps onto
  witness vectors, since that is the design point the whole soundness
  argument turns on.

  What does not fit is equally worth recording.  A coefficient is a
  pexpr, which contains no private variables, so no private-private
  product is representable; the language is linear in the secrets by
  construction.  Shuffle and permutation arguments, pairing-based
  credentials, hidden-order (strong-RSA) credentials and
  logarithmic-size range proofs are therefore out of scope.
*)
Section RealWorld.

  #[local] Open Scope string_scope.

  Definition HvecR : Hierarchy.vector_space :=
    @Vspace.pow_vspace 2 p q safe_prime prime_p prime_q.

  (* A single unit-coefficient term folds to base ^ x. *)
  Lemma terms_fold_single :
    ∀ (genv : string -> G) (penv wenv : string -> F) (v base : string),
    @terms_fold F fadd fmul fopp G gone gmul gpow genv penv wenv
      [mkterm (PConst fone) v base]%list = gpow (genv base) (wenv v).
  Proof.
    intros *.
    unfold terms_fold; cbn [List.fold_right].
    unfold term_denote; cbn [peval t_coeff t_var t_base].
    rewrite (@one_is_right_identity p q prime_p prime_q).
    unfold fmul, fone.
    rewrite (@zp_mul_one_left_id q prime_q).
    reflexivity.
  Qed.

  (* ---------------- 1. Chaum-Pedersen (DLEQ) ---------------- *)

  Definition cp_privs : Vector.t string 1 := ["x"].

  Definition cp_eqA : @equation F :=
    @simple_eq F fone "A" [mkterm (PConst fone) "x" "G"]%list.
  Definition cp_eqB : @equation F :=
    @simple_eq F fone "B" [mkterm (PConst fone) "x" "H"]%list.

  Definition cp_stmt : @stmt F := SLeaf [cp_eqA; cp_eqB]%list.

  Example cp_wf : wf_stmt cp_privs cp_stmt = true := eq_refl.
  Example cp_nodup :
    nodupb (Vector.to_list cp_privs) = true := eq_refl.
  Example cp_disj : disj_inv cp_stmt = true := eq_refl.

  (* The encoding means what it should: one x, two bases. *)
  Theorem cp_denote_correct :
    ∀ (genv : string -> G) (penv wenv : string -> F),
    @stmt_denote F fadd fmul fopp G gone gmul gpow genv penv wenv cp_stmt
    <-> ( genv "A" = gpow (genv "G") (wenv "x")
          ∧ genv "B" = gpow (genv "H") (wenv "x") ).
  Proof.
    intros genv penv wenv; cbn; split.
    +
      intro ha.
      inversion ha as [| ? ? hA hrest]; subst.
      inversion hrest as [| ? ? hB hnil]; subst.
      eapply (proj1 (@simple_eq_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        genv penv HvecR _ _ _)) in hA, hB.
      rewrite terms_fold_single in hA, hB.
      split; assumption.
    +
      intros (hA & hB).
      constructor; [| constructor; [| constructor]].
      ++
        eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
          (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
          genv penv HvecR _ _ _)).
        rewrite terms_fold_single; exact hA.
      ++
        eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
          (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
          genv penv HvecR _ _ _)).
        rewrite terms_fold_single; exact hB.
  Qed.

  (* ---------------- 2. Helios ballot validity ---------------- *)

  Definition ballot_privs : Vector.t string 1 := ["r"].

  Definition enc_alpha : @equation F :=
    @simple_eq F fone "alpha" [mkterm (PConst fone) "r" "g"]%list.

  (* m = 0:  beta = y^r *)
  Definition enc_beta_zero : @equation F :=
    @simple_eq F fone "beta" [mkterm (PConst fone) "r" "y"]%list.

  (* m = 1:  y^r * g * beta^-1 = 1, i.e. beta = y^r * g.  The constant
     g is a public offset, carried by eq_off. *)
  Definition enc_beta_one : @equation F :=
    mkeq [mkterm (PConst fone) "r" "y"]%list
         [ (PConst fone, "g") ; (POpp (PConst fone), "beta") ]%list.

  Definition ballot_zero : @stmt F := SLeaf [enc_alpha ; enc_beta_zero]%list.
  Definition ballot_one  : @stmt F := SLeaf [enc_alpha ; enc_beta_one]%list.

  Definition ballot_stmt : @stmt F := SOr ballot_zero ballot_one.

  Example ballot_wf : wf_stmt ballot_privs ballot_stmt = true := eq_refl.
  Example ballot_nodup :
    nodupb (Vector.to_list ballot_privs) = true := eq_refl.
  Example ballot_disj : disj_inv ballot_stmt = true := eq_refl.

  (* ---- a concrete ballot, compiled and run ---- *)

  (* trustee key pair, ballot randomness, and the ciphertext that
     encrypts m = 0 under it *)
  Definition sk : F := mk_field 11.
  Definition pk : G := gpow gen sk.
  Definition rval : F := mk_field 7.
  Definition ct_alpha : G := gpow gen rval.
  Definition ct_beta : G := gpow pk rval.

  Definition genvB : string -> G :=
    fun s =>
      if String.eqb s "g" then gen
      else if String.eqb s "y" then pk
      else if String.eqb s "alpha" then ct_alpha
      else if String.eqb s "beta" then ct_beta
      else gone.

  Definition penvB : string -> F := fun _ => fone.
  Definition wenvB : string -> F := fun _ => rval.

  Definition ballot_rel : @comp_rel G :=
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 1
      ballot_privs genvB penvB ballot_stmt.

  (* the honest prover takes the left branch, since m = 0 *)
  Definition ballot_witness : @comp_witness F G ballot_rel :=
    inl (@compile_witness F 1 ballot_privs wenvB).

  (* Stated against the left branch directly.  Going through `cbn' here
     would force evaluation of the compiled matrices, whose group
     elements carry primality proof terms and do not reduce cheaply;
     conversion handles the COr/inl step lazily instead. *)
  Lemma ballot_zero_holds :
    @comp_rel_holds F G gone gmul gpow
      (@compile F fadd fmul fopp G gone ginv_g gmul gpow 1
         ballot_privs genvB penvB ballot_zero)
      (@compile_witness F 1 ballot_privs wenvB).
  Proof.
    eapply (proj2 (@compile_leaf_correct F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      1 ballot_privs genvB penvB HvecR
      [enc_alpha ; enc_beta_zero]%list wenvB eq_refl eq_refl)).
    constructor; [| constructor; [| constructor]].
    +
      eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        genvB penvB HvecR _ _ _)).
      rewrite terms_fold_single; reflexivity.
    +
      eapply (proj2 (@simple_eq_denote F fzero fone fadd fmul fsub
        (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
        genvB penvB HvecR _ _ _)).
      rewrite terms_fold_single; reflexivity.
  Qed.

  Lemma ballot_rel_holds :
    @comp_rel_holds F G gone gmul gpow ballot_rel ballot_witness.
  Proof. exact ballot_zero_holds. Qed.

  (* The compiled Helios ballot-validity protocol accepts, for every
     challenge and every choice of prover randomness. *)
  Theorem helios_ballot_verifies :
    ∀ (rnd : @comp_rand F G ballot_rel) (c : F),
    @comp_verify F fsub G gone gmul gpow gdec ballot_rel c
      (@comp_prove F fadd fmul fsub fopp G gone gmul gpow
         ballot_rel ballot_witness rnd c) = true.
  Proof.
    intros rnd c.
    eapply (@comp_completeness F fzero fone fadd fmul fsub
      (@Zpfield.zp_div q) fopp (@Zpfield.zp_inv q) G gone ginv_g gmul gpow
      gdec HvecR).
    exact ballot_rel_holds.
  Qed.

  (* ---------------- 3. A two-option ballot ---------------- *)

  Definition ballot2_privs : Vector.t string 2 := ["r1"; "r2"].

  (* one option: its ciphertext encrypts 0 or 1, under randomness r *)
  Definition opt (r a b : string) : @stmt F :=
    SOr (SLeaf [ (@simple_eq F fone a [mkterm (PConst fone) r "g"]%list) ;
                 (@simple_eq F fone b [mkterm (PConst fone) r "y"]%list)
               ]%list)
        (SLeaf [ (@simple_eq F fone a [mkterm (PConst fone) r "g"]%list) ;
                 (mkeq [mkterm (PConst fone) r "y"]%list
                       [ (PConst fone, "g") ; (POpp (PConst fone), b) ]%list)
               ]%list).

  Definition ballot2_stmt : @stmt F :=
    SAnd (opt "r1" "alpha1" "beta1") (opt "r2" "alpha2" "beta2").

  Example ballot2_wf :
    wf_stmt ballot2_privs ballot2_stmt = true := eq_refl.
  Example ballot2_nodup :
    nodupb (Vector.to_list ballot2_privs) = true := eq_refl.
  Example ballot2_disj : disj_inv ballot2_stmt = true := eq_refl.

  (* Reusing one randomness across both options is rejected.  The two
     disjunctions would receive independent witness vectors while
     sharing a variable -- the pattern CheckerNecessity.v shows is
     unsound.  Per-option randomness, which is what the real protocol
     uses, is exactly what makes the checker accept. *)
  Definition ballot2_reuse : @stmt F :=
    SAnd (opt "r1" "alpha1" "beta1") (opt "r1" "alpha2" "beta2").

  Example ballot2_reuse_rejected :
    disj_inv ballot2_reuse = false := eq_refl.

  (* ---------- how the tree maps to witness vectors ----------

     A leaf's equation list is a *conjunction*, and an AND of pure
     leaves does not merely mean the same as a single multi-equation
     leaf -- it compiles to exactly the same relation.  Three cases are
     worth keeping straight, because only the third is dangerous:

       SLeaf [e1; e2]          one matrix  ->  ONE shared witness vector
       SAnd of pure subtrees   merged      ->  ONE shared witness vector
       SAnd with an OR inside  CAnd node   ->  INDEPENDENT witness vectors

     The first two bind a variable occurring in both equations to a
     single value.  The third does not, which is why disj_inv demands
     disjoint variable sets there, and why CheckerNecessity.v can
     refute the compiler that omits the check.

     This is exactly what makes the Chaum-Pedersen encoding above
     correct: A = G^x and B = H^x sit in one leaf, so the shared
     witness vector forces both equations to use the same x -- which is
     the whole content of a DLEQ proof.  Had the two equations landed
     on opposite sides of an OR they would have received independent
     witnesses, and the statement would no longer say that the two
     discrete logarithms are equal. *)

  Lemma leaf_is_conjunction :
    forall (genv : string -> G) (penv wenv : string -> F),
    @stmt_denote F fadd fmul fopp G gone gmul gpow genv penv wenv
      (SLeaf [cp_eqA; cp_eqB]%list)
    <-> ( @eq_denote F fadd fmul fopp G gone gmul gpow genv penv wenv cp_eqA
          /\ @eq_denote F fadd fmul fopp G gone gmul gpow genv penv wenv cp_eqB ).
  Proof.
    intros *; cbn [stmt_denote]; split.
    +
      intro ha.
      inversion ha as [| ? ? h1 hr]; subst.
      inversion hr as [| ? ? h2 hn]; subst.
      split; assumption.
    +
      intros (h1 & h2).
      constructor; [exact h1 | constructor; [exact h2 | constructor]].
  Qed.

  Lemma and_of_leaves_compiles_to_one_leaf :
    forall (genv : string -> G) (penv : string -> F),
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 1 cp_privs genv penv
      (SAnd (SLeaf [cp_eqA]%list) (SLeaf [cp_eqB]%list))
    = @compile F fadd fmul fopp G gone ginv_g gmul gpow 1 cp_privs genv penv
      (SLeaf [cp_eqA; cp_eqB]%list).
  Proof. intros; reflexivity. Qed.

End RealWorld.
