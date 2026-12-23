From Stdlib Require Import Utf8 List Bool String Lia.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Compiler Require Import
  LinearRelation Composition Dsl Nizk.
From Typed Require Import
  Session Package CompTyped RuleAnd RuleOr CompRules Syntax.

Import ListNotations.

(*
  The calculus's packages are the compiler's (T6.12).

  Syntax.spkg builds a statement's package by the rules (pkg_and,
  pkg_or); the compiler builds it as interp (compile s).  A package
  carries proofs, so the two are compared on their data, by

      pkg_ext P Q

  : the four carrier types are equal and, across those equalities,
  the relation (up to ↔), prover, simulator, verifier and randomness
  distribution agree pointwise.

  Proved:
  - pkg_ext_refl, pkg_ext_trans.
  - pkg_and_ext, pkg_or_ext: the two rules respect pkg_ext.
  - and_interp_ext, or_interp_ext: a rule applied to interpreted
    children is the interpreted node (CompRules.interp_and_agree
    and interp_or_agree, restated as pkg_ext).
  - spkg_compile_agree: for every DSL statement s,
        pkg_ext (spkg (of_stmt s)) (interp (compile s)).
    No hypothesis on s: not well-formedness, not disj_inv.
  - spkg_compile_verify: so the two verifiers accept the same
    transcripts, across the type equalities.

  Not proved: pkg_ext is not shown symmetric (it is, but nothing
  here needs it).  Nothing about threshold nodes: the compiler has
  none.
*)

Definition cast {A B : Type} (e : A = B) (x : A) : B :=
  eq_rect A (fun T => T) x B e.

Definition castd {A B : Type} (e : A = B) (d : dist A) : dist B :=
  eq_rect A (fun T => dist T) d B e.

Definition pkg_ext {C : Type} (P Q : sigma_pkg C) : Prop :=
  ∃ (ew : pk_wit P = pk_wit Q) (ea : pk_ann P = pk_ann Q)
    (ez : pk_resp P = pk_resp Q) (er : pk_rand P = pk_rand Q),
    (∀ w, pk_rel P w <-> pk_rel Q (cast ew w)) ∧
    (∀ w s, cast ea (pk_commit P w s) =
      pk_commit Q (cast ew w) (cast er s)) ∧
    (∀ w s c, cast ez (pk_respond P w s c) =
      pk_respond Q (cast ew w) (cast er s) c) ∧
    (∀ s c, cast ea (fst (pk_sim P s c)) =
      fst (pk_sim Q (cast er s) c)) ∧
    (∀ s c, cast ez (snd (pk_sim P s c)) =
      snd (pk_sim Q (cast er s) c)) ∧
    (∀ a c z, pk_verify P a c z =
      pk_verify Q (cast ea a) c (cast ez z)) ∧
    castd er (pk_rdist P) = pk_rdist Q.

Section PkgExt.

  Context {C : Type}.

  Lemma pkg_ext_refl : ∀ P : sigma_pkg C, pkg_ext P P.
  Proof.
    intros P.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    repeat split; intros; assumption.
  Qed.

  Lemma pkg_ext_trans :
    ∀ P Q R : sigma_pkg C, pkg_ext P Q -> pkg_ext Q R -> pkg_ext P R.
  Proof.
    intros P Q R ha hb.
    destruct P, Q, R; unfold pkg_ext in *; cbn in *.
    destruct ha as (ew & ea & ez & er & h1 & h2 & h3 & h4 & h5 & h6 & h7).
    destruct ew, ea, ez, er; cbn in *.
    destruct hb as (ew & ea & ez & er & k1 & k2 & k3 & k4 & k5 & k6 & k7).
    destruct ew, ea, ez, er; cbn in *.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    split; [intros w; specialize (h1 w); specialize (k1 w); tauto |].
    split; [intros; rewrite h2; eapply k2 |].
    split; [intros; rewrite h3; eapply k3 |].
    split; [intros; rewrite h4; eapply k4 |].
    split; [intros; rewrite h5; eapply k5 |].
    split; [intros; rewrite h6; eapply k6 |].
    rewrite h7; exact k7.
  Qed.

  Lemma pkg_and_ext :
    ∀ P P' Q Q' : sigma_pkg C,
    pkg_ext P P' -> pkg_ext Q Q' ->
    pkg_ext (pkg_and P Q) (pkg_and P' Q').
  Proof.
    intros P P' Q Q' ha hb.
    destruct P, P', Q, Q'; unfold pkg_ext in *; cbn in *.
    destruct ha as (ew & ea & ez & er & h1 & h2 & h3 & h4 & h5 & h6 & h7).
    destruct ew, ea, ez, er; cbn in *.
    destruct hb as (ew & ea & ez & er & k1 & k2 & k3 & k4 & k5 & k6 & k7).
    destruct ew, ea, ez, er; cbn in *.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    unfold and_rdist, and_zip; cbn.
    split; [intros w; specialize (h1 (fst w)); specialize (k1 (snd w));
      tauto |].
    split; [intros; rewrite h2, k2; reflexivity |].
    split; [intros; rewrite h3, k3; reflexivity |].
    split; [intros; rewrite h4, k4; reflexivity |].
    split; [intros; rewrite h5, k5; reflexivity |].
    split; [intros; rewrite h6, k6; reflexivity |].
    rewrite h7, k7; reflexivity.
  Qed.

  Context {HC : chal_sub C}.
  Context (lc : list C) (Hlc : lc <> [])
    (Hnd : NoDup lc) (Hall : ∀ x : C, In x lc).

  Lemma pkg_or_ext :
    ∀ P P' Q Q' : sigma_pkg C,
    pkg_ext P P' -> pkg_ext Q Q' ->
    pkg_ext (pkg_or lc Hlc Hnd Hall P Q) (pkg_or lc Hlc Hnd Hall P' Q').
  Proof.
    intros P P' Q Q' ha hb.
    destruct P, P', Q, Q'; unfold pkg_ext in *; cbn in *.
    destruct ha as (ew & ea & ez & er & h1 & h2 & h3 & h4 & h5 & h6 & h7).
    destruct ew, ea, ez, er; cbn in *.
    destruct hb as (ew & ea & ez & er & k1 & k2 & k3 & k4 & k5 & k6 & k7).
    destruct ew, ea, ez, er; cbn in *.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    unfold or_rel, or_commit, or_respond, or_sim, or_verify, or_rdist,
      or_zip; cbn.
    split; [intros [w | w]; [eapply h1 | eapply k1] |].
    split; [intros [w | w] s; [rewrite h2, k4 | rewrite h4, k2];
      reflexivity |].
    split; [intros [w | w] s c; [rewrite h3, k5 | rewrite h5, k3];
      reflexivity |].
    split; [intros; rewrite h4, k4; reflexivity |].
    split; [intros; rewrite h5, k5; reflexivity |].
    split; [intros; rewrite h6, k6; reflexivity |].
    rewrite h7, k7; reflexivity.
  Qed.

End PkgExt.

Section Agree.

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

  #[local] Notation compileC :=
    (@compile F add mul opp G gid ginv gop gpow n privs genv penv).
  #[local] Notation interpC r :=
    (@interp F zero one add mul sub div opp inv Fdec G gid ginv gop
      gpow Gdec Hvec lf Hlfn Hnd Hall r).
  #[local] Notation HCF :=
    (@field_chal_sub F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Hvec).
  #[local] Notation spkgC :=
    (@spkg F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).

  Lemma and_interp_ext :
    ∀ rl rr : @comp_rel G,
    pkg_ext (pkg_and (interpC rl) (interpC rr)) (interpC (CAnd rl rr)).
  Proof.
    intros rl rr.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    split; [intros w; tauto |].
    repeat (split; [intros; reflexivity |]); reflexivity.
  Qed.

  Lemma or_interp_ext :
    ∀ rl rr : @comp_rel G,
    pkg_ext (@pkg_or F HCF lf Hlfn Hnd Hall (interpC rl) (interpC rr))
      (interpC (COr rl rr)).
  Proof.
    intros rl rr.
    exists eq_refl, eq_refl, eq_refl, eq_refl; cbn.
    split; [intros [w | w]; reflexivity |].
    split.
    {
      intros [wl | wr] s; unfold or_commit; cbn; f_equal;
      symmetry; eapply prove_ann_independent.
    }
    split; [intros [w | w] s c; reflexivity |].
    split; [intros s c; reflexivity |].
    split; [intros s c; reflexivity |].
    split; [intros a c z; reflexivity | reflexivity].
  Qed.

  (* T6.12 *)
  Theorem spkg_compile_agree :
    ∀ s : @stmt F, pkg_ext (spkgC (of_stmt s)) (interpC (compileC s)).
  Proof.
    induction s as [eqs | a iha b ihb | a iha b ihb].
    +
      eapply pkg_ext_refl.
    +
      cbn [of_stmt leaves_only compile].
      destruct (leaves_only a) as [la |];
      [destruct (leaves_only b) as [lb |] |].
      ++
        eapply pkg_ext_refl.
      ++
        eapply pkg_ext_trans;
        [eapply pkg_and_ext; eassumption | eapply and_interp_ext].
      ++
        eapply pkg_ext_trans;
        [eapply pkg_and_ext; eassumption | eapply and_interp_ext].
    +
      cbn [of_stmt leaves_only compile].
      eapply pkg_ext_trans;
      [eapply pkg_or_ext; eassumption | eapply or_interp_ext].
  Qed.

  (* the calculus's verifier is the compiler's *)
  Corollary spkg_compile_verify :
    ∀ s : @stmt F,
    ∃ (ea : pk_ann (spkgC (of_stmt s)) = pk_ann (interpC (compileC s)))
      (ez : pk_resp (spkgC (of_stmt s)) =
            pk_resp (interpC (compileC s))),
    ∀ a c z,
      pk_verify (spkgC (of_stmt s)) a c z =
      pk_verify (interpC (compileC s)) (cast ea a) c (cast ez z).
  Proof.
    intros s.
    destruct (spkg_compile_agree s)
      as (ew & ea & ez & er & _ & _ & _ & _ & _ & ha & _).
    exists ea, ez; exact ha.
  Qed.

End Agree.
