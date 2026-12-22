From Stdlib Require Import Setoid
  setoid_ring.Field Lia Vector Utf8
  Psatz Bool String List.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Utility Require Import
  Util.
From Compiler Require Import
  LinearRelation Composition Dsl TranscriptZK.

(*
  Transcript-level SHVZK at the DSL level.

  compile_protocol_zkp (Dsl.v) compares the real and simulated
  distributions of a compiled statement only after mapping every
  transcript to its accept bit, so it is weaker than SHVZK (see the
  header of TranscriptZK.v).  This file gives the transcript-level
  version, as a corollary of compile_stmt_sound and
  comp_shvzk_transcript.  It lives in its own file so that Dsl.v is
  untouched.

  Proved: compile_protocol_zkp_transcript — for a well-formed
  statement whose denotation holds, there is a witness of the
  compiled relation for which the real and simulated *transcript*
  distributions are dist_equiv.

  Extra hypotheses compared with compile_protocol_zkp: the sample
  list lf must enumerate the field without repetition.

  Not proved: anything about the non-interactive (Fiat-Shamir)
  protocol.
*)
Section DslTranscriptZK.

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

  #[local] Notation comp_witnessC :=
    (@comp_witness F G).
  #[local] Notation comp_real_distributionC :=
    (@comp_real_distribution F add mul sub opp G gid gop gpow).
  #[local] Notation comp_simulator_distributionC :=
    (@comp_simulator_distribution F sub opp G gid gop gpow).
  #[local] Notation stmt_denoteC :=
    (@stmt_denote F add mul opp G gid gop gpow).
  #[local] Notation compileC :=
    (@compile F add mul opp G gid ginv gop gpow).
  #[local] Notation compile_stmt_soundC :=
    (@compile_stmt_sound F zero one add mul sub div opp inv
      G gid ginv gop gpow).

  Context
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  Corollary compile_protocol_zkp_transcript :
    ∀ (n : nat) (privs : Vector.t string n)
      (genv : string -> G) (penv : string -> F)
      (s : @stmt F) (wenv : string -> F) (lf : list F)
      (Hlfn : lf <> List.nil) (c : F),
    List.NoDup lf -> (∀ x : F, List.In x lf) ->
    wf_stmt privs s = true ->
    nodupb (Vector.to_list privs) = true ->
    stmt_denoteC genv penv wenv s ->
    ∃ (w : comp_witnessC (compileC privs genv penv s)),
      dist_equiv
        (comp_real_distributionC lf Hlfn
          (compileC privs genv penv s) w c)
        (comp_simulator_distributionC lf Hlfn
          (compileC privs genv penv s) c).
  Proof.
    intros * ha hb hc hd he.
    destruct (compile_stmt_soundC privs genv penv
      s wenv hc hd he) as (w & hw).
    exists w.
    eapply comp_shvzk_transcript.
    exact ha. exact hb. exact hw.
  Qed.

End DslTranscriptZK.

