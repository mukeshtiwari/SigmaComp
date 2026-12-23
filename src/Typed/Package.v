From Stdlib Require Import Utf8 List.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session.

Import ListNotations.

(*
  What a typed Σ-protocol is: a package of prover, simulator and
  verifier for a fixed statement, together with their laws.

  The challenge type C is a parameter of the package, not a field:
  the binary rules (AND, OR) compose two packages over the same
  challenge type.

  Three moves only, and the statement is baked into the
  package (as it is in Composition.comp_rel): pk_rel is a predicate on
  witnesses, not a relation between statements and witnesses.

  Prover and simulator share the randomness type pk_rand on purpose:
  the OR prover runs the simulator on one branch, so its randomness
  already contains the simulator's.

  The laws:
    pk_complete      honest transcripts are accepted
    pk_sim_accepts   simulated transcripts are accepted
    pk_sound         special soundness: two accepting responses to
                     distinct challenges on one announcement give a
                     witness (existence only; no extractor function)
    pk_shvzk         perfect special honest-verifier zero-knowledge
                     on *transcripts*: for every challenge the real
                     and simulated (announcement, response)
                     distributions are permutations of each other

  Defined: sigma_pkg, pkg_proto (the Session.proto shape of a
  package).

  Proved: accept_pkg_proto — running the shape's verdict on a
  three-move transcript is pk_verify.  No composition rules are
  proved here; those are step 2.
*)

Record sigma_pkg (C : Type) : Type := {
  pk_wit : Type;
  pk_ann : Type;
  pk_resp : Type;
  pk_rand : Type;

  pk_rel : pk_wit -> Prop;
  (* the commitment never sees the challenge *)
  pk_commit : pk_wit -> pk_rand -> pk_ann;
  pk_respond : pk_wit -> pk_rand -> C -> pk_resp;
  pk_sim : pk_rand -> C -> pk_ann * pk_resp;
  pk_verify : pk_ann -> C -> pk_resp -> bool;
  pk_rdist : dist pk_rand;

  pk_complete : ∀ (w : pk_wit) (s : pk_rand) (c : C),
    pk_rel w ->
    pk_verify (pk_commit w s) c (pk_respond w s c) = true;
  pk_sim_accepts : ∀ (s : pk_rand) (c : C),
    pk_verify (fst (pk_sim s c)) c (snd (pk_sim s c)) = true;
  pk_sound : ∀ (a : pk_ann) (c c' : C) (z z' : pk_resp),
    c <> c' ->
    pk_verify a c z = true -> pk_verify a c' z' = true ->
    ∃ w : pk_wit, pk_rel w;
  pk_shvzk : ∀ (w : pk_wit) (c : C),
    pk_rel w ->
    dist_equiv
      (Bind pk_rdist (fun s => Ret (pk_commit w s, pk_respond w s c)))
      (Bind pk_rdist (fun s => Ret (pk_sim s c)))
}.

Arguments pk_wit {C} _.
Arguments pk_ann {C} _.
Arguments pk_resp {C} _.
Arguments pk_rand {C} _.
Arguments pk_rel {C} _ _.
Arguments pk_commit {C} _ _ _.
Arguments pk_respond {C} _ _ _ _.
Arguments pk_sim {C} _ _ _.
Arguments pk_verify {C} _ _ _ _.
Arguments pk_rdist {C} _.
Arguments pk_complete {C} _ _ _ _ _.
Arguments pk_sim_accepts {C} _ _ _.
Arguments pk_sound {C} _ _ _ _ _ _ _ _ _.
Arguments pk_shvzk {C} _ _ _ _.

(* The protocol shape of a package: announcement, coin, response,
   verdict. *)
Definition pkg_proto {C : Type} (lc : list C) (P : sigma_pkg C) :
  proto [P2V; V2P; P2V] :=
  Send (pk_ann P) (fun a =>
  Coin C lc (fun c =>
  Send (pk_resp P) (fun z =>
  Done (pk_verify P a c z)))).

(* T1.1 *)
Lemma accept_pkg_proto :
  ∀ (C : Type) (lc : list C) (P : sigma_pkg C) (a : pk_ann P) (c : C)
    (z : pk_resp P),
  accept (pkg_proto lc P) (existT _ a (existT _ c (existT _ z tt))) =
  pk_verify P a c z.
Proof.
  intros *; reflexivity.
Qed.
