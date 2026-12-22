From Stdlib Require Import Utf8 List.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session.

Import ListNotations.

(*
  What a typed Σ-protocol is: a package of prover, simulator and
  verifier for a fixed statement, together with their laws.

  Three moves only in this step, and the statement is baked into the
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

Record sigma_pkg : Type := {
  pk_wit : Type;
  pk_ann : Type;
  pk_chal : Type;
  pk_resp : Type;
  pk_rand : Type;

  pk_rel : pk_wit -> Prop;
  (* the commitment never sees the challenge *)
  pk_commit : pk_wit -> pk_rand -> pk_ann;
  pk_respond : pk_wit -> pk_rand -> pk_chal -> pk_resp;
  pk_sim : pk_rand -> pk_chal -> pk_ann * pk_resp;
  pk_verify : pk_ann -> pk_chal -> pk_resp -> bool;
  pk_rdist : dist pk_rand;

  pk_complete : ∀ (w : pk_wit) (s : pk_rand) (c : pk_chal),
    pk_rel w ->
    pk_verify (pk_commit w s) c (pk_respond w s c) = true;
  pk_sim_accepts : ∀ (s : pk_rand) (c : pk_chal),
    pk_verify (fst (pk_sim s c)) c (snd (pk_sim s c)) = true;
  pk_sound : ∀ (a : pk_ann) (c c' : pk_chal) (z z' : pk_resp),
    c <> c' ->
    pk_verify a c z = true -> pk_verify a c' z' = true ->
    ∃ w : pk_wit, pk_rel w;
  pk_shvzk : ∀ (w : pk_wit) (c : pk_chal),
    pk_rel w ->
    dist_equiv
      (Bind pk_rdist (fun s => Ret (pk_commit w s, pk_respond w s c)))
      (Bind pk_rdist (fun s => Ret (pk_sim s c)))
}.

(* The protocol shape of a package: announcement, coin, response,
   verdict. *)
Definition pkg_proto (P : sigma_pkg) : proto [P2V; V2P; P2V] :=
  Send (pk_ann P) (fun a =>
  Coin (pk_chal P) (fun c =>
  Send (pk_resp P) (fun z =>
  Done (pk_verify P a c z)))).

(* T1.1 *)
Lemma accept_pkg_proto :
  ∀ (P : sigma_pkg) (a : pk_ann P) (c : pk_chal P) (z : pk_resp P),
  accept (pkg_proto P) (existT _ a (existT _ c (existT _ z tt))) =
  pk_verify P a c z.
Proof.
  intros *; reflexivity.
Qed.
