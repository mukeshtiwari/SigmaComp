From Stdlib Require Import Utf8 List Bool Permutation.
From Probability Require Import
  Prob Distr.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  Sequential composition of zero-knowledge.

  Run a package P; then run a second package whose *statement*
  depends on P's transcript:

      Q : pk_ann P * C * pk_resp P -> sigma_pkg D.

  Statement dependency is a family of packages, not a field of the
  package (HANDOFF.md, design decision 3).

  Defined: seq_proto, the six-move protocol shape; seq_transcript,
  the type of its runs as a dependent pair; real_tr / sim_tr, the
  honest and simulated three-move transcripts of P.

  Proved:
  - accept_seq_proto: the verdict is the conjunction of the two
    verdicts.
  - seq_shvzk: for fixed challenges c and d, the honest six-move
    transcript distribution equals the distribution obtained by
    running P's simulator and then, on the simulated transcript t,
    the simulator of Q t.  The second witness may depend on the
    first run's randomness, and is only required to be valid for the
    honestly generated first transcripts.

  Not proved here: soundness of the six-move protocol.  It is a
  (2,2)-tree statement whose later message types depend on earlier
  messages; it is RuleRewind.seq_proto_sound, over the dependent
  trees of Tree.v.  seq_shvzk is a statement about
  distributions and does not build a sigma_pkg (a package has three
  moves).
*)
Section RuleSeq.

  Context {C D : Type} (P : sigma_pkg C).
  Context (Q : pk_ann P * C * pk_resp P -> sigma_pkg D).
  (* the two coins' sample spaces *)
  Context (lc : list C) (ld : list D).

  (* P's three moves, then the three moves of Q at P's transcript. *)
  Definition seq_proto : proto [P2V; V2P; P2V; P2V; V2P; P2V] :=
    Send (pk_ann P) (fun a =>
    Coin C lc (fun c =>
    Send (pk_resp P) (fun z =>
    Send (pk_ann (Q (a, c, z))) (fun a' =>
    Coin D ld (fun d =>
    Send (pk_resp (Q (a, c, z))) (fun z' =>
    Done (pk_verify P a c z && pk_verify (Q (a, c, z)) a' d z'))))))).

  (* T2.7 *)
  Lemma accept_seq_proto :
    ∀ (a : pk_ann P) (c : C) (z : pk_resp P)
      (a' : pk_ann (Q (a, c, z))) (d : D)
      (z' : pk_resp (Q (a, c, z))),
    accept seq_proto
      (existT _ a (existT _ c (existT _ z
        (existT _ a' (existT _ d (existT _ z' tt)))))) =
    pk_verify P a c z && pk_verify (Q (a, c, z)) a' d z'.
  Proof.
    intros *; reflexivity.
  Qed.

  (* A run, with the second challenge fixed: P's transcript and the
     (announcement, response) of the package it selects. *)
  Definition seq_transcript : Type :=
    {t : pk_ann P * C * pk_resp P & (pk_ann (Q t) * pk_resp (Q t))%type}.

  Definition real_tr (w : pk_wit P) (s : pk_rand P) (c : C) :
    pk_ann P * C * pk_resp P :=
    (pk_commit P w s, c, pk_respond P w s c).

  Definition sim_tr (s : pk_rand P) (c : C) :
    pk_ann P * C * pk_resp P :=
    (fst (pk_sim P s c), c, snd (pk_sim P s c)).

  (* P's three-move transcripts are simulated by sim_tr. *)
  Lemma real_tr_sim_tr :
    ∀ (w : pk_wit P) (c : C),
    pk_rel P w ->
    Permutation
      (Bind (pk_rdist P) (fun s => Ret (real_tr w s c)))
      (Bind (pk_rdist P) (fun s => Ret (sim_tr s c))).
  Proof.
    intros * ha.
    eapply (bind_cont_perm (pk_rdist P) (pk_rdist P)
      (fun s => (pk_commit P w s, pk_respond P w s c))
      (fun s => pk_sim P s c)
      (fun x => Ret (fst x, c, snd x))).
    eapply pk_shvzk; exact ha.
  Qed.

  (* T2.8 *)
  Theorem seq_shvzk :
    ∀ (w : pk_wit P) (c : C) (d : D)
      (w' : ∀ s : pk_rand P, pk_wit (Q (real_tr w s c))),
    pk_rel P w ->
    (∀ s : pk_rand P, pk_rel (Q (real_tr w s c)) (w' s)) ->
    dist_equiv
      (Bind (pk_rdist P) (fun s =>
       Bind (pk_rdist (Q (real_tr w s c))) (fun s' =>
       Ret (existT _ (real_tr w s c)
         (pk_commit (Q (real_tr w s c)) (w' s) s',
          pk_respond (Q (real_tr w s c)) (w' s) s' d)
         : seq_transcript))))
      (Bind (pk_rdist P) (fun s =>
       Bind (pk_rdist (Q (sim_tr s c))) (fun s' =>
       Ret (existT _ (sim_tr s c) (pk_sim (Q (sim_tr s c)) s' d)
         : seq_transcript)))).
  Proof.
    intros * ha hb.
    unfold dist_equiv.
    (* simulate the second run, for every honest first transcript *)
    eapply Permutation_trans with (l' :=
      Bind (pk_rdist P) (fun s =>
        (fun t => Bind (pk_rdist (Q t)) (fun s' =>
          Ret (existT _ t (pk_sim (Q t) s' d) : seq_transcript)))
        (real_tr w s c))).
    +
      eapply bind_perm_r.
      intros s p hc.
      eapply (bind_cont_perm
        (pk_rdist (Q (real_tr w s c))) (pk_rdist (Q (real_tr w s c)))
        (fun s' => (pk_commit (Q (real_tr w s c)) (w' s) s',
                    pk_respond (Q (real_tr w s c)) (w' s) s' d))
        (fun s' => pk_sim (Q (real_tr w s c)) s' d)
        (fun y => Ret (existT _ (real_tr w s c) y : seq_transcript))).
      eapply pk_shvzk; eapply hb.
    +
      (* the continuation now depends on s only through the first
         transcript: simulate the first run *)
      eapply (bind_cont_perm (pk_rdist P) (pk_rdist P)
        (fun s => real_tr w s c) (fun s => sim_tr s c)
        (fun t => Bind (pk_rdist (Q t)) (fun s' =>
          Ret (existT _ t (pk_sim (Q t) s' d) : seq_transcript)))).
      eapply real_tr_sim_tr; exact ha.
  Qed.

End RuleSeq.
