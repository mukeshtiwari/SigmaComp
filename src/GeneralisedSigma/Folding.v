From Stdlib Require Import Utf8 List Lia Arith.
From GeneralisedSigma Require Import Rounds.

Import ListNotations.

(*
  Stage 1: relations that evolve across rounds.

  In a compressed protocol the statement changes at every round -- each
  step halves the witness vector and recombines the generators -- so at
  first sight the transcript type must be indexed by a chain of
  relations r0 -> r1 -> ... -> rmu.

  It need not be.  In Attema-Cramer's compression Pi_2 the prover sends
  exactly two group elements per round, whatever the depth (Theorem 2:
  "2*ceil(log2(n+1)) - 2 elements of G"), and extraction consumes three
  transcripts (A, B, c_i, z_i) that share the pair (A, B).  The message
  *types* are therefore constant; only the *statement* shrinks, and the
  verifier recomputes it as it consumes the transcript.

  So the fold belongs in the verification predicate, not in the type,
  and the transcript and tree types of Rounds.v carry over unchanged.
  This file provides that layer:

    step   : how a round folds the statement
    base   : the check at the leaf
    verify_fold          : the resulting verifier, by recursion on mu
    tree_accepting_at    : acceptance stated recursively, statement-indexed
    accepting_at_iff_paths : the two views of acceptance agree
    fold_tree_sound      : the extraction principle -- given leaf
                           extraction and a way to combine k children at
                           distinct challenges, a well-formed accepting
                           tree yields the conclusion at the root

  Note what fold_tree_sound is and is not.  The leaf extractor and the
  k-way combining step are *hypotheses*: it is a recursion scheme, not
  an extractor.  Supplying the combining step is where the
  protocol-specific cryptography lives.  At mu = 1, k = 2 it is
  Composition.comp_special_soundness, which is why
  SigmaInstance.comp_is_two_special_sound is a completely discharged
  instance.  For the compression mechanism it is inversion of a 3x3
  Vandermonde matrix in the three challenges -- exactly why k_i = 3 --
  and that is Compression.round_extract.

  fold_tree_sound_inv is the version the compression mechanism actually
  needs: its invariant is indexed by the arities still to come, so
  "the statement's dimension is 2^(remaining rounds)" is expressible and
  the combining step may assume it.  CompressedProtocol.v discharges it
  to get (3,...,3)-special soundness.
*)

Section Folding.

  Context {St Msg Chal Fin : Type}.

  (* One round folds the statement using the prover's message and the
     verifier's challenge. *)
  Variable step : St -> Msg -> Chal -> St.
  (* The final check, against the fully folded statement. *)
  Variable base : St -> Fin -> bool.

  Fixpoint verify_fold (mu : nat) (s : St) :
    @transcript Msg Chal Fin mu -> bool :=
    match mu with
    | 0 => fun z => base s z
    | S m => fun p =>
        verify_fold m (step s (fst (fst p)) (snd (fst p))) (snd p)
    end.

  (* Acceptance of a whole tree, stated by recursion on the tree and
     carrying the folded statement down.  This is the form the
     extraction proof needs. *)
  Fixpoint tree_accepting_at (ks : list nat) (s : St) :
    @ttree Msg Chal Fin ks -> Prop :=
    match ks with
    | []%list => fun z => base s z = true
    | (_ :: ks')%list => fun t =>
        List.Forall
          (fun ct => tree_accepting_at ks' (step s (fst t) (fst ct)) (snd ct))
          (snd t)
    end.

  (* The recursive view agrees with the path-based view of Rounds.v. *)
  Lemma accepting_at_iff_paths :
    ∀ (ks : list nat) (s : St) (t : @ttree Msg Chal Fin ks),
    tree_accepting_at ks s t
    <-> List.Forall (fun p => verify_fold (List.length ks) s p = true)
                    (paths ks t).
  Proof.
    induction ks as [| k ks' ih]; intros s t; cbn.
    +
      split.
      ++ intro h; constructor; [exact h | constructor].
      ++ intro h; inversion h as [| ? ? h1 ?]; subst; exact h1.
    +
      destruct t as [a l]; cbn.
      split.
      ++
        intro h.
        eapply List.Forall_flat_map.
        eapply List.Forall_impl; [| exact h].
        intros [c sub] hsub; cbn in hsub |- *.
        eapply List.Forall_map.
        eapply List.Forall_impl; [| eapply (proj1 (ih _ _)); exact hsub].
        intros p hp; cbn; exact hp.
      ++
        intro h.
        eapply List.Forall_flat_map in h.
        eapply List.Forall_impl; [| exact h].
        intros [c sub] hsub; cbn in hsub |- *.
        eapply ih.
        eapply List.Forall_map in hsub.
        eapply List.Forall_impl; [| exact hsub].
        intros p hp; cbn in hp; exact hp.
  Qed.

  (*
    The extraction principle.  R is the property to be established at a
    statement -- in applications, "a witness for this statement exists".
    Given
      - leaf extraction, and
      - a way to combine k children at pairwise distinct challenges,
    every well-formed accepting tree yields R at its root.
  *)
  Theorem fold_tree_sound :
    ∀ (R : St -> Prop) (ks : list nat) (s : St) (t : @ttree Msg Chal Fin ks),
    (∀ (s' : St) (z : Fin), base s' z = true -> R s') ->
    (∀ (k : nat) (s' : St) (a : Msg) (cs : list Chal),
       List.In k ks -> List.NoDup cs -> List.length cs = k ->
       (∀ c, List.In c cs -> R (step s' a c)) -> R s') ->
    wf_tree ks t -> tree_accepting_at ks s t -> R s.
  Proof.
    intros R ks; revert R.
    induction ks as [| k ks' ih]; intros R s t hbase hstep hwf hacc.
    +
      cbn in hacc; eapply hbase; exact hacc.
    +
      destruct t as [a l]; cbn in hwf, hacc.
      destruct hwf as (hlen & hnd & hwfc).
      eapply (hstep k s a (List.map fst l)).
      ++ left; reflexivity.
      ++ exact hnd.
      ++ rewrite List.length_map; exact hlen.
      ++
        intros c hc.
        eapply List.in_map_iff in hc.
        destruct hc as ([c' sub] & hceq & hin); cbn in hceq; subst c'.
        eapply (ih R (step s a c) sub).
        +++ exact hbase.
        +++
          intros k'' s'' a'' cs'' hk'' hnd'' hlen'' hall''.
          eapply (hstep k'' s'' a'' cs''); [right; exact hk'' | exact hnd''
                                           | exact hlen'' | exact hall''].
        +++
          rewrite List.Forall_forall in hwfc.
          exact (hwfc _ hin).
        +++
          rewrite List.Forall_forall in hacc.
          exact (hacc _ hin).
  Qed.


  (*
    fold_tree_sound with an invariant.

    The unindexed version above asks the combining step to hold at
    *every* statement, which no real compression protocol satisfies: a
    round is only meaningful when the statement's dimension matches the
    depth still to go.  Here the invariant I is indexed by the arities
    that remain, so "dimension = 2^(remaining rounds)" is expressible,
    and the combining step may assume it.  fold_tree_sound is the
    special case I := fun _ _ => True.
  *)
  Theorem fold_tree_sound_inv :
    ∀ (I : list nat -> St -> Prop) (R : St -> Prop)
      (ks : list nat) (s : St) (t : @ttree Msg Chal Fin ks),
    (∀ (s' : St) (z : Fin), I []%list s' -> base s' z = true -> R s') ->
    (∀ (k : nat) (ks' : list nat) (s' : St) (a : Msg) (c : Chal),
       I (k :: ks')%list s' -> I ks' (step s' a c)) ->
    (∀ (k : nat) (ks' : list nat) (s' : St) (a : Msg) (cs : list Chal),
       I (k :: ks')%list s' -> List.NoDup cs -> List.length cs = k ->
       (∀ c, List.In c cs -> R (step s' a c)) -> R s') ->
    I ks s -> wf_tree ks t -> tree_accepting_at ks s t -> R s.
  Proof.
    intros I R ks; revert I R.
    induction ks as [| k ks' ih]; intros I R s t hbase hpres hstep hI hwf hacc.
    +
      cbn in hacc; eapply hbase; [exact hI | exact hacc].
    +
      destruct t as [a l]; cbn in hwf, hacc.
      destruct hwf as (hlen & hnd & hwfc).
      eapply (hstep k ks' s a (List.map fst l)).
      ++ exact hI.
      ++ exact hnd.
      ++ rewrite List.length_map; exact hlen.
      ++
        intros c hc.
        eapply List.in_map_iff in hc.
        destruct hc as ([c' sub] & hceq & hin); cbn in hceq; subst c'.
        eapply (ih I R (step s a c) sub).
        +++ exact hbase.
        +++ intros k'' ks'' s'' a'' c''; eapply hpres.
        +++ intros k'' ks'' s'' a'' cs''; eapply hstep.
        +++ eapply hpres; exact hI.
        +++
          rewrite List.Forall_forall in hwfc.
          exact (hwfc _ hin).
        +++
          rewrite List.Forall_forall in hacc.
          exact (hacc _ hin).
  Qed.

End Folding.
