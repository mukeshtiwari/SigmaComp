From Stdlib Require Import Utf8 List Lia Arith.
From GeneralisedSigma Require Import Rounds Folding.

Import ListNotations.

(*
  Fiat-Shamir for multi-round transcripts.

  Nizk.v transforms the three-move protocol by hashing the
  announcement, and `Nizk.ann_to_list' / `ann_to_list_inj' establish
  that flattening the tree-shaped announcement into a list loses
  nothing -- the step the strong Fiat-Shamir argument
  (Bernhard-Pereira-Warinschi, ePrint 2016/771) needs before it can
  treat the hash input as binding.  With mu rounds there is no single
  announcement to hash: the challenge of round i must be bound to
  *everything sent so far*, or a prover can go back and regrind an
  earlier round.

  This file supplies that layer for the (2mu+1)-move setting of
  Rounds.v.  The hash input is a flat list over

      item ::= IMsg m | IChal c | IFin z

  and the prover threads an accumulator: round i hashes
  `pre ++ [IMsg m1; IChal c1; ...; IMsg mi]', where `pre' is whatever
  the caller prefixes -- and, exactly as in Nizk.v, the caller is the
  one responsible for baking the instance into it, since that is what
  makes the transform *strong*.

  The results:

  - `tr_to_list_inj' -- flattening a whole (2mu+1)-move transcript into
    items is injective.  This is the multi-round replacement for
    `Nizk.ann_to_list_inj'.
  - `pre_of_inj' -- flattening only the hashed part is injective on the
    hashed part.  It cannot be injective outright: the final message is
    not hashed, and the statement says precisely that and no more.
  - `fs_verify_prove' -- on an honestly generated proof the
    Fiat-Shamir verifier and the interactive verifier of Folding.v
    return the *same bit*.  So the transform costs nothing in
    completeness and adds nothing to acceptance.
  - `fs_msgs_determine_challenges' -- in any two accepting
    non-interactive proofs from the same prefix, equal messages force
    equal challenges.  This is the property the accumulator exists for:
    a prover cannot search for a favourable challenge without changing
    a message, and changing a message changes every later hash input.

  As in Nizk.v, soundness and zero-knowledge of the non-interactive
  protocol are random-oracle statements and are deliberately not
  axiomatised here; what is proved is what is provable without a ROM.
*)

Section MultiFiatShamir.

  Context {St Msg Chal Fin : Type}.
  Context {Cdec : forall x y : Chal, {x = y} + {x <> y}}.

  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.

  (* the hash-input alphabet *)
  Inductive item : Type :=
  | IMsg : Msg -> item
  | IChal : Chal -> item
  | IFin : Fin -> item.

  (* ---------------- flattening ---------------- *)

  Fixpoint tr_to_list (mu : nat) : @transcript Msg Chal Fin mu -> list item :=
    match mu with
    | 0%nat => fun z => [IFin z]%list
    | S m => fun p =>
        (IMsg (fst (fst p)) :: IChal (snd (fst p)) :: tr_to_list m (snd p))%list
    end.

  Lemma tr_to_list_length :
    ∀ (mu : nat) (t : @transcript Msg Chal Fin mu),
    List.length (tr_to_list mu t) = (2 * mu + 1)%nat.
  Proof.
    induction mu as [| mu ih]; intros t; cbn; [reflexivity |].
    rewrite ih; lia.
  Qed.

  (* The multi-round replacement for Nizk.ann_to_list_inj. *)
  Theorem tr_to_list_inj :
    ∀ (mu : nat) (t t' : @transcript Msg Chal Fin mu),
    tr_to_list mu t = tr_to_list mu t' -> t = t'.
  Proof.
    induction mu as [| mu ih]; intros t t' heq; cbn in heq.
    +
      injection heq as heq; exact heq.
    +
      destruct t as ((a & c) & r); destruct t' as ((a' & c') & r');
      cbn in heq |- *.
      injection heq as ha hc hr.
      rewrite (ih r r' hr), ha, hc; reflexivity.
  Qed.

  (* the hashed part: everything except the final message *)
  Fixpoint pre_of (mu : nat) : @transcript Msg Chal Fin mu -> list item :=
    match mu with
    | 0%nat => fun _ => []%list
    | S m => fun p =>
        (IMsg (fst (fst p)) :: IChal (snd (fst p)) :: pre_of m (snd p))%list
    end.

  (* two transcripts agree everywhere the hash can see *)
  Fixpoint tr_same_prefix (mu : nat) :
    @transcript Msg Chal Fin mu -> @transcript Msg Chal Fin mu -> Prop :=
    match mu with
    | 0%nat => fun _ _ => True
    | S m => fun p p' =>
        fst p = fst p' /\ tr_same_prefix m (snd p) (snd p')
    end.

  (* Injective on the hashed part -- and no further, because the final
     message is not hashed. *)
  Theorem pre_of_inj :
    ∀ (mu : nat) (t t' : @transcript Msg Chal Fin mu),
    pre_of mu t = pre_of mu t' -> tr_same_prefix mu t t'.
  Proof.
    induction mu as [| mu ih]; intros t t' heq; cbn in heq |- *;
    [exact I |].
    destruct t as ((a & c) & r); destruct t' as ((a' & c') & r');
    cbn in heq |- *.
    injection heq as ha hc hr.
    split; [rewrite ha, hc; reflexivity | eapply ih; exact hr].
  Qed.

  Fixpoint tr_msgs (mu : nat) : @transcript Msg Chal Fin mu -> list Msg :=
    match mu with
    | 0%nat => fun _ => []%list
    | S m => fun p => (fst (fst p) :: tr_msgs m (snd p))%list
    end.

  Fixpoint tr_last (mu : nat) : @transcript Msg Chal Fin mu -> Fin :=
    match mu with
    | 0%nat => fun z => z
    | S m => fun p => tr_last m (snd p)
    end.

  (* The two flattenings agree where they overlap: what the hash sees
     is the whole transcript minus its final message, which is why
     pre_of_inj can say nothing about that message and tr_to_list_inj
     can. *)
  Lemma tr_to_list_split :
    ∀ (mu : nat) (t : @transcript Msg Chal Fin mu),
    tr_to_list mu t = (pre_of mu t ++ [IFin (tr_last mu t)])%list.
  Proof.
    induction mu as [| mu ih]; intros t; cbn; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  (* ---------------- the transform ---------------- *)

  Variable hash : list item -> Chal.
  (* the prover, as a function of the hash input it has accumulated *)
  Variable strat : list item -> Msg.
  Variable fin : list item -> Fin.

  Fixpoint fs_prove (mu : nat) (s : St) (pre : list item) :
    @transcript Msg Chal Fin mu :=
    match mu with
    | 0%nat => fin pre
    | S m =>
        let a := strat pre in
        let c := hash (pre ++ [IMsg a])%list in
        (a, c, fs_prove m (step s a c) (pre ++ [IMsg a; IChal c])%list)
    end.

  Fixpoint fs_verify (mu : nat) (s : St) (pre : list item) :
    @transcript Msg Chal Fin mu -> bool :=
    match mu with
    | 0%nat => fun z => base s z
    | S m => fun p =>
        if Cdec (snd (fst p)) (hash (pre ++ [IMsg (fst (fst p))])%list)
        then fs_verify m (step s (fst (fst p)) (snd (fst p)))
               (pre ++ [IMsg (fst (fst p)); IChal (snd (fst p))])%list (snd p)
        else false
    end.

  (*
    On an honest proof the Fiat-Shamir verifier returns exactly what
    the interactive verifier of Folding.v would: the recomputed
    challenges are, by construction, the ones in the transcript.
  *)
  Theorem fs_verify_prove :
    ∀ (mu : nat) (s : St) (pre : list item),
    fs_verify mu s pre (fs_prove mu s pre)
    = verify_fold step base mu s (fs_prove mu s pre).
  Proof.
    induction mu as [| mu ih]; intros s pre; cbn; [reflexivity |].
    destruct (Cdec (hash (pre ++ [IMsg (strat pre)])%list)
                   (hash (pre ++ [IMsg (strat pre)])%list)) as [_ | hn];
    [| exfalso; eapply hn; reflexivity].
    eapply ih.
  Qed.

  (* Completeness transfers verbatim. *)
  Corollary fs_completeness :
    ∀ (mu : nat) (s : St) (pre : list item),
    verify_fold step base mu s (fs_prove mu s pre) = true ->
    fs_verify mu s pre (fs_prove mu s pre) = true.
  Proof. intros mu s pre h; rewrite fs_verify_prove; exact h. Qed.

  (*
    The point of the accumulator.  In two accepting proofs built from
    the same prefix, equal messages force equal challenges -- so a
    prover cannot hunt for a favourable challenge at round i without
    altering a message at round i or earlier, and altering it changes
    every hash input from that round on.  Note the statements need not
    be the same: challenge derivation depends only on the prefix.
  *)
  Theorem fs_msgs_determine_challenges :
    ∀ (mu : nat) (s s' : St) (pre : list item)
      (t t' : @transcript Msg Chal Fin mu),
    fs_verify mu s pre t = true ->
    fs_verify mu s' pre t' = true ->
    tr_msgs mu t = tr_msgs mu t' ->
    tr_same_prefix mu t t'.
  Proof.
    induction mu as [| mu ih]; intros s s' pre t t' hv hv' hm; cbn;
    [exact I |].
    destruct t as ((a & c) & r); destruct t' as ((a' & c') & r');
    cbn in hv, hv', hm |- *.
    injection hm as ha hr; subst a'.
    destruct (Cdec c (hash (pre ++ [IMsg a])%list)) as [hc | hc];
    [| discriminate].
    destruct (Cdec c' (hash (pre ++ [IMsg a])%list)) as [hc' | hc'];
    [| discriminate].
    subst c c'.
    split; [reflexivity |].
    eapply (ih (step s a (hash (pre ++ [IMsg a])%list))
               (step s' a (hash (pre ++ [IMsg a])%list))
               (pre ++ [IMsg a; IChal (hash (pre ++ [IMsg a])%list)])%list);
    [exact hv | exact hv' | exact hr].
  Qed.

End MultiFiatShamir.
