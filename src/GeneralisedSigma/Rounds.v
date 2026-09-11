From Stdlib Require Import Utf8 List Lia Arith.

Import ListNotations.

(*
  Multi-round public-coin protocols and (k1,...,kmu)-special soundness.

  The three-move sigma protocols of Compiler/Composition.v are the base
  point of two independent generalisations, as Attema and Cramer put it
  (CRYPTO 2020, Section 2):

    (1) from a colliding *pair* of transcripts to a k-collision, and
    (2) from protocols with one challenge to protocols with mu >= 1.

  This file formalises both axes at once and proves that the existing
  notion sits inside it exactly at mu = 1, k1 = 2
  (special_sound_iff_k_special_sound_2).  So nothing in the current
  development is superseded; it is recovered as an instance.

  The point of doing this before any compressed protocol exists is that
  the compressed pivot of Attema-Cramer is a (2*mu+1)-move argument with
  mu = ceil(log2 n) and ki = 3, so it cannot even be *stated* against a
  three-move transcript type.  See PLAN.md in this directory.
*)

Section Trees.

  (* Msg  : the prover's messages in rounds 1..mu
     Chal : the verifier's challenges
     Fin  : the prover's final message *)
  Context {Msg Chal Fin : Type}.

  (* A (2*mu+1)-move public-coin transcript: mu challenges interleaved
     with mu prover messages, then a final message.  At mu = 1 this is
     (announcement, challenge, response) -- an ordinary sigma
     transcript. *)
  Fixpoint transcript (mu : nat) : Type :=
    match mu with
    | 0 => Fin
    | S m => (Msg * Chal * transcript m)%type
    end.

  (* A (k1,...,kmu)-tree of transcripts; ks lists the arities top-down.
     Vertices carry prover messages, edges carry challenges, and each
     root-to-leaf path is one transcript. *)
  Fixpoint ttree (ks : list nat) : Type :=
    match ks with
    | []%list => Fin
    | (_ :: ks')%list => (Msg * list (Chal * ttree ks'))%type
    end.

  (* Well-formed: every node at depth i has exactly ki children, and
     sibling edges carry pairwise distinct challenges. *)
  Fixpoint wf_tree (ks : list nat) : ttree ks -> Prop :=
    match ks with
    | []%list => fun _ => True
    | (k :: ks')%list => fun t =>
        List.length (snd t) = k
        /\ List.NoDup (List.map fst (snd t))
        /\ List.Forall (fun ct => wf_tree ks' (snd ct)) (snd t)
    end.

  (* Every root-to-leaf path, read off as a transcript. *)
  Fixpoint paths (ks : list nat) :
    ttree ks -> list (transcript (List.length ks)) :=
    match ks with
    | []%list => fun t => [t]
    | (_ :: ks')%list => fun t =>
        List.flat_map
          (fun ct => List.map (fun p => (fst t, fst ct, p)) (paths ks' (snd ct)))
          (snd t)
    end.

End Trees.

Section Collapse.

  Context {Msg Chal Fin : Type}.

  (* mu = 1, k1 = 2: a well-formed (2)-tree is precisely a pair of
     transcripts sharing the first message, at two distinct
     challenges -- the hypothesis of ordinary special soundness. *)
  Theorem two_tree_is_colliding_pair :
    ∀ (t : @ttree Msg Chal Fin [2]%list),
    wf_tree [2]%list t ->
    ∃ (a : Msg) (c c' : Chal) (z z' : Fin),
      c <> c' /\ paths [2]%list t = [(a, c, z); (a, c', z')]%list.
  Proof.
    intros [a l] (hlen & hnd & _).
    cbn in hlen.
    destruct l as [| [c z] [| [c' z'] [| ? ?]]]; cbn in hlen; try lia.
    exists a, c, c', z, z'.
    split.
    +
      cbn in hnd.
      inversion hnd as [| ? ? hnin ?]; subst.
      intro heq; eapply hnin; left; symmetry; exact heq.
    +
      cbn; reflexivity.
  Qed.

  (* Conversely, a colliding pair assembles into a well-formed
     (2)-tree, so the two formulations carry the same information. *)
  Theorem colliding_pair_is_two_tree :
    ∀ (a : Msg) (c c' : Chal) (z z' : Fin),
    c <> c' ->
    let t : @ttree Msg Chal Fin [2]%list := (a, [(c, z); (c', z')]%list) in
    wf_tree [2]%list t /\ paths [2]%list t = [(a, c, z); (a, c', z')]%list.
  Proof.
    intros a c c' z z' hne; cbn.
    split; [split; [reflexivity | split] | reflexivity].
    +
      constructor; [| constructor; [| constructor]].
      ++ intros [h | h]; [eapply hne; symmetry; exact h | destruct h].
      ++ intro h; destruct h.
    +
      constructor; [exact I | constructor; [exact I | constructor]].
  Qed.

End Collapse.

Section Soundness.

  Context {Msg Chal Fin : Type}.

  Definition tree_accepting (ks : list nat)
    (verify : @transcript Msg Chal Fin (List.length ks) -> bool)
    (t : ttree ks) : Prop :=
    List.Forall (fun p => verify p = true) (paths ks t).

  (* (k1,...,kmu)-special soundness: every well-formed, wholly
     accepting tree yields the conclusion R -- in applications,
     "a witness exists". *)
  Definition k_special_sound (ks : list nat)
    (verify : @transcript Msg Chal Fin (List.length ks) -> bool)
    (R : Prop) : Prop :=
    ∀ t : ttree ks, wf_tree ks t -> tree_accepting ks verify t -> R.

  (* The connection to the existing development: ordinary special
     soundness *is* the (2)-instance of this notion, in both
     directions. *)
  Theorem special_sound_iff_k_special_sound_2 :
    ∀ (verify : @transcript Msg Chal Fin 1 -> bool) (R : Prop),
    (∀ (a : Msg) (c c' : Chal) (z z' : Fin),
       c <> c' -> verify (a, c, z) = true -> verify (a, c', z') = true -> R)
    <-> k_special_sound [2]%list verify R.
  Proof.
    intros verify R; split.
    +
      intros hpair t hwf hacc.
      destruct (two_tree_is_colliding_pair t hwf)
        as (a & c & c' & z & z' & hne & hpaths).
      unfold tree_accepting in hacc.
      rewrite hpaths in hacc.
      inversion hacc as [| ? ? h1 hrest]; subst.
      inversion hrest as [| ? ? h2 hnil]; subst.
      eapply hpair; [exact hne | exact h1 | exact h2].
    +
      intros hk a c c' z z' hne h1 h2.
      destruct (colliding_pair_is_two_tree a c c' z z' hne) as (hwf & hpaths).
      eapply hk; [exact hwf |].
      unfold tree_accepting; rewrite hpaths.
      constructor; [exact h1 | constructor; [exact h2 | constructor]].
  Qed.

  (* Counting, generalised from the k = 2 case that gives the 1/|C|
     knowledge error in Compiler/ConcreteSecurity.v: if no k+1 distinct
     challenges are all answerable, then at most k of them are.  This is
     the combinatorial half of the extractor analysis; the probabilistic
     half does not generalise as smoothly (see PLAN.md). *)
  Lemma filter_length_le_k :
    ∀ (A : Type) (e : A -> bool) (l : list A) (k : nat),
    List.NoDup l ->
    (∀ m : list A, List.NoDup m -> List.incl m l ->
       List.Forall (fun x => e x = true) m -> (List.length m <= k)%nat) ->
    (List.length (List.filter e l) <= k)%nat.
  Proof.
    intros A e l k hnd hbound.
    eapply hbound.
    + eapply List.NoDup_filter; exact hnd.
    + intros x hx; eapply (proj1 (List.filter_In _ _ _) hx).
    + eapply List.Forall_forall.
      intros x hx; eapply (proj2 (proj1 (List.filter_In _ _ _) hx)).
  Qed.

End Soundness.
