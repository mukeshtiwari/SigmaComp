From Stdlib Require Import Utf8 List Lia QArith micromega.Lqa.
From Probability Require Import Convex Sampling.
From GeneralisedSigma Require Import Rounds KnowledgeError
  TreeExtraction Extractor ExtractorRounds.

Import ListNotations.

(*
  What the extractor costs.

  Lemma 3 and Lemma 4 each have two halves.  The probability half --
  the extractor succeeds with probability at least (eps - kappa)^K --
  is proved in Extractor.v and ExtractorRounds.v.  The cost half, "in
  at most K calls to P*", was recorded as not formalised, on the
  grounds that nothing here counts steps.

  That was true but pessimistic about what counting would require.  The
  extractor of Appendix A.2 is not adaptive: it samples a
  (k_1,...,k_mu)-tree and either every leaf accepts or it fails.  One
  complete run of P* produces one root-to-leaf path, so its cost is the
  number of such paths -- and Rounds.paths already computes them.

  So the cost model is one definition and one induction.  calls_eq_K
  gives *exactly* K for a well-formed tree, slightly sharper than the
  paper's "at most": the paper allows an execution to stop early once a
  leaf rejects, and this counts the full tree.

  This does NOT give Theorem 8, and the difference is worth stating.
  Theorem 8's heavy-row extractor rewinds an unbounded number of times
  -- "invoke P* until it finds an accepting transcript", expected time
  1/eps -- so its analysis needs expected values over runs of unbounded
  length.  That is genuinely absent here, and is the same gap as the
  random-oracle work: infinite-support probability.  What this file
  closes is the strict-polynomial-time cost claim of A.2, which is the
  one the rest of the development actually uses.
*)

Section ExtractorCost.

  Context {Msg Chal Fin : Type}.

  (*
    One complete run of the prover yields one transcript, so the number
    of prover calls needed to build a tree is its number of
    root-to-leaf paths.
  *)
  Definition calls (ks : list nat)
    (t : @ttree Msg Chal Fin ks) : nat :=
    List.length (paths ks t).

  Lemma length_flat_map_const :
    ∀ (A B : Type) (f : A -> list B) (l : list A) (m : nat),
    List.Forall (fun x => List.length (f x) = m) l ->
    List.length (List.flat_map f l) = (List.length l * m)%nat.
  Proof.
    intros A B f; induction l as [| x l ih]; intros m h;
    cbn [List.flat_map List.length]; [lia |].
    rewrite List.length_app, (ih m (List.Forall_inv_tail h)).
    pose proof (List.Forall_inv h) as h1; cbv beta in h1.
    rewrite h1; lia.
  Qed.

  (*
    A well-formed (k_1,...,k_mu)-tree costs exactly K = prod_i k_i
    prover calls.
  *)
  Theorem calls_eq_K :
    ∀ (ks : list nat) (t : @ttree Msg Chal Fin ks),
    wf_tree ks t -> calls ks t = Kprod ks.
  Proof.
    unfold calls; induction ks as [| k ks ih]; intros t hwf.
    + cbn [paths Kprod List.length]; reflexivity.
    +
      destruct hwf as (hlen & hnd & hch).
      cbn [paths Kprod].
      rewrite (length_flat_map_const _ _ _ (snd t) (Kprod ks)).
      - rewrite hlen; reflexivity.
      -
        eapply List.Forall_impl; [| exact hch].
        intros ct hct; cbv beta in hct |- *.
        rewrite List.length_map; eapply ih; exact hct.
  Qed.

  (* the paper's phrasing *)
  Corollary calls_le_K :
    ∀ (ks : list nat) (t : @ttree Msg Chal Fin ks),
    wf_tree ks t -> (calls ks t <= Kprod ks)%nat.
  Proof.
    intros ks t hwf; rewrite (calls_eq_K ks t hwf); lia.
  Qed.

  (* the arity list is all the cost depends on: per-round challenge
     sets change the probability, not the number of calls *)
  Lemma KprodV_arities :
    ∀ (rs : list (nat * list Chal)),
    KprodV rs = Kprod (List.map fst rs).
  Proof.
    induction rs as [| (k, Ci) rs ih];
    cbn [KprodV Kprod List.map fst]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  Corollary calls_eq_KV :
    ∀ (rs : list (nat * list Chal))
      (t : @ttree Msg Chal Fin (List.map fst rs)),
    wf_tree (List.map fst rs) t ->
    calls (List.map fst rs) t = KprodV rs.
  Proof.
    intros rs t hwf.
    rewrite (calls_eq_K _ t hwf), KprodV_arities; reflexivity.
  Qed.

End ExtractorCost.

(*
  A concrete check, by computation: a (2,3)-tree has six root-to-leaf
  paths, so six prover runs, and Kprod agrees.
*)
Section CostExample.

  Definition node3 : @ttree nat nat nat [3%nat]%list :=
    (0%nat, [(1%nat, 10%nat); (2%nat, 20%nat); (3%nat, 30%nat)]%list).

  Definition tree23 : @ttree nat nat nat [2%nat; 3%nat]%list :=
    (0%nat, [(1%nat, node3); (2%nat, node3)]%list).

  Lemma nodup12 : List.NoDup [1%nat; 2%nat]%list.
  Proof.
    constructor; [cbn; intuition congruence |].
    constructor; [cbn; intuition congruence |].
    constructor.
  Qed.

  Lemma nodup123 : List.NoDup [1%nat; 2%nat; 3%nat]%list.
  Proof.
    constructor; [cbn; intuition congruence |].
    constructor; [cbn; intuition congruence |].
    constructor; [cbn; intuition congruence |].
    constructor.
  Qed.

  Lemma node3_wf : wf_tree [3%nat]%list node3.
  Proof.
    split; [reflexivity |]; split; [exact nodup123 |].
    repeat constructor.
  Qed.

  Example tree23_wf : wf_tree [2%nat; 3%nat]%list tree23.
  Proof.
    split; [reflexivity |]; split; [exact nodup12 |].
    constructor; [exact node3_wf |].
    constructor; [exact node3_wf |].
    constructor.
  Qed.

  Example tree23_calls : calls [2%nat; 3%nat]%list tree23 = 6%nat.
  Proof. reflexivity. Qed.

  Example tree23_K : Kprod [2%nat; 3%nat]%list = 6%nat.
  Proof. reflexivity. Qed.

  (* and the theorem agrees with both *)
  Example tree23_agrees :
    calls [2%nat; 3%nat]%list tree23 = Kprod [2%nat; 3%nat]%list.
  Proof. eapply calls_eq_K, tree23_wf. Qed.

End CostExample.
