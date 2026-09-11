From Stdlib Require Import Utf8 List Lia Morphisms
  QArith Qminmax micromega.Lqa ZArith.
From Probability Require Import Convex Sampling.
From GeneralisedSigma Require Import Rounds Folding KnowledgeError
  TreeExtraction.

Import ListNotations.
Open Scope Q_scope.

(*
  Attema-Cramer's Lemma 3, for a deterministic prover.

  KnowledgeError.v bounds a cheating prover's acceptance probability
  below the threshold kappa; TreeExtraction.round_bound handles one
  round of the tree-finding extractor.  This file runs the induction
  over all mu rounds and instantiates it.

  The prover is the deterministic strategy of KnowledgeError.v, so its
  acceptance rate after a history h is a ratio of counts,

      eps ks s h  =  ncount ks s h / q^|ks|,

  and `ncount_cons' -- the fact that the counts add over the challenge
  set -- is exactly the averaging step Lemma 3 needs.  No distribution
  over the prover's randomness appears here; the outer average over
  that randomness is TreeExtraction.extractor_success, by Jensen, and
  composes with this on top.

  `esucc' is the extractor: at a leaf it succeeds exactly when the
  final check passes, and at a node it draws k challenges from C
  without replacement and recurses below each, succeeding when every
  child does.  That is the Tree algorithm of the paper's proof, and
  `avg_prod' is its success probability.

  The result, `esucc_lower', is that

      max(eps ks s h - kappa ks, 0)^K  <=  esucc ks s h,   K = prod_i k_i,

  which is Lemma 3's probability bound.  The paper's other half, that
  the extractor makes at most K calls, is visible in the shape of the
  recursion -- esucc reaches the prover once per leaf of a
  (k_1,...,k_mu)-tree, and there are K of them -- but is not itself
  formalised here, since nothing in this development counts steps.
*)

Section Extractor.

  Context {St Msg Chal Fin : Type}.
  Context {Cdec : forall x y : Chal, {x = y} + {x <> y}}.

  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.
  Variable C : list Chal.
  Hypothesis Cnd : List.NoDup C.
  Hypothesis Cne : (0 < List.length C)%nat.
  Variable strat : list Chal -> Msg.
  Variable fin : list Chal -> Fin.

  #[local] Notation q := (List.length C).
  #[local] Notation ncountI := (ncount step base C strat fin).

  (* ---------------- rationals from counts ---------------- *)

  Lemma qn_pow : ∀ (a b : nat), qn (Nat.pow a b) == qpow (qn a) b.
  Proof.
    intros a b; induction b as [| b ih]; cbn [Nat.pow qpow].
    + reflexivity.
    + setoid_rewrite <-ih; setoid_rewrite qn_mul; reflexivity.
  Qed.

  Lemma qn_list_sum :
    ∀ (l : list nat), qn (List.list_sum l) == qsum (List.map qn l).
  Proof.
    induction l as [| a l ih]; cbn.
    + unfold qn; cbn; reflexivity.
    + setoid_rewrite <-ih; setoid_rewrite qn_add; reflexivity.
  Qed.

  Lemma qsum_div :
    ∀ (A : Type) (f : A -> Q) (d : Q) (l : list A),
    qsum (List.map (fun x => f x / d) l) == qsum (List.map f l) / d.
  Proof.
    intros A f d; induction l as [| a l ih]; cbn.
    + unfold Qdiv; ring.
    + setoid_rewrite ih; unfold Qdiv; ring.
  Qed.

  Lemma qpow_qn_pos : ∀ (n : nat), 0 < qpow (qn q) n.
  Proof.
    intro n; induction n as [| n ih]; cbn [qpow].
    + lra.
    + assert (hq : 0 < qn q) by (unfold qn, Qlt; cbn; lia).
      nra.
  Qed.

  (* ---------------- the prover's acceptance rate ---------------- *)

  Definition eps (ks : list nat) (s : St) (h : list Chal) : Q :=
    qn (ncountI ks s h) / qpow (qn q) (List.length ks).

  Lemma eps_bounds :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    0 <= eps ks s h /\ eps ks s h <= 1.
  Proof.
    intros ks s h; unfold eps.
    pose proof (qpow_qn_pos (List.length ks)) as hd.
    split.
    + eapply Qle_shift_div_l; [exact hd |].
      pose proof (qn_nonneg (ncountI ks s h)); lra.
    +
      eapply Qle_shift_div_r; [exact hd |].
      setoid_rewrite <-(qn_pow q (List.length ks)).
      assert (h1 : (ncountI ks s h <= Nat.pow q (List.length ks))%nat)
        by eapply ncount_le.
      pose proof (qn_le _ _ h1); lra.
  Qed.

  (* the averaging step: counts add over the challenge set *)
  Lemma eps_cons :
    ∀ (k : nat) (ks : list nat) (s : St) (h : list Chal),
    eps (k :: ks)%list s h
    == qsum (List.map
               (fun c => eps ks (step s (strat h) c) (h ++ [c])%list) C)
       / qn q.
  Proof.
    intros k ks s h; unfold eps.
    rewrite (ncount_cons step base C strat fin k ks s h).
    setoid_rewrite qn_list_sum.
    rewrite List.map_map.
    setoid_rewrite (qsum_div Chal
      (fun c => qn (ncountI ks (step s (strat h) c) (h ++ [c])%list))
      (qpow (qn q) (List.length ks)) C).
    cbn [List.length qpow].
    assert (hq : ~ qn q == 0) by (eapply qn_pos; exact Cne).
    assert (hp : ~ qpow (qn q) (List.length ks) == 0)
      by (pose proof (qpow_qn_pos (List.length ks)); lra).
    field; split; assumption.
  Qed.

  (* ---------------- the extractor ---------------- *)

  (* K = prod_i k_i: the number of prover calls, and the exponent *)
  Fixpoint Kprod (ks : list nat) : nat :=
    match ks with
    | []%list => 1%nat
    | (k :: ks')%list => (k * Kprod ks')%nat
    end.

  Fixpoint esucc (ks : list nat) (s : St) (h : list Chal) : Q :=
    match ks with
    | []%list => if base s (fin h) then 1 else 0
    | (k :: ks')%list =>
        avg_prod Cdec
          (fun c => esucc ks' (step s (strat h) c) (h ++ [c])%list) C k
    end.

  Lemma esucc_nonneg :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    List.Forall (fun k => (k <= q)%nat) ks -> 0 <= esucc ks s h.
  Proof.
    induction ks as [| k ks ih]; intros s h hks; cbn [esucc].
    + destruct (base s (fin h)); lra.
    +
      eapply avg_prod_nonneg;
      [intro x; eapply ih; exact (List.Forall_inv_tail hks)
      | exact Cnd | exact (List.Forall_inv hks)].
  Qed.

  (* ---------------- Lemma 3 ---------------- *)

  Theorem esucc_lower :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    shift_pow (kappa (qn q) ks) (Kprod ks) (eps ks s h) <= esucc ks s h.
  Proof.
    induction ks as [| k ks ih]; intros s h hks.
    +
      (* a leaf: the extractor succeeds exactly when the check passes *)
      cbn [esucc kappa Kprod].
      unfold shift_pow, eps; cbn [qpow List.length].
      unfold ncount; cbn [cvectors List.filter runs].
      destruct (base s (fin h)) eqn:hb; cbn [List.length].
      ++
        assert (he : clamp (qn 1 / 1 - 0) == 1)
          by (unfold clamp, qn; cbn; reflexivity).
        setoid_rewrite he; lra.
      ++
        assert (he : clamp (qn 0 / 1 - 0) == 0)
          by (unfold clamp, qn; cbn; reflexivity).
        setoid_rewrite he; lra.
    +
      destruct (List.Forall_inv hks) as (hk1 & hkq).
      pose proof (List.Forall_inv_tail hks) as hks'.
      assert (hqQ : 1 <= qn q)
        by (setoid_rewrite <-qn_one; eapply qn_le; lia).
      assert (hkap : 0 <= kappa (qn q) ks /\ kappa (qn q) ks <= 1).
      {
        eapply kappa_bounds; [exact hqQ |].
        eapply List.Forall_impl; [| exact hks'].
        intros x (h1 & h2); split; [exact h1 | eapply qn_le; exact h2].
      }
      cbn [esucc Kprod].
      setoid_rewrite (eps_cons k ks s h).
      setoid_rewrite (kappa_cons_kap_at (qn q) k ks).
      eapply (round_bound Chal Cdec C
                (fun c => esucc ks (step s (strat h) c) (h ++ [c])%list)
                (fun c => eps ks (step s (strat h) c) (h ++ [c])%list)
                (kappa (qn q) ks) k (Kprod ks)
                Cnd Cne hkq
                (fun x => eps_bounds ks _ _)
                (proj1 hkap) (proj2 hkap)).
      intro c; eapply ih; exact hks'.
  Qed.

  (* Lemma 3 in the form the paper states it: above the threshold, the
     extractor finds a tree with probability at least (eps - kappa)^K.
     The threshold is not a new quantity -- by
     TreeExtraction.kappa_is_knowledge_error it is exactly the bound
     KnowledgeError.multiround_knowledge_error proves. *)
  Corollary esucc_lower_pow :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    kappa (qn q) ks <= eps ks s h ->
    qpow (eps ks s h - kappa (qn q) ks) (Kprod ks) <= esucc ks s h.
  Proof.
    intros ks s h hks hle.
    pose proof (esucc_lower ks s h hks) as hl.
    setoid_rewrite (shift_pow_above (kappa (qn q) ks) (eps ks s h)
                      (Kprod ks) hle) in hl.
    exact hl.
  Qed.

End Extractor.
