From Stdlib Require Import Utf8 List Lia Morphisms
  QArith Qminmax micromega.Lqa ZArith.
From Probability Require Import Convex Sampling.
From GeneralisedSigma Require Import Rounds Folding KnowledgeError.

Import ListNotations.
Open Scope Q_scope.

(*
  Attema-Cramer, Appendix A.2, Lemma 3: the tree-finding extractor.

  KnowledgeError.v proves the *threshold*: a prover from whom no
  accepting (k1,...,kmu)-tree can be extracted is accepted with
  probability at most 1 - prod_i (|C| - k_i + 1)/|C|.  Lemma 3 supplies
  what turns that into a proof of knowledge -- a strict polynomial time
  algorithm that, for a prover accepted with probability eps > kappa,
  *finds* such a tree with probability at least (eps - kappa)^K in at
  most K = prod_i k_i calls.

  Two things are worth saying before the details.

  First, the two kappas are the same number.  The paper's Equation 23,

      kappa = sum_i (k_i - 1) q^{mu-i} prod_{j<i} (q - k_j + 1) / q^mu,

  telescopes to (q^mu - prod_i (q - k_i + 1))/q^mu, which is exactly
  KnowledgeError's bound; `kappa_is_knowledge_error' below proves it.
  So the threshold is not re-derived here, only used.

  Second, Sections A.1 and A.2 are *strict* polynomial time -- Lemma 3
  bounds the work at K calls.  The unbounded rewinding loop belongs to
  the heavy-row analysis of their Theorem 8, which is a separate result
  and not needed for the compressed protocol.  That is why everything
  below is finite arithmetic over Q plus Jensen, with no
  infinite-support distributions and no real analysis.

  What is proved here is the arithmetic spine of the lemma:

    kappa_rec              -- Equation 27, true by definition
    kappa_closed           -- the closed form
    kappa_is_knowledge_error -- Equation 23 is KnowledgeError's bound
    kappa_bounds           -- 0 <= kappa <= 1
    child_bound            -- inequalities (1) and (2) of Equation 25
    tree_step              -- the inductive step: k children give
                              max(eps - kappa, 0)^K at the parent
    extractor_success      -- Equations 28-29, the Jensen step

  The probabilistic facts the paper's proof rests on -- that the
  children's successes multiply, and Equation 26 for sampling without
  replacement -- are hypotheses here, in the same style as
  Folding.fold_tree_sound: the cryptographic content is supplied by the
  caller and the recursion is proved once.  Instantiating them against
  a probabilistic model of P* is the remaining step; see PLAN.md.
*)

Section TreeExtraction.

  (* ---------------- kappa ---------------- *)

  (* Equation 24, written as the recursion of Equation 27 -- so (27)
     holds by definition and does not need proving. *)
  Fixpoint kappa (q : Q) (ks : list nat) : Q :=
    match ks with
    | []%list => 0
    | (k :: ks')%list =>
        (qn k - 1 + kappa q ks' * (q - qn k + 1)) / q
    end.

  Lemma kappa_rec :
    ∀ (q : Q) (k : nat) (ks : list nat),
    kappa q (k :: ks)%list
    == (qn k - 1 + kappa q ks * (q - qn k + 1)) / q.
  Proof. reflexivity. Qed.

  Fixpoint qprod (q : Q) (ks : list nat) : Q :=
    match ks with
    | []%list => 1
    | (k :: ks')%list => (q - qn k + 1) * qprod q ks'
    end.

  Lemma qpow_nz :
    ∀ (q : Q) (n : nat), ~ q == 0 -> ~ qpow q n == 0.
  Proof.
    intros q n hq; induction n as [| n ih]; cbn [qpow].
    + intro hc; lra.
    + intro hc; eapply Qmult_integral in hc; destruct hc; contradiction.
  Qed.

  Lemma kappa_closed :
    ∀ (q : Q) (ks : list nat), ~ q == 0 ->
    kappa q ks == 1 - qprod q ks / qpow q (List.length ks).
  Proof.
    intros q ks hq; induction ks as [| k ks ih]; cbn [kappa qprod qpow
      List.length].
    + field.
    +
      pose proof (qpow_nz q (List.length ks) hq) as hp.
      setoid_rewrite ih.
      field; split; assumption.
  Qed.

  (* Equation 23 is exactly KnowledgeError's bound. *)
  Lemma qprod_kerr :
    ∀ (Chal : Type) (C : list Chal) (ks : list nat),
    List.Forall (fun k => (k <= List.length C)%nat) ks ->
    qprod (qn (List.length C)) ks == qn (kerr C ks).
  Proof.
    intros Chal C ks; induction ks as [| k ks ih]; intro hall; cbn [qprod].
    + reflexivity.
    +
      pose proof (List.Forall_inv hall) as hk.
      rewrite kerr_cons.
      setoid_rewrite (ih (List.Forall_inv_tail hall)).
      setoid_rewrite qn_mul.
      assert (hh : qn (List.length C) - qn k + 1
                   == qn (List.length C - k + 1)).
      {
        setoid_rewrite qn_add.
        setoid_rewrite (qn_sub _ _ hk).
        setoid_rewrite qn_one; reflexivity.
      }
      setoid_rewrite hh; reflexivity.
  Qed.

  Theorem kappa_is_knowledge_error :
    ∀ (Chal : Type) (C : list Chal) (ks : list nat),
    (0 < List.length C)%nat ->
    List.Forall (fun k => (k <= List.length C)%nat) ks ->
    kappa (qn (List.length C)) ks
    == 1 - qn (kerr C ks) / qpow (qn (List.length C)) (List.length ks).
  Proof.
    intros Chal C ks hq hall.
    assert (hqz : ~ qn (List.length C) == 0).
    { unfold qn; intro hc; unfold Qeq in hc; cbn in hc; lia. }
    setoid_rewrite (kappa_closed _ ks hqz).
    setoid_rewrite (qprod_kerr Chal C ks hall); reflexivity.
  Qed.

  Lemma kappa_bounds :
    ∀ (q : Q) (ks : list nat),
    1 <= q ->
    List.Forall (fun k => (1 <= k)%nat /\ qn k <= q) ks ->
    0 <= kappa q ks /\ kappa q ks <= 1.
  Proof.
    intros q ks hq; induction ks as [| k ks ih]; intro hall; cbn [kappa].
    + split; lra.
    +
      destruct (List.Forall_inv hall) as (hk1 & hkq).
      destruct (ih (List.Forall_inv_tail hall)) as (hlo & hhi).
      assert (hk : 1 <= qn k) by (rewrite <-qn_one; eapply qn_le; lia).
      split.
      ++ eapply Qle_shift_div_l; nra.
      ++ eapply Qle_shift_div_r; nra.
  Qed.


  (* ---------------- powers, a little more ---------------- *)

  Lemma qpow_add :
    ∀ (x : Q) (m n : nat), qpow x (m + n)%nat == qpow x m * qpow x n.
  Proof.
    intros x m n; induction m as [| m ih]; cbn [qpow Nat.add].
    + ring.
    + setoid_rewrite ih; ring.
  Qed.

  Lemma qpow_mul :
    ∀ (x : Q) (m n : nat), qpow (qpow x m) n == qpow x (m * n)%nat.
  Proof.
    intros x m n; induction n as [| n ih]; cbn [qpow].
    + rewrite Nat.mul_0_r; reflexivity.
    +
      setoid_rewrite ih.
      rewrite Nat.mul_succ_r, Nat.add_comm.
      setoid_rewrite qpow_add; reflexivity.
  Qed.

  (* ---------------- one level of the tree ---------------- *)

  (* the threshold one round up, i.e. the body of Equation 27 *)
  Definition kap_at (q kapp : Q) (k : nat) : Q :=
    (qn k - 1 + kapp * (q - qn k + 1)) / q.

  Lemma kappa_cons_kap_at :
    ∀ (q : Q) (k : nat) (ks : list nat),
    kappa q (k :: ks)%list == kap_at q (kappa q ks) k.
  Proof. reflexivity. Qed.

  (* l |-> kap_at q kapp l is non-decreasing while kapp <= 1; this is
     what lets inequality (2) of Equation 25 replace l by k *)
  Lemma kap_at_mono :
    ∀ (q kapp : Q) (l k : nat),
    0 < q -> kapp <= 1 -> qn l <= qn k ->
    kap_at q kapp l <= kap_at q kapp k.
  Proof.
    intros q kapp l k hq hk1 hlk; unfold kap_at.
    eapply qdiv_mono; [exact hq | nra].
  Qed.

  (* the algebra of inequalities (1) and (2), with the awkward
     division named away *)
  Lemma child_bound_core :
    ∀ (c A B E epsl kapp : Q),
    1 <= c -> 0 <= A -> B <= A ->
    c * E - kapp == c * A -> c * E <= epsl ->
    B <= epsl - kapp.
  Proof. intros c A B E epsl kapp h1 h2 h3 h4 h5; nra. Qed.

  (*
    Inequalities (1) and (2) of Equation 25.  Given the
    sampling-without-replacement bound of Equation 26 for the l-th
    child, that child's guarantee at threshold kapp is at least the
    parent's guarantee at the raised threshold kap_at q kapp k.
  *)
  Lemma child_bound :
    ∀ (q kapp eps epsl : Q) (l k K' : nat),
    0 < q -> 0 <= kapp -> kapp <= 1 ->
    1 <= qn l -> qn l <= qn k -> qn k <= q ->
    (q / (q - qn l + 1)) * (eps - (qn l - 1) / q) <= epsl ->
    shift_pow (kap_at q kapp k) K' eps <= shift_pow kapp K' epsl.
  Proof.
    intros q kapp eps epsl l k K' hq hk0 hk1 hl1 hlk hkq h26.
    assert (hqz : ~ q == 0) by lra.
    assert (hd : 0 < q - qn l + 1) by lra.
    assert (hdz : ~ (q - qn l + 1) == 0) by lra.
    assert (hc1 : 1 <= q / (q - qn l + 1))
      by (eapply Qle_shift_div_l; lra).
    assert (hAB : eps - kap_at q kapp k <= eps - kap_at q kapp l)
      by (pose proof (kap_at_mono q kapp l k hq hk1 hlk); lra).
    unfold shift_pow.
    eapply qpow_mono; [eapply clamp_nonneg |].
    destruct (Qlt_le_dec (eps - kap_at q kapp l) 0) as [hneg | hpos].
    +
      (* the parent's guarantee is already zero *)
      assert (hz : clamp (eps - kap_at q kapp k) == 0)
        by (unfold clamp; eapply Q.max_r; lra).
      setoid_rewrite hz; eapply clamp_nonneg.
    +
      eapply clamp_mono.
      eapply (child_bound_core (q / (q - qn l + 1))
                (eps - kap_at q kapp l) (eps - kap_at q kapp k)
                (eps - (qn l - 1) / q) epsl kapp
                hc1 hpos hAB); [| exact h26].
      unfold kap_at; field; split; assumption.
  Qed.

  (*
    The inductive step of Equation 25: k children each meeting the
    parent's guarantee multiply to the parent's guarantee raised to k,
    which is K = k * K'.
  *)
  Theorem tree_step :
    ∀ (b : Q) (K' : nat) (P : list Q),
    0 <= b ->
    List.Forall (fun p => qpow b K' <= p) P ->
    qpow b (K' * List.length P)%nat <= qprod_list P.
  Proof.
    intros b K' P hb hall.
    setoid_rewrite <-(qpow_mul b K' (List.length P)).
    eapply qprod_list_lower;
    [eapply qpow_nonneg; exact hb | exact hall].
  Qed.

  (* ---------------- the Jensen step, Equations 28-29 ---------------- *)

  Lemma shift_pow_above :
    ∀ (kap x : Q) (K : nat),
    kap <= x -> shift_pow kap K x == qpow (x - kap) K.
  Proof.
    intros kap x K h; unfold shift_pow, clamp.
    assert (hm : Qmax (x - kap) 0 == x - kap) by (eapply Q.max_l; lra).
    setoid_rewrite hm; reflexivity.
  Qed.

  (*
    Equation 29.  d is the distribution of the prover's first message,
    pairing each message's probability with the conditional success
    rate eps_a; wsum d is E[eps_a], which the law of total probability
    makes equal to eps.  Each branch contributes at least
    shift_pow kap K eps_a, so the extractor's unconditional success is
    at least E[f(eps_a)] >= f(E[eps_a]) = f(eps).
  *)
  Theorem extractor_success :
    ∀ (kap eps succ : Q) (K : nat) (d : list (Q * Q)),
    weights_nonneg d -> wtot d == 1 ->
    wsum d == eps ->
    wsumf (shift_pow kap K) d <= succ ->
    shift_pow kap K eps <= succ.
  Proof.
    intros kap eps succ K d hw h1 hmean hbr.
    pose proof (jensen (shift_pow kap K) (shift_pow_proper kap K)
                  (shift_pow_convex kap K) d hw h1) as hj.
    assert (he : shift_pow kap K (wsum d) == shift_pow kap K eps)
      by (eapply shift_pow_proper; exact hmean).
    setoid_rewrite he in hj.
    lra.
  Qed.

  (* and, above the threshold, that is literally (eps - kappa)^K *)
  Corollary extractor_success_pow :
    ∀ (kap eps succ : Q) (K : nat) (d : list (Q * Q)),
    weights_nonneg d -> wtot d == 1 ->
    wsum d == eps ->
    wsumf (shift_pow kap K) d <= succ ->
    kap <= eps ->
    qpow (eps - kap) K <= succ.
  Proof.
    intros kap eps succ K d hw h1 hmean hbr hle.
    pose proof (extractor_success kap eps succ K d hw h1 hmean hbr) as h.
    setoid_rewrite (shift_pow_above kap eps K hle) in h; exact h.
  Qed.


  (* ---------------- one round, assembled ---------------- *)

  (*
    The chaining step of Attema-Cramer's Equation 25, with the
    probabilistic content now discharged rather than assumed.

    P c is the extractor's success probability below challenge c, and
    w c the prover's acceptance rate there.  Given the induction
    hypothesis one round down -- P c is at least the guarantee at
    threshold kap and exponent K' -- one round up the extractor
    succeeds with at least the guarantee at the raised threshold
    kap_at q kap k and exponent k * K'.

    The route is: monotonicity of the draw in its integrand, then
    avg_prod_pow to pull the exponent K' outside the draw (uniform
    Jensen for t |-> t^K'), then avg_prod_lower_shift for the draw
    itself.  Carrying the threshold shift inside that last step is what
    yields kap_at rather than the cruder kap + (k-1)/q.
  *)
  Theorem round_bound :
    ∀ (A : Type) (Adec : ∀ x y : A, {x = y} + {x <> y})
      (C : list A) (P w : A -> Q) (kap : Q) (k K' : nat),
    List.NoDup C -> (0 < List.length C)%nat -> (k <= List.length C)%nat ->
    (∀ x : A, 0 <= w x /\ w x <= 1) ->
    0 <= kap -> kap <= 1 ->
    (∀ c : A, shift_pow kap K' (w c) <= P c) ->
    shift_pow (kap_at (qn (List.length C)) kap k) (k * K')%nat
      (qsum (List.map w C) / qn (List.length C))
    <= avg_prod Adec P C k.
  Proof.
    intros A Adec C P w kap k K' hnd hne hk hw hk0 hk1 hP.
    assert (hqz : ~ qn (List.length C) == 0)
      by (eapply qn_pos; lia).
    (* the threshold, in the two forms *)
    assert (hth : qsum (List.map w C) / qn (List.length C)
                  - kap_at (qn (List.length C)) kap k
                  == shift_thresh w C kap k)
      by (unfold kap_at, shift_thresh; field; exact hqz).
    unfold shift_pow at 1.
    setoid_rewrite hth.
    (* pull the exponent out of the draw *)
    setoid_rewrite <-(qpow_mul (clamp (shift_thresh w C kap k)) k K').
    eapply Qle_trans with
      (qpow (avg_prod Adec (fun c => clamp (w c - kap)) C k) K').
    +
      eapply qpow_mono; [eapply qpow_nonneg, clamp_nonneg |].
      eapply (avg_prod_lower_shift Adec k w C kap hw hk0 hk1 hnd hk).
    +
      eapply Qle_trans with
        (avg_prod Adec (fun c => qpow (clamp (w c - kap)) K') C k).
      ++
        eapply avg_prod_pow;
        [intro x; eapply clamp_nonneg | exact hnd | exact hk].
      ++
        eapply avg_prod_mono;
        [intro x; eapply qpow_nonneg, clamp_nonneg
        | intro x; exact (hP x) | exact hnd | exact hk].
  Qed.

End TreeExtraction.
