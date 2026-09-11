From Stdlib Require Import Utf8 List Lia QArith micromega.Lqa.
From Probability Require Import Convex Sampling.
From GeneralisedSigma Require Import KnowledgeError TreeExtraction Extractor.

Import ListNotations.

(*
  Lemma 4: challenge sets of different sizes in different rounds.

  Lemma 3 (Extractor.v, and RandomisedExtractor.v for a randomised
  prover) fixes one challenge set C throughout, so one q.  The paper's
  Lemma 4 lets round i draw from its own C_i, writes n_i = |C_i|, and
  states the threshold as

      kappa <= sum_i (k_i - 1) / n_i.                            (30)

  Most of the work was already general.  TreeExtraction.round_bound --
  the chaining step, and the only place the probability actually lives
  -- takes that round's challenge set as an argument and reads its size
  off it, so nothing there assumed a common q.  What did assume it were
  the three definitions carrying the recursion: eps, esucc and kappa.

  Here they are indexed by a list of *rounds*, each a pair (k_i, C_i).
  epsV and esuccV are defined by the recurrence rather than by counting
  challenge vectors, which is what Extractor.eps_cons proves the
  counting definition satisfies; over a single repeated set the two
  agree, and over different sets the recurrence is the definition that
  still makes sense.

  kappaV_le_sum is the paper's Equation 30.  As in the uniform case the
  exact kappa is smaller than that bound: the paper uses the sum, this
  development carries the product.
*)

Section ExtractorRounds.

  Context {St Msg Chal Fin : Type}.
  Context {Cdec : forall x y : Chal, {x = y} + {x <> y}}.

  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.
  Variable strat : list Chal -> Msg.
  Variable fin : list Chal -> Fin.

  (* one round: how many children to collect, and from which set *)
  Definition round : Type := (nat * list Chal)%type.

  Definition wf_round (r : round) : Prop :=
    (1 <= fst r)%nat /\ (fst r <= List.length (snd r))%nat
    /\ List.NoDup (snd r).

  Definition wf_rounds (rs : list round) : Prop :=
    List.Forall wf_round rs.

  (* ---------------- the three recursions, per round ------------- *)

  Fixpoint epsV (rs : list round) (s : St) (h : list Chal) : Q :=
    match rs with
    | []%list => if base s (fin h) then 1 else 0
    | ((k, Ci) :: rs')%list =>
        qsum (List.map
          (fun c => epsV rs' (step s (strat h) c) (h ++ [c])%list) Ci)
        / qn (List.length Ci)
    end.

  Fixpoint esuccV (rs : list round) (s : St) (h : list Chal) : Q :=
    match rs with
    | []%list => if base s (fin h) then 1 else 0
    | ((k, Ci) :: rs')%list =>
        avg_prod Cdec
          (fun c => esuccV rs' (step s (strat h) c) (h ++ [c])%list) Ci k
    end.

  Fixpoint KprodV (rs : list round) : nat :=
    match rs with
    | []%list => 1%nat
    | ((k, _) :: rs')%list => (k * KprodV rs')%nat
    end.

  Fixpoint kappaV (rs : list round) : Q :=
    match rs with
    | []%list => 0
    | ((k, Ci) :: rs')%list =>
        kap_at (qn (List.length Ci)) (kappaV rs') k
    end.

  (* ---------------- elementary bounds ---------------- *)

  Lemma qn_zero : qn 0 == 0.
  Proof. unfold qn; cbn; reflexivity. Qed.

  Lemma qn_gt0 : ∀ n : nat, (0 < n)%nat -> 0 < qn n.
  Proof.
    intros n h.
    assert (h1 : qn 1 <= qn n) by (eapply qn_le; lia).
    setoid_rewrite qn_one in h1; lra.
  Qed.

  Lemma qsum_map_nonneg :
    ∀ (l : list Chal) (w : Chal -> Q),
    (∀ c : Chal, 0 <= w c) -> 0 <= qsum (List.map w l).
  Proof.
    induction l as [| c l ih]; intros w hw;
    cbn [List.map qsum]; [lra |].
    pose proof (ih w hw); pose proof (hw c); lra.
  Qed.

  Lemma qsum_map_le :
    ∀ (l : list Chal) (w : Chal -> Q),
    (∀ c : Chal, w c <= 1) ->
    qsum (List.map w l) <= qn (List.length l).
  Proof.
    induction l as [| c l ih]; intros w hw;
    cbn [List.map qsum List.length].
    + setoid_rewrite qn_zero; lra.
    +
      setoid_rewrite qn_succ.
      pose proof (ih w hw); pose proof (hw c); lra.
  Qed.

  Lemma epsV_bounds :
    ∀ (rs : list round) (s : St) (h : list Chal),
    wf_rounds rs -> 0 <= epsV rs s h /\ epsV rs s h <= 1.
  Proof.
    induction rs as [| (k, Ci) rs ih]; intros s h hrs; cbn [epsV].
    + destruct (base s (fin h)); lra.
    +
      destruct (List.Forall_inv hrs) as (h1 & h2 & h3);
      cbn [fst snd] in h1, h2, h3.
      pose proof (List.Forall_inv_tail hrs) as hrs'.
      assert (hq : 0 < qn (List.length Ci)) by (eapply qn_gt0; lia).
      split.
      -
        eapply Qle_shift_div_l; [exact hq | ].
        setoid_rewrite (Qmult_0_l (qn (List.length Ci))).
        eapply qsum_map_nonneg; intro c; eapply (ih _ _ hrs').
      -
        eapply Qle_shift_div_r; [exact hq |].
        setoid_rewrite (Qmult_1_l (qn (List.length Ci))).
        eapply qsum_map_le; intro c; eapply (ih _ _ hrs').
  Qed.

  Lemma kappaV_bounds :
    ∀ (rs : list round),
    wf_rounds rs -> 0 <= kappaV rs /\ kappaV rs <= 1.
  Proof.
    induction rs as [| (k, Ci) rs ih]; intro hrs; cbn [kappaV]; [lra |].
    destruct (List.Forall_inv hrs) as (h1 & h2 & h3);
    cbn [fst snd] in h1, h2, h3.
    pose proof (ih (List.Forall_inv_tail hrs)) as (hk0 & hk1).
    assert (hq : 0 < qn (List.length Ci)) by (eapply qn_gt0; lia).
    assert (hk : 1 <= qn k)
      by (setoid_rewrite <-qn_one; eapply qn_le; lia).
    assert (hkq : qn k <= qn (List.length Ci)) by (eapply qn_le; lia).
    unfold kap_at; split.
    + eapply Qle_shift_div_l; [exact hq | nra].
    + eapply Qle_shift_div_r; [exact hq | nra].
  Qed.

  (* ---------------- what kappaV actually is ---------------- *)

  Fixpoint qprodV (rs : list round) : Q :=
    match rs with
    | []%list => 1
    | ((k, Ci) :: rs')%list =>
        qprodV rs'
        * ((qn (List.length Ci) - qn k + 1) / qn (List.length Ci))
    end.

  (*
    kappa in closed form: one minus the product, per round, of
    (n_i - k_i + 1)/n_i.  This is Equation 27 of the paper with a
    different challenge set in every round.
  *)
  Theorem kappaV_closed :
    ∀ (rs : list round), wf_rounds rs -> 1 - kappaV rs == qprodV rs.
  Proof.
    induction rs as [| (k, Ci) rs ih]; intro hrs;
    cbn [kappaV qprodV]; [lra |].
    destruct (List.Forall_inv hrs) as (h1 & h2 & h3);
    cbn [fst snd] in h1, h2, h3.
    pose proof (List.Forall_inv_tail hrs) as hrs'.
    pose proof (ih hrs') as hih.
    assert (hq : 0 < qn (List.length Ci)) by (eapply qn_gt0; lia).
    unfold kap_at.
    assert (he : 1 - (qn k - 1 + kappaV rs
                      * (qn (List.length Ci) - qn k + 1))
                     / qn (List.length Ci)
                 == (1 - kappaV rs)
                    * ((qn (List.length Ci) - qn k + 1)
                       / qn (List.length Ci)))
      by (field; lra).
    setoid_rewrite he; setoid_rewrite hih; reflexivity.
  Qed.

  (* ---------------- the paper's Equation 30 ---------------- *)

  Fixpoint kap_sum (rs : list round) : Q :=
    match rs with
    | []%list => 0
    | ((k, Ci) :: rs')%list =>
        (qn k - 1) / qn (List.length Ci) + kap_sum rs'
    end.

  (*
    The exact threshold is at most the paper's sum.  As in the uniform
    case the gap is real: the sum drops the factor (n_i - k_i + 1)/n_i
    that the product keeps.
  *)
  Theorem kappaV_le_sum :
    ∀ (rs : list round), wf_rounds rs -> kappaV rs <= kap_sum rs.
  Proof.
    induction rs as [| (k, Ci) rs ih]; intro hrs;
    cbn [kappaV kap_sum]; [lra |].
    destruct (List.Forall_inv hrs) as (h1 & h2 & h3);
    cbn [fst snd] in h1, h2, h3.
    pose proof (List.Forall_inv_tail hrs) as hrs'.
    pose proof (ih hrs') as hle.
    pose proof (kappaV_bounds rs hrs') as (hk0 & hk1).
    assert (hq : 0 < qn (List.length Ci)) by (eapply qn_gt0; lia).
    assert (hk : 1 <= qn k)
      by (setoid_rewrite <-qn_one; eapply qn_le; lia).
    assert (hkq : qn k <= qn (List.length Ci)) by (eapply qn_le; lia).
    unfold kap_at.
    eapply Qle_trans with ((qn k - 1) / qn (List.length Ci) + kappaV rs);
    [| lra].
    assert (he : (qn k - 1) / qn (List.length Ci) + kappaV rs
                 == (qn k - 1 + kappaV rs * qn (List.length Ci))
                    / qn (List.length Ci)) by (field; lra).
    setoid_rewrite he.
    eapply qdiv_mono; [exact hq | nra].
  Qed.

  (* ---------------- Lemma 4 ---------------- *)

  Theorem esucc_lower_rounds :
    ∀ (rs : list round) (s : St) (h : list Chal),
    wf_rounds rs ->
    shift_pow (kappaV rs) (KprodV rs) (epsV rs s h) <= esuccV rs s h.
  Proof.
    induction rs as [| (k, Ci) rs ih]; intros s h hrs.
    +
      cbn [epsV esuccV kappaV KprodV].
      unfold shift_pow; cbn [qpow].
      destruct (base s (fin h)) eqn:hb.
      -
        assert (he : clamp (1 - 0) == 1)
          by (unfold clamp; cbn; reflexivity).
        setoid_rewrite he; lra.
      -
        assert (he : clamp (0 - 0) == 0)
          by (unfold clamp; cbn; reflexivity).
        setoid_rewrite he; lra.
    +
      destruct (List.Forall_inv hrs) as (h1 & h2 & h3);
      cbn [fst snd] in h1, h2, h3.
      pose proof (List.Forall_inv_tail hrs) as hrs'.
      pose proof (kappaV_bounds rs hrs') as (hk0 & hk1).
      cbn [epsV esuccV kappaV KprodV].
      eapply (round_bound Chal Cdec Ci
                (fun c => esuccV rs (step s (strat h) c) (h ++ [c])%list)
                (fun c => epsV rs (step s (strat h) c) (h ++ [c])%list)
                (kappaV rs) k (KprodV rs)
                h3 ltac:(lia) h2
                (fun x => epsV_bounds rs _ _ hrs')
                hk0 hk1).
      intro c; eapply ih; exact hrs'.
  Qed.

  (* the paper's form, above the threshold *)
  Corollary esucc_lower_rounds_pow :
    ∀ (rs : list round) (s : St) (h : list Chal),
    wf_rounds rs ->
    kappaV rs <= epsV rs s h ->
    qpow (epsV rs s h - kappaV rs) (KprodV rs) <= esuccV rs s h.
  Proof.
    intros rs s h hrs hle.
    pose proof (esucc_lower_rounds rs s h hrs) as hb.
    setoid_rewrite (shift_pow_above (kappaV rs) (epsV rs s h)
                      (KprodV rs) hle) in hb.
    exact hb.
  Qed.

End ExtractorRounds.
