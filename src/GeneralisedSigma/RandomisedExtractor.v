From Stdlib Require Import Utf8 List Lia QArith micromega.Lqa.
From Probability Require Import Convex Sampling.
From GeneralisedSigma Require Import KnowledgeError TreeExtraction Extractor.

Import ListNotations.

(*
  Lemma 3 for a randomised prover.

  Extractor.esucc_lower proves the extraction bound

      max(eps - kappa, 0)^K  <=  esucc,     K = prod_i k_i,

  for a *deterministic* prover -- one that, at history h, sends
  strat h and finishes with fin h.  That left the development's
  proof-of-knowledge claim conditional on determinism, which is not
  what Attema-Cramer state.

  A randomised prover is a finite distribution over deterministic
  strategies, and lifting the bound to it needs nothing new: both the
  prover's acceptance rate and the extractor's success rate are
  weighted averages over that distribution, and

    - per strategy, esucc_lower already gives the bound;
    - t |-> max(t - kappa, 0)^K is convex, which is exactly
      TreeExtraction.extractor_success, already proved.

  So the outer Jensen step is the whole content, and it was in place
  before this file existed.  What remains here is the bookkeeping to
  connect the two: weighted sums over strategies, and their projection
  onto the (weight, value) lists Convex.v works with.

  Still not formalised, and still recorded as such: the paper's "at
  most K calls".  It is visible in the shape of esucc, which reaches
  the prover once per leaf of a (k_1,...,k_mu)-tree, but nothing in
  this development counts steps.
*)

Section RandomisedExtractor.

  Context {St Msg Chal Fin : Type}.
  Context {Cdec : forall x y : Chal, {x = y} + {x <> y}}.

  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.
  Variable C : list Chal.
  Hypothesis Cnd : List.NoDup C.
  Hypothesis Cne : (0 < List.length C)%nat.

  #[local] Notation q := (List.length C).

  (* ---------------- randomised provers ---------------- *)

  (* a deterministic strategy: what to send, and how to finish *)
  Definition strategy : Type :=
    ((list Chal -> Msg) * (list Chal -> Fin))%type.

  (* a randomised prover: a finite distribution over strategies *)
  Definition rprover : Type := list (Q * strategy).

  Definition epsP (ks : list nat) (s : St) (h : list Chal)
    (P : strategy) : Q :=
    eps step base C (fst P) (snd P) ks s h.

  Definition esuccP (ks : list nat) (s : St) (h : list Chal)
    (P : strategy) : Q :=
    @esucc St Msg Chal Fin Cdec step base C (fst P) (snd P) ks s h.

  Fixpoint rtot (d : rprover) : Q :=
    match d with
    | []%list => 0
    | ((w, _) :: t)%list => w + rtot t
    end.

  Fixpoint rsum (f : strategy -> Q) (d : rprover) : Q :=
    match d with
    | []%list => 0
    | ((w, P) :: t)%list => w * f P + rsum f t
    end.

  Definition rweights_nonneg (d : rprover) : Prop :=
    List.Forall (fun wp => 0 <= fst wp) d.

  Lemma rsum_mono :
    ∀ (f g : strategy -> Q) (d : rprover),
    rweights_nonneg d -> (∀ P : strategy, f P <= g P) ->
    rsum f d <= rsum g d.
  Proof.
    intros f g; induction d as [| (w, P) t ih]; intros hw hfg;
    cbn [rsum]; [lra |].
    pose proof (List.Forall_inv hw) as h1; cbv beta in h1; cbn in h1.
    pose proof (ih (List.Forall_inv_tail hw) hfg) as h2.
    pose proof (hfg P) as h3; nra.
  Qed.

  (* ---------------- projection onto Convex.v's lists ------------ *)

  Definition dproj (f : strategy -> Q) (d : rprover) : list (Q * Q) :=
    List.map (fun wp => (fst wp, f (snd wp))) d.

  Lemma wtot_dproj :
    ∀ (f : strategy -> Q) (d : rprover), wtot (dproj f d) == rtot d.
  Proof.
    intros f; induction d as [| (w, P) t ih];
    cbn [dproj List.map wtot rtot fst snd]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  Lemma wsum_dproj :
    ∀ (f : strategy -> Q) (d : rprover), wsum (dproj f d) == rsum f d.
  Proof.
    intros f; induction d as [| (w, P) t ih];
    cbn [dproj List.map wsum rsum fst snd]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  Lemma wsumf_dproj :
    ∀ (F : Q -> Q) (f : strategy -> Q) (d : rprover),
    wsumf F (dproj f d) == rsum (fun P => F (f P)) d.
  Proof.
    intros F f; induction d as [| (w, P) t ih];
    cbn [dproj List.map wsumf rsum fst snd]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  Lemma weights_nonneg_dproj :
    ∀ (f : strategy -> Q) (d : rprover),
    rweights_nonneg d -> weights_nonneg (dproj f d).
  Proof.
    intros f; induction d as [| (w, P) t ih]; intro hw;
    cbn [dproj List.map]; [constructor |].
    constructor.
    + pose proof (List.Forall_inv hw) as h1; cbv beta in h1; exact h1.
    + eapply ih, (List.Forall_inv_tail hw).
  Qed.

  (* ---------------- Lemma 3, randomised ---------------- *)

  (*
    The extraction bound for a randomised prover.  Both sides are
    weighted averages over the prover's coins, and the inequality
    survives averaging because the guarantee is convex in the
    acceptance rate.
  *)
  Theorem esucc_lower_rand :
    ∀ (d : rprover) (ks : list nat) (s : St) (h : list Chal),
    rweights_nonneg d -> rtot d == 1 ->
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    shift_pow (kappa (qn q) ks) (Kprod ks) (rsum (epsP ks s h) d)
    <= rsum (esuccP ks s h) d.
  Proof.
    intros d ks s h hw h1 hks.
    eapply (extractor_success _ _ _ _ (dproj (epsP ks s h) d)).
    + eapply weights_nonneg_dproj; exact hw.
    + setoid_rewrite (wtot_dproj (epsP ks s h) d); exact h1.
    + eapply wsum_dproj.
    +
      setoid_rewrite (wsumf_dproj
        (shift_pow (kappa (qn q) ks) (Kprod ks)) (epsP ks s h) d).
      eapply rsum_mono; [exact hw |].
      intro P; unfold epsP, esuccP.
      eapply (esucc_lower step base C Cnd Cne (fst P) (snd P));
      exact hks.
  Qed.

  (* and above the threshold, the paper's (eps - kappa)^K *)
  Corollary esucc_lower_rand_pow :
    ∀ (d : rprover) (ks : list nat) (s : St) (h : list Chal),
    rweights_nonneg d -> rtot d == 1 ->
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    kappa (qn q) ks <= rsum (epsP ks s h) d ->
    qpow (rsum (epsP ks s h) d - kappa (qn q) ks) (Kprod ks)
    <= rsum (esuccP ks s h) d.
  Proof.
    intros d ks s h hw h1 hks hle.
    pose proof (esucc_lower_rand d ks s h hw h1 hks) as hb.
    setoid_rewrite (shift_pow_above (kappa (qn q) ks)
      (rsum (epsP ks s h) d) (Kprod ks) hle) in hb.
    exact hb.
  Qed.

  (*
    A deterministic prover is the point mass, so the old bound is the
    special case -- which is the sanity check that the model is the
    right one.
  *)
  Definition point (P : strategy) : rprover := [(1, P)]%list.

  Lemma point_weights : ∀ P : strategy, rweights_nonneg (point P).
  Proof.
    intro P; unfold point, rweights_nonneg.
    constructor; [cbn [fst]; lra | constructor].
  Qed.

  Lemma point_tot : ∀ P : strategy, rtot (point P) == 1.
  Proof. intro P; cbn [rtot point]; ring. Qed.

  Lemma rsum_point :
    ∀ (f : strategy -> Q) (P : strategy), rsum f (point P) == f P.
  Proof. intros f P; cbn [rsum point]; ring. Qed.

  Corollary esucc_lower_rand_point :
    ∀ (P : strategy) (ks : list nat) (s : St) (h : list Chal),
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    shift_pow (kappa (qn q) ks) (Kprod ks) (epsP ks s h P)
    <= esuccP ks s h P.
  Proof.
    intros P ks s h hks.
    pose proof (esucc_lower_rand (point P) ks s h
      (point_weights P) (point_tot P) hks) as hb.
    setoid_rewrite (rsum_point (epsP ks s h) P) in hb.
    setoid_rewrite (rsum_point (esuccP ks s h) P) in hb.
    exact hb.
  Qed.

End RandomisedExtractor.
