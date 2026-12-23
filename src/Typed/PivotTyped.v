From Stdlib Require Import Utf8 List Lia Arith Bool.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  Rounds Folding KnowledgeError Extractor
  CompressedProtocol Binding Reduction CompressedPivot.
From Typed Require Import
  Session Package Tree Knowledge FoldProto.

Import ListNotations.

(*
  Case study: the compressed pivot Π_c = Π_2 ∘ Π_1 ∘ Π_0 of
  Attema–Cramer, read through the calculus.

  The shape (pivot_proto), for generators gs, auxiliary generator k,
  linear form ls, commitment P and claimed value y, with
  μ = rounds_for (length gs):

      coin c          Π_1's challenge
      send A          the masking message
      coin ch         the masking challenge
      μ rounds        send (A_i, B_i), coin c_i
      send z          the final opening

  Its arity list is 2 :: 2 :: repeat 3 μ.

  Proved:
  - pivot_proto_sound (T5.11, headline): the shape is sound at
    2 :: 2 :: repeat 3 μ, for
        no_relation (gs ++ [k]) -> ∃ z, r1_holds gs P ls y z.
    The two outer levels are by hand; the μ compression rounds come
    through FoldProto.dtree_ttree from
    CompressedProtocol.pi1_special_sound_any_dim, and the outer 2
    is CompressedPivot.pivot_sound.
  - pivot_knowledge_error (T5.12): by Knowledge.proto_knowledge_error,
    a prover for a false statement is accepted on at most
    q^(μ+2) − (q−1)²(q−2)^μ of the q^(μ+2) coin vectors, q = |lf|
    (pivot_kerr is the closed form of the product).
  - pivot_extractor_cost: a well-formed tree has 4 · 3^μ leaves.
  - pivot_accepts, pivot_sim_tr (T5.13): the honest transcript, as a
    run of the shape, is accepted (CompressedPivot.pivot_complete),
    and equals the simulator's for the same randomness
    (CompressedPivot.pivot_zero_knowledge).

  What the bound assumes.  no_relation (gs ++ [k]) is a property of
  the generators, not of the prover: if the generators satisfy a
  non-trivial relation the bound says nothing.  The prover is
  deterministic.  Zero-knowledge is the transcript equality the
  repository already has, not a statement about distributions.
*)
Section PivotTyped.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  (* the coins' sample space *)
  Context (lf : list F).

  (* the R_1 instance *)
  Context (gs : list G) (k : G) (ls : list F) (P : G) (y : F).

  #[local] Notation μ := (rounds_for (length gs)).
  #[local] Notation cstepF := (@cstep F add mul G gop gpow).
  #[local] Notation cbaseF := (@cbase F zero add mul G gid gop gpow Gdec).
  #[local] Notation mstepF := (@mstep F G gop gpow).
  #[local] Notation pad_stateF := (@pad_state F zero G gid).
  #[local] Notation red_stateF := (@red_state F mul G gop gpow).
  #[local] Notation r1_holdsF := (@r1_holds F zero add mul G gid gop gpow).
  #[local] Notation no_relationF := (@no_relation F zero G gid gop gpow).
  #[local] Notation copenF := (@copen F zero add mul G gid gop gpow).
  #[local] Notation ks3 := (repeat 3 μ).

  (* the padded R_2 instance at Π_1's challenge c *)
  Definition pivot_state (c : F) : @cstate F G :=
    pad_stateF (Nat.pow 2 μ) (red_stateF gs k ls P y c).

  Definition pivot_proto :
    uproto F (V2P :: P2V :: V2P :: dirs ks3) :=
    UCoin (fun c =>
    USend G (fun A =>
    UCoin (fun ch =>
    fold_proto cstepF cbaseF ks3 (mstepF (pivot_state c) A ch)))).

  Definition pivot_ks : list nat := 2 :: 2 :: ks3.

  Lemma pivot_coins :
    length pivot_ks = coins (V2P :: P2V :: V2P :: dirs ks3).
  Proof.
    cbn; rewrite coins_dirs; reflexivity.
  Qed.

  (* One Π_1 challenge: a (2 :: repeat 3 μ)-subtree opens the
     reduced statement. *)
  Lemma pivot_inner :
    length ls = length gs ->
    ∀ (c : F)
      (t : dtree (erase lf
        (USend G (fun A => UCoin (fun ch =>
          fold_proto cstepF cbaseF ks3 (mstepF (pivot_state c) A ch)))))
        (2 :: ks3)),
    dwf _ (2 :: ks3) t -> daccept _ (2 :: ks3) t ->
    copenF (red_stateF gs k ls P y c).
  Proof.
    intros hls c (A & l) ha hb.
    cbn in ha, hb.
    destruct ha as (ha & hc & hd).
    destruct l as [|(ch₁ & T₁) [|(ch₂ & T₂) [|? ?]]]; cbn in ha;
    try lia.
    cbn in hc.
    assert (hne : ch₁ <> ch₂).
    inversion hc as [|? ? he hf]; subst.
    intro hg; eapply he; left; symmetry; exact hg.
    destruct (dtree_ttree cstepF cbaseF lf ks3 _ T₁
      (hd _ (or_introl eq_refl)) (hb _ (or_introl eq_refl)))
      as (t₁ & hw₁ & ht₁).
    destruct (dtree_ttree cstepF cbaseF lf ks3 _ T₂
      (hd _ (or_intror (or_introl eq_refl)))
      (hb _ (or_intror (or_introl eq_refl))))
      as (t₂ & hw₂ & ht₂).
    eapply accepting_at_iff_paths in ht₁, ht₂.
    eapply (@pi1_special_sound_any_dim F zero one add mul sub div opp
      inv G gid ginv gop gpow Hvec Gdec (red_stateF gs k ls P y c)
      A ch₁ ch₂ t₁ t₂).
    +
      rewrite red_state_form; exact hls.
    +
      exact hne.
    +
      exact hw₁.
    +
      exact ht₁.
    +
      exact hw₂.
    +
      exact ht₂.
  Qed.

  (* T5.11 *)
  Theorem pivot_proto_sound :
    length ls = length gs ->
    proto_sound (erase lf pivot_proto) pivot_ks
      (no_relationF (gs ++ [k]) -> ∃ z : list F, r1_holdsF gs P ls y z).
  Proof.
    intros hls t ha hb hnr.
    cbn in t, ha, hb.
    destruct ha as (ha & hc & hd).
    destruct t as [|(c₁ & T₁) [|(c₂ & T₂) [|? ?]]]; cbn in ha;
    try lia.
    cbn in hc.
    assert (hne : c₁ <> c₂).
    inversion hc as [|? ? he hf]; subst.
    intro hg; eapply he; left; symmetry; exact hg.
    eapply (@pivot_sound F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Hvec gs k ls P y c₁ c₂ hnr hne).
    +
      exact (pivot_inner hls c₁ T₁
        (hd (existT _ c₁ T₁) (or_introl eq_refl))
        (hb (existT _ c₁ T₁) (or_introl eq_refl))).
    +
      exact (pivot_inner hls c₂ T₂
        (hd (existT _ c₂ T₂) (or_intror (or_introl eq_refl)))
        (hb (existT _ c₂ T₂) (or_intror (or_introl eq_refl)))).
  Qed.

  (* ---------------- knowledge error and cost ---------------- *)

  #[local] Notation q := (length lf).

  Lemma pivot_kerr :
    3 <= q ->
    kerr lf pivot_ks = (q - 1) * ((q - 1) * Nat.pow (q - 2) μ).
  Proof.
    intros ha.
    unfold pivot_ks.
    rewrite !kerr_cons, kerr_repeat.
    replace (q - 2 + 1) with (q - 1) by lia.
    replace (q - 3 + 1) with (q - 2) by lia.
    reflexivity.
  Qed.

  (* T5.12 *)
  Theorem pivot_knowledge_error :
    ∀ (hne : cvectors lf (length pivot_ks) <> []),
    NoDup lf -> 3 <= q -> length ls = length gs ->
    no_relationF (gs ++ [k]) ->
    ¬ (∃ z : list F, r1_holdsF gs P ls y z) ->
    ∀ σ : strategy pivot_proto,
    leq (prob_of_an_event (run pivot_proto σ)
          (uniform_with_replacement
            (cvectors lf (length pivot_ks)) hne))
        {| num := Nat.pow q (length pivot_ks) -
                  (q - 1) * ((q - 1) * Nat.pow (q - 2) μ);
           denum := BinPos.Pos.of_nat (Nat.pow q (length pivot_ks)) |} = true.
  Proof.
    intros * ha hb hc hd he σ.
    rewrite <-(pivot_kerr hb).
    eapply (proto_knowledge_error lf _ pivot_proto pivot_ks _ hne ha
      pivot_coins).
    +
      unfold pivot_ks.
      constructor; [lia |].
      constructor; [lia |].
      eapply Forall_forall; intros j hj.
      eapply repeat_spec in hj; subst j; lia.
    +
      exact (pivot_proto_sound hc).
    +
      intro hf; eapply he, hf, hd.
  Qed.

  Lemma pivot_Kprod : Kprod pivot_ks = 4 * Nat.pow 3 μ.
  Proof.
    unfold pivot_ks; cbn [Kprod].
    assert (ha : ∀ m, Kprod (repeat 3 m) = Nat.pow 3 m).
    induction m as [|m ih]; cbn [repeat Kprod Nat.pow];
    [reflexivity | rewrite ih; reflexivity].
    rewrite ha; lia.
  Qed.

  (* the extractor runs the prover 4 · 3^μ times *)
  Theorem pivot_extractor_cost :
    ∀ t : dtree (erase lf pivot_proto) pivot_ks,
    dwf _ pivot_ks t -> dleaves _ pivot_ks t = 4 * Nat.pow 3 μ.
  Proof.
    intros t ha.
    rewrite <-pivot_Kprod.
    eapply dleaves_eq_K; [exact pivot_coins | exact ha].
  Qed.

  (* ---------------- completeness and zero-knowledge ---------------- *)

  #[local] Notation pi1_proveF :=
    (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pi1_simF :=
    (@pi1_sim F zero add mul G gid ginv gop gpow).
  #[local] Notation pi1_verifyF :=
    (@pi1_verify F zero add mul G gid gop gpow Gdec).
  #[local] Notation pad_scalF := (@pad_scal F zero).
  #[local] Notation mask_respF := (@mask_resp F add mul).

  (* a Π_1 transcript at challenge c, as a run of the shape *)
  Definition pivot_tr (c : F)
    (t : @pi1_transcript F G (length ks3)) :
    transcript (erase lf pivot_proto) :=
    existT _ c (existT _ (fst (fst t)) (existT _ (snd (fst t))
      (fold_tr cstepF cbaseF lf ks3
        (mstepF (pivot_state c) (fst (fst t)) (snd (fst t)))
        (snd t)))).

  Lemma accept_pivot_tr :
    ∀ (c : F) (t : @pi1_transcript F G (length ks3)),
    accept (erase lf pivot_proto) (pivot_tr c t) =
    pi1_verifyF (length ks3) (pivot_state c) t.
  Proof.
    intros c t.
    unfold pivot_tr, pi1_verify; cbn.
    eapply accept_fold_tr.
  Qed.

  (* T5.13 *)
  Theorem pivot_accepts :
    ∀ (z rw : list F) (c ch : F) (cs : list F),
    length ls = length gs -> length z = length gs ->
    length rw = length gs ->
    r1_holdsF gs P ls y z ->
    accept (erase lf pivot_proto)
      (pivot_tr c (pi1_proveF (length ks3) (pivot_state c)
        (pad_scalF (Nat.pow 2 μ) z) (pad_scalF (Nat.pow 2 μ) rw)
        ch cs)) = true.
  Proof.
    intros * ha hb hc hd.
    rewrite accept_pivot_tr.
    rewrite repeat_length.
    eapply (@pivot_complete F zero one add mul sub div opp inv G gid
      ginv gop gpow Gdec Hvec gs k ls P y z rw c ch cs ha hb hc hd).
  Qed.

  (* the honest run is the simulator's, for the same randomness *)
  Theorem pivot_sim_tr :
    ∀ (z rw : list F) (c ch : F) (cs : list F),
    length ls = length gs -> length z = length gs ->
    length rw = length gs ->
    r1_holdsF gs P ls y z ->
    pivot_tr c (pi1_proveF (length ks3) (pivot_state c)
      (pad_scalF (Nat.pow 2 μ) z) (pad_scalF (Nat.pow 2 μ) rw) ch cs) =
    pivot_tr c (pi1_simF (length ks3) (pivot_state c)
      (mask_respF (pad_scalF (Nat.pow 2 μ) z)
        (pad_scalF (Nat.pow 2 μ) rw) ch) ch cs).
  Proof.
    intros * ha hb hc hd.
    f_equal.
    pose proof (le_pow2_rounds_for (length gs)) as hle.
    assert (hf : length (cform (red_stateF gs k ls P y c)) = length gs).
    rewrite red_state_form; exact ha.
    eapply (@pi1_perfect_simulation F zero one add mul sub div opp inv
      G gid ginv gop gpow Hvec).
    +
      unfold pivot_state; cbn [cgens pad_state].
      rewrite pad_gens_length, pad_scal_length; [reflexivity | |];
      cbn [cgens red_state]; lia.
    +
      unfold pivot_state; cbn [cform pad_state].
      rewrite !pad_scal_length; [reflexivity | lia | lia].
    +
      rewrite !pad_scal_length; [reflexivity | lia | lia].
    +
      eapply (@pad_open_fwd F zero one add mul sub div opp inv
        G gid ginv gop gpow Hvec).
      ++
        exact hle.
      ++
        exact hf.
      ++
        exact hb.
      ++
        eapply red_state_open_iff.
        eapply red_complete; exact hd.
  Qed.

End PivotTyped.
