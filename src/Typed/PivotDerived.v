From Stdlib Require Import Utf8 List Lia Arith Bool String Permutation.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  Rounds Folding KnowledgeError Extractor Compression
  CompressedProtocol Binding Reduction CompressedPivot.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package Tree Knowledge FoldProto PivotTyped PkgThresh
  Syntax Calculus PivotTerm.

Import ListNotations.

(*
  The compressed pivot, derived stage by stage (step 7).

  PivotTerm.v makes the pivot a term through Calculus.PPrim: one
  primitive whose soundness is PivotTyped.pivot_proto_sound.  Here
  the same protocol is built from the calculus's own constructors,

      pivot_term' =
        PCoin 2 (c =>                      Π₁'s challenge
        PRed 2 mask (A, ch =>              the masking round
        fold_term μ (mstep (state c) A ch)))

      fold_term 0     s = PFin (cbase s)               the opening
      fold_term (m+1) s = PRed 3 fold (ab, c =>        one fold round
                            fold_term m (cstep s ab c))

  and its judgement is derived by the rules, with one library lemma
  per stage as the rule's premise:

      PFin            CompressedProtocol.cbase_sound
      fold round      CompressedProtocol.cstep_sound      arity 3
      mask            CompressedProtocol.mask_extract     arity 2
      Π₁              CompressedPivot.pivot_sound         arity 2
                      (with pad_open_bwd)

  Proved:
  - pty_fold (T7.11): fold_term m s has type copen s when s has
    dimension 2^m.
  - pty_pivot' (T7.12): pivot_term' has type
    no_relation (gs ++ [k]) -> ∃ z, r1_holds gs P ls y z
    at the arities 2 :: 2 :: repeat 3 μ.  pivot_adequate' is
    Calculus.adequacy at that derivation: soundness, knowledge error
    and extractor cost.  None of Folding.fold_tree_sound_inv,
    pi1_special_sound_any_dim, pivot_proto_sound is used.
  - pivot_knowledge_error', pivot_cost': the same in closed form —
    acceptance probability at most
    (q^(μ+2) − (q−1)²(q−2)^μ) / q^(μ+2) when 3 ≤ q, and 4·3^μ
    leaves — by PivotTyped.pivot_kerr and pivot_Kprod.
  - hon_valid (T7.14): the honest witness — the padded z at the mask,
    then the folded response at every round — is valid, so by
    Calculus.preal_accepts every honest run is accepted
    (pivot_complete').
  - pivot_run_accepted: for an honest witness there is an honest
    run, and it is accepted (Calculus.honest_run_accepted).
  - zk_pivot' (T7.13): pivot_term' is zero-knowledge on honest
    witnesses, by Calculus.zk_coin and the mask rule Calculus.zk_hide:
    the masked response is uniform (PivotTerm.Uv_inj on
    PivotTerm.mask_vec), and the first message and the whole fold
    run are functions of it (mask_msg_determined).  The fold rounds
    are not zero-knowledge and are not claimed to be.
  - pivot_shape (T7.15): after erasure, the shape of pivot_term' and
    PivotTyped.pivot_proto are related by Calculus.peq — the same
    moves and coins, continuations equal pointwise (fold_shape for
    the fold rounds).  Leibniz equality is not claimed; it would
    need function extensionality.

  Not proved:
  - zero-knowledge for witnesses other than the honest one: a
    different valid opening at a fold round gives different
    messages.
  - the stage premises are proofs handed to the rules; nothing is
    decided syntactically.
*)
Section PivotDerived.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  (* the R_1 instance *)
  Context (gs : list G) (k : G) (ls : list F) (P : G) (y : F).
  Context (hls : List.length ls = List.length gs).

  (* Γ *)
  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).
  Context (Hpn : nodupb (Vector.to_list privs) = true).

  #[local] Notation μ := (rounds_for (List.length gs)).
  #[local] Notation N := (Nat.pow 2 μ).
  #[local] Notation ks3 := (repeat 3 μ).
  #[local] Notation cstateF := (@cstate F G).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation cmsgF := (@cmsg F zero add mul G gid gop gpow).
  #[local] Notation crespF := (@cresp F add mul G).
  #[local] Notation cstepF := (@cstep F add mul G gop gpow).
  #[local] Notation cbaseF := (@cbase F zero add mul G gid gop gpow Gdec).
  #[local] Notation copenF := (@copen F zero add mul G gid gop gpow).
  #[local] Notation cdimF := (@cdim F G).
  #[local] Notation mask_msgF := (@mask_msg F zero add mul G gid gop gpow).
  #[local] Notation mask_simF :=
    (@mask_sim_msg F zero add mul G gid ginv gop gpow).
  #[local] Notation mask_respF := (@mask_resp F add mul).
  #[local] Notation mstepF := (@mstep F G gop gpow).
  #[local] Notation pad_scalF := (@pad_scal F zero).
  #[local] Notation red_stateF := (@red_state F mul G gop gpow).
  #[local] Notation r1_holdsF := (@r1_holds F zero add mul G gid gop gpow).
  #[local] Notation no_relationF := (@no_relation F zero G gid gop gpow).
  #[local] Notation stateF c :=
    (@pivot_state F zero mul G gid gop gpow gs k ls P y c).
  #[local] Notation Uv :=
    (repeat_dist_ntimes_vector (uniform_with_replacement lf Hlfn) N).

  #[local] Notation protC :=
    (@prot F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation ptyC :=
    (@pty F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation PFinC :=
    (@PFin F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation PCoinC :=
    (@PCoin F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation PRedC :=
    (@PRed F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation pwitC :=
    (@pwit F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation pvalidC :=
    (@pvalid F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation prealC :=
    (@preal F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation ptransC :=
    (@ptrans F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation zkC :=
    (@zk F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).

  Definition pivot_R' : Prop :=
    no_relationF (gs ++ [k]) -> ∃ z : list F, r1_holdsF gs P ls y z.

  (* z opens the statement s *)
  Definition opens (s : cstateF) (z : list F) : Prop :=
    List.length z = List.length (cgens s) ∧
    gop (gexpF (cgens s) z) (gpow (caux s) (linF (cform s) z)) =
    ctarget s.

  (* ---------------- the stages ---------------- *)

  (* a fold round: the prover sends the two cross terms; there is no
     randomness *)
  Definition fold_stage (s : cstateF) : rstage :=
    {| rs_msg := (G * G)%type;
       rs_wit := list F;
       rs_rand := unit;
       rs_rdist := Ret tt;
       rs_commit := fun z _ => cmsgF s z;
       rs_rel := fun _ => True |}.

  (* the masking round: the prover commits to a uniform mask *)
  Definition mask_stage (s : cstateF) : rstage :=
    {| rs_msg := G;
       rs_wit := list F;
       rs_rand := Vector.t F N;
       rs_rdist := Uv;
       rs_commit := fun _ r => mask_msgF s (Vector.to_list r);
       rs_rel := opens s |}.

  Fixpoint fold_term (m : nat) (s : cstateF) {struct m} :
    protC (dirs (repeat 3 m)) (repeat 3 m) :=
    match m as m0 return protC (dirs (repeat 3 m0)) (repeat 3 m0) with
    | 0 => PFinC (list F) (cbaseF s)
    | S m' =>
        PRedC 3 (fold_stage s)
          (fun ab c => fold_term m' (cstepF s ab c))
    end.

  Definition pivot_inner' (c : F) :
    protC (P2V :: V2P :: dirs ks3) (2 :: ks3) :=
    PRedC 2 (mask_stage (stateF c))
      (fun A ch => fold_term μ (mstepF (stateF c) A ch)).

  Definition pivot_term' :
    protC (V2P :: P2V :: V2P :: dirs ks3) (2 :: 2 :: ks3) :=
    PCoinC 2 pivot_inner'.

  (* ---------------- T7.11, T7.12: typing ---------------- *)

  Lemma fold_warity :
    ∀ m : nat, warity (dirs (repeat 3 m)) (repeat 3 m).
  Proof.
    intros m; split.
    +
      symmetry; eapply coins_dirs.
    +
      eapply Forall_forall; intros j hj.
      eapply repeat_spec in hj; subst j; lia.
  Qed.

  Theorem pty_fold :
    ∀ (m : nat) (Δ : list string) (s : cstateF),
    cdimF (repeat 3 m) s ->
    ptyC _ _ Δ (fold_term m s) (copenF s).
  Proof.
    induction m as [|m ih]; intros Δ s ha.
    +
      cbn [fold_term].
      eapply (pty_sub lf Hlfn Hnd Hall privs genv penv _ _ Δ _
        (∃ z : list F, cbaseF s z = true)).
      eapply pty_fin.
      intros (z & hb).
      eapply cbase_sound; exact hb.
    +
      cbn [fold_term].
      eapply (pty_red lf Hlfn Hnd Hall privs genv penv _ _ Δ 3
        (fold_stage s) _
        (fun ab c => copenF (cstepF s ab c)) (copenF s)).
      ++
        lia.
      ++
        eapply fold_warity.
      ++
        intros ab c; eapply ih.
        eapply (cdim_step 3 (repeat 3 m) s ab c ha).
      ++
        intros ab cs hb hc hx.
        eapply (@cstep_sound F zero one add mul sub div opp inv
          G gid ginv gop gpow Hvec 3 (repeat 3 m) s ab cs ha hb hc hx).
  Qed.

  (* the masking round is 2-special-sound as a reduction *)
  Lemma mask_sound :
    ∀ (s : cstateF) (A : G) (cs : list F),
    List.length (cform s) = List.length (cgens s) ->
    NoDup cs -> List.length cs = 2 ->
    (∀ ch, In ch cs -> copenF (mstepF s A ch)) -> copenF s.
  Proof.
    intros s A cs ha hb hc hx.
    destruct cs as [|c₁ [|c₂ [|? ?]]]; cbn in hc; try lia.
    assert (hne : c₁ <> c₂).
    inversion hb as [|? ? he hf]; subst.
    intro hg; eapply he; left; symmetry; exact hg.
    destruct (hx c₁ (or_introl eq_refl)) as (z₁ & l₁ & e₁).
    destruct (hx c₂ (or_intror (or_introl eq_refl))) as (z₂ & l₂ & e₂).
    unfold mstep in l₁, l₂, e₁, e₂.
    cbn [cgens cform caux ctarget] in l₁, l₂, e₁, e₂.
    destruct (@mask_extract F zero one add mul sub div opp inv
      G gid ginv gop gpow Hvec s z₁ z₂ c₁ c₂ A
      ltac:(lia) ltac:(lia) ltac:(lia) hne e₁ e₂) as (w & hw & he).
    exists w; split; [lia | exact he].
  Qed.

  Lemma state_gens :
    ∀ c : F, List.length (cgens (stateF c)) = N.
  Proof.
    intros c.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    unfold pivot_state; cbn [cgens pad_state].
    rewrite pad_gens_length; [reflexivity |].
    cbn [cgens red_state]; lia.
  Qed.

  Lemma state_form :
    ∀ c : F, List.length (cform (stateF c)) = N.
  Proof.
    intros c.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    unfold pivot_state; cbn [cform pad_state].
    rewrite pad_scal_length; [reflexivity |].
    rewrite red_state_form; lia.
  Qed.

  Lemma inner_warity : warity (P2V :: V2P :: dirs ks3) (2 :: ks3).
  Proof.
    destruct (fold_warity μ) as (ha & hb).
    split; [cbn; rewrite ha; reflexivity | constructor; [lia | exact hb]].
  Qed.

  Lemma pty_inner :
    ∀ (Δ : list string) (c : F),
    ptyC _ _ Δ (pivot_inner' c) (copenF (stateF c)).
  Proof.
    intros Δ c.
    eapply (pty_red lf Hlfn Hnd Hall privs genv penv _ _ Δ 2
      (mask_stage (stateF c)) _
      (fun A ch => copenF (mstepF (stateF c) A ch))
      (copenF (stateF c))).
    +
      lia.
    +
      eapply fold_warity.
    +
      intros A ch; eapply pty_fold.
      split; [eapply Forall_forall; intros j hj;
        eapply repeat_spec in hj; exact hj |].
      rewrite repeat_length.
      unfold mstep; cbn [cgens cform].
      split; [eapply state_gens | eapply state_form].
    +
      intros A cs hb hc hx.
      eapply (mask_sound (stateF c) A cs); try assumption.
      rewrite state_gens, state_form; reflexivity.
  Qed.

  (* T7.12 *)
  Theorem pty_pivot' :
    ∀ Δ : list string, ptyC _ _ Δ pivot_term' pivot_R'.
  Proof.
    intros Δ.
    eapply (pty_coin lf Hlfn Hnd Hall privs genv penv _ _ Δ 2
      pivot_inner' (fun c => copenF (stateF c)) pivot_R').
    +
      lia.
    +
      eapply inner_warity.
    +
      intros c; eapply pty_inner.
    +
      intros cs hb hc hx hnr.
      destruct cs as [|c₁ [|c₂ [|? ?]]]; cbn in hc; try lia.
      assert (hne : c₁ <> c₂).
      inversion hb as [|? ? he hf]; subst.
      intro hg; eapply he; left; symmetry; exact hg.
      pose proof (le_pow2_rounds_for (List.length gs)) as hle.
      assert (ho : ∀ c, In c [c₁; c₂] ->
        copenF (red_stateF gs k ls P y c)).
      {
        intros c hi.
        destruct (hx c hi) as (z & hl & he).
        rewrite state_gens in hl.
        eapply (@pad_open_bwd F zero one add mul sub div opp inv
          G gid ginv gop gpow Hvec N (red_stateF gs k ls P y c) z).
        +
          exact hle.
        +
          rewrite red_state_form; exact hls.
        +
          exact hl.
        +
          exact he.
      }
      eapply (@pivot_sound F zero one add mul sub div opp inv Fdec
        G gid ginv gop gpow Hvec gs k ls P y c₁ c₂ hnr hne).
      eapply ho; left; reflexivity.
      eapply ho; right; left; reflexivity.
  Qed.

  (* soundness, knowledge error and cost of the derived term *)
  Definition pivot_adequate' :=
    adequacy lf Hlfn Hnd Hall privs genv penv Hpn _ _ [] pivot_term'
      pivot_R' (pty_pivot' []).

  (* the bound and the cost in closed form *)
  Theorem pivot_knowledge_error' :
    ∀ (hne : cvectors lf (List.length (2 :: 2 :: ks3)) <> []),
    3 <= List.length lf ->
    no_relationF (gs ++ [k]) ->
    ¬ (∃ z : list F, r1_holdsF gs P ls y z) ->
    ∀ σ : strategy
      (pshape lf Hlfn Hnd Hall privs genv penv pivot_term'),
    leq (prob_of_an_event
          (run (pshape lf Hlfn Hnd Hall privs genv penv pivot_term') σ)
          (uniform_with_replacement
            (cvectors lf (List.length (2 :: 2 :: ks3))) hne))
        {| num := Nat.pow (List.length lf) (List.length (2 :: 2 :: ks3)) -
                  (List.length lf - 1) *
                  ((List.length lf - 1) * Nat.pow (List.length lf - 2) μ);
           denum := BinPos.Pos.of_nat
             (Nat.pow (List.length lf) (List.length (2 :: 2 :: ks3))) |}
      = true.
  Proof.
    intros hne ha hb hc σ.
    rewrite <- (pivot_kerr lf gs ha).
    eapply (pty_knowledge_error lf Hlfn Hnd Hall privs genv penv Hpn
      _ _ [] pivot_term' pivot_R' hne).
    +
      constructor; [lia |].
      constructor; [lia |].
      eapply Forall_forall; intros j hj.
      eapply repeat_spec in hj; subst j; exact ha.
    +
      eapply pty_pivot'.
    +
      intro hx; eapply hc, hx, hb.
  Qed.

  Theorem pivot_cost' :
    ∀ t : dtree
      (erase lf (pshape lf Hlfn Hnd Hall privs genv penv pivot_term'))
      (2 :: 2 :: ks3),
    dwf _ (2 :: 2 :: ks3) t ->
    dleaves _ (2 :: 2 :: ks3) t = 4 * Nat.pow 3 μ.
  Proof.
    intros t ha.
    rewrite <- (pivot_Kprod gs).
    eapply (pty_cost lf Hlfn Hnd Hall privs genv penv
      _ _ [] pivot_term' pivot_R' t (pty_pivot' []) ha).
  Qed.

  (* ---------------- T7.14: the honest witness ---------------- *)

  Fixpoint fold_wit (m : nat) (s : cstateF) (z : list F) (cs : list F)
    {struct m} : pwitC (fold_term m s) cs :=
    match m as m0 return
      ∀ s : cstateF, pwitC (fold_term m0 s) cs with
    | 0 => fun _ => z
    | S m' => fun s =>
        existT (fun w : list F => ∀ r : unit,
            pwitC (fold_term m' (cstepF s (cmsgF s w) (hd zero cs)))
              (tl cs))
          z
          (fun _ => fold_wit m' (cstepF s (cmsgF s z) (hd zero cs))
            (crespF s z (hd zero cs)) (tl cs))
    end s.

  Lemma fold_valid :
    ∀ (m : nat) (s : cstateF) (z : list F) (cs : list F),
    List.length (cgens s) = Nat.pow 2 m ->
    List.length (cform s) = Nat.pow 2 m ->
    opens s z ->
    pvalidC (fold_term m s) cs (fold_wit m s z cs).
  Proof.
    induction m as [|m ih]; intros s z cs hg hl (hz & hQ).
    +
      cbn.
      unfold cbase.
      destruct (Nat.eq_dec (List.length z) (List.length (cgens s)))
        as [_ | hne]; [| exfalso; eapply hne; exact hz].
      destruct (Gdec _ _) as [_ | hne]; [reflexivity |].
      exfalso; eapply hne; exact hQ.
    +
      cbn [fold_term fold_wit pvalid projT1 projT2].
      split; [exact I |].
      intros r.
      cbn [Nat.pow] in hg, hl.
      assert (hh : Nat.div2 (List.length (cgens s)) = Nat.pow 2 m)
        by (rewrite hg; eapply Nat.div2_double).
      eapply ih.
      ++
        unfold cstep; cbn [cgens].
        rewrite hh, Compression.map2_length
          by (rewrite List.length_firstn, List.length_skipn; lia).
        rewrite List.length_firstn; lia.
      ++
        unfold cstep; cbn [cform].
        rewrite hh, Compression.map2_length
          by (rewrite List.length_firstn, List.length_skipn; lia).
        rewrite List.length_firstn; lia.
      ++
        assert (hc : List.length (crespF s z (hd zero cs)) = Nat.pow 2 m)
          by (eapply (cresp_length s z (hd zero cs) (Nat.pow 2 m)); lia).
        split.
        +++
          rewrite hc.
          unfold cstep; cbn [cgens].
          rewrite hh, Compression.map2_length
            by (rewrite List.length_firstn, List.length_skipn; lia).
          rewrite List.length_firstn; lia.
        +++
          eapply (@cround_complete F zero one add mul sub div opp inv
            G gid ginv gop gpow Hvec s z (hd zero cs) (Nat.pow 2 m));
          (lia || exact hQ).
  Qed.

  Definition hon_rel (z : list F) : Prop :=
    List.length z = List.length gs ∧ r1_holdsF gs P ls y z.

  (* the padded witness opens the padded reduced statement *)
  Lemma hon_opens :
    ∀ (c : F) (z : list F),
    hon_rel z -> opens (stateF c) (pad_scalF N z).
  Proof.
    intros c z (hb & hr).
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    split.
    +
      rewrite state_gens, pad_scal_length; [reflexivity | lia].
    +
      eapply (@pad_open_fwd F zero one add mul sub div opp inv
        G gid ginv gop gpow Hvec).
      ++
        exact hle.
      ++
        rewrite red_state_form; exact hls.
      ++
        exact hb.
      ++
        eapply red_state_open_iff.
        eapply red_complete; exact hr.
  Qed.

  (* the honest witness below Π₁'s coin c: the padded z, then the
     folds of the masked response *)
  Definition hon_wit (c : F) (z : list F) (cs : list F) :
    pwitC (pivot_inner' c) cs :=
    existT (fun w : list F => ∀ r : Vector.t F N,
        pwitC
          (fold_term μ (mstepF (stateF c)
            (mask_msgF (stateF c) (Vector.to_list r)) (hd zero cs)))
          (tl cs))
      (pad_scalF N z)
      (fun r => fold_wit μ
        (mstepF (stateF c) (mask_msgF (stateF c) (Vector.to_list r))
          (hd zero cs))
        (mask_respF (pad_scalF N z) (Vector.to_list r) (hd zero cs))
        (tl cs)).

  Definition Vhon (c : F) (cs : list F)
    (w : pwitC (pivot_inner' c) cs) : Prop :=
    ∃ z : list F, hon_rel z ∧ w = hon_wit c z cs.

  Lemma hon_valid :
    ∀ (c : F) (cs : list F) (w : pwitC (pivot_inner' c) cs),
    Vhon c cs w -> pvalidC (pivot_inner' c) cs w.
  Proof.
    intros c cs w (z & ha & hb); subst w.
    pose proof (hon_opens c z ha) as (hc & he).
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    assert (hp : List.length (pad_scalF N z) = N)
      by (destruct ha as (ha & _); rewrite pad_scal_length; lia).
    unfold pivot_inner', hon_wit.
    cbn [pvalid projT1 projT2 rs_rel mask_stage].
    split; [split; [exact hc | exact he] |].
    intros r.
    eapply fold_valid.
    +
      unfold mstep; cbn [cgens]; eapply state_gens.
    +
      unfold mstep; cbn [cform]; eapply state_form.
    +
      split.
      ++
        unfold mstep; cbn [cgens].
        rewrite mask_resp_length;
        [lia | rewrite Vector.length_to_list; lia].
      ++
        eapply (@mask_opens F zero one add mul sub div opp inv
          G gid ginv gop gpow Hvec).
        +++
          rewrite state_gens; lia.
        +++
          rewrite state_form; lia.
        +++
          rewrite Vector.length_to_list; lia.
        +++
          exact he.
  Qed.

  (* completeness of the derived term: every honest run is accepted *)
  Theorem pivot_complete' :
    ∀ (cs : list F) (w : pwitC pivot_term' cs),
    Vhon (hd zero cs) (tl cs) w ->
    ∀ (u : ptransC pivot_term') (p : prob),
    In (u, p) (prealC pivot_term' cs w) ->
    accept (erase lf (pshape lf Hlfn Hnd Hall privs genv penv pivot_term'))
      (to_tr lf Hlfn Hnd Hall privs genv penv pivot_term' u) = true.
  Proof.
    intros cs w ha u p hb.
    eapply (preal_accepts_shape lf Hlfn Hnd Hall privs genv penv
      _ _ pivot_term' cs w); [| exact hb].
    eapply (hon_valid (hd zero cs) (tl cs) w ha).
  Qed.

  (* the honest run is not empty: the mask is drawn from a
     non-empty distribution and the folds draw nothing *)
  Lemma fold_live :
    ∀ (m : nat) (s : cstateF) (z : list F) (cs : list F),
    plive lf Hlfn Hnd Hall privs genv penv (fold_term m s) cs
      (fold_wit m s z cs).
  Proof.
    induction m as [|m ih]; intros s z cs.
    +
      exact I.
    +
      cbn [fold_term fold_wit plive projT2].
      split; [eapply ret_ne | intros r; eapply ih].
  Qed.

  Theorem pivot_run_accepted :
    ∀ (cs : list F) (z : list F),
    hon_rel z ->
    ∃ (u : ptransC pivot_term') (p : prob),
      In (u, p) (prealC pivot_term' cs
        (hon_wit (hd zero cs) z (tl cs))) ∧
      accept
        (erase lf (pshape lf Hlfn Hnd Hall privs genv penv pivot_term'))
        (to_tr lf Hlfn Hnd Hall privs genv penv pivot_term' u) = true.
  Proof.
    intros cs z ha.
    eapply (honest_run_accepted lf Hlfn Hnd Hall privs genv penv
      _ _ pivot_term' cs (hon_wit (hd zero cs) z (tl cs))).
    +
      eapply (hon_valid (hd zero cs) (tl cs)).
      exists z; split; [exact ha | reflexivity].
    +
      unfold pivot_term', pivot_inner', hon_wit.
      cbn [plive projT2 rs_rdist mask_stage].
      split.
      ++
        eapply repeat_dist_ntimes_nonempty_vec, uniform_ne.
      ++
        intros r; eapply fold_live.
  Qed.

  (* ---------------- T7.13: zero-knowledge ---------------- *)

  Lemma bind_ret_id {X : Type} :
    ∀ d : dist X, Bind d (fun x => Ret x) = d.
  Proof.
    intros d.
    rewrite (bind_ret_map_id d (fun x => x)).
    erewrite map_ext; [eapply map_id |].
    intros (a, p); reflexivity.
  Qed.

  (* the simulated run below Π₁'s coin c, from a masked response zw:
     the first message is recomputed, the folds are run on zw *)
  Definition inner_sim (c : F) (cs : list F) (zw : list F) :
    dist (ptransC (pivot_inner' c)) :=
    Bind
      (prealC
        (fold_term μ (mstepF (stateF c)
          (mask_simF (stateF c) zw (hd zero cs)) (hd zero cs)))
        (tl cs)
        (fold_wit μ (mstepF (stateF c)
          (mask_simF (stateF c) zw (hd zero cs)) (hd zero cs))
          zw (tl cs)))
      (fun u => Ret
        (existT (fun a : G => {c0 : F &
            ptransC (fold_term μ (mstepF (stateF c) a c0))})
          (mask_simF (stateF c) zw (hd zero cs))
          (existT (fun c0 : F =>
              ptransC (fold_term μ (mstepF (stateF c)
                (mask_simF (stateF c) zw (hd zero cs)) c0)))
            (hd zero cs) u))).

  Definition zk_inner (c : F) : zkC (pivot_inner' c) (Vhon c).
  Proof.
    eapply (zk_hide lf Hlfn Hnd Hall privs genv penv 2
      (mask_stage (stateF c))
      (fun A ch => fold_term μ (mstepF (stateF c) A ch))
      (Vhon c) (list F)
      (fun _ => Bind Uv (fun v => Ret (Vector.to_list v)))
      (fun w r ch => mask_respF w (Vector.to_list r) ch)
      (inner_sim c)).
    +
      intros cs w (z & ha & hb); subst w.
      pose proof ha as (hz & _).
      unfold hon_wit.
      cbn [projT1 rs_rdist mask_stage].
      rewrite bind_ret_id.
      match goal with
      | |- Permutation ?l _ =>
          replace l with (Bind Uv (fun r => Ret (Vector.to_list
            (@mask_vec F zero add mul G gs ls hls z (hd zero cs) hz r))))
      end.
      ++
        eapply (Uv_inj lf Hlfn Hnd Hall gs
          (@mask_vec F zero add mul G gs ls hls z (hd zero cs) hz)
          (fun v => Ret (Vector.to_list v))).
        eapply (@mask_vec_inj F zero one add mul sub div opp inv
          G gid ginv gop gpow Hvec).
      ++
        eapply bind_ret_ext.
        intros r; rewrite mask_vec_to_list; reflexivity.
    +
      intros cs w (z & ha & hb) r; subst w.
      pose proof (hon_opens c z ha) as (hc & he).
      pose proof (le_pow2_rounds_for (List.length gs)) as hle.
      assert (hp : List.length (pad_scalF N z) = N)
        by (destruct ha as (ha & _); rewrite pad_scal_length; lia).
      unfold hon_wit, inner_sim.
      cbn [projT1 projT2 rs_commit mask_stage].
      rewrite <- (@mask_msg_determined F zero one add mul sub div opp
        inv G gid ginv gop gpow Hvec (stateF c) (pad_scalF N z)
        (Vector.to_list r) (hd zero cs)
        ltac:(rewrite state_gens; lia) ltac:(rewrite state_form; lia)
        ltac:(rewrite Vector.length_to_list; lia) he).
      eapply Permutation_refl.
  Defined.

  (* T7.13 *)
  Definition zk_pivot' :
    zkC pivot_term' (fun cs w => Vhon (hd zero cs) (tl cs) w) :=
    zk_coin lf Hlfn Hnd Hall privs genv penv 2 pivot_inner' Vhon
      zk_inner.

  (* ---------------- T7.15: the shape is the primitive's ---------- *)

  Lemma fold_shape :
    ∀ (m : nat) (s : cstateF),
    peq _
      (erase lf (pshape lf Hlfn Hnd Hall privs genv penv (fold_term m s)))
      (erase lf (fold_proto cstepF cbaseF (repeat 3 m) s)).
  Proof.
    induction m as [|m ih]; intros s; cbn.
    + apply peq_send; intros z; apply peq_done.
    + apply peq_send; intros ab; apply peq_coin; intros c.
      exact (ih (cstepF s ab c)).
  Qed.

  (* the derived term and PivotTyped.pivot_proto are the same public-
     coin protocol, up to pointwise-equal continuations *)
  Theorem pivot_shape :
    peq _
      (erase lf (pshape lf Hlfn Hnd Hall privs genv penv pivot_term'))
      (erase lf
        (@pivot_proto F zero add mul G gid gop gpow Gdec gs k ls P y)).
  Proof.
    cbn; apply peq_coin; intros c; apply peq_send; intros A.
    apply peq_coin; intros ch.
    exact (fold_shape μ (mstepF (stateF c) A ch)).
  Qed.

End PivotDerived.
