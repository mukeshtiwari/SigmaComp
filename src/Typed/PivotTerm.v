From Stdlib Require Import Utf8 List Lia Arith Bool String Permutation.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  Rounds Folding KnowledgeError Extractor
  CompressedProtocol Binding Reduction CompressedPivot.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package Tree Knowledge FoldProto PivotTyped PkgThresh
  Syntax Calculus.

Import ListNotations.

(*
  The compressed pivot is a term of the calculus (T6.14).

  Calculus.PPrim takes a multi-round package (Calculus.mpkg).  This
  file builds the one for the Attema–Cramer pivot of PivotTyped.v:

      shape      PivotTyped.pivot_proto      (2μ + 3 moves)
      arities    2 :: 2 :: repeat 3 μ
      R          no_relation (gs ++ [k]) -> ∃ z, r1_holds gs P ls y z
      witness    z : list F with |z| = |gs| and r1_holds … z
      randomness a uniform vector of 2^μ field elements
      prover     CompressedProtocol.pi1_prove on the padded instance
      simulator  CompressedProtocol.pi1_sim: the masked response is
                 drawn, the first message recomputed from it

  Proved:
  - pivot_real_sim: the honest run with mask rw is the simulated
    run with response mask_resp z rw ch, for a mask of the full
    padded length (PivotTyped.pivot_sim_tr has it for a padded
    short mask).
  - pivot_real_accepts: the honest run is accepted.
  - pivot_shvzk: so the two transcript distributions are equal —
    rw ↦ mask_resp z rw ch is injective on vectors, and the uniform
    distribution is invariant under injections.
  - pivot_mpkg, pivot_term, pty_pivot: the package, the term, its
    typing.  pivot_adequate: Calculus.adequacy at that term.
  - pty_then_pivot: a Σ-expression followed by the pivot is typed.

  The pivot enters as a primitive: its soundness is
  PivotTyped.pivot_proto_sound, not a derivation from smaller
  typed parts.  The coins are read from the list as c, ch, then the
  folding challenges.
*)
Section PivotTerm.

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

  #[local] Notation μ := (rounds_for (List.length gs)).
  #[local] Notation N := (Nat.pow 2 μ).
  #[local] Notation ks3 := (repeat 3 μ).
  #[local] Notation r1_holdsF := (@r1_holds F zero add mul G gid gop gpow).
  #[local] Notation no_relationF := (@no_relation F zero G gid gop gpow).
  #[local] Notation red_stateF := (@red_state F mul G gop gpow).
  #[local] Notation pi1_proveF :=
    (@pi1_prove F zero add mul G gid gop gpow).
  #[local] Notation pi1_simF :=
    (@pi1_sim F zero add mul G gid ginv gop gpow).
  #[local] Notation pad_scalF := (@pad_scal F zero).
  #[local] Notation mask_respF := (@mask_resp F add mul).
  #[local] Notation stateF c :=
    (@pivot_state F zero mul G gid gop gpow gs k ls P y c).
  #[local] Notation protoF :=
    (@pivot_proto F zero add mul G gid gop gpow Gdec gs k ls P y).
  #[local] Notation trF :=
    (@pivot_tr F zero add mul G gid gop gpow Gdec lf gs k ls P y).
  #[local] Notation Uv :=
    (repeat_dist_ntimes_vector (uniform_with_replacement lf Hlfn) N).

  Definition pivot_rel (z : list F) : Prop :=
    List.length z = List.length gs ∧ r1_holdsF gs P ls y z.

  (* the honest run and the simulated run, at the coins cs *)
  Definition pivot_real (z : list F) (r : Vector.t F N) (cs : list F) :
    transcript (erase lf protoF) :=
    trF (hd zero cs)
      (pi1_proveF (List.length ks3) (stateF (hd zero cs))
        (pad_scalF N z) (Vector.to_list r)
        (hd zero (tl cs)) (tl (tl cs))).

  Definition pivot_sim (r : Vector.t F N) (cs : list F) :
    transcript (erase lf protoF) :=
    trF (hd zero cs)
      (pi1_simF (List.length ks3) (stateF (hd zero cs))
        (Vector.to_list r) (hd zero (tl cs)) (tl (tl cs))).

  Lemma pivot_real_sim :
    ∀ (z rw : list F) (c ch : F) (cs : list F),
    pivot_rel z -> List.length rw = N ->
    trF c (pi1_proveF (List.length ks3) (stateF c)
      (pad_scalF N z) rw ch cs) =
    trF c (pi1_simF (List.length ks3) (stateF c)
      (mask_respF (pad_scalF N z) rw ch) ch cs).
  Proof.
    intros * (hb & hr) hc.
    f_equal.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    assert (hf : List.length (cform (red_stateF gs k ls P y c)) =
      List.length gs).
    rewrite red_state_form; exact hls.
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
      rewrite pad_scal_length; [exact hc | lia].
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
        eapply red_complete; exact hr.
  Qed.

  Lemma pivot_real_accepts :
    ∀ (z : list F) (r : Vector.t F N) (cs : list F),
    pivot_rel z ->
    accept (erase lf protoF) (pivot_real z r cs) = true.
  Proof.
    intros z r cs (hb & hr).
    unfold pivot_real.
    rewrite accept_pivot_tr.
    rewrite repeat_length.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    assert (hf : List.length
      (cform (red_stateF gs k ls P y (hd zero cs))) = List.length gs).
    rewrite red_state_form; exact hls.
    eapply (@pi1_complete F zero one add mul sub div opp inv
      G gid ginv gop gpow Hvec Gdec).
    +
      unfold pivot_state; cbn [cgens pad_state].
      rewrite pad_gens_length; [reflexivity |].
      cbn [cgens red_state]; lia.
    +
      unfold pivot_state; cbn [cform pad_state].
      rewrite pad_scal_length; [reflexivity | lia].
    +
      rewrite pad_scal_length; [reflexivity | lia].
    +
      eapply Vector.length_to_list.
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
        eapply red_complete; exact hr.
  Qed.

  (* ---------------- the masking, on vectors ---------------- *)

  Definition vcast {m m' : nat} (h : m = m') (v : Vector.t F m) :
    Vector.t F m' := eq_rect m (Vector.t F) v m' h.

  Lemma to_list_vcast :
    ∀ (m m' : nat) (h : m = m') (v : Vector.t F m),
    Vector.to_list (vcast h v) = Vector.to_list v.
  Proof.
    intros m m' h v; destruct h; reflexivity.
  Qed.

  Lemma mask_len :
    ∀ (z : list F) (ch : F) (r : Vector.t F N),
    List.length z = List.length gs ->
    List.length (mask_respF (pad_scalF N z) (Vector.to_list r) ch) = N.
  Proof.
    intros z ch r ha.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    rewrite mask_resp_length; rewrite pad_scal_length; try lia.
    eapply Vector.length_to_list.
  Qed.

  Definition mask_vec (z : list F) (ch : F)
    (hz : List.length z = List.length gs) (r : Vector.t F N) :
    Vector.t F N :=
    vcast (mask_len z ch r hz)
      (Vector.of_list (mask_respF (pad_scalF N z) (Vector.to_list r) ch)).

  Lemma mask_vec_to_list :
    ∀ (z : list F) (ch : F) (hz : List.length z = List.length gs)
      (r : Vector.t F N),
    Vector.to_list (mask_vec z ch hz r) =
    mask_respF (pad_scalF N z) (Vector.to_list r) ch.
  Proof.
    intros *; unfold mask_vec.
    rewrite to_list_vcast, Vector.to_list_of_list_opp; reflexivity.
  Qed.

  Lemma mask_vec_inj :
    ∀ (z : list F) (ch : F) (hz : List.length z = List.length gs)
      (r r' : Vector.t F N),
    mask_vec z ch hz r = mask_vec z ch hz r' -> r = r'.
  Proof.
    intros * ha.
    pose proof (le_pow2_rounds_for (List.length gs)) as hle.
    eapply f_equal with (f := @Vector.to_list F N) in ha.
    rewrite !mask_vec_to_list in ha.
    eapply Vector.to_list_inj.
    eapply (@mask_resp_inj F zero one add mul sub div opp inv
      G gid ginv gop gpow Hvec (pad_scalF N z) _ _ ch);
    [| | exact ha];
    rewrite pad_scal_length; try lia; eapply Vector.length_to_list.
  Qed.

  (* the uniform distribution on vectors is invariant under
     injections *)
  Lemma Uv_inj {X : Type} :
    ∀ (σ : Vector.t F N -> Vector.t F N) (f : Vector.t F N -> dist X),
    (∀ a a', σ a = σ a' -> a = a') ->
    Permutation (Bind Uv (fun e => f (σ e))) (Bind Uv f).
  Proof.
    intros * ha.
    eapply (bind_cont_perm Uv Uv σ (fun e => e) f).
    rewrite !bind_ret_map_id.
    assert (hb : map (fun '(a, p) => (a, p)) Uv = Uv).
    {
      erewrite map_ext.
      eapply map_id.
      intros (a, p); reflexivity.
    }
    rewrite hb.
    eapply dist_perm_inj.
    +
      eapply repeat_vector_fst_nodup.
      rewrite uniform_fst; exact Hnd.
    +
      eapply repeat_vector_fst_full.
      rewrite uniform_fst; exact Hall.
    +
      intros a p a' p' hc hd.
      rewrite (uniform_probability_multidraw_prob _ _ _ _ _ hc).
      rewrite (uniform_probability_multidraw_prob _ _ _ _ _ hd).
      reflexivity.
    +
      exact ha.
  Qed.

  Theorem pivot_shvzk :
    ∀ (z : list F) (cs : list F),
    pivot_rel z ->
    dist_equiv
      (Bind Uv (fun r => Ret (pivot_real z r cs)))
      (Bind Uv (fun r => Ret (pivot_sim r cs))).
  Proof.
    intros z cs ha.
    unfold dist_equiv.
    pose proof ha as (hz & _).
    rewrite (bind_ret_ext Uv (fun r => pivot_real z r cs)
      (fun r => pivot_sim (mask_vec z (hd zero (tl cs)) hz r) cs)).
    +
      eapply (Uv_inj (mask_vec z (hd zero (tl cs)) hz)
        (fun r => Ret (pivot_sim r cs))).
      eapply mask_vec_inj.
    +
      intros r.
      unfold pivot_real, pivot_sim.
      rewrite mask_vec_to_list.
      eapply pivot_real_sim; [exact ha | eapply Vector.length_to_list].
  Qed.

  (* ---------------- the package and the term ---------------- *)

  Definition pivot_R : Prop :=
    no_relationF (gs ++ [k]) -> ∃ z : list F, r1_holdsF gs P ls y z.

  Lemma pivot_warity :
    warity (V2P :: P2V :: V2P :: dirs ks3) (pivot_ks gs).
  Proof.
    split; [exact (pivot_coins gs) |].
    constructor; [lia |].
    constructor; [lia |].
    eapply Forall_forall; intros j hj.
    eapply repeat_spec in hj; subst j; lia.
  Qed.

  Definition pivot_mpkg :
    mpkg lf (V2P :: P2V :: V2P :: dirs ks3) (pivot_ks gs) :=
    Build_mpkg lf _ _ protoF pivot_R (list F) pivot_rel
      (Vector.t F N) Uv pivot_real pivot_sim
      pivot_warity
      (pivot_proto_sound (Fdec := Fdec) (Hvec := Hvec)
        lf gs k ls P y hls)
      (fun z r cs ha => pivot_real_accepts z r cs ha)
      pivot_shvzk.

  (* Γ *)
  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).
  Context (Hpn : nodupb (Vector.to_list privs) = true).

  #[local] Notation protC :=
    (@prot F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation ptyC :=
    (@pty F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation styC :=
    (@sty F zero add mul opp Fdec G gid gop gpow lf n privs genv penv).
  #[local] Notation spkgC :=
    (@spkg F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).

  Definition pivot_term : protC _ (pivot_ks gs) :=
    PPrim lf Hlfn Hnd Hall privs genv penv pivot_mpkg.

  Theorem pty_pivot :
    ∀ Δ : list string, ptyC _ _ Δ pivot_term pivot_R.
  Proof.
    intros Δ.
    exact (pty_prim lf Hlfn Hnd Hall privs genv penv _ _ Δ pivot_mpkg).
  Qed.

  Definition pivot_adequate :=
    adequacy lf Hlfn Hnd Hall privs genv penv Hpn _ _ [] pivot_term
      pivot_R (pty_pivot []).

  (* a Σ-expression, then the pivot *)
  Theorem pty_then_pivot :
    ∀ (Δ : list string) (e : @sexp F),
    styC Δ e ->
    ptyC _ _ (Δ ++ [])
      (PSeq lf Hlfn Hnd Hall privs genv penv e (fun _ => pivot_term))
      (sat (add := add) (mul := mul) (opp := opp) (gid := gid)
         (gop := gop) (gpow := gpow) genv penv e ∧
       ∃ t : pk_ann (spkgC e) * F * pk_resp (spkgC e),
         pk_verify (spkgC e) (fst (fst t)) (snd (fst t)) (snd t) = true ∧
         pivot_R).
  Proof.
    intros Δ e ha.
    eapply (pty_seq lf Hlfn Hnd Hall privs genv penv _ _ Δ [] e
      (fun _ => pivot_term) (fun _ => pivot_R) ha pivot_warity).
    intros t; eapply pty_pivot.
  Qed.

End PivotTerm.
