From Stdlib Require Import Setoid
  setoid_ring.Field Lia List Utf8 Bool Arith Eqdep_dec.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Compiler Require Import
  Lagrange Composition Threshold.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  Threshold over packages: connecting sigma_pkg to the Shamir
  challenge-sharing protocol of Compiler/Threshold.v.

  Threshold.v's Protocol section is abstract in its children but
  homogeneous: all children share one transcript type T.  A family of
  packages P : nat -> sigma_pkg F is not homogeneous (each child has
  its own announcement and response types), so the children are
  presented through the dependent sum

      thresh_tr := {i : nat & pk_ann (P i) * pk_resp (P i)}

  with a verifier that rejects a transcript filed under the wrong
  index.  This makes Threshold.v's results apply to *heterogeneous*
  children, which its own comp_rel instance (one statement repeated
  n times) does not cover.

  Proved (T2.9):
  - pkg_child_special_sound: the children satisfy the special
    soundness hypothesis of Threshold.thresh_special_sound.
  - pkg_thresh_special_sound: hence two accepting threshold
    transcripts with the same child announcements and distinct top
    challenges give thr children with a witness.
  - pkg_child_prove_ok / pkg_child_sim_ok and pkg_thresh_complete:
    the honest threshold prover of Threshold.thresh_complete, with
    package provers on the honest branches and package simulators on
    the others, is accepted.

  NOT proved (T2.10): zero-knowledge of the threshold protocol, and
  therefore no pkg_thresh : sigma_pkg F.  Threshold.v has no
  distribution over the prover's choices (which branches are
  simulated, at which challenges) and no simulator; SHVZK needs both,
  plus a bijection between "choose the n - thr simulated challenges"
  and "choose a polynomial of degree ≤ n - thr through (0, c)" from
  Lagrange.v.  See HANDOFF.md.
*)
Section RuleThresh.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Context (P : nat -> sigma_pkg F).

  #[local] Notation thresh_verifyC :=
    (@thresh_verify F zero one add mul sub inv Fdec _).
  #[local] Notation cs_outC :=
    (@cs_out F zero one add mul sub inv).
  #[local] Notation ts_outC :=
    (@ts_out F zero one add mul sub inv _).
  #[local] Notation base0C :=
    (@base0 F zero).

  (* A child transcript, tagged with the child it belongs to. *)
  Definition thresh_tr : Type :=
    {i : nat & (pk_ann (P i) * pk_resp (P i))%type}.

  (* Verify a tagged transcript as child i: reject a wrong tag. *)
  Definition child_verify (i : nat) (c : F) (t : thresh_tr) : bool :=
    match Nat.eq_dec (projT1 t) i with
    | left e =>
        let az := eq_rect (projT1 t)
          (fun j => (pk_ann (P j) * pk_resp (P j))%type)
          (projT2 t) i e in
        pk_verify (P i) (fst az) c (snd az)
    | right _ => false
    end.

  Definition child_holds (i : nat) : Prop :=
    ∃ w : pk_wit (P i), pk_rel (P i) w.

  (* Same child, same announcement. *)
  Definition child_same (i : nat) (t t' : thresh_tr) : Prop :=
    ∃ (a : pk_ann (P i)) (z z' : pk_resp (P i)),
      t = existT _ i (a, z) ∧ t' = existT _ i (a, z').

  Lemma child_verify_at :
    ∀ (i : nat) (c : F) (a : pk_ann (P i)) (z : pk_resp (P i)),
    child_verify i c (existT _ i (a, z)) = pk_verify (P i) a c z.
  Proof.
    intros *.
    unfold child_verify.
    destruct (Nat.eq_dec (projT1 (existT
      (fun j => (pk_ann (P j) * pk_resp (P j))%type) i (a, z))) i)
      as [e | e].
    +
      pose proof (UIP_refl_nat i e) as ha.
      subst e; reflexivity.
    +
      exfalso; eapply e; reflexivity.
  Qed.

  (* T2.9, soundness side *)
  Lemma pkg_child_special_sound :
    ∀ (i : nat) (c c' : F) (t t' : thresh_tr),
    c <> c' -> child_same i t t' ->
    child_verify i c t = true -> child_verify i c' t' = true ->
    child_holds i.
  Proof.
    intros * ha (a & z & z' & hb & hc) hd he.
    subst t t'.
    rewrite child_verify_at in hd, he.
    eapply (pk_sound (P i) a c c' z z' ha hd he).
  Qed.

  Theorem pkg_thresh_special_sound :
    ∀ (xs : list F) (thr n : nat) (default : thresh_tr) (c c' : F)
      (cs cs' : list F) (ts ts' : list thresh_tr)
      (base base' : list (F * F)),
    NoDup xs ->
    (thr <= n)%nat ->
    c <> c' ->
    (∀ i, (i < n)%nat ->
      child_same i (nth i ts default) (nth i ts' default)) ->
    thresh_verifyC child_verify xs thr n default c cs ts base = true ->
    thresh_verifyC child_verify xs thr n default c' cs' ts' base' = true ->
    thresh_holds child_holds thr n.
  Proof.
    intros * hxs hthr hne hsame hv hv'.
    eapply (@thresh_special_sound F zero one add mul sub div opp inv
      Fdec Hfield _ child_verify child_holds child_same
      pkg_child_special_sound xs hxs thr n default c c'
      cs cs' ts ts' base base' hthr hne hsame hv hv').
  Qed.

  (* T2.9, completeness side: fix the witnesses and randomness the
     prover would use at each child. *)
  Context (w : ∀ i : nat, pk_wit (P i)) (s : ∀ i : nat, pk_rand (P i)).

  Definition child_prove (i : nat) (c : F) : thresh_tr :=
    existT _ i (pk_commit (P i) (w i) (s i), pk_respond (P i) (w i) (s i) c).

  Definition child_sim (i : nat) (c : F) : thresh_tr :=
    existT _ i (pk_sim (P i) (s i) c).

  Lemma pkg_child_prove_ok :
    ∀ (i : nat) (c : F),
    pk_rel (P i) (w i) -> child_verify i c (child_prove i c) = true.
  Proof.
    intros * ha.
    unfold child_prove.
    rewrite child_verify_at.
    eapply pk_complete; exact ha.
  Qed.

  Lemma pkg_child_sim_ok :
    ∀ (i : nat) (c : F), child_verify i c (child_sim i c) = true.
  Proof.
    intros *.
    unfold child_sim.
    destruct (pk_sim (P i) (s i) c) as (a & z) eqn:ha.
    rewrite child_verify_at.
    pose proof (pk_sim_accepts (P i) (s i) c) as hb.
    rewrite ha in hb; exact hb.
  Qed.

  (* The honest threshold prover of Threshold.v: simulate the
     children listed in sim at the chosen challenges, prove the
     others at the interpolated ones. *)
  Theorem pkg_thresh_complete :
    ∀ (xs : list F) (thr n : nat) (c : F) (default : thresh_tr)
      (sim : list (nat * F)),
    length xs = n ->
    length sim = (n - thr)%nat ->
    (thr <= n)%nat ->
    NoDup (map fst (base0C xs c sim)) ->
    (∀ i, (i < n)%nat ->
      existsb (fun p => Nat.eqb (fst p) i) sim = false ->
      pk_rel (P i) (w i)) ->
    thresh_verifyC child_verify xs thr n default c
      (cs_outC xs n c sim)
      (ts_outC xs child_prove child_sim n c sim)
      (base0C xs c sim) = true.
  Proof.
    intros * ha hb hc hd he.
    eapply (@thresh_complete F zero one add mul sub div opp inv
      Fdec Hfield _ child_verify (fun i => pk_rel (P i) (w i)) xs
      child_prove child_sim pkg_child_prove_ok pkg_child_sim_ok
      thr n c default sim ha hb hc hd he).
  Qed.

End RuleThresh.
