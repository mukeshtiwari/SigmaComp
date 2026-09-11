From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Amortise.

Import ListNotations.

(*
  Opening affine maps (Attema-Cramer, Section 5.2, Protocols 6 and 7).

  An affine map Phi : F^n -> F^s is s affine forms x |-> L_i(x) + b_i.
  The protocol has the prover reveal y = Phi(x) and then run an
  *amortized nullity check* on Phi_1(x) - y_1, ..., Phi_s(x) - y_s: the
  verifier sends rho, both fold the s forms into one with coefficients
  rho^{i-1}, and a single compressed opening settles all s at once.

  For *linear* forms this is already Amortise.batch_sound, which says
  precisely that the revealed values are the true evaluations.  What is
  added here is the affine part, and it is thin by design: batching s
  affine forms batches their linear parts (the existing `batch') and
  their constants, and the constants fold by Horner -- which is what
  `peval' already is.  So `batch_aff' pairs the two and
  `batch_aff_eval' says opening the batch evaluates the polynomial
  whose coefficients are the individual affine openings, exactly as in
  the linear case.
*)

Section Affine.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field affine_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.

  #[local] Notation polyF := (@poly F).
  #[local] Notation pevalF := (@peval F zero add mul).
  #[local] Notation paddF := (@padd F add).
  #[local] Notation psubF := (@psub F sub opp).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation batchF := (@batch F zero add mul).

  (* an affine form: a linear part and a constant *)
  Definition affine : Type := (list F * F)%type.

  Definition aff_eval (f : affine) (x : list F) : F :=
    linF (fst f) x + snd f.

  (* the batched affine form: linear parts by `batch', constants by
     Horner, which is what peval already computes *)
  Definition batch_aff (n : nat) (rho : F) (fs : list affine) : affine :=
    (batchF n rho (List.map fst fs),
     pevalF (List.map snd fs) rho).

  Lemma padd_map_aff :
    ∀ (fs : list affine) (w : list F),
    paddF (List.map (fun l => linF l w) (List.map fst fs))
          (List.map snd fs)
    = List.map (fun f => linF (fst f) w + snd f) fs.
  Proof.
    induction fs as [| (l, b) fs ih]; intro w;
    cbn [List.map padd fst snd]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  (* opening the batched affine form evaluates the openings *)
  Theorem batch_aff_eval :
    ∀ (n : nat) (rho : F) (fs : list affine) (w : list F),
    List.Forall (fun f => List.length (fst f) = n) fs ->
    aff_eval (batch_aff n rho fs) w
    = pevalF (List.map (fun f => aff_eval f w) fs) rho.
  Proof.
    intros n rho fs w h.
    unfold aff_eval, batch_aff; cbn [fst snd].
    rewrite (batch_lin n rho (List.map fst fs) w).
    + rewrite <-padd_map_aff, padd_eval; reflexivity.
    +
      rewrite List.Forall_map; eapply List.Forall_impl; [| exact h].
      intros a ha; cbv beta in ha |- *; exact ha.
  Qed.

  (* ---------------- soundness of the opening ---------------- *)

  (*
    The revealed values are the true ones.  Same shape as
    batch_sound: the batched opening agreeing with the claimed
    polynomial at s distinct challenges pins every coefficient, and the
    coefficients are the individual affine evaluations.
  *)
  Theorem open_affine_sound :
    ∀ (n : nat) (fs : list affine) (w : list F) (ys rhos : list F),
    List.Forall (fun f => List.length (fst f) = n) fs ->
    List.length ys = List.length fs ->
    List.length rhos = List.length fs ->
    List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos ->
       aff_eval (batch_aff n rho fs) w = pevalF ys rho) ->
    List.map (fun f => aff_eval f w) fs = ys.
  Proof.
    intros n fs w ys rhos hlen hys hrhos hnd hall.
    set (u := List.map (fun f => aff_eval f w) fs).
    assert (hu : List.length u = List.length fs)
      by (subst u; eapply List.length_map).
    eapply psub_zero_eq; [lia |].
    eapply (poly_coeffs_zero (Fdec := Fdec)
              (List.length rhos) (psubF u ys) rhos);
    [reflexivity | exact hnd | |].
    + pose proof (@psub_length F sub opp u ys); lia.
    +
      intros r hr.
      rewrite psub_eval.
      assert (hb : pevalF u r = pevalF ys r).
      {
        subst u; rewrite <-(batch_aff_eval n r fs w hlen).
        eapply hall; exact hr.
      }
      rewrite hb; field.
  Qed.

  Lemma peval_repeat_zero :
    ∀ (k : nat) (r : F), pevalF (List.repeat zero k) r = zero.
  Proof.
    induction k as [| k ih]; intro r;
    cbn [List.repeat peval]; [reflexivity |].
    rewrite ih; field.
  Qed.

  (* the nullity check: all s forms vanish *)
  Corollary nullity_sound :
    ∀ (n : nat) (fs : list affine) (w : list F) (rhos : list F),
    List.Forall (fun f => List.length (fst f) = n) fs ->
    List.length rhos = List.length fs ->
    List.NoDup rhos ->
    (∀ rho : F, List.In rho rhos -> aff_eval (batch_aff n rho fs) w = zero) ->
    List.Forall (fun f => aff_eval f w = zero) fs.
  Proof.
    intros n fs w rhos hlen hrhos hnd hall.
    assert (hz : List.map (fun f => aff_eval f w) fs
                 = List.repeat zero (List.length fs)).
    {
      eapply (open_affine_sound n fs w _ rhos);
      try assumption.
      + eapply List.repeat_length.
      +
        intros rho hr; rewrite (hall rho hr).
        symmetry; eapply peval_repeat_zero.
    }
    eapply List.Forall_forall.
    intros a ha; cbv beta.
    assert (hin : List.In (aff_eval a w)
                    (List.map (fun f => aff_eval f w) fs))
      by (exact (List.in_map (fun f => aff_eval f w) fs a ha)).
    rewrite hz in hin.
    eapply List.repeat_spec; exact hin.
  Qed.

End Affine.
