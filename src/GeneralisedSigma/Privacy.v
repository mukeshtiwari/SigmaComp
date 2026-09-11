From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Linearise.

Import ListNotations.

(*
  1-privacy of the packed secret sharing (Attema-Cramer, Theorem 4,
  the SHVZK half).

  In Pi_cs the prover interpolates f through (0, rho) and
  (i, alpha_i) for i = 1..m, with rho uniform, and reveals f(c).  The
  claim is that f(c) leaks nothing: as rho ranges over the field, f(c)
  ranges over the whole field, once each.

  The argument is the one the rest of this development already uses for
  zero knowledge -- exhibit a bijection, as mask_resp_inj and
  mask_resp_right do for the masking round.  Here it is even simpler.
  By Linearise.lag_interp_linear_form the interpolated value is a
  *linear form* in the interpolation values with public coefficients,
  so it is affine in rho with coefficient the Lagrange basis factor of
  node 0.  That factor is a product of terms (c - x_j) * inv(0 - x_j),
  nonzero exactly when c avoids the other nodes -- which is the
  condition the protocol already needs for f(c) to say anything.

  So privacy_inj and privacy_surj give the bijection, and
  lag_head_nonzero supplies its hypothesis from the node condition.
*)

Section Privacy.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field privacy_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation lag_basisF := (@lag_basis F one mul sub inv).
  #[local] Notation lag_coeffsF := (@lag_coeffs F one mul sub inv).

  (* ---------------- the coefficient of the random slot ---------- *)

  (*
    The head coefficient is the Lagrange basis factor of the first
    node.  select puts (x0, rest) first, so this is definitional.
  *)
  Lemma lag_coeffs_head :
    ∀ (x0 : F) (rest : list F) (c : F),
    List.nth 0 (lag_coeffsF (x0 :: rest)%list c) zero
    = lag_basisF x0 rest c.
  Proof. intros; reflexivity. Qed.

  (* a product of nonzero factors is nonzero *)
  Lemma lag_basis_nonzero :
    ∀ (xi : F) (xs : list F) (c : F),
    (∀ y : F, List.In y xs -> ~ (c - y) = zero) ->
    (∀ y : F, List.In y xs -> ~ (xi - y) = zero) ->
    ~ lag_basisF xi xs c = zero.
  Proof.
    intros xi xs c; induction xs as [| y xs ih]; intros hc hx;
    unfold lag_basis; cbn [List.fold_right].
    + intro h; eapply (@zero_neq_one F (@eq F) zero one _); symmetry; exact h.
    +
      assert (hcy : ~ (c - y) = zero)
        by (eapply hc; left; reflexivity).
      assert (hxy : ~ (xi - y) = zero)
        by (eapply hx; left; reflexivity).
      assert (hrest : ~ lag_basisF xi xs c = zero).
      {
        eapply ih;
        [intros z hz; eapply hc; right; exact hz
        | intros z hz; eapply hx; right; exact hz].
      }
      intro h.
      destruct (mul_zero_factor (Fdec := Fdec) _ _ h) as [hl | hr];
      [| contradiction].
      destruct (mul_zero_factor (Fdec := Fdec) _ _ hl) as [h1 | h2];
      [contradiction |].
      eapply hxy.
      replace (xi - y) with ((xi - y) * (inv (xi - y) * (xi - y)))
        by (field; exact hxy).
      rewrite h2; field.
  Qed.

  (* the hypothesis privacy needs, from the node condition *)
  Lemma lag_head_nonzero :
    ∀ (x0 : F) (rest : list F) (c : F),
    (∀ y : F, List.In y rest -> ~ (c - y) = zero) ->
    (∀ y : F, List.In y rest -> ~ (x0 - y) = zero) ->
    ~ List.nth 0 (lag_coeffsF (x0 :: rest)%list c) zero = zero.
  Proof.
    intros x0 rest c hc hx.
    rewrite lag_coeffs_head; eapply lag_basis_nonzero; assumption.
  Qed.

  (* ---------------- the bijection ---------------- *)

  Lemma lin_cons :
    ∀ (a : F) (l : list F) (x : F) (v : list F),
    linF (a :: l)%list (x :: v)%list = a * x + linF l v.
  Proof. reflexivity. Qed.

  (*
    Injective in the random slot: two values of rho giving the same
    revealed evaluation are equal.
  *)
  Theorem privacy_inj :
    ∀ (coeffs vals : list F) (r1 r2 : F),
    ~ List.nth 0 coeffs zero = zero ->
    linF coeffs (r1 :: vals)%list = linF coeffs (r2 :: vals)%list ->
    r1 = r2.
  Proof.
    intros [| a l] vals r1 r2 hnz h;
    cbn [List.nth] in hnz; [contradiction |].
    rewrite !lin_cons in h.
    assert (hd : a * (r1 - r2) = zero)
      by (replace (a * (r1 - r2))
          with ((a * r1 + linF l vals) - (a * r2 + linF l vals))
          by field; rewrite h; field).
    destruct (mul_zero_factor (Fdec := Fdec) _ _ hd) as [ha | hr];
    [contradiction |].
    replace r1 with ((r1 - r2) + r2) by field; rewrite hr; field.
  Qed.

  (*
    ... and surjective: every value of the revealed evaluation is hit.
    Together with privacy_inj this is the bijection, so a uniform rho
    gives a uniform f(c) -- the revealed evaluation carries no
    information about the shared secrets.
  *)
  Theorem privacy_surj :
    ∀ (coeffs vals : list F) (t : F),
    ~ List.nth 0 coeffs zero = zero ->
    ∃ r : F, linF coeffs (r :: vals)%list = t.
  Proof.
    intros [| a l] vals t hnz;
    cbn [List.nth] in hnz; [contradiction |].
    exists ((t - linF l vals) * inv a).
    rewrite lin_cons; field; exact hnz.
  Qed.

  (*
    1-privacy, in the shape Theorem 4 uses it: the interpolation
    through (x0, rho) and the secret-carrying nodes, evaluated at a
    challenge c distinct from those nodes, is a bijection in rho.
  *)
  Theorem one_privacy :
    ∀ (x0 : F) (rest : list F) (c : F) (vals : list F),
    (∀ y : F, List.In y rest -> ~ (c - y) = zero) ->
    (∀ y : F, List.In y rest -> ~ (x0 - y) = zero) ->
    (∀ r1 r2 : F,
       linF (lag_coeffsF (x0 :: rest)%list c) (r1 :: vals)%list
       = linF (lag_coeffsF (x0 :: rest)%list c) (r2 :: vals)%list ->
       r1 = r2)
    /\ (∀ t : F, ∃ r : F,
          linF (lag_coeffsF (x0 :: rest)%list c) (r :: vals)%list = t).
  Proof.
    intros x0 rest c vals hc hx.
    pose proof (lag_head_nonzero x0 rest c hc hx) as hnz.
    split.
    + intros r1 r2 h; eapply privacy_inj; [exact hnz | exact h].
    + intro t; eapply privacy_surj; exact hnz.
  Qed.

End Privacy.
