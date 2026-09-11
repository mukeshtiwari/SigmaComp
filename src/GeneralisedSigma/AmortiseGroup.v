From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.

Import ListNotations.

(*
  Amortisation, group half.

  Amortise.v collapses m *scalar* claims into one; this collapses m
  *group* equations into one target, which is what turns a
  `Leaf m n' of the compiled relation into a single compact commitment.

  The argument is the same shape and cannot reuse the scalar one: the
  coefficients here live in G, where there is no polynomial division.
  What carries over is the vector-space action, which supplies exactly
  the two things the factoring induction needs -- scaling by (x - a),
  and cancelling a nonzero scalar.

  `gpeval Es x' is the group polynomial sum_j x^j * E_j in Horner form,
  and `gpoly_coeffs_id' is the conclusion: m distinct roots and degree
  below m force every coefficient to be the identity.  In use the E_j
  are the discrepancies of the m equations, so this says a prover who
  satisfies the batched equation at m distinct challenges satisfies
  every one of them.
*)

Section AmortiseGroup.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field agfield : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "*" := mul.
  #[local] Infix "+" := add.
  #[local] Infix "-" := sub.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).

  (* a nonzero scalar can be cancelled from an exponent *)
  Lemma gpow_cancel :
    ∀ (X : G) (c : F), c <> zero -> X ^ c = gid -> X = gid.
  Proof.
    intros X c hc h.
    assert (hone : X = X ^ one) by (rewrite field_one; reflexivity).
    rewrite hone.
    assert (hcc : one = c * inv c) by (field; exact hc).
    rewrite hcc, smul_associative_fmul, h, vid_identity; reflexivity.
  Qed.

  (* the group polynomial sum_j x^j * E_j, in Horner form *)
  Fixpoint gpeval (Es : list G) (x : F) : G :=
    match Es with
    | []%list => gid
    | (E :: Es')%list => E @ ((gpeval Es' x) ^ x)
    end.

  Fixpoint gquot (a : F) (Es : list G) : list G :=
    match Es with
    | []%list => []%list
    | (E :: Es')%list =>
        match Es' with
        | []%list => []%list
        | (_ :: _)%list => (gpeval Es' a :: gquot a Es')%list
        end
    end.

  Lemma gquot_length :
    ∀ (Es : list G) (a : F),
    List.length (gquot a Es) = Nat.pred (List.length Es).
  Proof.
    induction Es as [| E Es ih]; intro a; cbn [gquot List.length];
    [reflexivity |].
    destruct Es as [| E' Es']; cbn [List.length]; [reflexivity |].
    cbn [gquot List.length] in ih |- *.
    rewrite (ih a); reflexivity.
  Qed.

  Lemma gop_AC : ∀ (a b c d : G), (a @ b) @ (c @ d) = (a @ c) @ (b @ d).
  Proof.
    intros a b c d.
    rewrite <-!associative.
    f_equal.
    rewrite !associative, (@commutative G (@eq G) gop _ b c); reflexivity.
  Qed.

  (* the one rearrangement the division identity needs, isolated *)
  Lemma gsplit :
    ∀ (E X Y : G) (a x : F),
    E @ ((X @ (Y ^ (x - a))) ^ x)
    = (E @ (X ^ a)) @ ((X @ (Y ^ x)) ^ (x - a)).
  Proof.
    intros E X Y a x.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    rewrite <-!associative.
    f_equal.
    rewrite !associative.
    rewrite <-smul_distributive_fadd.
    assert (h1 : a + (x - a) = x) by field.
    rewrite h1.
    assert (h2 : (x - a) * x = x * (x - a)) by field.
    rewrite h2; reflexivity.
  Qed.

  (*
    The division identity.  Stated without inverses -- P(x) = P(a) +
    (x - a)*Q(x) rather than P(x) - P(a) = ... -- which keeps the
    algebra to gsplit alone.
  *)
  Lemma gquot_spec :
    ∀ (Es : list G) (a x : F),
    gpeval Es x
    = (gpeval Es a) @ ((gpeval (gquot a Es) x) ^ (x - a)).
  Proof.
    induction Es as [| E Es ih]; intros a x; cbn [gpeval gquot].
    + rewrite vid_identity, left_identity; reflexivity.
    +
      destruct Es as [| E' Es'].
      ++
        cbn [gpeval].
        rewrite !vid_identity, !right_identity; reflexivity.
      ++
        cbn [gpeval] in ih |- *.
        rewrite (ih a x) at 1.
        eapply gsplit.
  Qed.


  (* ---------------- coefficients ---------------- *)

  Definition gpscale (c : F) (Q : list G) : list G :=
    List.map (fun E => E ^ c) Q.

  Fixpoint gpadd (P Q : list G) : list G :=
    match P, Q with
    | []%list, Q => Q
    | P, []%list => P
    | (p :: P')%list, (q :: Q')%list => ((p @ q) :: gpadd P' Q')%list
    end.

  Definition gmulXa (a : F) (Q : list G) : list G :=
    gpadd (gpscale (opp a) Q) (gid :: Q)%list.

  Lemma gpscale_id :
    ∀ (c : F) (Q : list G),
    List.Forall (fun E => E = gid) Q ->
    List.Forall (fun E => E = gid) (gpscale c Q).
  Proof.
    intros c Q h; unfold gpscale.
    eapply List.Forall_map, List.Forall_impl; [| exact h].
    intros E hE; cbn; rewrite hE; eapply vid_identity.
  Qed.

  Lemma gpadd_id :
    ∀ (P Q : list G),
    List.Forall (fun E => E = gid) P ->
    List.Forall (fun E => E = gid) Q ->
    List.Forall (fun E => E = gid) (gpadd P Q).
  Proof.
    induction P as [| p P ih]; intros [| q Q] hp hq; cbn; try assumption.
    pose proof (List.Forall_inv hp) as h1; cbv beta in h1.
    pose proof (List.Forall_inv hq) as h2; cbv beta in h2.
    constructor;
    [rewrite h1, h2; eapply left_identity
    | eapply ih; [eapply List.Forall_inv_tail; exact hp
                 | eapply List.Forall_inv_tail; exact hq]].
  Qed.

  Lemma gmulXa_id :
    ∀ (a : F) (Q : list G),
    List.Forall (fun E => E = gid) Q ->
    List.Forall (fun E => E = gid) (gmulXa a Q).
  Proof.
    intros a Q h; unfold gmulXa.
    eapply gpadd_id; [eapply gpscale_id; exact h |].
    constructor; [reflexivity | exact h].
  Qed.

  Lemma gmulXa_nonempty :
    ∀ (a : F) (Q : list G), gmulXa a Q <> []%list.
  Proof.
    intros a Q; unfold gmulXa, gpscale.
    destruct Q as [| x Q]; cbn [List.map gpadd]; discriminate.
  Qed.

  Lemma gpadd_shift :
    ∀ (v : G) (S Q : list G),
    gpadd [v]%list (gpadd S (gid :: Q)%list) = gpadd S (v :: Q)%list.
  Proof.
    intros v [| s S] Q; cbn [gpadd].
    + f_equal; eapply right_identity.
    +
      f_equal.
      rewrite right_identity, (@commutative G (@eq G) gop _ v s);
      reflexivity.
  Qed.

  Lemma gpeval_cons :
    ∀ (E : G) (Es : list G) (a : F),
    gpeval (E :: Es)%list a = E @ ((gpeval Es a) ^ a).
  Proof. reflexivity. Qed.

  Lemma gquot_cons2 :
    ∀ (a : F) (E E' : G) (Es : list G),
    gquot a (E :: E' :: Es)%list
    = (gpeval (E' :: Es)%list a :: gquot a (E' :: Es)%list)%list.
  Proof. reflexivity. Qed.

  Lemma gmulXa_cons :
    ∀ (a : F) (v : G) (Q : list G),
    gmulXa a (v :: Q)%list
    = ((v ^ (opp a)) @ gid :: gpadd (gpscale (opp a) Q) (v :: Q)%list)%list.
  Proof.
    intros a v Q; unfold gmulXa, gpscale; cbn [List.map gpadd]; reflexivity.
  Qed.

  Lemma gpoly_div_coeff :
    ∀ (Es : list G) (a : F),
    Es <> []%list ->
    Es = gpadd [gpeval Es a]%list (gmulXa a (gquot a Es)).
  Proof.
    induction Es as [| E Es ih]; intros a hne; [contradiction |].
    destruct Es as [| E' Es'].
    +
      cbn [gquot gmulXa gpscale List.map gpadd gpeval].
      f_equal.
      rewrite vid_identity, !right_identity; reflexivity.
    +
      assert (hne' : (E' :: Es')%list <> []%list) by discriminate.
      specialize (ih a hne').
      rewrite gquot_cons2, gmulXa_cons, (gpeval_cons E (E' :: Es')%list a).
      cbn [gpadd].
      f_equal.
      ++
        rewrite <-associative, right_identity,
          <-smul_distributive_fadd.
        assert (h0 : a + opp a = zero) by field.
        rewrite h0, field_zero, right_identity; reflexivity.
      ++ rewrite ih at 1; unfold gmulXa; eapply gpadd_shift.
  Qed.

  (*
    m distinct roots and degree below m force every coefficient to be
    the identity.  In use the coefficients are the discrepancies of the
    m equations being batched, so this is what says a prover who
    satisfies the batched equation at m distinct challenges satisfies
    every one of them.
  *)
  Theorem gpoly_coeffs_id :
    ∀ (n : nat) (Es : list G) (roots : list F),
    List.length roots = n ->
    List.NoDup roots ->
    (List.length Es <= n)%nat ->
    (∀ r, List.In r roots -> gpeval Es r = gid) ->
    List.Forall (fun E => E = gid) Es.
  Proof.
    induction n as [| n ih]; intros Es roots hlen hnd hEs hr.
    + destruct Es as [| E Es]; [constructor | cbn in hEs; lia].
    +
      destruct Es as [| E Es]; [constructor |].
      destruct roots as [| r0 rs]; [cbn in hlen; lia |].
      pose proof (List.NoDup_cons_iff r0 rs) as hnc.
      destruct (proj1 hnc hnd) as (hr0 & hnd').
      assert (hz : gpeval (E :: Es)%list r0 = gid)
        by (eapply hr; left; reflexivity).
      assert (hdiv : (E :: Es)%list
                     = gmulXa r0 (gquot r0 (E :: Es)%list)).
      {
        rewrite (gpoly_div_coeff (E :: Es)%list r0 ltac:(discriminate)) at 1.
        rewrite hz.
        destruct (gmulXa r0 (gquot r0 (E :: Es)%list)) as [| m0 ms] eqn:hm.
        + exfalso; eapply gmulXa_nonempty; exact hm.
        + cbn [gpadd]; f_equal; eapply left_identity.
      }
      assert (hq : ∀ r, List.In r rs ->
                   gpeval (gquot r0 (E :: Es)%list) r = gid).
      {
        intros r hrin.
        pose proof (gquot_spec (E :: Es)%list r0 r) as hs.
        rewrite hz, left_identity in hs.
        rewrite (hr r (or_intror hrin)) in hs.
        assert (hne : r - r0 <> zero).
        {
          eapply sub_neq_zero; intro heq; subst r; contradiction.
        }
        eapply gpow_cancel; [exact hne | symmetry; exact hs].
      }
      assert (hqlen : (List.length (gquot r0 (E :: Es)%list) <= n)%nat)
        by (rewrite gquot_length; cbn [List.length] in hEs |- *; lia).
      pose proof (ih (gquot r0 (E :: Es)%list) rs
                    ltac:(cbn in hlen; lia) hnd' hqlen hq) as hqz.
      rewrite hdiv.
      eapply gmulXa_id; exact hqz.
  Qed.

End AmortiseGroup.
