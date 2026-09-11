From Stdlib Require Import Utf8 List Lia
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression.

Import ListNotations.

(*
  Amortisation: batching many claims into one.

  A `Leaf m n' of the compiled relation carries m equations over n'
  secrets; a compact commitment has a single target.  Collapsing m into
  one means batching under a challenge, and the soundness of that is a
  Vandermonde argument: if the batched claim holds at m distinct
  challenges then every individual claim holds.

  The obstacle is that Lagrange.v proves everything about roots at the
  level of *evaluations* -- `roots_bound' concludes that a polynomial
  with enough roots vanishes everywhere, which over a small field does
  not force its coefficients to vanish.  Batching needs exactly that
  stronger conclusion, because the coefficients are the individual
  claims.

  `poly_coeffs_zero' below supplies it.  `mulXa a q' is (X - a) * q as
  a coefficient list; `poly_div_coeff' is the division identity at that
  level; and the induction then factors one root out at a time, using
  `mulXa_zero' to carry the hypothesis back up.
*)

Section Amortise.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field amortise_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation polyF := (@poly F).
  #[local] Notation pevalF := (@peval F zero add mul).
  #[local] Notation paddF := (@padd F add).
  #[local] Notation pscaleF := (@pscale F mul).
  #[local] Notation quotF := (@quot F zero add mul).
  #[local] Notation psubF := (@psub F sub opp).
  #[local] Notation linF := (@Compression.lin F zero add mul).

  (* (X - a) * q, as a coefficient list *)
  Definition mulXa (a : F) (q : polyF) : polyF :=
    paddF (pscaleF (opp a) q) (zero :: q)%list.

  Lemma mulXa_eval :
    ∀ (a : F) (q : polyF) (x : F),
    pevalF (mulXa a q) x = (x - a) * pevalF q x.
  Proof.
    intros a q x; unfold mulXa.
    rewrite padd_eval, pscale_eval; cbn [peval]; field.
  Qed.

  Lemma pscale_zeros :
    ∀ (c : F) (q : polyF),
    List.Forall (fun x => x = zero) q ->
    List.Forall (fun x => x = zero) (pscaleF c q).
  Proof.
    intros c q h; unfold pscale.
    eapply List.Forall_map, List.Forall_impl; [| exact h].
    intros x hx; cbn; rewrite hx; field.
  Qed.

  Lemma padd_zeros :
    ∀ (p q : polyF),
    List.Forall (fun x => x = zero) p ->
    List.Forall (fun x => x = zero) q ->
    List.Forall (fun x => x = zero) (paddF p q).
  Proof.
    induction p as [| a p ih]; intros [| b q] hp hq; cbn; try assumption.
    inversion hp as [| ? ? ha hp']; subst.
    inversion hq as [| ? ? hb hq']; subst.
    constructor; [field | eapply ih; assumption].
  Qed.

  Lemma mulXa_zero :
    ∀ (a : F) (q : polyF),
    List.Forall (fun c => c = zero) q ->
    List.Forall (fun c => c = zero) (mulXa a q).
  Proof.
    intros a q h; unfold mulXa.
    eapply padd_zeros; [eapply pscale_zeros; exact h |].
    constructor; [reflexivity | exact h].
  Qed.

  (* one-layer unfoldings, so cbn never has to guess how far to go *)
  Lemma peval_cons :
    ∀ (c : F) (p : polyF) (a : F),
    pevalF (c :: p)%list a = c + a * pevalF p a.
  Proof. reflexivity. Qed.

  Lemma quot_cons2 :
    ∀ (a c d : F) (p : polyF),
    quotF a (c :: d :: p)%list
    = (pevalF (d :: p)%list a :: quotF a (d :: p)%list)%list.
  Proof. reflexivity. Qed.

  Lemma mulXa_cons :
    ∀ (a v : F) (Q : polyF),
    mulXa a (v :: Q)%list
    = ((opp a * v + zero)
       :: paddF (pscaleF (opp a) Q) (v :: Q)%list)%list.
  Proof.
    intros a v Q; unfold mulXa, pscale; cbn [List.map padd]; reflexivity.
  Qed.

  Lemma mulXa_nonempty :
    ∀ (a : F) (q : polyF), mulXa a q <> []%list.
  Proof.
    intros a q; unfold mulXa, pscale.
    destruct q as [| x q]; cbn [List.map padd]; discriminate.
  Qed.

  (* moving the constant term across a shift *)
  Lemma padd_shift :
    ∀ (v : F) (S Q : polyF),
    paddF [v]%list (paddF S (zero :: Q)%list)
    = paddF S (v :: Q)%list.
  Proof.
    intros v [| s S] Q; cbn [padd];
    f_equal; try field; try reflexivity.
  Qed.

  (* the division identity, at the level of coefficient lists *)
  Lemma poly_div_coeff :
    ∀ (p : polyF) (a : F),
    p <> []%list ->
    p = paddF [pevalF p a]%list (mulXa a (quotF a p)).
  Proof.
    induction p as [| c p ih]; intros a hne; [contradiction |].
    destruct p as [| d p'].
    +
      cbn [quot mulXa pscale List.map padd peval].
      f_equal; try field; try reflexivity.
    +
      assert (hne' : (d :: p')%list <> []%list) by discriminate.
      specialize (ih a hne').
      rewrite quot_cons2, mulXa_cons, (peval_cons c (d :: p')%list a).
      cbn [padd].
      f_equal; [field |].
      rewrite ih at 1; unfold mulXa; eapply padd_shift.
  Qed.

  (*
    The coefficient lemma batching needs: a polynomial of degree below
    m with m distinct roots has *zero coefficients*.  roots_bound gives
    only that it vanishes everywhere, which over a small field does not
    pin the coefficients -- and the coefficients are the individual
    claims.
  *)
  Lemma poly_coeffs_zero :
    ∀ (n : nat) (p : polyF) (roots : list F),
    List.length roots = n ->
    List.NoDup roots ->
    (List.length p <= n)%nat ->
    (∀ r, List.In r roots -> pevalF p r = zero) ->
    List.Forall (fun c => c = zero) p.
  Proof.
    induction n as [| n ih]; intros p roots hlen hnd hp hr.
    + destruct p as [| c p]; [constructor | cbn in hp; lia].
    +
      destruct p as [| c p]; [constructor |].
      destruct roots as [| r0 rs]; [cbn in hlen; lia |].
      inversion hnd as [| ? ? hr0 hnd']; subst.
      (* factor out the first root *)
      assert (hz : pevalF (c :: p)%list r0 = zero)
        by (eapply hr; left; reflexivity).
      assert (hdiv : (c :: p)%list = mulXa r0 (quotF r0 (c :: p)%list)).
      {
        rewrite (poly_div_coeff (c :: p)%list r0 ltac:(discriminate)) at 1.
        rewrite hz; cbn [padd].
        destruct (mulXa r0 (quotF r0 (c :: p)%list)) as [| m0 ms] eqn:hm.
        + exfalso; eapply mulXa_nonempty; exact hm.
        + f_equal; field.
      }
      (* the remaining roots are roots of the quotient *)
      assert (hq : ∀ r, List.In r rs ->
                   pevalF (quotF r0 (c :: p)%list) r = zero).
      {
        intros r hrin.
        pose proof (quot_spec (c :: p)%list r0 r) as hs.
        rewrite hz, (hr r (or_intror hrin)) in hs.
        assert (hne : r - r0 <> zero).
        {
          eapply sub_neq_zero; intro heq; subst r; contradiction.
        }
        assert (hzz : (r - r0) * pevalF (quotF r0 (c :: p)%list) r = zero)
          by (rewrite <-hs; field).
        destruct (@mul_zero_factor F zero one add mul sub div opp inv
                    Fdec Hfield _ _ hzz) as [h1 | h1];
        [contradiction | exact h1].
      }
      assert (hqlen : (List.length (quotF r0 (c :: p)%list) <= n)%nat)
        by (rewrite quot_length; cbn [List.length] in hp |- *; lia).
      pose proof (ih (quotF r0 (c :: p)%list) rs
                    ltac:(cbn in hlen; lia) hnd' hqlen hq) as hqz.
      rewrite hdiv.
      eapply mulXa_zero; exact hqz.
  Qed.


  (* ---------------- batching many forms into one ---------------- *)

  (*
    m linear forms on one committed vector, batched under a challenge:
    the batched form is  sum_j rho^j * L_j,  and opening it yields the
    polynomial whose coefficients are the individual openings, evaluated
    at rho.  So m distinct challenges pin every individual opening --
    by poly_coeffs_zero, which is where the coefficient-level root
    lemma is finally used.
  *)

  Lemma lin_padd :
    ∀ (a b w : polyF),
    List.length a = List.length b ->
    linF (paddF a b) w = linF a w + linF b w.
  Proof.
    induction a as [| x a ih]; intros [| y b] [| z w] h;
    cbn in h |- *; try lia; try field.
    rewrite ih by lia; field.
  Qed.

  Lemma lin_pscale :
    ∀ (c : F) (a w : polyF),
    linF (pscaleF c a) w = c * linF a w.
  Proof.
    intros c; induction a as [| x a ih]; intros [| z w];
    cbn; try field.
    rewrite ih; field.
  Qed.

  Lemma lin_zeros_n :
    ∀ (n : nat) (w : polyF), linF (List.repeat zero n) w = zero.
  Proof.
    induction n as [| n ih]; intros [| z w]; cbn; try field.
    rewrite ih; field.
  Qed.

  Lemma padd_length_eq :
    ∀ (p q : polyF),
    List.length p = List.length q ->
    List.length (paddF p q) = List.length p.
  Proof.
    induction p as [| a p ih]; intros [| b q] h; cbn in h |- *;
    try lia.
    rewrite ih by lia; reflexivity.
  Qed.

  Fixpoint batch (n : nat) (rho : F) (ls : list polyF) : polyF :=
    match ls with
    | []%list => List.repeat zero n
    | (l :: ls')%list => paddF l (pscaleF rho (batch n rho ls'))
    end.

  Lemma batch_length :
    ∀ (n : nat) (rho : F) (ls : list polyF),
    List.Forall (fun l => List.length l = n) ls ->
    List.length (batch n rho ls) = n.
  Proof.
    intros n rho; induction ls as [| l ls ih]; intro h; cbn [batch].
    + eapply List.repeat_length.
    +
      pose proof (List.Forall_inv h) as hl; cbv beta in hl.
      pose proof (List.Forall_inv_tail h) as hls.
      assert (hps : List.length (pscaleF rho (batch n rho ls)) = n)
        by (unfold pscale; rewrite List.length_map; eapply ih; exact hls).
      rewrite padd_length_eq by lia; exact hl.
  Qed.

  (* opening the batched form is evaluating the openings *)
  Theorem batch_lin :
    ∀ (n : nat) (rho : F) (ls : list polyF) (w : polyF),
    List.Forall (fun l => List.length l = n) ls ->
    linF (batch n rho ls) w
    = pevalF (List.map (fun l => linF l w) ls) rho.
  Proof.
    intros n rho; induction ls as [| l ls ih]; intros w h;
    cbn [batch List.map peval].
    + eapply lin_zeros_n.
    +
      pose proof (List.Forall_inv h) as hl; cbv beta in hl.
      pose proof (List.Forall_inv_tail h) as hls.
      rewrite lin_padd
        by (unfold pscale; rewrite List.length_map,
              (batch_length n rho ls hls); lia).
      rewrite lin_pscale, (ih w hls); field.
  Qed.


  (* equal-length lists whose difference vanishes are equal *)
  Lemma psub_zero_eq :
    ∀ (a b : polyF),
    List.length a = List.length b ->
    List.Forall (fun c => c = zero) (psubF a b) -> a = b.
  Proof.
    induction a as [| x a ih]; intros [| y b] hlen h;
    cbn in hlen |- *; try lia; [reflexivity |].
    cbn in h.
    pose proof (List.Forall_inv h) as h1; cbv beta in h1.
    pose proof (List.Forall_inv_tail h) as h2.
    f_equal.
    +
      replace x with ((x - y) + y) by field.
      rewrite h1; field.
    + eapply ih; [lia | exact h2].
  Qed.

  (*
    Amortisation, sound.  If the batched opening is correct at m
    distinct challenges, then every individual opening is correct --
    m being the number of forms.  This is the step that lets m claims
    travel as one, and the whole weight of it sits on
    poly_coeffs_zero: the individual openings are the *coefficients* of
    the polynomial the batched opening evaluates, so knowing that
    polynomial vanishes everywhere would not be enough.
  *)
  Theorem batch_sound :
    ∀ (n : nat) (ls : list polyF) (w : polyF) (ys rhos : list F),
    List.Forall (fun l => List.length l = n) ls ->
    List.length ys = List.length ls ->
    List.length rhos = List.length ls ->
    List.NoDup rhos ->
    (∀ rho, List.In rho rhos ->
       linF (batch n rho ls) w = pevalF ys rho) ->
    List.map (fun l => linF l w) ls = ys.
  Proof.
    intros n ls w ys rhos hlen hys hrhos hnd hall.
    set (u := List.map (fun l => linF l w) ls).
    assert (hu : List.length u = List.length ls)
      by (unfold u; eapply List.length_map).
    eapply psub_zero_eq; [lia |].
    eapply (poly_coeffs_zero (List.length rhos) (psubF u ys) rhos);
    [reflexivity | exact hnd | |].
    + pose proof (@psub_length F sub opp u ys); lia.
    +
      intros r hr.
      rewrite psub_eval.
      assert (hb : pevalF u r = pevalF ys r).
      {
        unfold u; rewrite <-(batch_lin n r ls w hlen).
        eapply hall; exact hr.
      }
      rewrite hb; field.
  Qed.

End Amortise.
