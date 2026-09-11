From Stdlib Require Import Utf8 List Lia PeanoNat QArith micromega.Lqa
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From GeneralisedSigma Require Import Compression Binding.

Import ListNotations.

(*
  A finite game layer, in Q.

  The computational layer was filed as needing a framework such as
  SSProve.  It does not, and there is a concrete reason not to use one
  here: SSProve's advantage rests on
  realsum.__admitted__interchange_psum, an *admitted* lemma in
  mathcomp-experimental-reals ("lacks proof", says its own deprecation
  note).  Everything downstream of it inherits a hole rather than an
  axiom, and this development has been closed under the global context
  throughout.

  It also does not need one.  Everything here is finite: finite
  challenge sets, finite generator lists, and -- following
  RandomisedExtractor.v -- a randomised adversary modelled as a finite
  distribution over deterministic ones.  So a winning probability is an
  exact rational, and the reductions are inequalities between rationals
  that `lra' can see.  What is given up is asymptotics: there is no
  security parameter and no negligibility, so statements are concrete
  ("advantage at most eps") rather than asymptotic.  Nothing in this
  development ever used the asymptotic form.
*)

(* ---------------- games over finite adversary mixtures --------- *)

Section FiniteGames.

  Context {I O : Type}.

  (* a deterministic adversary, and a finite mixture of them *)
  Definition adv : Type := I -> O.
  Definition radv : Type := list (Q * adv).

  Fixpoint gtot (D : radv) : Q :=
    match D with
    | []%list => 0
    | ((w, _) :: t)%list => w + gtot t
    end.

  Fixpoint gsum (f : adv -> Q) (D : radv) : Q :=
    match D with
    | []%list => 0
    | ((w, A) :: t)%list => w * f A + gsum f t
    end.

  Definition gweights_nonneg (D : radv) : Prop :=
    List.Forall (fun wA => 0 <= fst wA) D.

  Lemma gsum_mono :
    ∀ (f g : adv -> Q) (D : radv),
    gweights_nonneg D -> (∀ A : adv, f A <= g A) ->
    gsum f D <= gsum g D.
  Proof.
    intros f g; induction D as [| (w, A) t ih]; intros hw hfg;
    cbn [gsum]; [lra |].
    pose proof (List.Forall_inv hw) as h1; cbv beta in h1; cbn in h1.
    pose proof (ih (List.Forall_inv_tail hw) hfg) as h2.
    pose proof (hfg A) as h3; nra.
  Qed.

  (* the probability that the mixture wins *)
  Definition win_val (win : I -> O -> bool) (x : I) (A : adv) : Q :=
    if win x (A x) then 1 else 0.

  Definition succ (win : I -> O -> bool) (x : I) (D : radv) : Q :=
    gsum (win_val win x) D.

  Lemma succ_nonneg :
    ∀ (win : I -> O -> bool) (x : I) (D : radv),
    gweights_nonneg D -> 0 <= succ win x D.
  Proof.
    intros win x; induction D as [| (w, A) t ih]; intro hw;
    unfold succ in *; cbn [gsum]; [lra |].
    pose proof (List.Forall_inv hw) as h1; cbv beta in h1; cbn in h1.
    pose proof (ih (List.Forall_inv_tail hw)) as h2.
    assert (hv : 0 <= win_val win x A)
      by (unfold win_val; destruct (win x (A x)); lra).
    nra.
  Qed.

End FiniteGames.

(* ---------------- reductions ---------------- *)

Section Reduction.

  Context {I O O' : Type}.

  (* post-processing an adversary's output *)
  Definition compose_adv (f : O -> O') (A : @adv I O) : @adv I O' :=
    fun x => f (A x).

  Definition rmap (f : O -> O') (D : @radv I O) : @radv I O' :=
    List.map (fun p => (fst p, compose_adv f (snd p))) D.

  (* one layer, as a lemma: cbn on rmap would leave the goal's tail as
     a raw map while the induction hypothesis still says rmap *)
  Lemma rmap_cons :
    ∀ (f : O -> O') (q : Q) (A : @adv I O) (t : @radv I O),
    rmap f ((q, A) :: t)%list
    = ((q, compose_adv f A) :: rmap f t)%list.
  Proof. reflexivity. Qed.

  Lemma gtot_rmap :
    ∀ (f : O -> O') (D : @radv I O), gtot (rmap f D) == gtot D.
  Proof.
    intros f; induction D as [| (w, A) t ih];
    cbn [rmap List.map gtot fst snd]; [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  Lemma gweights_nonneg_rmap :
    ∀ (f : O -> O') (D : @radv I O),
    gweights_nonneg D -> gweights_nonneg (rmap f D).
  Proof.
    intros f; induction D as [| (w, A) t ih]; intro hw;
    cbn [rmap List.map]; [constructor |].
    constructor.
    + pose proof (List.Forall_inv hw) as h1; cbv beta in h1; exact h1.
    + eapply ih, (List.Forall_inv_tail hw).
  Qed.

  (*
    The reduction lemma.  If post-processing turns every win in one
    game into a win in another, the second game is at least as easy.
    This is the whole shape of a cryptographic reduction, and over
    finite mixtures it is a monotone weighted sum.
  *)
  Theorem reduction_sound :
    ∀ (win : I -> O -> bool) (win' : I -> O' -> bool)
      (f : O -> O') (x : I) (D : @radv I O),
    gweights_nonneg D ->
    (∀ o : O, win x o = true -> win' x (f o) = true) ->
    succ win x D <= succ win' x (rmap f D).
  Proof.
    intros win win' f x D hw hf.
    unfold succ; revert hw.
    induction D as [| (q, A) t ih]; intro hw.
    + cbn [rmap List.map gsum]; lra.
    +
    rewrite rmap_cons; cbn [gsum].
    pose proof (List.Forall_inv hw) as h1; cbv beta in h1; cbn in h1.
    pose proof (ih (List.Forall_inv_tail hw)) as h2.
    assert (hstep : win_val win x A
                    <= win_val win' x (compose_adv f A)).
    {
      unfold win_val, compose_adv.
      destruct (win x (A x)) eqn:hb.
      + rewrite (hf (A x) hb); lra.
      + destruct (win' x (f (A x))); lra.
    }
    nra.
  Qed.

End Reduction.

(* ---------------- binding reduces to finding a relation -------- *)

Section BindingGame.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation dvecF := (@dvec F sub).

  Definition all_zerob (d : list F) : bool :=
    List.forallb (fun x => if Fdec x zero then true else false) d.

  Lemma all_zerob_true :
    ∀ (d : list F),
    all_zerob d = true -> List.Forall (fun x => x = zero) d.
  Proof.
    intros d h; unfold all_zerob in h.
    rewrite List.forallb_forall in h.
    eapply List.Forall_forall; intros x hx.
    specialize (h x hx).
    destruct (Fdec x zero) as [he | _]; [exact he | discriminate].
  Qed.

  (* the adversary wins by exhibiting a nontrivial relation *)
  Definition relation_win (gs : list G) (d : list F) : bool :=
    andb (Nat.eqb (List.length d) (List.length gs))
      (andb (if Gdec (gexpF gs d) gid then true else false)
            (negb (all_zerob d))).

  (* ... or by exhibiting two different openings of one commitment *)
  Definition binding_win (gs : list G) (ww : list F * list F) : bool :=
    andb (Nat.eqb (List.length gs) (List.length (fst ww)))
      (andb (Nat.eqb (List.length (fst ww)) (List.length (snd ww)))
        (andb (if Gdec (gexpF gs (fst ww)) (gexpF gs (snd ww))
               then true else false)
              (negb (if List.list_eq_dec Fdec (fst ww) (snd ww)
                     then true else false)))).

  (* the reduction itself: subtract the two openings *)
  Definition to_relation (ww : list F * list F) : list F :=
    dvecF (fst ww) (snd ww).

  Lemma binding_to_relation :
    ∀ (gs : list G) (ww : list F * list F),
    binding_win gs ww = true -> relation_win gs (to_relation ww) = true.
  Proof.
    intros gs (w, w') h; cbn [fst snd] in *.
    unfold binding_win in h; cbn [fst snd] in h.
    eapply Bool.andb_true_iff in h as [hl1 h].
    eapply Bool.andb_true_iff in h as [hl2 h].
    eapply Bool.andb_true_iff in h as [hcol hne].
    eapply Nat.eqb_eq in hl1, hl2.
    destruct (Gdec (gexpF gs w) (gexpF gs w')) as [hc | _];
    [| discriminate].
    destruct (List.list_eq_dec Fdec w w') as [_ | hnew];
    [cbn in hne; discriminate |].
    unfold relation_win, to_relation; cbn [fst snd].
    eapply Bool.andb_true_iff; split.
    + eapply Nat.eqb_eq; rewrite (dvec_length w w' hl2); lia.
    +
      eapply Bool.andb_true_iff; split.
      -
        rewrite (collision_is_relation gs w w' hl1 hl2 hc).
        destruct (Gdec gid gid) as [_ | hx]; [reflexivity | contradiction].
      -
        eapply Bool.negb_true_iff, Bool.not_true_iff_false.
        intro hz; eapply hnew.
        eapply dvec_zero_eq; [exact hl2 | eapply all_zerob_true; exact hz].
  Qed.

  (*
    Breaking binding is no easier than finding a relation among the
    generators.  A concrete reduction, with no loss: the same mixture,
    post-processed, wins at least as often.
  *)
  Theorem binding_reduces_to_relation :
    ∀ (gs : list G) (D : @radv (list G) (list F * list F)),
    gweights_nonneg D ->
    succ binding_win gs D
    <= succ relation_win gs (rmap to_relation D).
  Proof.
    intros gs D hw.
    eapply reduction_sound; [exact hw |].
    intros o ho; eapply binding_to_relation; exact ho.
  Qed.

  (*
    ... so a bound on the relation game is a bound on binding.  This is
    the assumption `Binding.no_relation' asks for, in quantitative
    form: no adversary in the class finds a relation with probability
    above eps.
  *)
  Corollary binding_bound_of_relation_bound :
    ∀ (gs : list G) (eps : Q),
    (∀ D' : @radv (list G) (list F),
       gweights_nonneg D' -> gtot D' == 1 ->
       succ relation_win gs D' <= eps) ->
    ∀ D : @radv (list G) (list F * list F),
      gweights_nonneg D -> gtot D == 1 ->
      succ binding_win gs D <= eps.
  Proof.
    intros gs eps hrel D hw ht.
    eapply Qle_trans;
    [eapply binding_reduces_to_relation; exact hw |].
    eapply hrel.
    + eapply gweights_nonneg_rmap; exact hw.
    + setoid_rewrite (gtot_rmap to_relation D); exact ht.
  Qed.

  (* ---------------- the two statements are one ---------------- *)

  Lemma all_zerob_of_forall :
    ∀ (d : list F),
    List.Forall (fun x => x = zero) d -> all_zerob d = true.
  Proof.
    intros d h; unfold all_zerob.
    rewrite List.forallb_forall; intros x hx.
    rewrite List.Forall_forall in h; specialize (h x hx); cbv beta in h.
    destruct (Fdec x zero) as [_ | hn]; [reflexivity | contradiction].
  Qed.

  (*
    Binding.no_relation is exactly the relation game being unwinnable.
    Stating it as a Prop and stating it as a game are the same
    assumption, so a theorem may take whichever form suits it.
  *)
  Theorem no_relation_iff_unwinnable :
    ∀ gs : list G,
    (@no_relation F zero G gid gop gpow gs)
    <-> (∀ d : list F, relation_win gs d = false).
  Proof.
    intro gs; unfold no_relation, relation_win; split.
    +
      intros hnr d.
      destruct (Nat.eqb (List.length d) (List.length gs)) eqn:hl;
      cbn [andb]; [| reflexivity].
      destruct (Gdec (gexpF gs d) gid) as [hg | _];
      cbn [andb]; [| reflexivity].
      rewrite (all_zerob_of_forall d
                 (hnr d (proj1 (Nat.eqb_eq _ _) hl) hg)).
      reflexivity.
    +
      intros hno d hl hg; specialize (hno d).
      rewrite (proj2 (Nat.eqb_eq _ _) hl) in hno; cbn [andb] in hno.
      destruct (Gdec (gexpF gs d) gid) as [_ | hn];
      [| contradiction].
      cbn [andb] in hno.
      eapply all_zerob_true, Bool.negb_false_iff; exact hno.
  Qed.

  Lemma gsum_const_zero :
    ∀ (D : @radv (list G) (list F)) (f : @adv (list G) (list F) -> Q),
    (∀ A, f A == 0) -> gsum f D == 0.
  Proof.
    intros D f h; induction D as [| (w, A) t ih];
    cbn [gsum]; [reflexivity |].
    rewrite ih, (h A); ring.
  Qed.

  (* an unwinnable game has zero success, for every mixture *)
  Corollary no_relation_zero_succ :
    ∀ (gs : list G) (D : @radv (list G) (list F)),
    (@no_relation F zero G gid gop gpow gs) ->
    succ relation_win gs D == 0.
  Proof.
    intros gs D hnr; unfold succ.
    eapply gsum_const_zero; intro A; unfold win_val.
    rewrite (proj1 (no_relation_iff_unwinnable gs) hnr (A gs)).
    reflexivity.
  Qed.

End BindingGame.
