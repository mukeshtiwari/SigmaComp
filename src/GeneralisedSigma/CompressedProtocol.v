From Stdlib Require Import Utf8 List Lia Arith
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Rounds Folding Compression MultiFiatShamir.

Import ListNotations.

(*
  Stages 3 and 4 completed: the compression mechanism as a
  (3,...,3)-special-sound multi-round protocol.

  Compression.v proves the algebra of one round in isolation --
  round_complete (the honest prover convinces the verifier) and
  round_extract (three accepting transcripts at distinct challenges,
  sharing the first message, yield an opening of the *unfolded*
  statement).  Rounds.v gives the transcript trees and the definition
  of (k1,...,kmu)-special soundness, and Folding.v turns a statement
  fold into a verifier plus a recursion principle over such trees.

  This file is the join.  The state of the protocol is (g, k, L, Q);
  `cstep' is Attema-Cramer's fold

      g' = g_L^c * g_R,  L' = c*L_L + L_R,  Q' = A * Q^c * B^{c^2},

  `cbase' is the final check at dimension one, and `copen' is the
  property extraction must establish -- that the statement has an
  opening.  The dimension halves each round, so the invariant relating
  a state to the rounds still to come is

      |g| = |L| = 2^(number of remaining rounds),

  which is exactly what fold_tree_sound_inv was generalised to carry.
  Discharging its three obligations with cbase_sound, cdim_step and
  cstep_sound yields compressed_special_sound: for every mu, the
  mu-round compressed protocol is (3,...,3)-special sound.

  Note where the 3 comes from.  It is not a design choice: the verifier
  folds the target as A * Q^c * B^{c^2}, a quadratic in the challenge,
  so isolating Q needs three evaluations and the inverse of a 3x3
  Vandermonde matrix (Compression.vandermonde3).  Two would suffice for
  a linear fold, and two is what an ordinary sigma protocol uses -- see
  SigmaInstance.comp_is_two_special_sound for that end of the scale.
*)

Section CompressedProtocol.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  Add Field cpfield : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  (* Only the group operation gets a notation: `^' and `*' are left as
     applications so that the nat arithmetic on dimensions below stays
     in the nat scope. *)
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexp := (@gexp F G gid gop gpow).
  #[local] Notation lin := (@lin F zero add mul).

  (* The statement of the compressed pivot: generator vector g,
     auxiliary generator k, public linear form L, commitment Q. *)
  Record cstate : Type := mkstate {
    cgens : list G ;
    caux : G ;
    cform : list F ;
    ctarget : G }.

  (* One round.  The prover's message is the pair (A, B). *)
  Definition cstep (s : cstate) (ab : G * G) (c : F) : cstate :=
    let h := Nat.div2 (length (cgens s)) in
    mkstate
      (Compression.map2 (fun l r => gop (gpow l c) r)
         (firstn h (cgens s)) (skipn h (cgens s)))
      (caux s)
      (Compression.map2 (fun a b => add (mul c a) b)
         (firstn h (cform s)) (skipn h (cform s)))
      (fst ab @ (gpow (ctarget s) c @ gpow (snd ab) (mul c c))).

  (* The check at the leaf: the final response opens the folded
     statement. *)
  Definition cbase (s : cstate) (z : list F) : bool :=
    if Nat.eq_dec (length z) (length (cgens s)) then
      (if Gdec (gexp (cgens s) z @ gpow (caux s) (lin (cform s) z))
               (ctarget s)
       then true else false)
    else false.

  (* What extraction must produce. *)
  Definition copen (s : cstate) : Prop :=
    ∃ z : list F,
      length z = length (cgens s)
      /\ gexp (cgens s) z @ gpow (caux s) (lin (cform s) z) = ctarget s.

  (* The invariant tying a state to the rounds still to come. *)
  Definition cdim (ks : list nat) (s : cstate) : Prop :=
    List.Forall (fun k => k = 3) ks
    /\ length (cgens s) = Nat.pow 2 (length ks)
    /\ length (cform s) = Nat.pow 2 (length ks).

  (* ---------------- the three obligations ---------------- *)

  Lemma cbase_sound :
    ∀ (s : cstate) (z : list F), cbase s z = true -> copen s.
  Proof.
    intros s z h.
    unfold cbase in h.
    destruct (Nat.eq_dec (length z) (length (cgens s))) as [hl | hl];
    [| discriminate].
    destruct (Gdec (gexp (cgens s) z @ gpow (caux s) (lin (cform s) z))
                   (ctarget s)) as [he | he]; [| discriminate].
    exists z; split; assumption.
  Qed.

  Lemma cdim_step :
    ∀ (k : nat) (ks : list nat) (s : cstate) (ab : G * G) (c : F),
    cdim (k :: ks)%list s -> cdim ks (cstep s ab c).
  Proof.
    intros k ks s ab c (hf & hg & hl).
    assert (hg2 : length (cgens s) = 2 * Nat.pow 2 (length ks))
      by (rewrite hg; cbn [length]; rewrite Nat.pow_succ_r'; reflexivity).
    assert (hl2 : length (cform s) = 2 * Nat.pow 2 (length ks))
      by (rewrite hl; cbn [length]; rewrite Nat.pow_succ_r'; reflexivity).
    assert (hh : Nat.div2 (length (cgens s)) = Nat.pow 2 (length ks))
      by (rewrite hg2; eapply Nat.div2_double).
    split; [exact (List.Forall_inv_tail hf) |].
    unfold cstep; cbn [cgens cform].
    rewrite hh.
    rewrite !Compression.map2_length
      by (rewrite List.length_firstn, List.length_skipn; lia).
    rewrite !List.length_firstn; lia.
  Qed.

  Lemma cstep_sound :
    ∀ (k : nat) (ks : list nat) (s : cstate) (ab : G * G) (cs : list F),
    cdim (k :: ks)%list s -> List.NoDup cs -> length cs = k ->
    (∀ c, List.In c cs -> copen (cstep s ab c)) -> copen s.
  Proof.
    intros k ks s ab cs (hf & hg & hl) hnd hlen hall.
    assert (hlen3 : length cs = 3)
      by (rewrite hlen; exact (List.Forall_inv hf)).
    clear hlen.
    (* three pairwise distinct challenges *)
    destruct cs as [| c1 [| c2 [| c3 [| c4 cs]]]]; cbn in hlen3; try lia.
    inversion hnd as [| x1 l1 hi1 hnd1]; subst.
    inversion hnd1 as [| x2 l2 hi2 hnd2]; subst.
    assert (n12 : c1 <> c2) by (intro hc; subst; eapply hi1; left; reflexivity).
    assert (n13 : c1 <> c3)
      by (intro hc; subst; eapply hi1; right; left; reflexivity).
    assert (n23 : c2 <> c3) by (intro hc; subst; eapply hi2; left; reflexivity).
    (* the halving point *)
    assert (hg2 : length (cgens s) = 2 * Nat.pow 2 (length ks))
      by (rewrite hg; cbn [length]; rewrite Nat.pow_succ_r'; reflexivity).
    assert (hl2 : length (cform s) = 2 * Nat.pow 2 (length ks))
      by (rewrite hl; cbn [length]; rewrite Nat.pow_succ_r'; reflexivity).
    set (h := Nat.div2 (length (cgens s))) in *.
    assert (hh : h = Nat.pow 2 (length ks))
      by (unfold h; rewrite hg2; eapply Nat.div2_double).
    assert (hgL : length (firstn h (cgens s)) = h)
      by (rewrite List.length_firstn; lia).
    assert (hgR : length (skipn h (cgens s)) = h)
      by (rewrite List.length_skipn; lia).
    assert (hlL : length (firstn h (cform s)) = h)
      by (rewrite List.length_firstn; lia).
    assert (hlR : length (skipn h (cform s)) = h)
      by (rewrite List.length_skipn; lia).
    (* the three openings of the folded statements *)
    assert (hz : ∀ c : F, List.In c [c1; c2; c3]%list ->
      ∃ z : list F, length z = h
        /\ gexp (Compression.map2 (fun l r => gop (gpow l c) r)
                   (firstn h (cgens s)) (skipn h (cgens s))) z
             @ gpow (caux s)
                 (lin (Compression.map2 (fun a b => add (mul c a) b)
                         (firstn h (cform s)) (skipn h (cform s))) z)
           = fst ab @ (gpow (ctarget s) c @ gpow (snd ab) (mul c c))).
    {
      intros c hc.
      destruct (hall c hc) as (z & hzl & hze).
      exists z; split; [| exact hze].
      revert hzl; unfold cstep; cbn [cgens].
      fold h; rewrite Compression.map2_length by lia; lia.
    }
    destruct (hz c1 (or_introl eq_refl)) as (z1 & e1 & q1).
    destruct (hz c2 (or_intror (or_introl eq_refl))) as (z2 & e2 & q2).
    destruct (hz c3 (or_intror (or_intror (or_introl eq_refl))))
      as (z3 & e3 & q3).
    (* one round of extraction *)
    destruct (round_extract (firstn h (cgens s)) (skipn h (cgens s))
                (caux s) (firstn h (cform s)) (skipn h (cform s))
                z1 z2 z3 c1 c2 c3 (fst ab) (snd ab) (ctarget s)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) n12 n13 n23 q1 q2 q3)
      as (zbar & hbl & hbe).
    rewrite !List.firstn_skipn in hbe.
    exists zbar; split; [lia | exact hbe].
  Qed.

  (* ---------------- (3,...,3)-special soundness ---------------- *)

  Theorem compressed_special_sound :
    ∀ (mu : nat) (s : cstate),
    cdim (List.repeat 3 mu) s ->
    k_special_sound (List.repeat 3 mu)
      (verify_fold cstep cbase (length (List.repeat 3 mu)) s)
      (copen s).
  Proof.
    intros mu s hdim t hwf hacc.
    eapply (fold_tree_sound_inv cstep cbase cdim copen
              (List.repeat 3 mu) s t).
    + intros s' z _ hb; exact (cbase_sound s' z hb).
    + intros k ks' s' a c hi; exact (cdim_step k ks' s' a c hi).
    + intros k ks' s' a cs' hi hnd hlen hallc;
      exact (cstep_sound k ks' s' a cs' hi hnd hlen hallc).
    + exact hdim.
    + exact hwf.
    + eapply accepting_at_iff_paths; exact hacc.
  Qed.

  (* The invariant is satisfiable: a dimension-2^mu statement is a
     legitimate root for a mu-round proof. *)
  Lemma cdim_repeat :
    ∀ (mu : nat) (s : cstate),
    length (cgens s) = Nat.pow 2 mu ->
    length (cform s) = Nat.pow 2 mu ->
    cdim (List.repeat 3 mu) s.
  Proof.
    intros mu s hg hl.
    unfold cdim; rewrite List.repeat_length.
    split; [| split; assumption].
    eapply List.Forall_forall; intros x hx.
    eapply List.repeat_spec; exact hx.
  Qed.


  (* ---------------- the executable prover ---------------- *)

  (*
    Everything above is about what a transcript proves.  This is the
    other half: the honest prover that produces one, written so that it
    extracts to OCaml.

    Round i sends the two group elements

        A = g_R^{z_L} * k^{L_R(z_L)},   B = g_L^{z_R} * k^{L_L(z_R)}

    and, after the challenge, folds its witness to z' = z_L + c*z_R.
    Compression.round_complete says that is the right fold; cround_complete
    below restates it against cstep, and compress_complete runs the
    induction over all mu rounds.
  *)

  Definition cmsg (s : cstate) (z : list F) : G * G :=
    let h := Nat.div2 (length (cgens s)) in
    (gexp (skipn h (cgens s)) (firstn h z)
       @ gpow (caux s) (lin (skipn h (cform s)) (firstn h z)),
     gexp (firstn h (cgens s)) (skipn h z)
       @ gpow (caux s) (lin (firstn h (cform s)) (skipn h z))).

  Definition cresp (s : cstate) (z : list F) (c : F) : list F :=
    let h := Nat.div2 (length (cgens s)) in
    Compression.map2 add (firstn h z)
      (List.map (fun x => mul c x) (skipn h z)).

  Lemma cresp_length :
    ∀ (s : cstate) (z : list F) (c : F) (h : nat),
    length (cgens s) = (2 * h)%nat -> length z = (2 * h)%nat ->
    length (cresp s z c) = h.
  Proof.
    intros s z c h hg hz; unfold cresp.
    assert (hh : Nat.div2 (length (cgens s)) = h)
      by (rewrite hg; eapply Nat.div2_double).
    rewrite hh, Compression.map2_length
      by (rewrite List.length_firstn, List.length_map, List.length_skipn; lia).
    rewrite List.length_firstn; lia.
  Qed.

  Lemma cround_complete :
    ∀ (s : cstate) (z : list F) (c : F) (h : nat),
    length (cgens s) = (2 * h)%nat ->
    length (cform s) = (2 * h)%nat ->
    length z = (2 * h)%nat ->
    gexp (cgens s) z @ gpow (caux s) (lin (cform s) z) = ctarget s ->
    gexp (cgens (cstep s (cmsg s z) c)) (cresp s z c)
      @ gpow (caux (cstep s (cmsg s z) c))
             (lin (cform (cstep s (cmsg s z) c)) (cresp s z c))
    = ctarget (cstep s (cmsg s z) c).
  Proof.
    intros s z c h hg hl hz hQ.
    assert (hh : Nat.div2 (length (cgens s)) = h)
      by (rewrite hg; eapply Nat.div2_double).
    assert (e1 : length (firstn h (cgens s)) = h)
      by (rewrite List.length_firstn; lia).
    assert (e2 : length (skipn h (cgens s)) = h)
      by (rewrite List.length_skipn; lia).
    assert (e3 : length (firstn h (cform s)) = h)
      by (rewrite List.length_firstn; lia).
    assert (e4 : length (skipn h (cform s)) = h)
      by (rewrite List.length_skipn; lia).
    assert (e5 : length (firstn h z) = h)
      by (rewrite List.length_firstn; lia).
    assert (e6 : length (skipn h z) = h)
      by (rewrite List.length_skipn; lia).
    (* split the commitment into its two halves *)
    rewrite <-(List.firstn_skipn h (cgens s)) in hQ.
    rewrite <-(List.firstn_skipn h (cform s)) in hQ.
    rewrite <-(List.firstn_skipn h z) in hQ.
    rewrite gexp_app in hQ by lia.
    rewrite lin_app in hQ by lia.
    unfold cstep, cmsg, cresp; cbn [cgens cform caux ctarget fst snd].
    rewrite hh.
    rewrite <-hQ.
    symmetry; rewrite associative.
    eapply round_complete; lia.
  Qed.

  (* the honest prover: challenges are consumed from a list *)
  Fixpoint compress_prove (mu : nat) (s : cstate) (z : list F)
    (cs : list F) : @transcript (G * G) F (list F) mu :=
    match mu with
    | 0%nat => z
    | S m =>
        let a := cmsg s z in
        let c := List.hd zero cs in
        (a, c, compress_prove m (cstep s a c) (cresp s z c) (List.tl cs))
    end.

  Theorem compress_complete :
    ∀ (mu : nat) (s : cstate) (z : list F) (cs : list F),
    length (cgens s) = Nat.pow 2 mu ->
    length (cform s) = Nat.pow 2 mu ->
    length z = Nat.pow 2 mu ->
    gexp (cgens s) z @ gpow (caux s) (lin (cform s) z) = ctarget s ->
    verify_fold cstep cbase mu s (compress_prove mu s z cs) = true.
  Proof.
    induction mu as [| mu ih]; intros s z cs hg hl hz hQ; cbn [compress_prove
      verify_fold].
    +
      unfold cbase.
      destruct (Nat.eq_dec (length z) (length (cgens s))) as [_ | hne];
      [| exfalso; eapply hne; lia].
      destruct (Gdec (gexp (cgens s) z @ gpow (caux s) (lin (cform s) z))
                     (ctarget s)) as [_ | hne]; [reflexivity |].
      exfalso; eapply hne; exact hQ.
    +
      cbn [Nat.pow] in hg, hl, hz.
      assert (hh : Nat.div2 (length (cgens s)) = Nat.pow 2 mu)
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
        eapply (cresp_length s z (List.hd zero cs) (Nat.pow 2 mu)); lia.
      ++
        eapply (cround_complete s z (List.hd zero cs) (Nat.pow 2 mu));
        (lia || exact hQ).
  Qed.


  (* ---------------- what the compression reveals ---------------- *)

  (*
    Pi_2 is not zero-knowledge on its own, and it is worth recording
    exactly how much it leaks rather than leaving that as folklore.

    Each round replaces z by z_L + c*z_R, which is linear in z, so after
    mu rounds the single remaining scalar is a fixed linear form applied
    to the original witness -- with coefficients the verifier can
    compute, since they are products of its own challenges.  That is
    `compress_final_linear' below.

    The consequence cuts both ways.  Standalone, Pi_2 hands the verifier
    L(z) for a known L, and at mu = 0 that is the witness itself
    (`compress_zero_reveals_witness').  Composed on top of the pivot
    Pi_0, whose response is already masked by the prover's randomness,
    the same fact is what makes the composition zero-knowledge: a linear
    form of a masked value is simulatable.  Building that composition is
    future work; see PLAN.md.
  *)

  Lemma lin_scale_coef :
    ∀ (ls zs : list F) (c : F),
    lin (List.map (fun x => mul c x) ls) zs = mul c (lin ls zs).
  Proof.
    induction ls as [| l ls ih]; intros [| z zs] c; cbn; try field.
    rewrite ih; field.
  Qed.

  (* the public coefficients the compression collapses the witness onto *)
  Fixpoint fold_coef (mu : nat) (cs : list F) : list F :=
    match mu with
    | 0%nat => [one]%list
    | S m =>
        let inner := fold_coef m (List.tl cs) in
        (inner ++ List.map (fun x => mul (List.hd zero cs) x) inner)%list
    end.

  Lemma fold_coef_length :
    ∀ (mu : nat) (cs : list F),
    List.length (fold_coef mu cs) = Nat.pow 2 mu.
  Proof.
    induction mu as [| mu ih]; intro cs; cbn [fold_coef Nat.pow];
    [reflexivity |].
    rewrite List.length_app, List.length_map, !ih; lia.
  Qed.

  (* stated so that cbn never has to unfold these fixpoints, which
     would replace them by their fix-terms and lose the rewrite target *)
  Lemma tr_last_succ :
    ∀ (m : nat) (p : @transcript (G * G) F (list F) (S m)),
    tr_last (S m) p = tr_last m (snd p).
  Proof. reflexivity. Qed.

  Lemma fold_coef_succ :
    ∀ (m : nat) (cs : list F),
    fold_coef (S m) cs
    = (fold_coef m (List.tl cs)
       ++ List.map (fun x => mul (List.hd zero cs) x)
            (fold_coef m (List.tl cs)))%list.
  Proof. reflexivity. Qed.

  Theorem compress_final_linear :
    ∀ (mu : nat) (s : cstate) (z cs : list F),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length z = Nat.pow 2 mu ->
    tr_last mu (compress_prove mu s z cs)
    = [lin (fold_coef mu cs) z]%list.
  Proof.
    induction mu as [| mu ih]; intros s z cs hg hz.
    +
      (* no rounds: the transcript is the witness *)
      cbn [tr_last compress_prove fold_coef].
      destruct z as [| z0 [| z1 zs]]; cbn in hz; try lia.
      cbn [lin]; f_equal; field.
    +
      cbn [Nat.pow] in hg, hz.
      assert (hh : Nat.div2 (List.length (cgens s)) = Nat.pow 2 mu)
        by (rewrite hg; eapply Nat.div2_double).
      assert (hgs : List.length (cgens (cstep s (cmsg s z)
                                          (List.hd zero cs)))
                    = Nat.pow 2 mu).
      {
        unfold cstep; cbn [cgens].
        rewrite hh, Compression.map2_length
          by (rewrite List.length_firstn, List.length_skipn; lia).
        rewrite List.length_firstn; lia.
      }
      assert (hzs : List.length (cresp s z (List.hd zero cs))
                    = Nat.pow 2 mu)
        by (eapply (cresp_length s z (List.hd zero cs) (Nat.pow 2 mu)); lia).
      change (tr_last (S mu) (compress_prove (S mu) s z cs))
        with (tr_last mu (compress_prove mu
                (cstep s (cmsg s z) (List.hd zero cs))
                (cresp s z (List.hd zero cs)) (List.tl cs))).
      rewrite (ih _ _ (List.tl cs) hgs hzs), fold_coef_succ.
      f_equal.
      (* one round of the fold, read off on the coefficients *)
      assert (hin : List.length (fold_coef mu (List.tl cs)) = Nat.pow 2 mu)
        by eapply fold_coef_length.
      assert (hL : List.length (List.firstn (Nat.pow 2 mu) z)
                   = Nat.pow 2 mu)
        by (rewrite List.length_firstn; lia).
      assert (hR : List.length (List.skipn (Nat.pow 2 mu) z)
                   = Nat.pow 2 mu)
        by (rewrite List.length_skipn; lia).
      unfold cresp; rewrite hh.
      rewrite lin_add by (rewrite ?List.length_map; lia).
      rewrite lin_scale.
      rewrite <-(List.firstn_skipn (Nat.pow 2 mu) z) at 3.
      rewrite lin_app by lia.
      rewrite lin_scale_coef.
      reflexivity.
  Qed.

  (* the degenerate case, stated so it cannot be overlooked *)
  Remark compress_zero_reveals_witness :
    ∀ (s : cstate) (z cs : list F), compress_prove 0 s z cs = z.
  Proof. reflexivity. Qed.


  (* ---------------- Pi_1 = Pi_2 o Pi_0 : the masking round ------------ *)

  (*
    The pivot Pi_0 proves knowledge of x and gamma with P = g^x h^gamma
    while revealing L(x).  Writing Q := P * k^{L(x)}, that statement is
    itself a cstate opening of dimension n+1, with generators g ++ [h],
    form L ++ [0] and witness x ++ [gamma].  So Pi_0's three-move
    protocol is the ordinary masking round *on a cstate*:

      prover   -> A = g^r k^{L(r)}          (r uniform)
      verifier -> c
      prover   -> zw = r + c*w
      both     -> Q' = A * Q^c

    and its verification says exactly that zw opens Q' against the same
    generators and form -- another cstate.  Pi_1 replaces the long
    final message zw by a run of Pi_2 on that folded statement.

    Keeping both rounds over cstate is what makes the composition
    cheap: the state type never changes, so `mstep' below is just
    another statement fold and Pi_2 plugs straight on.
  *)

  Definition mask_msg (s : cstate) (rw : list F) : G :=
    gexp (cgens s) rw @ gpow (caux s) (lin (cform s) rw).

  Definition mask_resp (w rw : list F) (c : F) : list F :=
    Compression.map2 add rw (List.map (fun x => mul c x) w).

  Definition mstep (s : cstate) (A : G) (c : F) : cstate :=
    mkstate (cgens s) (caux s) (cform s) (A @ gpow (ctarget s) c).

  Lemma mask_resp_length :
    ∀ (w rw : list F) (c : F),
    List.length rw = List.length w ->
    List.length (mask_resp w rw c) = List.length w.
  Proof.
    intros w rw c h; unfold mask_resp.
    rewrite Compression.map2_length by (rewrite List.length_map; lia).
    exact h.
  Qed.

  (* the masked response opens the folded statement *)
  Lemma mask_opens :
    ∀ (s : cstate) (w rw : list F) (c : F),
    List.length (cgens s) = List.length w ->
    List.length (cform s) = List.length w ->
    List.length rw = List.length w ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    gexp (cgens (mstep s (mask_msg s rw) c)) (mask_resp w rw c)
      @ gpow (caux (mstep s (mask_msg s rw) c))
             (lin (cform (mstep s (mask_msg s rw) c)) (mask_resp w rw c))
    = ctarget (mstep s (mask_msg s rw) c).
  Proof.
    intros s w rw c hg hl hr hopen.
    unfold mask_resp, mask_msg, mstep; cbn [cgens cform caux ctarget].
    rewrite gexp_add by (rewrite ?List.length_map; lia).
    rewrite lin_add by (rewrite ?List.length_map; lia).
    rewrite gexp_pow by lia.
    rewrite lin_scale.
    rewrite <-hopen.
    rewrite smul_distributive_vadd.
    rewrite <-smul_associative_fmul.
    rewrite smul_distributive_fadd.
    rewrite (@commutative F (@eq F) mul _ (lin (cform s) w) c).
    eapply gop_AC.
  Qed.

  (* ---------------- the protocol ---------------- *)

  Definition pi1_transcript (mu : nat) : Type :=
    (G * F * @transcript (G * G) F (list F) mu)%type.

  Definition pi1_prove (mu : nat) (s : cstate) (w rw : list F)
    (c : F) (cs : list F) : pi1_transcript mu :=
    let A := mask_msg s rw in
    (A, c, compress_prove mu (mstep s A c) (mask_resp w rw c) cs).

  Definition pi1_verify (mu : nat) (s : cstate)
    (t : pi1_transcript mu) : bool :=
    verify_fold cstep cbase mu
      (mstep s (fst (fst t)) (snd (fst t))) (snd t).

  Theorem pi1_complete :
    ∀ (mu : nat) (s : cstate) (w rw : list F) (c : F) (cs : list F),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length (cform s) = Nat.pow 2 mu ->
    List.length w = Nat.pow 2 mu ->
    List.length rw = Nat.pow 2 mu ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    pi1_verify mu s (pi1_prove mu s w rw c cs) = true.
  Proof.
    intros mu s w rw c cs hg hl hw hr hopen.
    unfold pi1_verify, pi1_prove; cbn [fst snd].
    eapply compress_complete.
    + unfold mstep; cbn [cgens]; lia.
    + unfold mstep; cbn [cform]; lia.
    + rewrite mask_resp_length; lia.
    + eapply mask_opens; lia || exact hopen.
  Qed.

  (* ---------------- perfect simulation ---------------- *)

  (* the first message, recomputed from the response and the statement
     alone -- no witness *)
  Definition mask_sim_msg (s : cstate) (zw : list F) (c : F) : G :=
    (gexp (cgens s) zw @ gpow (caux s) (lin (cform s) zw))
    @ ginv (gpow (ctarget s) c).

  Definition pi1_sim (mu : nat) (s : cstate) (zw : list F)
    (c : F) (cs : list F) : pi1_transcript mu :=
    let A := mask_sim_msg s zw c in
    (A, c, compress_prove mu (mstep s A c) zw cs).

  Lemma group_right_cancel :
    ∀ (a b d : G), a = b @ d -> b = a @ ginv d.
  Proof.
    intros a b d h; subst a.
    rewrite <-associative, right_inverse, right_identity; reflexivity.
  Qed.

  (* the honest first message is a function of the response *)
  Lemma mask_msg_determined :
    ∀ (s : cstate) (w rw : list F) (c : F),
    List.length (cgens s) = List.length w ->
    List.length (cform s) = List.length w ->
    List.length rw = List.length w ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    mask_msg s rw = mask_sim_msg s (mask_resp w rw c) c.
  Proof.
    intros s w rw c hg hl hr hopen.
    unfold mask_sim_msg.
    eapply group_right_cancel.
    pose proof (mask_opens s w rw c hg hl hr hopen) as h.
    unfold mstep in h; cbn [cgens cform caux ctarget] in h.
    exact h.
  Qed.

  (*
    Perfect zero knowledge, stated without a distribution layer: the
    honest transcript is *equal* to the simulated one on the
    corresponding response, and the simulator never sees the witness.
    Together with mask_resp_right and mask_resp_inj below -- for
    fixed w and c the
    map r |-> r + c*w is a bijection, so a uniform r gives a uniform
    response -- this is perfect special honest-verifier zero knowledge.

    Note what does the work.  Pi_2 contributes no randomness of its
    own: by compress_final_linear it is a deterministic public function
    of the response.  All the hiding is in the masking round, and this
    theorem says the compression carries none of it away.
  *)
  Theorem pi1_perfect_simulation :
    ∀ (mu : nat) (s : cstate) (w rw : list F) (c : F) (cs : list F),
    List.length (cgens s) = List.length w ->
    List.length (cform s) = List.length w ->
    List.length rw = List.length w ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    pi1_prove mu s w rw c cs = pi1_sim mu s (mask_resp w rw c) c cs.
  Proof.
    intros mu s w rw c cs hg hl hr hopen.
    unfold pi1_prove, pi1_sim.
    rewrite (mask_msg_determined s w rw c hg hl hr hopen).
    reflexivity.
  Qed.

  (* ---------------- the masking is a bijection ---------------- *)

  Lemma mask_resp_right :
    ∀ (w zw : list F) (c : F),
    List.length zw = List.length w ->
    mask_resp w
      (Compression.map2 sub zw (List.map (fun x => mul c x) w)) c = zw.
  Proof.
    intros w zw c h; unfold mask_resp.
    revert zw h; induction w as [| a w ih]; intros [| b zw] h;
    cbn in h |- *; try lia; [reflexivity |].
    rewrite (ih zw ltac:(lia)); f_equal; field.
  Qed.

  Lemma mask_resp_inj :
    ∀ (w rw rw' : list F) (c : F),
    List.length rw = List.length w ->
    List.length rw' = List.length w ->
    mask_resp w rw c = mask_resp w rw' c -> rw = rw'.
  Proof.
    intros w rw rw' c; revert rw rw'; unfold mask_resp.
    induction w as [| a w ih]; intros [| x rw] [| y rw'] h1 h2 he;
    cbn in h1, h2, he |- *; try lia; [reflexivity |].
    injection he as hx he'.
    rewrite (ih rw rw' ltac:(lia) ltac:(lia) he').
    f_equal.
    (* cancel the common summand *)
    replace x with (sub (add x (mul c a)) (mul c a)) by field.
    rewrite hx; field.
  Qed.


  (* ---------------- Pi_1 : special soundness ---------------- *)

  (*
    Two accepting Pi_1 transcripts sharing the first message, at
    distinct challenges, yield an opening of the original statement.
    This is the ordinary Schnorr extraction on the masking round, with
    Pi_2's own (3,...,3)-special soundness supplying the two openings
    it works from.
  *)

  Lemma pair_combine2 :
    ∀ (u v : G) (p q p' q' : F),
    ((gpow u p) @ (gpow v q)) @ ((gpow u p') @ (gpow v q'))
    = (gpow u (add p p')) @ (gpow v (add q q')).
  Proof.
    intros u v p q p' q'.
    rewrite !smul_distributive_fadd.
    eapply gop_AC.
  Qed.

  Lemma vandermonde2 :
    ∀ (c1 c2 : F), c1 <> c2 ->
    ∃ a1 a2 : F, add a1 a2 = zero
                 /\ add (mul a1 c1) (mul a2 c2) = one.
  Proof.
    intros c1 c2 h.
    pose proof (sub_neq_zero c1 c2 h) as hn.
    exists (inv (sub c1 c2)), (opp (inv (sub c1 c2))).
    split; field; exact hn.
  Qed.

  Lemma combine2 :
    ∀ (A Q : G) (c1 c2 a1 a2 : F),
    add a1 a2 = zero ->
    add (mul a1 c1) (mul a2 c2) = one ->
    (gpow (A @ (gpow Q c1)) a1) @ (gpow (A @ (gpow Q c2)) a2) = Q.
  Proof.
    intros A Q c1 c2 a1 a2 h0 h1.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    rewrite pair_combine2.
    assert (e1 : add (mul c1 a1) (mul c2 a2) = one)
      by (rewrite <-h1; field).
    rewrite h0, e1.
    rewrite field_zero, field_one, left_identity; reflexivity.
  Qed.

  Definition comb2 (b1 b2 : F) (z1 z2 : list F) : list F :=
    Compression.map2 add (List.map (fun z => mul b1 z) z1)
                         (List.map (fun z => mul b2 z) z2).

  Lemma comb2_length :
    ∀ (b1 b2 : F) (z1 z2 : list F),
    List.length z1 = List.length z2 ->
    List.length (comb2 b1 b2 z1 z2) = List.length z1.
  Proof.
    intros b1 b2 z1 z2 h; unfold comb2.
    rewrite Compression.map2_length by (rewrite !List.length_map; lia).
    rewrite List.length_map; reflexivity.
  Qed.

  Lemma gexp_comb2 :
    ∀ (gs : list G) (b1 b2 : F) (z1 z2 : list F),
    List.length gs = List.length z1 ->
    List.length z1 = List.length z2 ->
    gexp gs (comb2 b1 b2 z1 z2)
    = (gpow (gexp gs z1) b1) @ (gpow (gexp gs z2) b2).
  Proof.
    intros gs b1 b2 z1 z2 h1 h2; unfold comb2.
    rewrite gexp_add by (rewrite !List.length_map; lia).
    rewrite !gexp_pow by lia; reflexivity.
  Qed.

  Lemma lin_comb2 :
    ∀ (ls : list F) (b1 b2 : F) (z1 z2 : list F),
    List.length ls = List.length z1 ->
    List.length z1 = List.length z2 ->
    lin ls (comb2 b1 b2 z1 z2)
    = add (mul b1 (lin ls z1)) (mul b2 (lin ls z2)).
  Proof.
    intros ls b1 b2 z1 z2 h1 h2; unfold comb2.
    rewrite lin_add by (rewrite !List.length_map; lia).
    rewrite !lin_scale; reflexivity.
  Qed.

  Theorem mask_extract :
    ∀ (s : cstate) (z1 z2 : list F) (c1 c2 : F) (A : G),
    List.length (cgens s) = List.length z1 ->
    List.length (cform s) = List.length z1 ->
    List.length z1 = List.length z2 ->
    c1 <> c2 ->
    gexp (cgens s) z1 @ gpow (caux s) (lin (cform s) z1)
      = A @ gpow (ctarget s) c1 ->
    gexp (cgens s) z2 @ gpow (caux s) (lin (cform s) z2)
      = A @ gpow (ctarget s) c2 ->
    ∃ w : list F,
      List.length w = List.length z1 /\
      gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s.
  Proof.
    intros s z1 z2 c1 c2 A hg hl h12 hne e1 e2.
    destruct (vandermonde2 c1 c2 hne) as (a1 & a2 & v0 & v1).
    exists (comb2 a1 a2 z1 z2).
    split; [rewrite comb2_length; lia |].
    rewrite gexp_comb2 by lia.
    rewrite lin_comb2 by lia.
    rewrite <-(combine2 A (ctarget s) c1 c2 a1 a2 v0 v1).
    rewrite <-e1, <-e2.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    rewrite smul_distributive_fadd.
    rewrite (@commutative F (@eq F) mul _ (lin (cform s) z1) a1).
    rewrite (@commutative F (@eq F) mul _ (lin (cform s) z2) a2).
    eapply gop_AC.
  Qed.

  Theorem pi1_special_sound :
    ∀ (mu : nat) (s : cstate) (A : G) (c1 c2 : F)
      (t1 t2 : @ttree (G * G) F (list F) (List.repeat 3 mu)),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length (cform s) = Nat.pow 2 mu ->
    c1 <> c2 ->
    wf_tree (List.repeat 3 mu) t1 ->
    tree_accepting (List.repeat 3 mu)
      (verify_fold cstep cbase (List.length (List.repeat 3 mu))
         (mstep s A c1)) t1 ->
    wf_tree (List.repeat 3 mu) t2 ->
    tree_accepting (List.repeat 3 mu)
      (verify_fold cstep cbase (List.length (List.repeat 3 mu))
         (mstep s A c2)) t2 ->
    ∃ w : list F,
      List.length w = Nat.pow 2 mu /\
      gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s.
  Proof.
    intros mu s A c1 c2 t1 t2 hg hl hne hw1 ha1 hw2 ha2.
    assert (hd1 : cdim (List.repeat 3 mu) (mstep s A c1))
      by (eapply cdim_repeat; unfold mstep; cbn [cgens cform]; lia).
    assert (hd2 : cdim (List.repeat 3 mu) (mstep s A c2))
      by (eapply cdim_repeat; unfold mstep; cbn [cgens cform]; lia).
    destruct (compressed_special_sound mu (mstep s A c1) hd1 t1 hw1 ha1)
      as (z1 & hz1 & he1).
    destruct (compressed_special_sound mu (mstep s A c2) hd2 t2 hw2 ha2)
      as (z2 & hz2 & he2).
    unfold mstep in hz1, he1, hz2, he2;
    cbn [cgens cform caux ctarget] in hz1, he1, hz2, he2.
    destruct (mask_extract s z1 z2 c1 c2 A
                ltac:(lia) ltac:(lia) ltac:(lia) hne he1 he2)
      as (w & hwl & hwe).
    exists w; split; [lia | exact hwe].
  Qed.


  (* ---------------- arbitrary dimension, by padding ---------------- *)

  (*
    Everything above needs the dimension to be exactly 2^mu, because
    each round halves it.  Real statements do not oblige.  Rather than
    generalise the fold to odd lengths -- which would break
    round_extract's requirement that the two halves match -- we pad, as
    implementations do.

    Padding is free because it changes nothing: the extra generators are
    the identity and the extra form coefficients are zero, so the padded
    commitment is the same group element and the padded statement has
    exactly the same openings.  `vid_identity' -- gid^r = gid for every
    r -- is what makes this work in both directions, including for
    openings that put junk in the padded positions.
  *)

  Definition pad_gens (n : nat) (gs : list G) : list G :=
    (gs ++ List.repeat gid (n - List.length gs))%list.

  Definition pad_scal (n : nat) (l : list F) : list F :=
    (l ++ List.repeat zero (n - List.length l))%list.

  Lemma pad_gens_length :
    ∀ (n : nat) (gs : list G),
    (List.length gs <= n)%nat -> List.length (pad_gens n gs) = n.
  Proof.
    intros n gs h; unfold pad_gens.
    rewrite List.length_app, List.repeat_length; lia.
  Qed.

  Lemma pad_scal_length :
    ∀ (n : nat) (l : list F),
    (List.length l <= n)%nat -> List.length (pad_scal n l) = n.
  Proof.
    intros n l h; unfold pad_scal.
    rewrite List.length_app, List.repeat_length; lia.
  Qed.

  (* the padded positions contribute nothing, whatever is put in them *)
  Lemma gexp_pad_tail :
    ∀ (k : nat) (v : list F), gexp (List.repeat gid k) v = gid.
  Proof.
    induction k as [| k ih]; intros [| x v]; cbn [List.repeat gexp];
    try reflexivity.
    rewrite vid_identity, ih, left_identity; reflexivity.
  Qed.

  Lemma lin_pad_tail :
    ∀ (k : nat) (v : list F), lin (List.repeat zero k) v = zero.
  Proof.
    induction k as [| k ih]; intros [| x v]; cbn [List.repeat lin];
    try reflexivity.
    rewrite ih; field.
  Qed.

  Lemma gexp_pad :
    ∀ (n : nat) (gs : list G) (w : list F),
    (List.length gs <= n)%nat -> List.length w = n ->
    gexp (pad_gens n gs) w = gexp gs (List.firstn (List.length gs) w).
  Proof.
    intros n gs w hn hw; unfold pad_gens.
    rewrite <-(List.firstn_skipn (List.length gs) w) at 1.
    rewrite gexp_app by (rewrite List.length_firstn; lia).
    rewrite gexp_pad_tail, right_identity; reflexivity.
  Qed.

  Lemma lin_pad :
    ∀ (n : nat) (ls : list F) (w : list F),
    (List.length ls <= n)%nat -> List.length w = n ->
    lin (pad_scal n ls) w = lin ls (List.firstn (List.length ls) w).
  Proof.
    intros n ls w hn hw; unfold pad_scal.
    rewrite <-(List.firstn_skipn (List.length ls) w) at 1.
    rewrite lin_app by (rewrite List.length_firstn; lia).
    rewrite lin_pad_tail; field.
  Qed.

  Definition pad_state (n : nat) (s : cstate) : cstate :=
    mkstate (pad_gens n (cgens s)) (caux s)
            (pad_scal n (cform s)) (ctarget s).

  Lemma firstn_pad_scal :
    ∀ (n : nat) (w : list F) (m : nat),
    m = List.length w -> (m <= n)%nat ->
    List.firstn m (pad_scal n w) = w.
  Proof.
    intros n w m hm hn; subst m; unfold pad_scal.
    rewrite List.firstn_app, List.firstn_all, Nat.sub_diag; cbn.
    rewrite List.app_nil_r; reflexivity.
  Qed.

  (* an opening of the statement is an opening of its padding *)
  Theorem pad_open_fwd :
    ∀ (n : nat) (s : cstate) (w : list F),
    (List.length (cgens s) <= n)%nat ->
    List.length (cform s) = List.length (cgens s) ->
    List.length w = List.length (cgens s) ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    gexp (cgens (pad_state n s)) (pad_scal n w)
      @ gpow (caux (pad_state n s))
             (lin (cform (pad_state n s)) (pad_scal n w))
    = ctarget (pad_state n s).
  Proof.
    intros n s w hn hl hw hopen.
    unfold pad_state; cbn [cgens cform caux ctarget].
    assert (hpl : List.length (pad_scal n w) = n)
      by (eapply pad_scal_length; lia).
    rewrite gexp_pad by lia.
    rewrite lin_pad by lia.
    rewrite (firstn_pad_scal n w (List.length (cgens s)) ltac:(lia) hn).
    rewrite (firstn_pad_scal n w (List.length (cform s)) ltac:(lia)
               ltac:(lia)).
    exact hopen.
  Qed.

  (* and conversely, so extraction from the padding is extraction *)
  Theorem pad_open_bwd :
    ∀ (n : nat) (s : cstate) (w' : list F),
    (List.length (cgens s) <= n)%nat ->
    List.length (cform s) = List.length (cgens s) ->
    List.length w' = n ->
    gexp (cgens (pad_state n s)) w'
      @ gpow (caux (pad_state n s)) (lin (cform (pad_state n s)) w')
    = ctarget (pad_state n s) ->
    ∃ w : list F,
      List.length w = List.length (cgens s) /\
      gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s.
  Proof.
    intros n s w' hn hl hw' hopen.
    unfold pad_state in hopen; cbn [cgens cform caux ctarget] in hopen.
    rewrite gexp_pad in hopen by lia.
    rewrite lin_pad in hopen by lia.
    rewrite hl in hopen.
    exists (List.firstn (List.length (cgens s)) w').
    split; [rewrite List.length_firstn; lia | exact hopen].
  Qed.

  (* ---------------- the round count for a given dimension ---------- *)

  Definition rounds_for (n : nat) : nat := Nat.log2_up n.

  Lemma le_pow2_rounds_for :
    ∀ (n : nat), (n <= Nat.pow 2 (rounds_for n))%nat.
  Proof.
    intro n; unfold rounds_for.
    destruct n as [| [| m]].
    + cbn; lia.
    + cbn; lia.
    + pose proof (Nat.log2_up_spec (S (S m)) ltac:(lia)); lia.
  Qed.

  (*
    Pi_1 at any dimension: pad to 2^mu with mu = ceil(log2 n) and run.
    Completeness transfers by pad_open_fwd, and an extracted opening
    comes back by pad_open_bwd, so the padding is invisible from both
    sides.
  *)
  Theorem pi1_complete_any_dim :
    ∀ (s : cstate) (w rw : list F) (c : F) (cs : list F),
    List.length (cform s) = List.length (cgens s) ->
    List.length w = List.length (cgens s) ->
    List.length rw = List.length (cgens s) ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    pi1_verify (rounds_for (List.length (cgens s)))
      (pad_state (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
      (pi1_prove (rounds_for (List.length (cgens s)))
         (pad_state (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
         (pad_scal (Nat.pow 2 (rounds_for (List.length (cgens s)))) w)
         (pad_scal (Nat.pow 2 (rounds_for (List.length (cgens s)))) rw)
         c cs)
    = true.
  Proof.
    intros s w rw c cs hl hw hr hopen.
    pose proof (le_pow2_rounds_for (List.length (cgens s))) as hle.
    eapply pi1_complete.
    + unfold pad_state; cbn [cgens]; eapply pad_gens_length; lia.
    + unfold pad_state; cbn [cform]; eapply pad_scal_length; lia.
    + eapply pad_scal_length; lia.
    + eapply pad_scal_length; lia.
    + eapply pad_open_fwd; lia || exact hopen.
  Qed.

  (* soundness at any dimension: an extraction from the padded run is
     an extraction, by pad_open_bwd *)
  Theorem pi1_special_sound_any_dim :
    ∀ (s : cstate) (A : G) (c1 c2 : F)
      (t1 t2 : @ttree (G * G) F (list F)
                 (List.repeat 3 (rounds_for (List.length (cgens s))))),
    List.length (cform s) = List.length (cgens s) ->
    c1 <> c2 ->
    wf_tree (List.repeat 3 (rounds_for (List.length (cgens s)))) t1 ->
    tree_accepting (List.repeat 3 (rounds_for (List.length (cgens s))))
      (verify_fold cstep cbase
         (List.length (List.repeat 3 (rounds_for (List.length (cgens s)))))
         (mstep (pad_state
                   (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
                A c1)) t1 ->
    wf_tree (List.repeat 3 (rounds_for (List.length (cgens s)))) t2 ->
    tree_accepting (List.repeat 3 (rounds_for (List.length (cgens s))))
      (verify_fold cstep cbase
         (List.length (List.repeat 3 (rounds_for (List.length (cgens s)))))
         (mstep (pad_state
                   (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
                A c2)) t2 ->
    ∃ w : list F,
      List.length w = List.length (cgens s) /\
      gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s.
  Proof.
    intros s A c1 c2 t1 t2 hl hne hw1 ha1 hw2 ha2.
    pose proof (le_pow2_rounds_for (List.length (cgens s))) as hle.
    assert (hgp : List.length
                    (cgens (pad_state
                              (Nat.pow 2
                                 (rounds_for (List.length (cgens s)))) s))
                  = Nat.pow 2 (rounds_for (List.length (cgens s))))
      by (unfold pad_state; cbn [cgens]; eapply pad_gens_length; lia).
    assert (hfp : List.length
                    (cform (pad_state
                              (Nat.pow 2
                                 (rounds_for (List.length (cgens s)))) s))
                  = Nat.pow 2 (rounds_for (List.length (cgens s))))
      by (unfold pad_state; cbn [cform]; eapply pad_scal_length; lia).
    destruct (pi1_special_sound
                (rounds_for (List.length (cgens s)))
                (pad_state
                   (Nat.pow 2 (rounds_for (List.length (cgens s)))) s)
                A c1 c2 t1 t2 hgp hfp hne hw1 ha1 hw2 ha2)
      as (w & hwl & hwe).
    eapply (pad_open_bwd
              (Nat.pow 2 (rounds_for (List.length (cgens s)))) s w);
    [lia | exact hl | lia | exact hwe].
  Qed.


  (* ---------------- Fiat-Shamir: a compressed NIZK ---------------- *)

  (*
    MultiFiatShamir.v is generic over step and base; this instantiates
    it at the compression, and then at Pi_1, giving a non-interactive
    compressed proof.

    As in Nizk.v the hash is an abstract parameter, and the caller is
    responsible for baking the instance into it -- that is what makes
    the transform *strong*.  The prefix threading is what makes it
    multi-round sound in the sense of
    fs_msgs_determine_challenges: round i hashes everything sent
    before it, so a prover cannot regrind an earlier challenge without
    changing an earlier message.

    Note the prover cannot be MultiFiatShamir's generic `fs_prove',
    which recomputes its message from the hash prefix alone: the real
    compression message cmsg depends on the witness.  So the prover is
    defined here and related to the interactive one --
    cfs_prove_compress says it is exactly compress_prove run on the
    challenges the hash produces, which is what lets completeness be
    inherited rather than reproved.
  *)

  Context {Fdec : forall x y : F, {x = y} + {x <> y}}.

  #[local] Notation citem := (@item (G * G) F (list F)).

  Variable chash : list citem -> F.

  (* Cdec is implicit in fs_verify and not inferable from its
     arguments, so it is pinned here once *)
  #[local] Notation cfsver :=
    (@fs_verify cstate (G * G) F (list F) Fdec cstep cbase chash).

  Fixpoint cfs_chals (mu : nat) (s : cstate) (z : list F)
    (pre : list citem) : list F :=
    match mu with
    | 0%nat => []%list
    | S m =>
        let a := cmsg s z in
        let c := chash (pre ++ [IMsg a])%list in
        (c :: cfs_chals m (cstep s a c) (cresp s z c)
                (pre ++ [IMsg a; IChal c])%list)%list
    end.

  Fixpoint cfs_prove (mu : nat) (s : cstate) (z : list F)
    (pre : list citem) : @transcript (G * G) F (list F) mu :=
    match mu with
    | 0%nat => z
    | S m =>
        let a := cmsg s z in
        let c := chash (pre ++ [IMsg a])%list in
        (a, c, cfs_prove m (cstep s a c) (cresp s z c)
                 (pre ++ [IMsg a; IChal c])%list)
    end.

  Lemma cfs_prove_compress :
    ∀ (mu : nat) (s : cstate) (z : list F) (pre : list citem),
    cfs_prove mu s z pre = compress_prove mu s z (cfs_chals mu s z pre).
  Proof.
    induction mu as [| mu ih]; intros s z pre;
    cbn [cfs_prove cfs_chals compress_prove List.hd List.tl];
    [reflexivity |].
    rewrite ih; reflexivity.
  Qed.

  (* the transform returns the same bit as the interactive verifier *)
  Theorem cfs_verify_prove :
    ∀ (mu : nat) (s : cstate) (z : list F) (pre : list citem),
    cfsver mu s pre (cfs_prove mu s z pre)
    = verify_fold cstep cbase mu s (cfs_prove mu s z pre).
  Proof.
    induction mu as [| mu ih]; intros s z pre; cbn [cfs_prove]; [reflexivity |].
    cbn [fs_verify verify_fold fst snd].
    destruct (Fdec (chash (pre ++ [IMsg (cmsg s z)])%list)
                   (chash (pre ++ [IMsg (cmsg s z)])%list)) as [_ | hn];
    [| exfalso; eapply hn; reflexivity].
    eapply ih.
  Qed.

  Theorem cfs_complete :
    ∀ (mu : nat) (s : cstate) (z : list F) (pre : list citem),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length (cform s) = Nat.pow 2 mu ->
    List.length z = Nat.pow 2 mu ->
    gexp (cgens s) z @ gpow (caux s) (lin (cform s) z) = ctarget s ->
    cfsver mu s pre (cfs_prove mu s z pre) = true.
  Proof.
    intros mu s z pre hg hl hz hopen.
    rewrite cfs_verify_prove, cfs_prove_compress.
    eapply compress_complete; assumption.
  Qed.

  (* ---------------- the same for Pi_1 ---------------- *)

  (* the masking message is a single group element; it enters the hash
     alphabet as (A, gid), an injective encoding, so binding is
     unaffected *)
  Definition mask_item (A : G) : citem := IMsg (A, gid).

  Lemma mask_item_inj : ∀ (A B : G), mask_item A = mask_item B -> A = B.
  Proof.
    intros A B h; unfold mask_item in h.
    inversion h; reflexivity.
  Qed.

  Definition pi1_fs_prove (mu : nat) (s : cstate) (w rw : list F)
    (pre : list citem) : pi1_transcript mu :=
    let A := mask_msg s rw in
    let c := chash (pre ++ [mask_item A])%list in
    (A, c, cfs_prove mu (mstep s A c) (mask_resp w rw c)
             (pre ++ [mask_item A; IChal c])%list).

  Definition pi1_fs_verify (mu : nat) (s : cstate) (pre : list citem)
    (t : pi1_transcript mu) : bool :=
    if Fdec (snd (fst t))
            (chash (pre ++ [mask_item (fst (fst t))])%list)
    then cfsver mu
           (mstep s (fst (fst t)) (snd (fst t)))
           (pre ++ [mask_item (fst (fst t)); IChal (snd (fst t))])%list
           (snd t)
    else false.

  Theorem pi1_fs_complete :
    ∀ (mu : nat) (s : cstate) (w rw : list F) (pre : list citem),
    List.length (cgens s) = Nat.pow 2 mu ->
    List.length (cform s) = Nat.pow 2 mu ->
    List.length w = Nat.pow 2 mu ->
    List.length rw = Nat.pow 2 mu ->
    gexp (cgens s) w @ gpow (caux s) (lin (cform s) w) = ctarget s ->
    pi1_fs_verify mu s pre (pi1_fs_prove mu s w rw pre) = true.
  Proof.
    intros mu s w rw pre hg hl hw hr hopen.
    unfold pi1_fs_verify, pi1_fs_prove; cbn [fst snd].
    destruct (Fdec (chash (pre ++ [mask_item (mask_msg s rw)])%list)
                   (chash (pre ++ [mask_item (mask_msg s rw)])%list))
      as [_ | hn]; [| exfalso; eapply hn; reflexivity].
    eapply cfs_complete.
    + unfold mstep; cbn [cgens]; lia.
    + unfold mstep; cbn [cform]; lia.
    + rewrite mask_resp_length; lia.
    + eapply mask_opens; lia || exact hopen.
  Qed.

  (* binding, inherited: equal messages force equal challenges *)
  Corollary cfs_binding :
    ∀ (mu : nat) (s s' : cstate) (pre : list citem)
      (t t' : @transcript (G * G) F (list F) mu),
    cfsver mu s pre t = true ->
    cfsver mu s' pre t' = true ->
    tr_msgs mu t = tr_msgs mu t' ->
    tr_same_prefix mu t t'.
  Proof.
    intros mu s s' pre t t' h1 h2 hm.
    eapply (@fs_msgs_determine_challenges cstate (G * G) F (list F)
              Fdec cstep cbase chash mu s s' pre);
    assumption.
  Qed.

End CompressedProtocol.

