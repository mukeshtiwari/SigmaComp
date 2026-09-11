From Stdlib Require Import Utf8 List Lia Vector.
From Algebra Require Import Hierarchy Group Monoid Field Vector_space.
From Utility Require Import Util.
From Crypto Require Import Sigma.
From Compiler Require Import LinearRelation Composition.

Import VectorNotations.

(*
  Stage 2: the pivotal Sigma-protocol Pi_0 of Attema-Cramer.

  Pi_0 opens one public linear form on a compactly committed vector:
  given a Pedersen vector commitment P = g^x * h^rho to a long secret x
  and a public linear form L, prove knowledge of x while revealing
  L(x) and nothing else.

  The point of this stage is that *no new protocol is needed*.  The
  pivot is a two-equation leaf of the existing compiler:

    row 1 :  P = h^rho * prod g_i^{x_i}      (the commitment)
    row 2 :  Y = g0^{L(x)}                   (the linear form, as a
                                              group equation)

  Writing L(x) = y as the group equation Y = g0^{L(x)} costs nothing:
  in a group of prime order, exponentiation by a fixed base is
  injective, so the verifier's check g0^{L(z)} = g0^{y'} * Y^c is
  equivalent to the scalar check L(z) = y' + c*y that the paper states.
  The blinding scalar rho carries coefficient gid in the second row, so
  it does not appear in the form.

  Consequently completeness, special soundness and SHVZK of the pivot
  are instances of the generic theorems in Composition.v, and the
  extraction of Stage 1 applies unchanged.  This validates the Stage 1
  design decision: the pivot needs no relation-indexed transcript type.
*)

Section Pivot.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.
  Context
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  (* NB: Composition.v already binds the name row_evalC (with n
     applied), so spell the application out here. *)
  #[local] Notation rowev n row xs := (@row_eval F G gid gop gpow n row xs).

  (* The linear form, in the shape row_eval_pow_row produces. *)
  Definition Lform {n : nat} (l x : Vector.t F n) : F :=
    Vector.fold_right (fun '(a, v) acc => add (mul a v) acc)
      (zip_with (@pair F F) l x) zero.

  (* The pivot relation: a two-equation leaf over n+1 secrets,
     the blinding scalar first. *)
  Definition pivot_rel {n : nat}
    (g : Vector.t G n) (h g0 : G) (l : Vector.t F n) (P Y : G) :
    @comp_rel G :=
    Leaf 2 (S n)
      [ (h :: g) ; (gid :: Vector.map (gpow g0) l) ]
      [ P ; Y ].

  Definition pivot_witness {n : nat} (rho : F) (x : Vector.t F n) :
    Vector.t F (S n) := rho :: x.

  (* The compiled relation says exactly what the pivot claims. *)
  Theorem pivot_rel_correct :
    ∀ (n : nat) (g : Vector.t G n) (h g0 : G) (l : Vector.t F n)
      (P Y : G) (rho : F) (x : Vector.t F n),
    @comp_rel_holds F G gid gop gpow (pivot_rel g h g0 l P Y)
      (pivot_witness rho x)
    <-> ( gop (gpow h rho) (rowev n g x) = P
          /\ gpow g0 (Lform l x) = Y ).
  Proof.
    intros *; cbn [comp_rel_holds pivot_rel pivot_witness].
    unfold mat_eval; cbn [Vector.map].
    unfold pivot_witness.
    rewrite !row_eval_cons.
    rewrite row_eval_pow_row.
    split.
    +
      intro heq.
      split.
      ++ exact (f_equal (fun v => Vector.hd v) heq).
      ++
        pose proof (f_equal (fun v => Vector.hd (Vector.tl v)) heq) as h2.
        cbn in h2.
        rewrite vid_identity, left_identity in h2.
        unfold Lform; exact h2.
    +
      intros (h1 & h2).
      assert (hg : gop (gpow gid rho)
        (gpow g0 (Vector.fold_right
           (fun '(a, v) acc => add (mul a v) acc)
           (zip_with (@pair F F) l x) zero)) = Y).
      {
        rewrite vid_identity, left_identity.
        unfold Lform in h2; exact h2.
      }
      rewrite h1, hg; reflexivity.
  Qed.

  (* Completeness, special soundness and SHVZK come free: the pivot is
     a comp_rel, so the generic theorems apply verbatim. *)
  Corollary pivot_completeness :
    ∀ (n : nat) (g : Vector.t G n) (h g0 : G) (l : Vector.t F n)
      (P Y : G) (w : @comp_witness F G (pivot_rel g h g0 l P Y))
      (s : @comp_rand F G (pivot_rel g h g0 l P Y)) (c : F),
    @comp_rel_holds F G gid gop gpow (pivot_rel g h g0 l P Y) w ->
    @comp_verify F sub G gid gop gpow Gdec (pivot_rel g h g0 l P Y) c
      (@comp_prove F add mul sub opp G gid gop gpow
         (pivot_rel g h g0 l P Y) w s c) = true.
  Proof.
    intros *.
    eapply (@comp_completeness F zero one add mul sub div opp inv
      G gid ginv gop gpow Gdec Hvec).
  Qed.

  Corollary pivot_special_soundness :
    ∀ (n : nat) (g : Vector.t G n) (h g0 : G) (l : Vector.t F n)
      (P Y : G) (c c' : F)
      (t t' : @comp_transcript F G (pivot_rel g h g0 l P Y)),
    c <> c' ->
    @comp_same_announcement F G (pivot_rel g h g0 l P Y) t t' ->
    @comp_verify F sub G gid gop gpow Gdec (pivot_rel g h g0 l P Y) c t = true ->
    @comp_verify F sub G gid gop gpow Gdec (pivot_rel g h g0 l P Y) c' t' = true ->
    ∃ w, @comp_rel_holds F G gid gop gpow (pivot_rel g h g0 l P Y) w.
  Proof.
    intros *.
    eapply (@comp_special_soundness F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Gdec Hvec).
  Qed.

  Corollary pivot_zk :
    ∀ (n : nat) (g : Vector.t G n) (h g0 : G) (l : Vector.t F n)
      (P Y : G) (lf : list F) (Hlfn : lf <> List.nil)
      (w : @comp_witness F G (pivot_rel g h g0 l P Y)) (c : F),
    @comp_rel_holds F G gid gop gpow (pivot_rel g h g0 l P Y) w ->
    List.map (fun '(t, p) =>
      (@comp_verify F sub G gid gop gpow Gdec (pivot_rel g h g0 l P Y) c t, p))
      (@comp_real_distribution F add mul sub opp G gid gop gpow
         lf Hlfn (pivot_rel g h g0 l P Y) w c) =
    List.map (fun '(t, p) =>
      (@comp_verify F sub G gid gop gpow Gdec (pivot_rel g h g0 l P Y) c t, p))
      (@comp_simulator_distribution F sub opp G gid gop gpow
         lf Hlfn (pivot_rel g h g0 l P Y) c).
  Proof.
    intros *.
    eapply (@comp_special_honest_verifier_zkp F zero one add mul sub div
      opp inv G gid ginv gop gpow Gdec Hvec).
  Qed.

End Pivot.
