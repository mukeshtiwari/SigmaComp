From Stdlib Require Import Setoid
  Lia Vector Utf8 Bool.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Utility Require Import
  Util.
From Compiler Require Import
  LinearRelation Composition Nizk.
From Typed Require Import
  Session Package CompTyped.

Import VectorNotations.

(*
  Three sanity checks of CompTyped.interp, over an abstract group
  (no concrete instance, nothing from src/Examples):

    schnorr          one leaf, one equation:    h = g ^ x
    chaum_pedersen   one leaf, two equations:   h₁ = g₁ ^ x ∧ h₂ = g₂ ^ x
                     (the EQ case)
    schnorr_or       CDS OR of two Schnorr leaves

  For each one this file states
  - the carrier types interp computes (witness, announcement,
    challenge, response, randomness), all by reflexivity, and
  - the relation the package proves, in its textbook form (via the
    instance lemmas of LinearRelation.v).

  The interesting line is the OR: its response type
  Vector.t F 1 * Vector.t F 1 * F carries the left sub-challenge, and
  its randomness type is the same as its response type — the prover's
  randomness contains the simulator's.

  Nothing new is proved about these protocols: completeness, special
  soundness and transcript-level SHVZK are the fields of the package
  that interp returns.
*)
Section Examples.

  (* Underlying Field of Vector Space *)
  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  (* Vector Element *)
  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  Context
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  (* A duplicate-free enumeration of the field. *)
  Context
    (lf : list F) (Hlfn : lf <> List.nil)
    (Hnd : List.NoDup lf) (Hall : ∀ x : F, List.In x lf).

  #[local] Infix "^" := gpow.

  #[local] Notation interpC :=
    (@interp F zero one add mul sub div opp inv Fdec
      G gid ginv gop gpow Gdec Hvec lf Hlfn Hnd Hall).

  (* ---------------- Schnorr ---------------- *)

  Definition schnorr (g h : G) : @comp_rel G :=
    Leaf 1 1 [[g]] [h].

  Lemma schnorr_carriers :
    ∀ (g h : G),
    pk_wit (interpC (schnorr g h)) = Vector.t F 1 ∧
    pk_ann (interpC (schnorr g h)) = Vector.t G 1 ∧
    pk_chal (interpC (schnorr g h)) = F ∧
    pk_resp (interpC (schnorr g h)) = Vector.t F 1 ∧
    pk_rand (interpC (schnorr g h)) = Vector.t F 1.
  Proof.
    intros *.
    repeat split; reflexivity.
  Qed.

  Lemma schnorr_rel :
    ∀ (g h : G) (x : F),
    pk_rel (interpC (schnorr g h)) [x] <-> h = g ^ x.
  Proof.
    intros *; cbn.
    eapply schnorr_instance.
  Qed.

  (* ---------------- Chaum-Pedersen (EQ) ---------------- *)

  Definition chaum_pedersen (g₁ g₂ h₁ h₂ : G) : @comp_rel G :=
    Leaf 2 1 [[g₁]; [g₂]] [h₁; h₂].

  Lemma chaum_pedersen_carriers :
    ∀ (g₁ g₂ h₁ h₂ : G),
    pk_wit (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) = Vector.t F 1 ∧
    pk_ann (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) = Vector.t G 2 ∧
    pk_chal (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) = F ∧
    pk_resp (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) = Vector.t F 1 ∧
    pk_rand (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) = Vector.t F 1.
  Proof.
    intros *.
    repeat split; reflexivity.
  Qed.

  Lemma chaum_pedersen_rel :
    ∀ (g₁ g₂ h₁ h₂ : G) (x : F),
    pk_rel (interpC (chaum_pedersen g₁ g₂ h₁ h₂)) [x] <->
    h₁ = g₁ ^ x ∧ h₂ = g₂ ^ x.
  Proof.
    intros *; cbn.
    eapply chaum_pedersen_instance.
  Qed.

  (* ---------------- CDS OR of two Schnorr leaves ---------------- *)

  Definition schnorr_or (g h₁ h₂ : G) : @comp_rel G :=
    COr (schnorr g h₁) (schnorr g h₂).

  Lemma schnorr_or_carriers :
    ∀ (g h₁ h₂ : G),
    pk_wit (interpC (schnorr_or g h₁ h₂)) =
      (Vector.t F 1 + Vector.t F 1)%type ∧
    pk_ann (interpC (schnorr_or g h₁ h₂)) =
      (Vector.t G 1 * Vector.t G 1)%type ∧
    pk_chal (interpC (schnorr_or g h₁ h₂)) = F ∧
    pk_resp (interpC (schnorr_or g h₁ h₂)) =
      (Vector.t F 1 * Vector.t F 1 * F)%type ∧
    pk_rand (interpC (schnorr_or g h₁ h₂)) =
      (Vector.t F 1 * Vector.t F 1 * F)%type.
  Proof.
    intros *.
    repeat split; reflexivity.
  Qed.

  Lemma schnorr_or_rel_left :
    ∀ (g h₁ h₂ : G) (x : F),
    pk_rel (interpC (schnorr_or g h₁ h₂)) (inl [x]) <-> h₁ = g ^ x.
  Proof.
    intros *; cbn.
    eapply schnorr_instance.
  Qed.

  Lemma schnorr_or_rel_right :
    ∀ (g h₁ h₂ : G) (x : F),
    pk_rel (interpC (schnorr_or g h₁ h₂)) (inr [x]) <-> h₂ = g ^ x.
  Proof.
    intros *; cbn.
    eapply schnorr_instance.
  Qed.

End Examples.
