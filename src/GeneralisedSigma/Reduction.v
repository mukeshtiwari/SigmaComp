From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From GeneralisedSigma Require Import Compression Amortise Binding.

Import ListNotations.

(*
  The paper's Pi_1: the reduction from R_1 to R_2
  (Attema-Cramer, Section 4.1, Protocol 3, Lemma 1).

  R_1 is a commitment together with a *claimed value* of a linear form:

      P = g^z  and  L(z) = y.

  R_2 folds the value into the commitment using an extra generator k:

      Q = g^z * k^{L(z)}.

  This development's `cstate' is already in R_2 form -- its target is
  gexp gens z @ aux ^ (lin form z) -- so the reduction was assumed
  rather than proved.  This file supplies it.

  Naming: the paper's Pi_1 is *this* protocol, a 2-move reduction.
  CompressedProtocol.pi1 is a different object, the masking
  composition Pi_2 . Pi_0.  Two protocols, one name; they are kept
  apart here by calling this one `red' throughout.

  The soundness argument is the paper's, and it lands exactly on the
  binding machinery: two accepting transcripts at distinct challenges
  rearrange into a *collision* on the extended generator list
  gs ++ [k], so Binding.opening_unique finishes it.  The paper says
  "either we have found a non-trivial discrete log relation, or ..."
  -- and no_relation is the hypothesis that rules out the first branch.
*)

Section Reduction.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field reduction_field : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexpF := (@Compression.gexp F G gid gop gpow).
  #[local] Notation linF := (@Compression.lin F zero add mul).
  #[local] Notation pscaleF := (@pscale F mul).

  (* ---------------- the two relations ---------------- *)

  Definition r1_holds (gs : list G) (P : G) (ls : list F) (y : F)
    (z : list F) : Prop :=
    gexpF gs z = P /\ linF ls z = y.

  (* the challenge-dependent R_2 instance the reduction produces *)
  Definition red_form (ls : list F) (c : F) : list F := pscaleF c ls.
  Definition red_target (P k : G) (y c : F) : G := P @ (k ^ (c * y)).

  Definition r2_holds (gs : list G) (k : G) (ls : list F) (P : G)
    (y c : F) (z : list F) : Prop :=
    gexpF gs z @ (k ^ (linF (red_form ls c) z)) = red_target P k y c.

  (* ---------------- completeness ---------------- *)

  Theorem red_complete :
    ∀ (gs : list G) (k : G) (ls : list F) (P : G) (y : F) (z : list F),
    r1_holds gs P ls y z ->
    ∀ c : F, r2_holds gs k ls P y c z.
  Proof.
    intros gs k ls P y z (hP & hy) c.
    unfold r2_holds, red_form, red_target.
    rewrite lin_pscale, hy, hP; reflexivity.
  Qed.

  (* ---------------- plumbing ---------------- *)

  Lemma gexp_app :
    ∀ (gs hs : list G) (ds es : list F),
    List.length gs = List.length ds ->
    gexpF (gs ++ hs)%list (ds ++ es)%list
    = (gexpF gs ds) @ (gexpF hs es).
  Proof.
    induction gs as [| g gs ih]; intros hs [| d ds] es h;
    cbn in h |- *; try lia.
    + rewrite left_identity; reflexivity.
    + rewrite (ih hs ds es ltac:(lia)), associative; reflexivity.
  Qed.

  Lemma gexp_single :
    ∀ (k : G) (e : F), gexpF [k]%list [e]%list = k ^ e.
  Proof.
    intros k e; cbn [Compression.gexp]; eapply right_identity.
  Qed.

  Lemma app_split_eq :
    ∀ (A : Type) (l1 l2 r1 r2 : list A),
    List.length l1 = List.length r1 ->
    (l1 ++ l2)%list = (r1 ++ r2)%list -> l1 = r1 /\ l2 = r2.
  Proof.
    induction l1 as [| x l1 ih]; intros l2 [| y r1] r2 hlen h;
    cbn in hlen |- *; try lia.
    + split; [reflexivity | exact h].
    +
      injection h; intros h2 h1; subst y.
      destruct (ih l2 r1 r2 ltac:(lia) h2) as [ha hb]; subst.
      split; reflexivity.
  Qed.

  (* ---------------- soundness ---------------- *)

  (*
    Lemma 1.  Two accepting transcripts at distinct challenges give a
    witness for R_1 -- unless the prover knows a relation among
    gs ++ [k], which `no_relation' excludes.

    The rearrangement is the paper's: multiply the first equation by
    k^{c2*y} and the second by k^{c1*y}.  The right-hand sides become
    equal, so the left-hand sides are a collision on gs ++ [k].
  *)
  Theorem red_sound :
    ∀ (gs : list G) (k : G) (ls : list F) (P : G) (y c1 c2 : F)
      (z1 z2 : list F),
    @no_relation F zero G gid gop gpow (gs ++ [k])%list ->
    List.length gs = List.length z1 ->
    List.length z1 = List.length z2 ->
    c1 <> c2 ->
    r2_holds gs k ls P y c1 z1 ->
    r2_holds gs k ls P y c2 z2 ->
    r1_holds gs P ls y z1.
  Proof.
    intros gs k ls P y c1 c2 z1 z2 hnr hg hz hne h1 h2.
    unfold r2_holds, red_form, red_target in h1, h2.
    rewrite lin_pscale in h1, h2.
    (* both sides, multiplied through: a collision on gs ++ [k] *)
    assert (hcol :
      gexpF (gs ++ [k])%list (z1 ++ [c1 * linF ls z1 + c2 * y])%list
      = gexpF (gs ++ [k])%list (z2 ++ [c2 * linF ls z2 + c1 * y])%list).
    {
      rewrite !gexp_app by lia.
      rewrite !gexp_single, !smul_distributive_fadd.
      rewrite !associative.
      rewrite h1, h2, <-!associative, <-!smul_distributive_fadd.
      f_equal; f_equal; field.
    }
    (* binding: the two openings coincide *)
    assert (heq :
      (z1 ++ [c1 * linF ls z1 + c2 * y])%list
      = (z2 ++ [c2 * linF ls z2 + c1 * y])%list).
    {
      eapply (opening_unique (gs ++ [k])%list); try assumption.
      + rewrite !List.length_app; cbn [List.length]; lia.
      + rewrite !List.length_app; cbn [List.length]; lia.
    }
    destruct (app_split_eq F z1 _ z2 _ hz heq) as [hzz hlast].
    subst z2.
    injection hlast; intro hl.
    (* c1 L + c2 y = c2 L + c1 y  and  c1 <> c2  force L = y *)
    assert (hy : linF ls z1 = y).
    {
      assert (hd : (c1 - c2) * (linF ls z1 - y) = zero)
        by (replace ((c1 - c2) * (linF ls z1 - y))
            with ((c1 * linF ls z1 + c2 * y)
                  - (c2 * linF ls z1 + c1 * y)) by field;
            rewrite hl; field).
      destruct (mul_zero_factor (Fdec := Fdec) _ _ hd) as [hc | hv].
      +
        exfalso; eapply hne.
        replace c1 with ((c1 - c2) + c2) by field; rewrite hc; field.
      +
        replace (linF ls z1) with ((linF ls z1 - y) + y) by field.
        rewrite hv; field.
    }
    split; [| exact hy].
    (* and then the commitment opens *)
    rewrite hy in h1.
    eapply (gop_cancel_r _ _ (k ^ (c1 * y))); exact h1.
  Qed.

End Reduction.
