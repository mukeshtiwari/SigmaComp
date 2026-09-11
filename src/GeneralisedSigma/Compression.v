From Stdlib Require Import Utf8 List Lia Permutation setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.

Import ListNotations.

(*
  Stage 3: the compression mechanism (Attema-Cramer, Protocol 4).

  The compressed pivot Pi_2 proves knowledge of z with

      Q = g^z * k^{L(z)}

  for a generator vector g, an auxiliary generator k and a public linear
  form L.  One round halves the dimension:

      prover  ->  A = g_R^{z_L} * k^{L_R(z_L)},
                  B = g_L^{z_R} * k^{L_L(z_R)}
      verifier -> c
      prover  ->  z' = z_L + c*z_R
      both    ->  g' = g_L^c * g_R      (componentwise)
                  Q' = A * Q^c * B^{c^2}
                  L' = c*L_L + L_R

  and the protocol recurses on (g', Q', L'; z') until the dimension is
  small.  Because the prover sends exactly two group elements per round,
  the transcript types of Rounds.v apply and the statement folding is
  the `step' of Folding.v -- this is the Stage 1 decision in action.

  This file develops the algebraic layer over *lists* rather than
  dependent vectors: halving is firstn/skipn, which is far more
  tractable than Vector.splitat, and the length side conditions are
  carried explicitly.

  Status: complete and axiom-free.  The multi-exponentiation layer, the
  folding identities, round_complete (Q' = gexp g' z' * k^{L'(z')} for
  the honest prover) and round_extract (three accepting transcripts at
  distinct challenges yield an opening of the *unfolded* statement, by
  inverting the 3x3 Vandermonde matrix in the challenges -- this is
  exactly why k_i = 3) are all proved here.  CompressedProtocol.v then
  feeds round_extract into Folding.fold_tree_sound_inv to obtain
  (3,...,3)-special soundness for the whole mu-round protocol.
*)

Section Compression.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Add Field cfield : (@field_theory_for_stdlib_tactic F
    (@eq F) zero one opp add mul sub inv div vector_space_field).

  #[local] Infix "*" := mul.
  #[local] Infix "+" := add.
  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).

  Fixpoint map2 {A B C : Type} (f : A -> B -> C)
    (l1 : list A) (l2 : list B) : list C :=
    match l1, l2 with
    | (a :: l1')%list, (b :: l2')%list => (f a b :: map2 f l1' l2')%list
    | _, _ => []%list
    end.

  Lemma map2_length :
    ∀ (A B C : Type) (f : A -> B -> C) (l1 : list A) (l2 : list B),
    length l1 = length l2 -> length (map2 f l1 l2) = length l1.
  Proof.
    induction l1 as [| a l1 ih]; intros [| b l2] h; cbn in h |- *;
    try lia.
    rewrite ih by lia; reflexivity.
  Qed.

  (* multi-exponentiation, and the linear form as a coefficient list *)
  Fixpoint gexp (gs : list G) (zs : list F) : G :=
    match gs, zs with
    | (g :: gs')%list, (z :: zs')%list => (g ^ z) @ gexp gs' zs'
    | _, _ => gid
    end.

  Fixpoint lin (ls zs : list F) : F :=
    match ls, zs with
    | (l :: ls')%list, (z :: zs')%list => l * z + lin ls' zs'
    | _, _ => zero
    end.

  (* rearrangement in the commutative group *)
  Lemma gop_AC : ∀ (a b c d : G), (a @ b) @ (c @ d) = (a @ c) @ (b @ d).
  Proof.
    intros a b c d.
    rewrite <-!associative.
    f_equal.
    rewrite !associative.
    f_equal.
    eapply commutative.
  Qed.

  (* An AC normaliser for products in the commutative group: fold a
     product into gprod and reorder it by a permutation.  This keeps
     round completeness free of hand-written rewrite chains. *)
  Definition gprod (l : list G) : G := List.fold_right gop gid l.

  Lemma gprod_cons : ∀ (x : G) (l : list G), gprod (x :: l)%list = x @ gprod l.
  Proof. reflexivity. Qed.

  Lemma gop_swap : ∀ (a b r : G), a @ (b @ r) = b @ (a @ r).
  Proof.
    intros a b r.
    rewrite !associative.
    f_equal.
    eapply commutative.
  Qed.

  Lemma gprod_perm :
    ∀ (l1 l2 : list G), Permutation l1 l2 -> gprod l1 = gprod l2.
  Proof.
    intros l1 l2 hp.
    induction hp as [| x l l' hp ih | x y l | l1 l2 l3 hp1 ih1 hp2 ih2].
    + reflexivity.
    + rewrite !gprod_cons; rewrite ih; reflexivity.
    + rewrite !gprod_cons; eapply gop_swap.
    + rewrite ih1; exact ih2.
  Qed.

  Lemma gexp_pow :
    ∀ (gs : list G) (zs : list F) (c : F),
    length gs = length zs ->
    gexp gs (List.map (fun z => c * z) zs) = (gexp gs zs) ^ c.
  Proof.
    induction gs as [| g gs ih]; intros [| z zs] c hlen; cbn in hlen |- *.
    + rewrite vid_identity; reflexivity.
    + lia.
    + lia.
    +
      rewrite ih by lia.
      rewrite smul_distributive_vadd.
      f_equal.
      rewrite <-!smul_associative_fmul.
      f_equal.
      field.
  Qed.

  Lemma gexp_app :
    ∀ (g1 : list G) (z1 : list F) (g2 : list G) (z2 : list F),
    length g1 = length z1 ->
    gexp (g1 ++ g2)%list (z1 ++ z2)%list = (gexp g1 z1) @ (gexp g2 z2).
  Proof.
    induction g1 as [| g g1 ih]; intros [| z z1] g2 z2 hlen;
    cbn in hlen |- *; try lia.
    + rewrite left_identity; reflexivity.
    +
      rewrite ih by lia.
      rewrite associative; reflexivity.
  Qed.

  Lemma lin_app :
    ∀ (l1 z1 l2 z2 : list F),
    length l1 = length z1 ->
    lin (l1 ++ l2)%list (z1 ++ z2)%list = lin l1 z1 + lin l2 z2.
  Proof.
    induction l1 as [| l l1 ih]; intros [| z z1] l2 z2 hlen;
    cbn in hlen |- *; try lia.
    + field.
    + rewrite ih by lia; field.
  Qed.

  (* the response fold z' = z_L + c * z_R decomposes *)
  Lemma gexp_add :
    ∀ (gs : list G) (zs ws : list F),
    length gs = length zs -> length zs = length ws ->
    gexp gs (map2 add zs ws) = (gexp gs zs) @ (gexp gs ws).
  Proof.
    induction gs as [| g gs ih]; intros [| z zs] [| w ws] h1 h2;
    cbn in h1, h2 |- *; try lia.
    + rewrite left_identity; reflexivity.
    +
      rewrite ih by lia.
      rewrite smul_distributive_fadd.
      eapply gop_AC.
  Qed.

  (* the generator fold g' = g_L^c * g_R decomposes *)
  Lemma gexp_fold_gens :
    ∀ (gL gR : list G) (zs : list F) (c : F),
    length gL = length gR -> length gL = length zs ->
    gexp (map2 (fun l r => (l ^ c) @ r) gL gR) zs
    = ((gexp gL zs) ^ c) @ (gexp gR zs).
  Proof.
    induction gL as [| g gL ih]; intros [| r gR] [| z zs] c h1 h2;
    cbn in h1, h2 |- *; try lia.
    + rewrite vid_identity, left_identity; reflexivity.
    +
      rewrite ih by lia.
      rewrite (smul_distributive_vadd z (gpow g c) r).
      rewrite <-!smul_associative_fmul.
      rewrite (@commutative F (@eq F) mul _ c z).
      rewrite smul_associative_fmul.
      rewrite (smul_distributive_vadd c (gpow g z) (gexp gL zs)).
      eapply gop_AC.
  Qed.

  (* Putting the two together: the folded generators applied to the
     folded response split into the four products that A, Q^c and
     B^{c^2} supply.  This is the heart of round completeness. *)
  Theorem gexp_fold_round :
    ∀ (gL gR : list G) (zL zR : list F) (c : F),
    length gL = length gR ->
    length gL = length zL ->
    length zL = length zR ->
    gexp (map2 (fun l r => (l ^ c) @ r) gL gR)
         (map2 add zL (List.map (fun z => c * z) zR))
    = ((gexp gL zL) ^ c) @ (((gexp gL zR) ^ c) ^ c)
      @ ((gexp gR zL) @ ((gexp gR zR) ^ c)).
  Proof.
    intros gL gR zL zR c h1 h2 h3.
    assert (hlen : length (map2 add zL (List.map (fun z => c * z) zR))
                   = length zL).
    {
      clear h1 h2.
      revert zR h3.
      induction zL as [| a zL ih]; intros [| b zR] h3;
      cbn in h3 |- *; try lia.
      rewrite ih by lia; reflexivity.
    }
    rewrite gexp_fold_gens by lia.
    rewrite !gexp_add by (try lia; rewrite List.length_map; lia).
    rewrite !gexp_pow by lia.
    rewrite smul_distributive_vadd.
    rewrite <-!associative.
    reflexivity.
  Qed.

  (* the scalar counterpart: the folded linear form applied to the
     folded response splits the same way *)
  Lemma lin_fold_round :
    ∀ (lL lR zL zR : list F) (c : F),
    length lL = length lR ->
    length lL = length zL ->
    length zL = length zR ->
    lin (map2 (fun a b => c * a + b) lL lR)
        (map2 add zL (List.map (fun z => c * z) zR))
    = lin lR zL + c * (lin lL zL + lin lR zR) + (c * c) * lin lL zR.
  Proof.
    induction lL as [| a lL ih]; intros [| b lR] [| x zL] [| y zR] c h1 h2 h3;
    cbn in h1, h2, h3 |- *; try lia.
    + field.
    +
      rewrite ih by lia.
      field.
  Qed.

  (* Round completeness: the folded statement holds for the folded
     response.  With Q = (gexp gL zL * gexp gR zR) * k^{lin lL zL + lin
     lR zR}, A = gexp gR zL * k^{lin lR zL} and B = gexp gL zR * k^{lin
     lL zR}, the verifier's Q' = A * Q^c * B^{c*c} is exactly
     gexp g' z' * k^{L'(z')} for the folded generators, form and
     response.  The two fold-round identities do the work; gprod_perm
     handles the resulting rearrangement. *)
  Theorem round_complete :
    forall (gL gR : list G) (k : G) (lL lR zL zR : list F) (c : F),
    length gL = length gR ->
    length gL = length zL ->
    length zL = length zR ->
    length lL = length lR ->
    length lL = length zL ->
    ((gexp gR zL @ k ^ (lin lR zL))
       @ (((gexp gL zL @ gexp gR zR) @ k ^ (lin lL zL + lin lR zR)) ^ c))
       @ ((gexp gL zR @ k ^ (lin lL zR)) ^ (c * c))
    = gexp (map2 (fun l r => (l ^ c) @ r) gL gR)
           (map2 add zL (List.map (fun z => c * z) zR))
      @ k ^ (lin (map2 (fun a b => c * a + b) lL lR)
                 (map2 add zL (List.map (fun z => c * z) zR))).
  Proof.
    intros gL gR k lL lR zL zR c h1 h2 h3 h4 h5.
    rewrite gexp_fold_round by lia.
    rewrite lin_fold_round by lia.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    rewrite !smul_distributive_fadd.
    rewrite (@commutative F (@eq F) mul _ (lin lL zL + lin lR zR) c).
    rewrite (@commutative F (@eq F) mul _ (lin lL zR) (c * c)).
    set (a1 := gexp gR zL).
    set (a2 := k ^ lin lR zL).
    set (a3 := gexp gL zL ^ c).
    set (a4 := gexp gR zR ^ c).
    set (a5 := k ^ (c * (lin lL zL + lin lR zR))).
    set (a6 := gexp gL zR ^ (c * c)).
    set (a7 := k ^ (c * c * lin lL zR)).
    transitivity (gprod [a1; a2; a3; a4; a5; a6; a7]%list).
    +
      cbn [gprod List.fold_right].
      rewrite right_identity, <-!associative; reflexivity.
    +
      transitivity (gprod [a3; a6; a1; a4; a2; a5; a7]%list).
      ++
        eapply gprod_perm.
        eapply perm_trans with (a3 :: [a1; a2; a4; a5; a6; a7])%list.
        { eapply Permutation_sym;
          eapply (Permutation_middle [a1; a2]%list [a4; a5; a6; a7]%list a3). }
        eapply perm_skip.
        eapply perm_trans with (a6 :: [a1; a2; a4; a5; a7])%list.
        { eapply Permutation_sym;
          eapply (Permutation_middle [a1; a2; a4; a5]%list [a7]%list a6). }
        eapply perm_skip.
        eapply perm_skip.
        eapply perm_swap.
      ++
        cbn [gprod List.fold_right].
        rewrite right_identity, <-!associative; reflexivity.
  Qed.


  (* ---------------- 3-special soundness: the combiner ----------------

     A prover who answers three distinct challenges from the same first
     message (A, B) has committed to Q'_i = A * Q^{c_i} * B^{c_i^2} for
     i = 1, 2, 3.  Solving the 3x3 Vandermonde system in the challenges
     produces coefficients that isolate Q from those three values --
     which is exactly why the compression mechanism is (3,...,3)-special
     sound rather than (2,...,2). *)

  (* The Vandermonde system solved, with explicit coefficients: these
     are the X-coefficients of the Lagrange basis polynomials for the
     three nodes. *)
  Theorem vandermonde3 :
    ∀ (c1 c2 c3 : F),
    c1 <> c2 -> c1 <> c3 -> c2 <> c3 ->
    ∃ a1 a2 a3 : F,
      a1 + a2 + a3 = zero
      /\ a1 * c1 + a2 * c2 + a3 * c3 = one
      /\ a1 * (c1 * c1) + a2 * (c2 * c2) + a3 * (c3 * c3) = zero.
  Proof.
    intros c1 c2 c3 h12 h13 h23.
    pose proof (sub_neq_zero c1 c2 h12) as n12.
    pose proof (sub_neq_zero c1 c3 h13) as n13.
    pose proof (sub_neq_zero c2 c3 h23) as n23.
    assert (n21 : sub c2 c1 <> zero).
    { intro hf; eapply n12; assert (h : sub c1 c2 = opp (sub c2 c1)) by field.
      rewrite h, hf; field. }
    assert (n31 : sub c3 c1 <> zero).
    { intro hf; eapply n13; assert (h : sub c1 c3 = opp (sub c3 c1)) by field.
      rewrite h, hf; field. }
    assert (n32 : sub c3 c2 <> zero).
    { intro hf; eapply n23; assert (h : sub c2 c3 = opp (sub c3 c2)) by field.
      rewrite h, hf; field. }
    exists (div (opp (c2 + c3)) (mul (sub c1 c2) (sub c1 c3))).
    exists (div (opp (c1 + c3)) (mul (sub c2 c1) (sub c2 c3))).
    exists (div (opp (c1 + c2)) (mul (sub c3 c1) (sub c3 c2))).
    split; [| split]; field; repeat split; assumption.
  Qed.

  Lemma pair_combine :
    ∀ (u v w : G) (p q r p' q' r' : F),
    ((u ^ p) @ ((v ^ q) @ (w ^ r))) @ ((u ^ p') @ ((v ^ q') @ (w ^ r')))
    = (u ^ (p + p')) @ ((v ^ (q + q')) @ (w ^ (r + r'))).
  Proof.
    intros u v w p q r p' q' r'.
    rewrite !smul_distributive_fadd.
    rewrite <-!associative.
    rewrite (gop_swap (w ^ r) (u ^ p')).
    rewrite (gop_swap (v ^ q) (u ^ p')).
    rewrite (gop_swap (w ^ r) (v ^ q')).
    reflexivity.
  Qed.

  (* Given the coefficients, the three transcript values collapse to Q. *)
  Theorem combine3 :
    ∀ (A Q B : G) (c1 c2 c3 a1 a2 a3 : F),
    a1 + a2 + a3 = zero ->
    (a1 * c1) + (a2 * c2) + (a3 * c3) = one ->
    (a1 * (c1 * c1)) + (a2 * (c2 * c2)) + (a3 * (c3 * c3)) = zero ->
    ((A @ ((Q ^ c1) @ (B ^ (c1 * c1)))) ^ a1)
      @ (((A @ ((Q ^ c2) @ (B ^ (c2 * c2)))) ^ a2)
         @ ((A @ ((Q ^ c3) @ (B ^ (c3 * c3)))) ^ a3))
    = Q.
  Proof.
    intros A Q B c1 c2 c3 a1 a2 a3 h0 h1 h2.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    rewrite pair_combine.
    rewrite pair_combine.
    assert (e0 : a1 + (a2 + a3) = zero) by (rewrite <-h0; field).
    assert (e1 : c1 * a1 + (c2 * a2 + c3 * a3) = one) by (rewrite <-h1; field).
    assert (e2 : c1 * c1 * a1 + (c2 * c2 * a2 + c3 * c3 * a3) = zero)
      by (rewrite <-h2; field).
    rewrite e0, e1, e2.
    rewrite !field_zero, field_one.
    rewrite left_identity, right_identity.
    reflexivity.
  Qed.

  (* The combiner in usable form: three accepting transcripts at
     pairwise distinct challenges recover Q. *)
  Corollary three_transcripts_recover :
    ∀ (A Q B : G) (c1 c2 c3 : F),
    c1 <> c2 -> c1 <> c3 -> c2 <> c3 ->
    ∃ a1 a2 a3 : F,
      ((A @ ((Q ^ c1) @ (B ^ (c1 * c1)))) ^ a1)
        @ (((A @ ((Q ^ c2) @ (B ^ (c2 * c2)))) ^ a2)
           @ ((A @ ((Q ^ c3) @ (B ^ (c3 * c3)))) ^ a3))
      = Q.
  Proof.
    intros A Q B c1 c2 c3 h12 h13 h23.
    destruct (vandermonde3 c1 c2 c3 h12 h13 h23)
      as (a1 & a2 & a3 & h0 & h1 & h2).
    exists a1, a2, a3.
    eapply combine3; assumption.
  Qed.


  (* ---------------- witness reconstruction ----------------

     three_transcripts_recover gives Q as a product of powers of the
     three transcript *values*.  To extract a witness we must exhibit an
     explicit z-bar with Q = gexp g z-bar * k^{L(z-bar)}.  Working out
     the algebra, z-bar is the concatenation of two three-term
     combinations of the responses:

        z-bar_L = sum_i (c_i * a_i) . z_i        z-bar_R = sum_i a_i . z_i

     so the pieces needed are: how gexp and lin act on such
     combinations, and how lin acts on a folded coefficient list. *)

  Lemma lin_scale :
    ∀ (ls zs : list F) (c : F),
    lin ls (List.map (fun z => c * z) zs) = c * lin ls zs.
  Proof.
    induction ls as [| l ls ih]; intros [| z zs] c; cbn; try field.
    rewrite ih; field.
  Qed.

  Lemma lin_add :
    ∀ (ls zs ws : list F),
    length ls = length zs -> length zs = length ws ->
    lin ls (map2 add zs ws) = lin ls zs + lin ls ws.
  Proof.
    induction ls as [| l ls ih]; intros [| z zs] [| w ws] h1 h2;
    cbn in h1, h2 |- *; try lia; try field.
    rewrite ih by lia; field.
  Qed.

  (* the folded coefficient list acts as c * lL + lR *)
  Lemma lin_fold_coeff :
    ∀ (lL lR zs : list F) (c : F),
    length lL = length lR -> length lL = length zs ->
    lin (map2 (fun a b => c * a + b) lL lR) zs
    = c * lin lL zs + lin lR zs.
  Proof.
    induction lL as [| a lL ih]; intros [| b lR] [| z zs] c h1 h2;
    cbn in h1, h2 |- *; try lia; try field.
    rewrite ih by lia; field.
  Qed.

  (* the three-term combination of responses *)
  Definition comb3 (b1 b2 b3 : F) (z1 z2 z3 : list F) : list F :=
    map2 add (List.map (fun z => b1 * z) z1)
      (map2 add (List.map (fun z => b2 * z) z2)
                (List.map (fun z => b3 * z) z3)).

  Lemma comb3_length :
    ∀ (b1 b2 b3 : F) (z1 z2 z3 : list F),
    length z1 = length z2 -> length z2 = length z3 ->
    length (comb3 b1 b2 b3 z1 z2 z3) = length z1.
  Proof.
    intros b1 b2 b3 z1 z2 z3 h1 h2.
    unfold comb3.
    revert z2 z3 h1 h2.
    induction z1 as [| a z1 ih]; intros [| b z2] [| d z3] h1 h2;
    cbn in h1, h2 |- *; try lia.
    rewrite ih by lia; reflexivity.
  Qed.

  Lemma gexp_comb3 :
    ∀ (gs : list G) (b1 b2 b3 : F) (z1 z2 z3 : list F),
    length gs = length z1 -> length z1 = length z2 ->
    length z2 = length z3 ->
    gexp gs (comb3 b1 b2 b3 z1 z2 z3)
    = ((gexp gs z1) ^ b1) @ (((gexp gs z2) ^ b2) @ ((gexp gs z3) ^ b3)).
  Proof.
    intros gs b1 b2 b3 z1 z2 z3 h1 h2 h3.
    assert (m2 : length (List.map (fun z => b2 * z) z2)
               = length (List.map (fun z => b3 * z) z3))
      by (rewrite !List.length_map; lia).
    assert (inner : length (map2 add (List.map (fun z => b2 * z) z2)
                                    (List.map (fun z => b3 * z) z3))
                  = length z2)
      by (rewrite map2_length by exact m2; rewrite List.length_map; lia).
    unfold comb3.
    rewrite gexp_add
      by (rewrite ?List.length_map, ?inner; lia).
    rewrite gexp_add
      by (rewrite ?List.length_map; lia).
    rewrite !gexp_pow by lia.
    reflexivity.
  Qed.

  Lemma lin_comb3 :
    ∀ (ls : list F) (b1 b2 b3 : F) (z1 z2 z3 : list F),
    length ls = length z1 -> length z1 = length z2 ->
    length z2 = length z3 ->
    lin ls (comb3 b1 b2 b3 z1 z2 z3)
    = b1 * lin ls z1 + (b2 * lin ls z2 + b3 * lin ls z3).
  Proof.
    intros ls b1 b2 b3 z1 z2 z3 h1 h2 h3.
    assert (m2 : length (List.map (fun z => b2 * z) z2)
               = length (List.map (fun z => b3 * z) z3))
      by (rewrite !List.length_map; lia).
    assert (inner : length (map2 add (List.map (fun z => b2 * z) z2)
                                    (List.map (fun z => b3 * z) z3))
                  = length z2)
      by (rewrite map2_length by exact m2; rewrite List.length_map; lia).
    unfold comb3.
    rewrite lin_add
      by (rewrite ?List.length_map, ?inner; lia).
    rewrite lin_add
      by (rewrite ?List.length_map; lia).
    rewrite !lin_scale.
    reflexivity.
  Qed.


  (* A 3x3 transpose in the commutative group: the three transcripts
     each contribute a gL-part, a gR-part and a k-part, and extraction
     needs them regrouped by kind.  Proved once via gprod_perm. *)
  Lemma gprod_transpose3 :
    ∀ (x1 y1 w1 x2 y2 w2 x3 y3 w3 : G),
    gprod [x1; y1; w1; x2; y2; w2; x3; y3; w3]%list
    = gprod [x1; x2; x3; y1; y2; y3; w1; w2; w3]%list.
  Proof.
    intros x1 y1 w1 x2 y2 w2 x3 y3 w3.
    eapply gprod_perm.
    eapply perm_skip.
    eapply perm_trans with (x2 :: [y1; w1; y2; w2; x3; y3; w3])%list.
    { eapply Permutation_sym;
      eapply (Permutation_middle [y1; w1]%list [y2; w2; x3; y3; w3]%list x2). }
    eapply perm_skip.
    eapply perm_trans with (x3 :: [y1; w1; y2; w2; y3; w3])%list.
    { eapply Permutation_sym;
      eapply (Permutation_middle [y1; w1; y2; w2]%list [y3; w3]%list x3). }
    eapply perm_skip.
    eapply perm_skip.
    eapply perm_trans with (y2 :: [w1; w2; y3; w3])%list.
    { eapply Permutation_sym;
      eapply (Permutation_middle [w1]%list [w2; y3; w3]%list y2). }
    eapply perm_skip.
    eapply perm_trans with (y3 :: [w1; w2; w3])%list.
    { eapply Permutation_sym;
      eapply (Permutation_middle [w1; w2]%list [w3]%list y3). }
    eapply perm_skip.
    eapply Permutation_refl.
  Qed.


  (* Raising the three split transcripts to the Vandermonde
     coefficients and multiplying regroups them by kind. *)
  Lemma three_split_product :
    ∀ (GL1 GR1 GL2 GR2 GL3 GR3 kk : G) (c1 c2 c3 a1 a2 a3 s1 s2 s3 : F),
    ((((GL1 ^ c1) @ GR1) @ (kk ^ s1)) ^ a1)
      @ (((((GL2 ^ c2) @ GR2) @ (kk ^ s2)) ^ a2)
         @ ((((GL3 ^ c3) @ GR3) @ (kk ^ s3)) ^ a3))
    = ((GL1 ^ (c1 * a1)) @ ((GL2 ^ (c2 * a2)) @ (GL3 ^ (c3 * a3))))
      @ (((GR1 ^ a1) @ ((GR2 ^ a2) @ (GR3 ^ a3)))
         @ (kk ^ (s1 * a1 + (s2 * a2 + s3 * a3)))).
  Proof.
    intros GL1 GR1 GL2 GR2 GL3 GR3 kk c1 c2 c3 a1 a2 a3 s1 s2 s3.
    rewrite !smul_distributive_vadd.
    rewrite <-!smul_associative_fmul.
    transitivity (gprod [GL1 ^ (c1 * a1); GR1 ^ a1; kk ^ (s1 * a1);
                         GL2 ^ (c2 * a2); GR2 ^ a2; kk ^ (s2 * a2);
                         GL3 ^ (c3 * a3); GR3 ^ a3; kk ^ (s3 * a3)]%list).
    { cbn [gprod List.fold_right];
      rewrite right_identity, <-!associative; reflexivity. }
    rewrite gprod_transpose3.
    cbn [gprod List.fold_right].
    rewrite right_identity, <-!associative.
    rewrite <-!smul_distributive_fadd.
    reflexivity.
  Qed.


  (* ---------------- the one-round extractor ----------------

     Three accepting transcripts for the folded statements, at pairwise
     distinct challenges and sharing the first message (A, B), yield an
     explicit witness for the unfolded statement.  This is
     3-special soundness of one compression round. *)
  Theorem round_extract :
    ∀ (gL gR : list G) (kk : G) (lL lR : list F)
      (z1 z2 z3 : list F) (c1 c2 c3 : F) (A B Q : G),
    length gL = length gR ->
    length lL = length gL ->
    length lR = length gL ->
    length z1 = length gL ->
    length z2 = length gL ->
    length z3 = length gL ->
    c1 <> c2 -> c1 <> c3 -> c2 <> c3 ->
    gexp (map2 (fun l r => (l ^ c1) @ r) gL gR) z1
      @ kk ^ (lin (map2 (fun a b => c1 * a + b) lL lR) z1)
      = A @ ((Q ^ c1) @ (B ^ (c1 * c1))) ->
    gexp (map2 (fun l r => (l ^ c2) @ r) gL gR) z2
      @ kk ^ (lin (map2 (fun a b => c2 * a + b) lL lR) z2)
      = A @ ((Q ^ c2) @ (B ^ (c2 * c2))) ->
    gexp (map2 (fun l r => (l ^ c3) @ r) gL gR) z3
      @ kk ^ (lin (map2 (fun a b => c3 * a + b) lL lR) z3)
      = A @ ((Q ^ c3) @ (B ^ (c3 * c3))) ->
    ∃ zbar : list F,
      length zbar = (length gL + length gR)%nat
      /\ gexp (gL ++ gR)%list zbar
           @ kk ^ (lin (lL ++ lR)%list zbar) = Q.
  Proof.
    intros gL gR kk lL lR z1 z2 z3 c1 c2 c3 A B Q
      hg hlL hlR e1l e2l e3l n12 n13 n23 ht1 ht2 ht3.
    destruct (vandermonde3 c1 c2 c3 n12 n13 n23)
      as (a1 & a2 & a3 & v0 & v1 & v2).
    rewrite gexp_fold_gens in ht1, ht2, ht3 by lia.
    rewrite lin_fold_coeff in ht1, ht2, ht3 by lia.
    exists (comb3 (c1 * a1) (c2 * a2) (c3 * a3) z1 z2 z3
            ++ comb3 a1 a2 a3 z1 z2 z3)%list.
    split.
    +
      rewrite List.length_app, !comb3_length by lia; lia.
    +
      rewrite gexp_app by (rewrite comb3_length by lia; lia).
      rewrite lin_app by (rewrite comb3_length by lia; lia).
      rewrite !gexp_comb3 by lia.
      rewrite !lin_comb3 by lia.
      rewrite <-(combine3 A Q B c1 c2 c3 a1 a2 a3 v0 v1 v2).
      rewrite <-ht1, <-ht2, <-ht3.
      rewrite three_split_product.
      rewrite <-associative.
      do 3 f_equal.
      field.
  Qed.

End Compression.
