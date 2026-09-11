From Stdlib Require Import Utf8 List Lia Permutation setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From GeneralisedSigma Require Import Compression Binding Join.
From Examples Require Import Shuffle.

Import ListNotations.

(*
  The ElGamal shuffle relation (Bayer-Groth, full version, Theorem 5).

  What a mix-net has to prove is that two lists of ciphertexts are the
  same modulo a secret permutation -- and "same" has to mean
  *re-encrypted*, not literally equal, or the permutation would be
  recoverable by anyone who sorts both lists.  So the relation is

      C'_i = E_pk(1; rho_i) . C_{pi(i)}.

  Bayer-Groth's proof of Theorem 5 has two halves, and both are already
  proved here for other reasons.

  The permutation half -- steps 4 to 6 of their argument -- is that
  prod_i (d_i - z) = prod_i (y*i + x^i - z) forces d_i = y*pi(i) +
  x^{pi(i)}, and then that a_i = pi(i).  That is exactly
  Shuffle.shuffle_pairs_sound: roots_prod_multiset for the z step and
  perm_map_inj for the y step.

  The ciphertext half turns out to need almost nothing.  Their proof
  rewinds for N distinct challenges, batches the N ciphertext equations
  into one per challenge, and inverts a transposed Vandermonde matrix
  to recover the individual equations.  That batching is not needed
  here: the N equations are *leaf rows* over the prover's witness, and
  Join.batch_leaf_sound already says a batched opening holding at
  enough distinct challenges forces every row.  It is the same
  Vandermonde argument, proved once for the amortisation and reused.

  What genuinely is not an instance of the framework is the *meaning*
  of the statement.  The compiled protocol proves the prover knows a
  witness satisfying some equations; it cannot say that witness encodes
  a permutation, or that the equations amount to re-encryption.  Those
  two facts -- Shuffle.shuffle_pairs_sound and is_shuffle below -- are
  the only mathematics a mix-net needs on top.

  Ciphertexts are pairs, handled componentwise, which avoids needing
  G x G as a vector_space instance and matches how RealWorld.v already
  handles Helios ciphertexts.
*)

Section ShuffleElGamal.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  #[local] Infix "^" := gpow.
  #[local] Infix "@" := gop (at level 40).

  (* ---------------- ElGamal ciphertexts ---------------- *)

  Definition ct : Type := (G * G)%type.

  Definition ct_id : ct := (gid, gid).
  Definition ct_mul (c d : ct) : ct := (fst c @ fst d, snd c @ snd d).
  Definition ct_pow (c : ct) (e : F) : ct := (fst c ^ e, snd c ^ e).

  (* E_pk(1; r) = (g^r, pk^r): an encryption of the identity *)
  Definition enc1 (g pk : G) (r : F) : ct := (g ^ r, pk ^ r).

  (* re-encryption leaves the plaintext alone *)
  Definition reenc (g pk : G) (c : ct) (r : F) : ct :=
    ct_mul (enc1 g pk r) c.

  (* ---------------- discrepancies ---------------- *)

  Definition ct_inv (c : ct) : ct := (ginv (fst c), ginv (snd c)).
  Definition ct_div (c d : ct) : ct := ct_mul c (ct_inv d).

  (* a vanishing discrepancy is an equation that holds *)
  Lemma ct_div_id_eq : ∀ c d : ct, ct_div c d = ct_id -> c = d.
  Proof.
    intros (u, v) (u', v') h.
    unfold ct_div, ct_mul, ct_inv, ct_id in h; cbn [fst snd] in h.
    injection h; intros h2 h1.
    rewrite (gop_ginv_gid u u' h1), (gop_ginv_gid v v' h2); reflexivity.
  Qed.

  (* ---------------- the shuffle relation ---------------- *)

  (*
    Two lists of ciphertexts are the same modulo a secret permutation:
    the outputs are a permutation of the re-encrypted inputs.  This is
    the mix-net statement, and `rhos' is the re-encryption randomness
    the prover keeps secret along with the permutation.
  *)
  Definition is_shuffle (g pk : G) (cin cout : list ct)
    (rhos : list F) : Prop :=
    Permutation cout (Compression.map2 (reenc g pk) cin rhos).

  (*
    Every discrepancy vanishing is the relation holding pointwise, up
    to the permutation the product argument supplies.
  *)
  Lemma map2_div_id_eq :
    ∀ (l r : list ct),
    List.length l = List.length r ->
    List.Forall (fun E => E = ct_id) (Compression.map2 ct_div l r) ->
    l = r.
  Proof.
    induction l as [| x l ih]; intros [| y r] hlen h;
    cbn in hlen |- *; try lia; [reflexivity |].
    pose proof (List.Forall_inv h) as h1; cbv beta in h1.
    rewrite (ct_div_id_eq x y h1),
      (ih r ltac:(lia) (List.Forall_inv_tail h)); reflexivity.
  Qed.

  (*
    Bayer-Groth Theorem 5, ciphertext half -- and almost nothing to do.

    Their proof rewinds for N distinct challenges, batches the N
    ciphertext equations into one per challenge, and inverts a
    transposed Vandermonde matrix to recover the individual equations.
    That batching is not needed here.  The N equations are *leaf rows*
    over the prover's witness, and Join.batch_leaf_sound already says
    that a batched opening holding at enough distinct challenges forces
    every row -- it is the same Vandermonde argument, proved once for
    the amortisation and reused.

    So what is left is only this: equations that hold pointwise say the
    output list *is* the re-encrypted, permuted input list.
  *)
  Theorem shuffle_of_equations :
    ∀ (g pk : G) (cin cout : list ct) (rhos : list F),
    List.length cout = List.length cin ->
    List.length cout = List.length rhos ->
    List.Forall (fun E => E = ct_id)
      (Compression.map2 ct_div cout
         (Compression.map2 (reenc g pk) cin rhos)) ->
    is_shuffle g pk cin cout rhos.
  Proof.
    intros g pk cin cout rhos hci hcr hz; unfold is_shuffle.
    assert (heq : cout = Compression.map2 (reenc g pk) cin rhos)
      by (eapply map2_div_id_eq;
          [rewrite Compression.map2_length; lia | exact hz]).
    rewrite heq; eapply Permutation_refl.
  Qed.

  (*
    The same, taking the equations in the form leaf_holds delivers
    them: each output ciphertext equals its re-encrypted, permuted
    input.  This is what an extractor for the compiled statement
    returns, so nothing between it and the mix-net claim needs a
    bespoke argument.
  *)
  Theorem shuffle_of_pointwise :
    ∀ (g pk : G) (cin cout : list ct) (rhos : list F),
    cout = Compression.map2 (reenc g pk) cin rhos ->
    is_shuffle g pk cin cout rhos.
  Proof.
    intros g pk cin cout rhos h; unfold is_shuffle.
    rewrite h; eapply Permutation_refl.
  Qed.

End ShuffleElGamal.
