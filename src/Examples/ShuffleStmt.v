From Stdlib Require Import Utf8 String List Lia Permutation
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Dsl.
From GeneralisedSigma Require Import Flatten.
From Examples Require Import Shuffle.

Import ListNotations.

(*
  Generating the shuffle statement, and closing the loop.

  Shuffle.v proves the shuffle sound for abstract lists of pairs.  This
  file generates the actual surface statement for an n-element shuffle
  -- the DSL has no indexing, so it has to be built -- and then shows
  that what the generated statement *says* is exactly what the
  soundness lemma consumes.

  The product chain is the part the DSL cannot express directly: it
  multiplies secrets together.  That is precisely what Flatten.v is
  for, so `shuffle_expr' is written as a surface `sexpr' and flattening
  turns it into multiplication triples plus a linear residue.  Nothing
  here needs to know that; `shuffle_expr_is_product' is a statement
  about the surface semantics, and the compiler pipeline preserves it.

  `shuffle_stmt_sound' is the loop closed: if the generated expression
  takes the intended public value at n+1 distinct challenges z, and one
  challenge y separates the pairs, then the committed pairs really are
  a permutation of the intended ones.
*)

Section ShuffleStmt.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field shufflestmtfield : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation sevalF := (@seval F add mul opp).
  #[local] Notation liftF := (@lift F add mul).

  (* ---------------- indexed names ---------------- *)

  (* the DSL has no indexing, so an n-element shuffle is generated *)
  Fixpoint ticks (n : nat) : string :=
    match n with
    | 0%nat => EmptyString
    | S m => String.append (ticks m) ("'"%string)
    end.

  Definition aname (i : nat) : string := String.append ("a"%string) (ticks i).
  Definition bname (i : nat) : string := String.append ("b"%string) (ticks i).

  Definition shuffle_names (n : nat) : list (string * string) :=
    List.map (fun i => (aname i, bname i)) (List.seq 0 n).

  Lemma shuffle_names_length :
    ∀ (n : nat), List.length (shuffle_names n) = n.
  Proof.
    intro n; unfold shuffle_names.
    rewrite List.length_map, List.length_seq; reflexivity.
  Qed.

  (* ---------------- the generated statement ---------------- *)

  (* one factor: z - (y * a_i + b_i) *)
  Definition shuffle_term (yv zv a b : string) : @sexpr F :=
    SAddE (SPubV zv)
      (SOppE (SAddE (SMulE (SPubV yv) (SPrivV a)) (SPrivV b))).

  (*
    the product chain.  This is the part that multiplies secrets
    together, so `snorm' rejects it and `flatten' replaces each product
    by a fresh private variable carrying a multiplication triple.
  *)
  Fixpoint shuffle_expr (yv zv : string) (ns : list (string * string))
    : @sexpr F :=
    match ns with
    | []%list => SConst one
    | ((a, b) :: ns')%list =>
        SMulE (shuffle_term yv zv a b) (shuffle_expr yv zv ns')
    end.

  (* the pairs the prover has actually committed to *)
  Definition pair_vals (wenv : string -> F)
    (ns : list (string * string)) : list (F * F) :=
    List.map (fun ab => (wenv (fst ab), wenv (snd ab))) ns.

  Lemma pair_vals_length :
    ∀ (wenv : string -> F) (ns : list (string * string)),
    List.length (pair_vals wenv ns) = List.length ns.
  Proof. intros; eapply List.length_map. Qed.

  Lemma lift_pair : ∀ (y a b : F), liftF y (a, b) = y * a + b.
  Proof. intros; reflexivity. Qed.

  (* what the generated statement says *)
  Theorem shuffle_expr_is_product :
    ∀ (penv wenv : string -> F) (yv zv : string)
      (ns : list (string * string)),
    sevalF penv wenv (shuffle_expr yv zv ns)
    = List.fold_right (fun u acc => (penv zv - u) * acc) one
        (List.map (liftF (penv yv)) (pair_vals wenv ns)).
  Proof.
    intros penv wenv yv zv; unfold pair_vals.
    induction ns as [| [a b] ns ih];
    cbn [shuffle_expr List.map List.fold_right].
    + reflexivity.
    +
      unfold shuffle_term; cbn [seval].
      rewrite ih, lift_pair; cbn [fst snd]; field.
  Qed.

  (* ---------------- the challenge environment ---------------- *)

  Definition chal_env (penv : string -> F) (zv : string) (z : F)
    : string -> F :=
    fun s => if String.eqb s zv then z else penv s.

  Lemma chal_env_z :
    ∀ (penv : string -> F) (zv : string) (z : F),
    chal_env penv zv z zv = z.
  Proof.
    intros penv zv z; unfold chal_env.
    rewrite String.eqb_refl; reflexivity.
  Qed.

  Lemma chal_env_y :
    ∀ (penv : string -> F) (yv zv : string) (z : F),
    yv <> zv -> chal_env penv zv z yv = penv yv.
  Proof.
    intros penv yv zv z h; unfold chal_env.
    destruct (String.eqb yv zv) eqn:he; [| reflexivity].
    exfalso; eapply h, String.eqb_eq; exact he.
  Qed.

  (* ---------------- the loop closed ---------------- *)

  (*
    The generated statement, satisfied at enough challenges, forces the
    permutation.  The three hypotheses are the three things a shuffle
    proof supplies: n+1 distinct z from rewinding, one y that separates
    the pairs, and the statement itself holding at each z.
  *)
  Theorem shuffle_stmt_sound :
    ∀ (penv wenv : string -> F) (yv zv : string)
      (ns : list (string * string)) (Q : list (F * F)) (zs : list F),
    yv <> zv ->
    List.length ns = List.length Q ->
    (∀ p q, List.In p (pair_vals wenv ns) -> List.In q Q ->
       liftF (penv yv) p = liftF (penv yv) q -> p = q) ->
    List.length zs = S (List.length ns) ->
    List.NoDup zs ->
    (∀ z : F, List.In z zs ->
       sevalF (chal_env penv zv z) wenv (shuffle_expr yv zv ns)
       = List.fold_right (fun u acc => (z - u) * acc) one
           (List.map (liftF (penv yv)) Q)) ->
    Permutation (pair_vals wenv ns) Q.
  Proof.
    intros penv wenv yv zv ns Q zs hne hlen hsep hzs hnd h.
    eapply (shuffle_extract_sound (Fdec := Fdec) _ _ (penv yv) zs).
    + rewrite pair_vals_length; exact hlen.
    + exact hsep.
    + rewrite pair_vals_length; exact hzs.
    + exact hnd.
    +
      intros z hz.
      rewrite <-(h z hz), shuffle_expr_is_product,
        (chal_env_z penv zv z), (chal_env_y penv yv zv z hne).
      reflexivity.
  Qed.

  (* the same, for the generated n-element statement *)
  Corollary shuffle_n_sound :
    ∀ (penv wenv : string -> F) (yv zv : string) (n : nat)
      (Q : list (F * F)) (zs : list F),
    yv <> zv ->
    List.length Q = n ->
    (∀ p q, List.In p (pair_vals wenv (shuffle_names n)) -> List.In q Q ->
       liftF (penv yv) p = liftF (penv yv) q -> p = q) ->
    List.length zs = S n ->
    List.NoDup zs ->
    (∀ z : F, List.In z zs ->
       sevalF (chal_env penv zv z) wenv
         (shuffle_expr yv zv (shuffle_names n))
       = List.fold_right (fun u acc => (z - u) * acc) one
           (List.map (liftF (penv yv)) Q)) ->
    Permutation (pair_vals wenv (shuffle_names n)) Q.
  Proof.
    intros penv wenv yv zv n Q zs hne hq hsep hzs hnd h.
    eapply (shuffle_stmt_sound penv wenv yv zv _ Q zs);
    try assumption; rewrite shuffle_names_length; lia.
  Qed.

  (* ---------------- through the flattener ---------------- *)

  (*
    The last link, and the one that was previously only on paper.

    The prover does not prove `shuffle_expr' -- it cannot, since the
    chain multiplies secrets.  It proves the two things the compiler
    leaves behind: the linear residue e', and the multiplication
    triples obs.  Those are what become rows of the committed leaf.

    Flatten.flatten_correct says the flattening is semantics
    preserving, so the residue's value *is* the chain's value once the
    triples hold.  Chaining it with shuffle_expr_is_product and
    shuffle_stmt_sound closes the gap: the compiled artefacts,
    satisfied at enough challenges, force the permutation.
  *)
  Theorem shuffle_flat_sound :
    ∀ (penv wenv : string -> F) (yv zv : string)
      (ns : list (string * string)) (Q : list (F * F)) (zs : list F)
      (nf : list string) (e' : sexpr)
      (obs : list (sexpr * sexpr * string)) (nf' : list string),
    yv <> zv ->
    List.length ns = List.length Q ->
    (∀ p q, List.In p (pair_vals wenv ns) -> List.In q Q ->
       liftF (penv yv) p = liftF (penv yv) q -> p = q) ->
    List.length zs = S (List.length ns) ->
    List.NoDup zs ->
    @flatten F nf (shuffle_expr yv zv ns) = (e', obs, nf') ->
    (∀ z : F, List.In z zs ->
       (* the triples hold ... *)
       @obs_hold F add mul opp (chal_env penv zv z) wenv obs
       (* ... and the linear residue takes the intended public value *)
       /\ sevalF (chal_env penv zv z) wenv e'
          = List.fold_right (fun u acc => (z - u) * acc) one
              (List.map (liftF (penv yv)) Q)) ->
    Permutation (pair_vals wenv ns) Q.
  Proof.
    intros penv wenv yv zv ns Q zs nf e' obs nf'
      hne hlen hsep hzs hnd hfl h.
    eapply (shuffle_stmt_sound penv wenv yv zv ns Q zs);
    try assumption.
    intros z hz.
    destruct (h z hz) as [hobs hval].
    rewrite <-hval; symmetry.
    eapply (flatten_correct (shuffle_expr yv zv ns) nf
              (chal_env penv zv z) wenv e' obs nf' hfl hobs).
  Qed.

  (* the same for the generated n-element statement *)
  Corollary shuffle_flat_n_sound :
    ∀ (penv wenv : string -> F) (yv zv : string) (n : nat)
      (Q : list (F * F)) (zs : list F)
      (nf : list string) (e' : sexpr)
      (obs : list (sexpr * sexpr * string)) (nf' : list string),
    yv <> zv ->
    List.length Q = n ->
    (∀ p q, List.In p (pair_vals wenv (shuffle_names n)) -> List.In q Q ->
       liftF (penv yv) p = liftF (penv yv) q -> p = q) ->
    List.length zs = S n ->
    List.NoDup zs ->
    @flatten F nf (shuffle_expr yv zv (shuffle_names n))
      = (e', obs, nf') ->
    (∀ z : F, List.In z zs ->
       @obs_hold F add mul opp (chal_env penv zv z) wenv obs
       /\ sevalF (chal_env penv zv z) wenv e'
          = List.fold_right (fun u acc => (z - u) * acc) one
              (List.map (liftF (penv yv)) Q)) ->
    Permutation (pair_vals wenv (shuffle_names n)) Q.
  Proof.
    intros penv wenv yv zv n Q zs nf e' obs nf'
      hne hq hsep hzs hnd hfl h.
    eapply (shuffle_flat_sound penv wenv yv zv _ Q zs nf e' obs nf');
    try assumption; rewrite shuffle_names_length; lia.
  Qed.

End ShuffleStmt.
