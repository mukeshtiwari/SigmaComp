From Stdlib Require Import Utf8 String List Lia Permutation
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
From Compiler Require Dsl.
From GeneralisedSigma Require Import Flatten Circuit TriplesSound.
From Examples Require Import Shuffle ShuffleStmt.

Import ListNotations.

(*
  The shuffle, in one theorem.

  Until now the two halves met on paper.  The algebraic half --
  roots_prod_multiset and perm_map_inj -- said the product identity
  forces a permutation.  The protocol half proved knowledge of secrets
  satisfying the compiled statement.  Nothing connected them, because
  the compiler's outputs are a linear residue and a list of
  multiplication triples, and the triples were only related to the
  committed layout in the *completeness* direction.

  TriplesSound.obs_hold_of_layout supplies the missing direction, and
  this file chains it:

    the product check on the triple layout, at enough challenges
      -> the flattener's obligations hold                (obs_hold_of_layout)
      -> the residue's value is the product chain's       (flatten_correct)
      -> the product identity holds at each z            (shuffle_expr_is_product)
      -> the committed pairs are a permutation           (shuffle_stmt_sound)

  Every hypothesis is something a verifier checks or a challenge it
  draws.  Nothing about the permutation is assumed.
*)

Section ShuffleEnd.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field shuffleend_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Infix "-" := sub.

  #[local] Notation sevalF := (@Dsl.seval F add mul opp).
  #[local] Notation liftF := (@lift F add mul).
  #[local] Notation obs_holdF := (@obs_hold F add mul opp).
  #[local] Notation obs_triplesF := (@obs_triples F add mul opp).
  #[local] Notation shuffle_exprF := (@shuffle_expr F one).
  #[local] Notation tri_checkF :=
    (@tri_check F zero one add mul sub inv).

  (*
    The whole thing.  `nodes' lays the flattener's obligations out on
    one interpolation node each (plus one padding slot), `cs' are the
    challenges for the product check, and `zs' the challenges for the
    shuffle identity.
  *)
  Theorem shuffle_end_to_end :
    ∀ (penv wenv : string -> F) (yv zv : string)
      (ns : list (string * string)) (Q : list (F * F)) (zs : list F)
      (nf : list string) (e' : Dsl.sexpr)
      (obs : list (Dsl.sexpr * Dsl.sexpr * string)) (nf' : list string)
      (a0 b0 g0 : F) (nodes cs : list F) (n : nat),
    (* the two challenge names are distinct *)
    yv <> zv ->
    List.length ns = List.length Q ->
    (* y separates the pairs in play *)
    (∀ p q, List.In p (pair_vals wenv ns) -> List.In q Q ->
       liftF (penv yv) p = liftF (penv yv) q -> p = q) ->
    (* n+1 distinct shuffle challenges *)
    List.length zs = S (List.length ns) -> List.NoDup zs ->
    (* the compiler's output *)
    @flatten F nf (shuffle_exprF yv zv ns) = (e', obs, nf') ->
    (* the triple layout, and enough challenges for the product check *)
    List.length nodes = S (List.length obs) -> List.NoDup nodes ->
    (2 * S (List.length obs) <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    (* what the verifier checks at each shuffle challenge *)
    (∀ z : F, List.In z zs ->
       (∀ c : F, List.In c cs ->
          tri_checkF (obs_triplesF (chal_env penv zv z) wenv obs)
            a0 b0 g0 nodes c)
       /\ sevalF (chal_env penv zv z) wenv e'
          = List.fold_right (fun u acc => (z - u) * acc) one
              (List.map (liftF (penv yv)) Q)) ->
    Permutation (pair_vals wenv ns) Q.
  Proof.
    intros penv wenv yv zv ns Q zs nf e' obs nf' a0 b0 g0 nodes cs n
      hne hlen hsep hzs hnd hfl hnl hnnd hn hcs hcsnd h.
    eapply (shuffle_flat_sound (Fdec := Fdec)
              penv wenv yv zv ns Q zs nf e' obs nf');
    try assumption.
    intros z hz.
    destruct (h z hz) as [hchk hval]; split; [| exact hval].
    eapply (obs_hold_of_layout (Fdec := Fdec) (chal_env penv zv z) wenv obs
              a0 b0 g0 nodes cs n);
    try assumption.
    + rewrite obs_triples_length; exact hnl.
    + rewrite obs_triples_length; exact hn.
  Qed.

End ShuffleEnd.
