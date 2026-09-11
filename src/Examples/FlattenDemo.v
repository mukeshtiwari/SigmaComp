From Stdlib Require Import Utf8 String List ZArith Vector.
From Utility Require Import Zpstar.
From Compiler Require Import Dsl.
From GeneralisedSigma Require Import Flatten Circuit.
From Examples Require Import CompilerIns.

Import ListNotations.
Open Scope string_scope.

(*
  The wiring, demonstrated by computation.

  Dsl.snorm rejects a product of two secrets -- that is the one thing
  the compiled Sigma-protocol cannot express.  Flatten.flatten replaces
  each such product by a fresh private variable and records the
  obligation that the variable equals the product.  What is left is
  linear, so snorm accepts it and the existing compiler takes over; the
  obligations are exactly the multiplication triples the linearisation
  reduction of Circuit.v discharges.

  Everything below is proved by `reflexivity', so these are the actual
  outputs of the functions rather than claims about them.
*)

Section FlattenDemo.

  #[local] Notation F := CompilerIns.F.

  (* a supply of fresh names: p, p', p'', ... -- injective, and no
     declared variable ends in a prime *)
  Definition finvI : F -> F := @Zpfield.zp_inv CompilerIns.q.
  Definition fdivI : F -> F -> F := @Zpfield.zp_div CompilerIns.q.

  (* the used-set the flattener starts from: the declared variables *)
  Definition used0 : list string := ["x"; "y"; "z"]%string.

  Fixpoint mkp_unused (n : nat) : string :=
    match n with
    | 0%nat => "p"
    | S m => String.append (mkp_unused m) "'"
    end.

  (* ---------------- what the DSL already accepts ---------------- *)

  (* a public scalar times a secret is linear, so snorm handles it *)
  Definition e_lin : @sexpr F := SMulE (SPubV "k") (SPrivV "x").

  Example lin_accepted : @snorm F fzero fone e_lin <> None.
  Proof. cbn; discriminate. Qed.

  (* flattening leaves it alone: no fresh variable, no obligation *)
  Example lin_untouched :
    @flatten F used0 e_lin = (e_lin, []%list, used0).
  Proof. reflexivity. Qed.

  (* ---------------- what it rejects ---------------- *)

  Definition e_xy : @sexpr F := SMulE (SPrivV "x") (SPrivV "y").

  Example xy_rejected : @snorm F fzero fone e_xy = None.
  Proof. reflexivity. Qed.

  (* the flattening replaces the product by a fresh private variable
     and emits one obligation *)
  Example xy_flattened :
    @flatten F used0 e_xy
    = (SPrivV "''", [(SPrivV "x", SPrivV "y", "''")]%list,
       ("''" :: used0)%list).
  Proof. reflexivity. Qed.

  (* and the residue is linear, so the compiler accepts it *)
  Example xy_accepted :
    @snorm F fzero fone (SPrivV "''") <> None.
  Proof. cbn; discriminate. Qed.

  (* ---------------- a circuit, not just a gate ---------------- *)

  (* (x + 2) * y : one multiplication, so one fresh variable *)
  Definition e_circ : @sexpr F :=
    SMulE (SAddE (SPrivV "x") (SConst (mk_field 2%Z))) (SPrivV "y").

  Example circ_rejected : @snorm F fzero fone e_circ = None.
  Proof. reflexivity. Qed.

  Example circ_flattened :
    @flatten F used0 e_circ
    = (SPrivV "''",
       [(SAddE (SPrivV "x") (SConst (mk_field 2%Z)), SPrivV "y", "''")]%list,
       ("''" :: used0)%list).
  Proof. reflexivity. Qed.

  (* two multiplications: two fresh variables, in traversal order *)
  Definition e_two : @sexpr F :=
    SAddE (SMulE (SPrivV "x") (SPrivV "y"))
          (SMulE (SPrivV "y") (SPrivV "z")).

  Example two_flattened :
    @flatten F used0 e_two
    = (SAddE (SPrivV "''") (SPrivV "'''"),
       [(SPrivV "x", SPrivV "y", "''");
        (SPrivV "y", SPrivV "z", "'''")]%list,
       ("'''" :: "''" :: used0)%list).
  Proof. reflexivity. Qed.

  (* the residue of every one of these is flat, hence compilable *)
  Example all_flat :
    (flatb (fst (fst (@flatten F used0 e_xy)))
     && flatb (fst (fst (@flatten F used0 e_circ)))
     && flatb (fst (fst (@flatten F used0 e_two))))%bool = true.
  Proof. reflexivity. Qed.


  (* ---------------- a whole statement, end to end ---------------- *)

  (*
    "I know x and y with P = G^x, Q = G^y and R = G^(x*y)."

    The third conjunct is the one the compiler could not express.
    Written the natural way -- with the product in the *scalar*, over a
    public point -- sflatten turns it into R = G^p and hands back the
    single obligation p = x*y, which is exactly one multiplication
    triple for the reduction of Circuit.v.

    Everything here is reflexivity or eq_refl, so it is what the
    functions actually return.
  *)

  Definition s_full : @sstmt F :=
    SSAndS
      (SSAndS (SSEq (GPointV "P") (GSmulE (SPrivV "x") (GPointV "G")))
              (SSEq (GPointV "Q") (GSmulE (SPrivV "y") (GPointV "G"))))
      (SSEq (GPointV "R")
            (GSmulE (SMulE (SPrivV "x") (SPrivV "y")) (GPointV "G"))).

  (* before flattening the compiler rejects it *)
  Example full_rejected :
    @elab F fzero fone "A" "B" s_full = None.
  Proof. reflexivity. Qed.

  Definition s_flat := @sflatten F used0 s_full.

  (* the product moves out into a single obligation *)
  Example full_obligation :
    snd (fst s_flat) = [(SPrivV "x", SPrivV "y", "''")]%list.
  Proof. reflexivity. Qed.

  Example full_residue :
    fst (fst s_flat)
    = SSAndS
        (SSAndS (SSEq (GPointV "P") (GSmulE (SPrivV "x") (GPointV "G")))
                (SSEq (GPointV "Q") (GSmulE (SPrivV "y") (GPointV "G"))))
        (SSEq (GPointV "R") (GSmulE (SPrivV "''") (GPointV "G"))).
  Proof. reflexivity. Qed.

  (* and now it elaborates *)
  Example full_accepted :
    @elab F fzero fone "A" "B" (fst (fst s_flat)) <> None.
  Proof. cbn; discriminate. Qed.

  (* the compiled statement, and the three checkers on it *)
  Definition st_flat : @stmt F :=
    match @elab F fzero fone "A" "B" (fst (fst s_flat)) with
    | Some t => t
    | None => SLeaf []%list
    end.

  Definition privs3 : Vector.t string 3 :=
    Vector.cons _ "x" _ (Vector.cons _ "y" _
      (Vector.cons _ "''" _ (Vector.nil _))).

  Example full_checkers :
    (@wf_stmt F 3 privs3 st_flat
     && nodupb (Vector.to_list privs3)
     && @disj_inv F st_flat)%bool = true.
  Proof. reflexivity. Qed.


  (* ---------------- the obligation, as a triple ---------------- *)

  (*
    The last link.  Flatten.obs_triples evaluates the obligations into
    (alpha, beta, gamma) triples -- the exact input
    Circuit.triples_layout_complete consumes -- and obs_triples_correct
    says each is a correct product.  The demo statement leaves one, so
    the f- and g-blocks hold two entries each (a hiding value and the
    triple's component) and four h-nodes suffice.
  *)

  Example demo_one_triple :
    ∀ penv wenv,
    List.length (@obs_triples F fadd fmul fopp penv wenv
                   (snd (fst s_flat))) = 1%nat.
  Proof. reflexivity. Qed.

  (* the triple is correct exactly when the prover set p := x * y *)
  Theorem demo_triple_correct :
    ∀ penv wenv,
    @obs_hold F fadd fmul fopp penv wenv (snd (fst s_flat)) ->
    ∀ a b g, List.In (a, b, g)
      (@obs_triples F fadd fmul fopp penv wenv (snd (fst s_flat))) ->
    g = fmul a b.
  Proof.
    intros penv wenv h a b g hin.
    eapply obs_triples_correct; [exact h | exact hin].
  Qed.

End FlattenDemo.
