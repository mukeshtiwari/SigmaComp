From Stdlib Require Import Utf8 String List ZArith Lia Permutation.
From Utility Require Import Zpstar.
From Algebra Require Import Hierarchy Vector_space.
From Compiler Require Import Dsl.
From GeneralisedSigma Require Import Compression CompressedProtocol
  Rounds MultiFiatShamir Flatten Join LeafJoin LayoutLeaf Pipeline.
From Examples Require Import CompilerIns Shuffle ShuffleStmt.
Import Vspace Schnorr Zpfield.
Import ListNotations.

(*
  A Bayer-Groth shuffle, written as a program and compiled.

  The shuffle's defining identity (Bayer-Groth, Section 4) is

      prod_i (z - (y*a_i + b_i))  =  prod_i (z - (y*i + x^i)),

  which holds exactly when the committed pairs (a_i, b_i) are a
  permutation of the intended (i, x^i).  Shuffle.shuffle_pairs_sound
  proves that; this file *runs* the prover side of it.

  Nothing here is hand-built.  ShuffleStmt.shuffle_expr generates the
  product chain as surface syntax, Pipeline.compile_arith takes it to
  the cstate the compressed protocol consumes, and the protocol runs on
  the result.  Contrast ShuffleIns.v, which builds its commitments
  directly and never calls the flattener.

  The prover claims pi = (1 -> 3, 2 -> 1, 3 -> 2) over x = 5.
*)

Section ShuffleExample.

  #[local] Notation F := CompilerIns.F.
  #[local] Notation G := CompilerIns.G.

  Definition FdecS : ∀ x y : F, {x = y} + {x <> y} :=
    @Zpfield.zp_dec CompilerIns.q.

  #[local] Notation pi1_verifyS :=
    (@pi1_verify F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation pi1_proveS :=
    (@pi1_prove F fzero fadd fmul G gone gmul gpow).
  #[local] Notation pad_stateS := (@pad_state F fzero G gone).
  #[local] Notation pad_scalS := (@pad_scal F fzero).
  #[local] Notation compile_arithS :=
    (@compile_arith F fzero fadd fmul fopp G gone gmul gpow).

  (* ---------------- the statement, generated ---------------- *)

  Definition nsS : list (string * string) := shuffle_names 3.

  Definition shuffle_prog : @sexpr F :=
    @shuffle_expr F fone "y" "z" nsS.

  Definition usedS : list string :=
    (("y"%string) :: ("z"%string) :: List.concat
       (List.map (fun p => [fst p; snd p]%list) nsS))%list.

  (* the DSL alone cannot state it: the chain multiplies secrets *)
  Example shuffle_rejected : @snorm F fzero fone shuffle_prog = None.
  Proof. reflexivity. Qed.

  (* n - 1 multiplication gates for an n-element shuffle *)
  Example shuffle_gates : @arith_gates F usedS shuffle_prog = 2%nat.
  Proof. reflexivity. Qed.

  (* ---------------- the witness ---------------- *)

  Fixpoint fpow (b : F) (n : nat) : F :=
    match n with
    | 0%nat => fone
    | S m => fmul b (fpow b m)
    end.

  Definition xS : F := mk_field 5%Z.       (* the shuffle's base *)
  Definition yS : F := mk_field 11%Z.      (* challenge y *)
  Definition zS : F := mk_field 7%Z.       (* challenge z *)

  (* intended: (i, x^i) for i = 1, 2, 3 *)
  Definition aInt : list F := List.map mk_field [1; 2; 3]%Z.
  Definition bInt : list F := [fpow xS 1; fpow xS 2; fpow xS 3]%list.

  (* claimed: the same pairs under pi = (1 -> 3, 2 -> 1, 3 -> 2) *)
  Definition aS : list F := List.map mk_field [3; 1; 2]%Z.
  Definition bS : list F := [fpow xS 3; fpow xS 1; fpow xS 2]%list.

  (* one factor of the chain *)
  Definition tv (i : nat) : F :=
    fsub zS (fadd (fmul yS (List.nth i aS fzero))
                  (List.nth i bS fzero)).

  (*
    The environment.  The two gate variables are the flattener's, and
    their values are the partial products it introduced them for:
    the chain is t1 * (t2 * (t3 * 1)), so the gates hold t2 * (t3 * 1)
    and t1 * that.
  *)
  Definition wenvS (s : string) : F :=
    if String.eqb s "a" then List.nth 0 aS fzero
    else if String.eqb s "b" then List.nth 0 bS fzero
    else if String.eqb s "a'" then List.nth 1 aS fzero
    else if String.eqb s "b'" then List.nth 1 bS fzero
    else if String.eqb s "a''" then List.nth 2 aS fzero
    else if String.eqb s "b''" then List.nth 2 bS fzero
    else if String.eqb s "''''" then fmul (tv 1) (fmul (tv 2) fone)
    else if String.eqb s "'''''" then
      fmul (tv 0) (fmul (tv 1) (fmul (tv 2) fone))
    else fzero.

  Definition penvS (s : string) : F :=
    if String.eqb s "y" then yS
    else if String.eqb s "z" then zS
    else fzero.

  (* ---------------- the shuffle identity, checked ------------- *)

  Definition prod_of (a b : list F) : F :=
    List.fold_right
      (fun p acc => fmul (fsub zS (fadd (fmul yS (fst p)) (snd p))) acc)
      fone (List.combine a b).

  (*
    The claim itself: the prover's pairs and the intended pairs give
    the same product, because they are the same multiset.  This is what
    Shuffle.shuffle_pairs_sound turns into a permutation.
  *)
  Example shuffle_identity :
    (if FdecS (prod_of aS bS) (prod_of aInt bInt) then true else false)
    = true.
  Proof. vm_compute; reflexivity. Qed.

  (* and the generated program computes exactly that product *)
  Example program_is_the_product :
    (if FdecS (@seval F fadd fmul fopp penvS wenvS shuffle_prog)
              (prod_of aS bS) then true else false) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* a prover who permutes the second components differently fails *)
  Definition bBad : list F := [fpow xS 3; fpow xS 2; fpow xS 1]%list.

  Example tampered_differs :
    (if FdecS (prod_of aS bBad) (prod_of aInt bInt) then true else false)
    = false.
  Proof. vm_compute; reflexivity. Qed.

  (* ---------------- compiling it ---------------- *)

  Definition cgS (i : Z) : G := gpow gen (mk_field i).

  Definition gsS : list G :=
    List.map cgS [1; 2; 3; 5; 7; 11; 13; 17; 19]%Z.

  Definition rhoS : F := mk_field 29%Z.
  Definition a0S : F := mk_field 31%Z.
  Definition b0S : F := mk_field 37%Z.
  Definition g0S : F := fmul a0S b0S.

  Definition compiledS : (@cstate F G * list F) :=
    compile_arithS gsS rhoS a0S b0S g0S usedS penvS wenvS shuffle_prog.

  Definition shuffle_state : @cstate F G := fst compiledS.
  Definition shuffle_wit : list F := snd compiledS.

  Example gens_match :
    List.length gsS = (3 * S (@arith_gates F usedS shuffle_prog))%nat.
  Proof. reflexivity. Qed.

  Definition muS : nat := rounds_for 9.

  Example rounds_is_four : muS = 4%nat.
  Proof. reflexivity. Qed.

  (* ---------------- running the protocol ---------------- *)

  Definition shuffle_run (rw : list F) (c : F) (cs : list F) : bool :=
    pi1_verifyS muS
      (pad_stateS (Nat.pow 2 muS) shuffle_state)
      (pi1_proveS muS (pad_stateS (Nat.pow 2 muS) shuffle_state)
         (pad_scalS (Nat.pow 2 muS) shuffle_wit)
         (pad_scalS (Nat.pow 2 muS) rw) c cs).

  Theorem shuffle_run_true :
    ∀ (rw : list F) (c : F) (cs : list F),
    List.length rw = 9%nat -> shuffle_run rw c cs = true.
  Proof.
    intros rw c cs hrw.
    unfold shuffle_run, shuffle_state, compiledS, compile_arith, muS.
    cbn [fst].
    eapply (leaf_join_complete (List.length gsS) rhoS
              (layout_rows gsS)
              (layout_pubs gsS (arith_witness a0S b0S g0S usedS
                                  penvS wenvS shuffle_prog))
              (arith_witness a0S b0S g0S usedS penvS wenvS shuffle_prog)
              rw c cs).
    + eapply layout_rows_width; reflexivity.
    + reflexivity.
    + rewrite hrw; reflexivity.
    + eapply layout_leaf_holds.
  Qed.

  (* ---------------- wrappers for OCaml ---------------- *)

  Definition shuffle_run_z (rw : list Z) (c : Z) (cs : list Z) : bool :=
    shuffle_run (List.map mk_field rw) (mk_field c) (List.map mk_field cs).

  Definition shuffle_run_bad (wbad rw : list Z) (c : Z) (cs : list Z)
    : bool :=
    pi1_verifyS muS
      (pad_stateS (Nat.pow 2 muS) shuffle_state)
      (pi1_proveS muS (pad_stateS (Nat.pow 2 muS) shuffle_state)
         (pad_scalS (Nat.pow 2 muS) (List.map mk_field wbad))
         (pad_scalS (Nat.pow 2 muS) (List.map mk_field rw))
         (mk_field c) (List.map mk_field cs)).

  Definition shuffle_proof (rw : list Z) (c : Z) (cs : list Z)
    : @pi1_transcript F G muS :=
    pi1_proveS muS (pad_stateS (Nat.pow 2 muS) shuffle_state)
      (pad_scalS (Nat.pow 2 muS) shuffle_wit)
      (pad_scalS (Nat.pow 2 muS) (List.map mk_field rw))
      (mk_field c) (List.map mk_field cs).

  Definition shuffle_mask (rw : list Z) (c : Z) (cs : list Z) : (Z * Z) :=
    let t := shuffle_proof rw c cs in
    (Schnorr.v (fst (fst t)), Zpfield.v (snd (fst t))).

  Definition shuffle_round_msgs (rw : list Z) (c : Z) (cs : list Z)
    : list (Z * Z) :=
    List.map (fun p => (Schnorr.v (fst p), Schnorr.v (snd p)))
      (@tr_msgs (G * G) F (list F) muS (snd (shuffle_proof rw c cs))).

  Definition shuffle_final (rw : list Z) (c : Z) (cs : list Z) : list Z :=
    List.map (fun x => Zpfield.v x)
      (@tr_last (G * G) F (list F) muS (snd (shuffle_proof rw c cs))).

  Definition shuffle_wit_z : list Z :=
    List.map (fun x => Zpfield.v x) shuffle_wit.

  Definition shuffle_gate_count : nat := @arith_gates F usedS shuffle_prog.
  Definition shuffle_dim : nat := List.length shuffle_wit.
  Definition shuffle_rounds : nat := muS.

  Definition claimed_pairs_z : list (Z * Z) :=
    List.map (fun p => (Zpfield.v (fst p), Zpfield.v (snd p)))
      (List.combine aS bS).
  Definition intended_pairs_z : list (Z * Z) :=
    List.map (fun p => (Zpfield.v (fst p), Zpfield.v (snd p)))
      (List.combine aInt bInt).

End ShuffleExample.
