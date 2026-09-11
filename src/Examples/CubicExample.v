From Stdlib Require Import Utf8 String List ZArith Lia.
From Utility Require Import Zpstar.
From Algebra Require Import Hierarchy Vector_space.
From Compiler Require Import Dsl.
From GeneralisedSigma Require Import Compression CompressedProtocol Rounds MultiFiatShamir Flatten Join LeafJoin LayoutLeaf Pipeline.
From Examples Require Import CompilerIns.
Import Vspace Schnorr Zpfield.
Import ListNotations.

(*
  An arbitrary arithmetic statement, compiled and proved.

      I know x such that  x^3 + x + 5 = 35.

  The point of this file is that nothing here is built by hand.  The
  statement is written in the surface language; Pipeline.compile_arith
  runs the whole chain -- flatten, obs_triples, the CDP layout, the
  committed leaf -- and returns the cstate together with the witness
  that opens it; and the compressed protocol runs on that pair.

  Contrast CompressedIns.v and ShuffleIns.v, which construct their
  commitments directly.  This one starts from syntax.

  Everything below is either computation or proof: cubic_gates and
  cubic_residue are the compiler's actual output, and cubic_run_true
  proves the honest prover verifies for *every* challenge.
*)

Section CubicExample.

  #[local] Notation F := CompilerIns.F.
  #[local] Notation G := CompilerIns.G.

  Definition Fdec : ∀ x y : F, {x = y} + {x <> y} :=
    @Zpfield.zp_dec CompilerIns.q.

  #[local] Notation pi1_verifyC :=
    (@pi1_verify F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation pi1_proveC :=
    (@pi1_prove F fzero fadd fmul G gone gmul gpow).
  #[local] Notation pad_stateC := (@pad_state F fzero G gone).
  #[local] Notation pad_scalC := (@pad_scal F fzero).
  #[local] Notation compile_arithC :=
    (@compile_arith F fzero fadd fmul fopp G gone gmul gpow).

  (* ---------------- the statement ---------------- *)

  (* x^3 + x + 5, as surface syntax *)
  Definition cubic : @sexpr F :=
    SAddE (SAddE (SMulE (SMulE (SPrivV "x") (SPrivV "x")) (SPrivV "x"))
                 (SPrivV "x"))
          (SConst (mk_field 5%Z)).

  Definition used0 : list string := ["x"]%string.

  (* the DSL alone cannot state it: it multiplies secrets *)
  Example cubic_rejected : @snorm F fzero fone cubic = None.
  Proof. reflexivity. Qed.

  (* two multiplication gates, and a linear residue the DSL accepts *)
  Example cubic_gates : @arith_gates F used0 cubic = 2%nat.
  Proof. reflexivity. Qed.

  Example cubic_residue_linear :
    @snorm F fzero fone (@arith_residue F used0 cubic) <> None.
  Proof. cbn; discriminate. Qed.

  (* ---------------- the witness ---------------- *)

  (* x = 3, so the gates hold 9 and 27 *)
  Definition wenvC (s : string) : F :=
    if String.eqb s "x" then mk_field 3%Z
    else if String.eqb s "''" then mk_field 9%Z
    else if String.eqb s "'''" then mk_field 27%Z
    else fzero.

  Definition penvC (_ : string) : F := fzero.

  (* the layout's padding slots; h(0) = f(0) g(0) as in the protocol *)
  Definition a0C : F := mk_field 11%Z.
  Definition b0C : F := mk_field 13%Z.
  Definition g0C : F := fmul a0C b0C.

  (* the statement really is satisfied at this witness *)
  (* decided, not stated as an equality: Zp elements carry a proof
     component, so two equal values need not be syntactically equal *)
  Example cubic_holds :
    (if Fdec (@seval F fadd fmul fopp penvC wenvC cubic)
             (mk_field 35%Z) then true else false) = true.
  Proof. vm_compute; reflexivity. Qed.

  (* ---------------- compiling it ---------------- *)

  Definition cg (i : Z) : G := gpow gen (mk_field i).

  (* 3 * (gates + 1) = 9 generators *)
  Definition gsC : list G :=
    List.map cg [1; 2; 3; 5; 7; 11; 13; 17; 19]%Z.

  Definition rhoC : F := mk_field 23%Z.

  Definition compiled : (@cstate F G * list F) :=
    compile_arithC gsC rhoC a0C b0C g0C used0 penvC wenvC cubic.

  Definition cubic_state : @cstate F G := fst compiled.
  Definition cubic_wit : list F := snd compiled.

  Example gens_match :
    List.length gsC = (3 * S (@arith_gates F used0 cubic))%nat.
  Proof. reflexivity. Qed.

  Example wit_dim : List.length cubic_wit = 9%nat.
  Proof. reflexivity. Qed.

  Definition muC : nat := rounds_for 9.

  Example rounds_is_four : muC = 4%nat.
  Proof. reflexivity. Qed.

  (* ---------------- running the protocol ---------------- *)

  Definition cubic_run (rw : list F) (c : F) (cs : list F) : bool :=
    pi1_verifyC muC
      (pad_stateC (Nat.pow 2 muC) cubic_state)
      (pi1_proveC muC (pad_stateC (Nat.pow 2 muC) cubic_state)
         (pad_scalC (Nat.pow 2 muC) cubic_wit)
         (pad_scalC (Nat.pow 2 muC) rw) c cs).

  (* proved, not tested: the honest prover verifies at every challenge *)
  Theorem cubic_run_true :
    ∀ (rw : list F) (c : F) (cs : list F),
    List.length rw = 9%nat -> cubic_run rw c cs = true.
  Proof.
    intros rw c cs hrw.
    unfold cubic_run, cubic_state, compiled, compile_arith, muC.
    cbn [fst].
    eapply (leaf_join_complete (List.length gsC) rhoC
              (layout_rows gsC)
              (layout_pubs gsC (arith_witness a0C b0C g0C used0
                                  penvC wenvC cubic))
              (arith_witness a0C b0C g0C used0 penvC wenvC cubic)
              rw c cs).
    + eapply layout_rows_width; reflexivity.
    + reflexivity.
    + rewrite hrw; reflexivity.
    + eapply layout_leaf_holds.
  Qed.

  (* ---------------- wrappers for OCaml ---------------- *)

  Definition cubic_run_z (rw : list Z) (c : Z) (cs : list Z) : bool :=
    cubic_run (List.map mk_field rw) (mk_field c) (List.map mk_field cs).

  (* a prover who does not know x *)
  Definition cubic_run_bad (wbad rw : list Z) (c : Z) (cs : list Z)
    : bool :=
    pi1_verifyC muC
      (pad_stateC (Nat.pow 2 muC) cubic_state)
      (pi1_proveC muC (pad_stateC (Nat.pow 2 muC) cubic_state)
         (pad_scalC (Nat.pow 2 muC) (List.map mk_field wbad))
         (pad_scalC (Nat.pow 2 muC) (List.map mk_field rw))
         (mk_field c) (List.map mk_field cs)).

  (* ---------------- the transcript, as integers ---------------- *)

  (*
    The proof itself, so a driver can print it.  A Pi_1 transcript is
    the masking commitment A, the masking challenge, and then one
    (A, B) pair per compression round followed by the final response --
    which after four rounds is a single field element rather than the
    nine the witness started as.
  *)
  Definition cubic_proof (rw : list Z) (c : Z) (cs : list Z)
    : @pi1_transcript F G muC :=
    pi1_proveC muC (pad_stateC (Nat.pow 2 muC) cubic_state)
      (pad_scalC (Nat.pow 2 muC) cubic_wit)
      (pad_scalC (Nat.pow 2 muC) (List.map mk_field rw))
      (mk_field c) (List.map mk_field cs).

  (* the masking commitment A, and the challenge bound to it *)
  Definition cubic_mask (rw : list Z) (c : Z) (cs : list Z) : (Z * Z) :=
    let t := cubic_proof rw c cs in
    (Schnorr.v (fst (fst t)), Zpfield.v (snd (fst t))).

  (* the (A, B) pair sent in each compression round *)
  Definition cubic_round_msgs (rw : list Z) (c : Z) (cs : list Z)
    : list (Z * Z) :=
    List.map (fun p => (Schnorr.v (fst p), Schnorr.v (snd p)))
      (@tr_msgs (G * G) F (list F) muC (snd (cubic_proof rw c cs))).

  (* the final response: one field element, not nine *)
  Definition cubic_final (rw : list Z) (c : Z) (cs : list Z) : list Z :=
    List.map (fun x => Zpfield.v x)
      (@tr_last (G * G) F (list F) muC (snd (cubic_proof rw c cs))).

  (* the witness dimension it started from, for contrast *)
  Definition cubic_wit_z : list Z :=
    List.map (fun x => Zpfield.v x) cubic_wit.

  Definition cubic_gate_count : nat := @arith_gates F used0 cubic.
  Definition cubic_dim : nat := List.length cubic_wit.
  Definition cubic_rounds : nat := muC.

End CubicExample.
