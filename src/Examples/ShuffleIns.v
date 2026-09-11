From Stdlib Require Import Utf8 ZArith String List Lia.
From Utility Require Import Zpstar.
From Algebra Require Import Hierarchy Vector_space.
From GeneralisedSigma Require Import Compression CompressedProtocol Join LeafJoin.
From Examples Require Import Shuffle.
From Examples Require Import CompilerIns.
From Examples Require Import CompressedIns.
Import Vspace Schnorr Zpfield.
Import ListNotations.

(*
  A three-element shuffle, compiled and actually proved.

  ShuffleExample.v checks the *algebraic* core: the product identity
  and the permutation it forces.  This file does the other half -- it
  builds the group-level statement and runs the compressed protocol on
  it, so what comes out is a transcript, not a computation in the
  clear.

  Two families of equations over the same twelve secrets
  (a_1..a_3, r_1..r_3, b_1..b_3, s_1..s_3):

    - six Pedersen commitments  A_i = g^{a_i} h^{r_i},
                                B_i = g^{b_i} h^{s_i};
    - one multi-exponentiation  C = prod_i C_i^{a_i}, public bases,
      secret exponents -- one of Bayer-Groth's three core arguments.

  join_two_leaves puts both into a *single* commitment, and Pi_1 proves
  it in ceil(log2 12) = 4 rounds.  run_sh_true proves -- not tests --
  that the honest prover always verifies, for every challenge.

  What this does and does not show.  The transcript is a
  zero-knowledge proof of knowledge of secrets satisfying the compiled
  statement.  That those secrets encode a permutation is not computed
  here; it is what shuffle_stmt_sound *concludes* from the same
  statement holding at enough challenges.  The two halves meet on
  paper, not yet in one Rocq theorem.
*)

Section ShuffleIns.

  #[local] Notation F := CompilerIns.F.
  #[local] Notation G := CompilerIns.G.

  #[local] Notation gexpI := (@Compression.gexp F G gone gmul gpow).
  #[local] Notation leaf_stateI :=
    (@leaf_state F fzero G gone gmul gpow).
  #[local] Notation pi1_verifyI :=
    (@pi1_verify F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation pi1_proveI :=
    (@pi1_prove F fzero fadd fmul G gone gmul gpow).
  #[local] Notation pad_stateI := (@pad_state F fzero G gone).
  #[local] Notation pad_scalI := (@pad_scal F fzero).
  #[local] Notation liftI := (@lift F fadd fmul).

  Definition FdecS : ∀ x y : F, {x = y} + {x <> y} :=
    @Zpfield.zp_dec CompilerIns.q.

  (* ---------------- the secrets ---------------- *)

  (* a_1..a_3 at 0..2, r at 3..5, b at 6..8, s at 9..11 *)
  Definition nsec : nat := 12.

  Definition gg : G := cg 1.
  Definition hh : G := cg 2.

  (* public bases of the multi-exponentiation *)
  Definition mbase (k : nat) : G := cg (Z.of_nat (11 + k)).

  (*
    The shuffle: intended list (i, x^i) with x = 5, prover claiming
    pi = (1 -> 3, 2 -> 1, 3 -> 2).  So a = (3,1,2) and
    b = (x^3, x^1, x^2) = (125, 5, 25), with r and s blinding.
  *)
  Definition wsh : list F :=
    List.map mk_field
      [3; 1; 2; 11; 13; 17; 125; 5; 25; 19; 23; 29]%Z.

  (* ---------------- the two families ---------------- *)

  (* generator x in column i, y in column j, identity elsewhere *)
  Definition erow (i j : nat) (x y : G) : list G :=
    List.map (fun k => if Nat.eqb k i then x
                       else if Nat.eqb k j then y else gone)
             (List.seq 0 nsec).

  Definition mrow : list G :=
    List.map (fun k => if Nat.ltb k 3 then mbase k else gone)
             (List.seq 0 nsec).

  Definition rows_com : list (list G) :=
    [erow 0 3 gg hh; erow 1 4 gg hh; erow 2 5 gg hh;
     erow 6 9 gg hh; erow 7 10 gg hh; erow 8 11 gg hh]%list.

  Definition rows_mexp : list (list G) := [mrow]%list.

  (* the public values, defined as exactly what the witness opens *)
  Definition pubs_of (rows : list (list G)) : list G :=
    List.map (fun r => gexpI r wsh) rows.

  Definition pubs_com : list G := pubs_of rows_com.
  Definition pubs_mexp : list G := pubs_of rows_mexp.

  Lemma erow_length :
    ∀ (i j : nat) (x y : G), List.length (erow i j x y) = nsec.
  Proof.
    intros; unfold erow.
    rewrite List.length_map, List.length_seq; reflexivity.
  Qed.

  Lemma rows_com_width :
    List.Forall (fun r => List.length r = nsec) rows_com.
  Proof. repeat constructor. Qed.

  Lemma rows_mexp_width :
    List.Forall (fun r => List.length r = nsec) rows_mexp.
  Proof.
    repeat constructor.
  Qed.

  (* ---------------- one commitment, both families -------------- *)

  Definition rhoS : F := mk_field 17.
  Definition muS : nat := rounds_for nsec.

  Definition sh_state : @cstate F G :=
    leaf_stateI nsec rhoS (rows_com ++ rows_mexp)%list
                (pubs_com ++ pubs_mexp)%list.

  Definition sh_pad : @cstate F G :=
    pad_stateI (Nat.pow 2 muS) sh_state.

  Example rounds_is_four : muS = 4%nat.
  Proof. reflexivity. Qed.

  (* seven equations over twelve secrets, in one commitment *)
  Example one_commitment : List.length (cgens sh_state) = nsec.
  Proof. reflexivity. Qed.

  Definition run_sh (rw : list F) (c : F) (cs : list F) : bool :=
    pi1_verifyI muS sh_pad
      (pi1_proveI muS sh_pad
         (pad_scalI (Nat.pow 2 muS) wsh)
         (pad_scalI (Nat.pow 2 muS) rw) c cs).

  (* the honest prover always verifies -- proved, not tested *)
  Theorem run_sh_true :
    ∀ (rw : list F) (c : F) (cs : list F),
    List.length rw = nsec -> run_sh rw c cs = true.
  Proof.
    intros rw c cs hrw; unfold run_sh, sh_pad, sh_state, muS.
    eapply (join_two_leaves_complete nsec rhoS rows_com pubs_com
              rows_mexp pubs_mexp wsh rw c cs).
    + eapply rows_com_width.
    + eapply rows_mexp_width.
    + reflexivity.
    + reflexivity.
    + exact hrw.
    + reflexivity.
    + reflexivity.
  Qed.

  (* ---------------- wrappers for OCaml ---------------- *)

  Definition run_sh_z (rw : list Z) (c : Z) (cs : list Z) : bool :=
    run_sh (List.map mk_field rw) (mk_field c) (List.map mk_field cs).

  (* a prover who does not know the secrets: wrong witness *)
  Definition run_sh_bad (wbad : list Z) (rw : list Z)
    (c : Z) (cs : list Z) : bool :=
    pi1_verifyI muS sh_pad
      (pi1_proveI muS sh_pad
         (pad_scalI (Nat.pow 2 muS) (List.map mk_field wbad))
         (pad_scalI (Nat.pow 2 muS) (List.map mk_field rw))
         (mk_field c) (List.map mk_field cs)).

  Definition proof_rounds : nat := muS.
  Definition secrets : nat := nsec.
  Definition equations : nat :=
    List.length (rows_com ++ rows_mexp)%list.

  (* ---------------- the algebraic side, for OCaml -------------- *)

  Definition pairs_of (u v : list Z) : list (F * F) :=
    List.combine (List.map mk_field u) (List.map mk_field v).

  (* prod_i (z - (y*p1 + p2)) *)
  Definition prodF (y z : F) (Pl : list (F * F)) : F :=
    List.fold_right (fun u acc => fmul (fsub z u) acc) fone
      (List.map (liftI y) Pl).

  (* does the shuffle identity hold at this (y, z)? *)
  Definition shuffle_id_z (y z : Z) (a b c d : list Z) : bool :=
    if FdecS (prodF (mk_field y) (mk_field z) (pairs_of a b))
             (prodF (mk_field y) (mk_field z) (pairs_of c d))
    then true else false.

  (* does this y separate the pairs? *)
  Definition sep_z (y : Z) (a b c d : list Z) : bool :=
    @sep_check F fadd fmul FdecS (mk_field y)
      (pairs_of a b) (pairs_of c d).

End ShuffleIns.
