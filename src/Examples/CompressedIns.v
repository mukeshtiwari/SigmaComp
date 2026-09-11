From Stdlib Require Import Utf8 ZArith
  Vector String List Lia.
From Utility Require Import Zpstar.
From Algebra Require Import Hierarchy Vector_space.
From GeneralisedSigma Require Import Rounds Folding Compression CompressedProtocol.
From Examples Require Import CompilerIns.
Import Vspace Schnorr Zpfield.
Import ListNotations.

(*
  A concrete, executable instance of the compressed pivot Pi_2, over
  the same small Schnorr group (p = 5927, q = 2963, g = 4) as the other
  runnable examples here.

  The statement is a dimension-4 compact commitment:

      Q = g_1^{z_1} g_2^{z_2} g_3^{z_3} g_4^{z_4} * k^{L(z)}

  with public generators g_i, public auxiliary generator k and public
  linear form L = (1, 2, 3, 4).  The prover knows z = (2, 3, 5, 7).
  With mu = 2 rounds the dimension halves twice, so the final message
  is a *single* field element instead of four -- which is the whole
  point of compression, and is visible in `proof_size' below.

  Everything here is computation: `run' produces the proof and checks
  it, `run_tampered' shows a modified final message being rejected, and
  `run_true' proves -- not tests -- that the honest run always
  verifies, for every pair of challenges.  The wrappers are extracted
  to OCaml by src/Extraction (Compilerlib); the driver is
  src/Executable/Compressedcode/main.ml.
*)
Section CompressedIns.

  #[local] Notation F := CompilerIns.F.
  #[local] Notation G := CompilerIns.G.

  #[local] Notation gexpI := (@Compression.gexp F G gone gmul gpow).
  #[local] Notation linI := (@Compression.lin F fzero fadd fmul).
  #[local] Notation cstepI := (@cstep F fadd fmul G gmul gpow).
  #[local] Notation cbaseI :=
    (@cbase F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation cprove := (@compress_prove F fzero fadd fmul G gone
    gmul gpow).

  (* the public generator vector, the auxiliary generator and the
     public linear form *)
  Definition cg (i : Z) : G := gpow gen (mk_field i).

  Definition gsI : list G := [cg 1; cg 2; cg 3; cg 5]%list.
  Definition kkI : G := cg 7.
  Definition lsI : list F :=
    [mk_field 1; mk_field 2; mk_field 3; mk_field 4]%list.

  (* the prover's secret *)
  Definition witI : list F :=
    [mk_field 2; mk_field 3; mk_field 5; mk_field 7]%list.

  (* the commitment, defined as exactly what the witness opens *)
  Definition targetI : G :=
    gmul (gexpI gsI witI) (gpow kkI (linI lsI witI)).

  Definition st0 : @cstate F G := mkstate gsI kkI lsI targetI.

  Lemma st0_dims : List.length (cgens st0) = Nat.pow 2 2.
  Proof. reflexivity. Qed.

  Lemma st0_form_dims : List.length (cform st0) = Nat.pow 2 2.
  Proof. reflexivity. Qed.

  Lemma wit_dims : List.length witI = Nat.pow 2 2.
  Proof. reflexivity. Qed.

  (* the opening holds by construction, so this needs no computation *)
  Lemma st0_open :
    gmul (gexpI (cgens st0) witI)
         (gpow (caux st0) (linI (cform st0) witI)) = ctarget st0.
  Proof. reflexivity. Qed.

  (* ---------------- running the protocol ---------------- *)

  Definition proofI (c1 c2 : F) : @transcript (G * G) F (list F) 2 :=
    cprove 2 st0 witI [c1; c2]%list.

  Definition run (c1 c2 : F) : bool :=
    verify_fold cstepI cbaseI 2 st0 (proofI c1 c2).

  (* The honest run always verifies -- proved, not tested. *)
  Theorem run_true : ∀ c1 c2 : F, run c1 c2 = true.
  Proof.
    intros c1 c2; unfold run, proofI.
    eapply (compress_complete 2 st0 witI [c1; c2]%list
              st0_dims st0_form_dims wit_dims st0_open).
  Qed.

  (* Tampering with the final message: replace it and watch the
     verifier reject. *)
  Definition with_fin (t : @transcript (G * G) F (list F) 2)
    (z : list F) : @transcript (G * G) F (list F) 2 :=
    (fst t, (fst (snd t), z)).

  Definition run_tampered (c1 c2 : F) : bool :=
    verify_fold cstepI cbaseI 2 st0
      (with_fin (proofI c1 c2) [mk_field 1]%list).

  (* how much the prover actually sends: 2 group elements per round,
     plus a final vector of dimension 2^mu / 2^mu = 1 *)
  Definition proof_size (mu : nat) : nat := (2 * mu + 1)%nat.

  (* ---------------- extraction wrappers ---------------- *)

  Definition run_z (c1 c2 : Z) : bool := run (mk_field c1) (mk_field c2).

  Definition run_tampered_z (c1 c2 : Z) : bool :=
    run_tampered (mk_field c1) (mk_field c2).

  (* the final message of an honest proof, as integers *)
  Definition final_msg (c1 c2 : Z) : list Z :=
    List.map (fun x => Zpfield.v x)
      (snd (snd (proofI (mk_field c1) (mk_field c2)))).

  (* the two group elements sent in round 1, as integers *)
  Definition round1_msg (c1 c2 : Z) : (Z * Z) :=
    let a := fst (fst (proofI (mk_field c1) (mk_field c2))) in
    (Schnorr.v (fst a), Schnorr.v (snd a)).


  (* ---------------- an odd dimension, by padding ---------------- *)

  (*
    Dimension 3 is not a power of two, so the fold cannot be run on it
    directly.  rounds_for 3 = 2, and padding to 2^2 = 4 with an
    identity generator and a zero coefficient leaves the commitment
    unchanged -- run3_true proves the padded run verifies, for every
    challenge and every prover randomness.
  *)

  Definition gs3 : list G := [cg 1; cg 2; cg 3]%list.
  Definition ls3 : list F :=
    [mk_field 1; mk_field 2; mk_field 3]%list.
  Definition wit3 : list F :=
    [mk_field 2; mk_field 3; mk_field 5]%list.

  Definition target3 : G :=
    gmul (gexpI gs3 wit3) (gpow kkI (linI ls3 wit3)).

  Definition st3 : @cstate F G := mkstate gs3 kkI ls3 target3.

  Definition mu3 : nat := rounds_for (List.length (cgens st3)).

  Definition sp3 : @cstate F G :=
    @pad_state F fzero G gone (Nat.pow 2 mu3) st3.

  #[local] Notation padF := (@pad_scal F fzero).
  #[local] Notation pi1verI :=
    (@pi1_verify F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation pi1provI :=
    (@pi1_prove F fzero fadd fmul G gone gmul gpow).

  Definition run3 (rw : list F) (c : F) (cs : list F) : bool :=
    pi1verI mu3 sp3
      (pi1provI mu3 sp3
         (padF (Nat.pow 2 mu3) wit3)
         (padF (Nat.pow 2 mu3) rw) c cs).

  Example mu3_is_two : mu3 = 2%nat.
  Proof. reflexivity. Qed.

  Theorem run3_true :
    ∀ (rw : list F) (c : F) (cs : list F),
    List.length rw = 3%nat -> run3 rw c cs = true.
  Proof.
    intros rw c cs hrw; unfold run3.
    eapply (pi1_complete_any_dim st3 wit3 rw c cs);
    [reflexivity | reflexivity | exact hrw | reflexivity].
  Qed.

  (* extraction wrapper: three integers of prover randomness *)
  Definition run3_z (r1 r2 r3 c1 c2 c3 : Z) : bool :=
    run3 [mk_field r1; mk_field r2; mk_field r3]%list
      (mk_field c1) [mk_field c2; mk_field c3]%list.

  Definition dim3_rounds : nat := mu3.

End CompressedIns.
