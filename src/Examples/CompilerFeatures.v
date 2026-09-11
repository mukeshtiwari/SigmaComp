From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar Sha256.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl Lagrange Threshold Nizk.
From Examples Require Import Prime CompilerIns NotEqualsExample.
Import Vspace Schnorr Zpfield
  ListNotations VectorNotations.

(*
  Concrete instances of the proven-but-so-far-undemoed features, over
  the same small Schnorr group as CompilerIns.v (p = 5927, q = 2963,
  G = 4).  Three protocols are exported for extraction; the driver is
  src/Executable/Featurescode/main.ml.

  1. Range (Dsl.range_stmt, theorem range_sound): "x ∈ [0, 10)" for
     the committed x = 6, via bit commitments over the weights
     [1; 2; 4; 2] and the linking equation A^x·Π A^{-w_i·b_i} = 1.
     One merged Leaf — 9 equations, 13 private scalars.

  2. Not-equals through the surface pipeline (Dsl.elab, theorems
     elab_sound / neq_sound / neq_complete): the sigma-compiler
     notequals.rs statement from NotEqualsExample.v,

         C = (3x+1)·A + r·B  AND  2x−5 ≠ 1,

     elaborated at runtime by the extracted `elab` (the not-equals
     lowering commits to L(x) = 2x−6 and proves knowledge of
     j = L(x)⁻¹ with A = C'^j·B^s), then compiled and run at the
     honest witness x = 2.

  3. Shamir-style t-of-n threshold (Threshold.thresh_verify,
     theorems thresh_complete / comp_thresh_special_sound): a 2-of-3
     proof of "I know the discrete log of H_i" where the prover
     holds the witnesses of children 0 and 1 and simulates child 2.
     The challenges of the three children are constrained to a
     degree-1 interpolant through (0, c), leaving the prover exactly
     n − thr = 1 challenge of freedom.

  The commitment randomness and demo witnesses are fixed here; the
  per-run protocol randomness comes from the OCaml driver.  The
  second base B = G^17 has a demo-known discrete log — a deployment
  derives an independent base.  Correctness of every accepting run
  is the corresponding completeness theorem; what the executable
  adds is the extracted code actually running.
*)
Section CompilerFeatures.

  #[local] Open Scope string_scope.

  Definition finv : F -> F := @Zpfield.zp_inv q.
  Definition fdec : forall x y : F, {x = y} + {x <> y} :=
    @Zpfield.zp_dec q.
  Definition genB : G := gpow gen (mk_field 17).
  Definition penvF : string -> F := fun _ => fone.
  Definition fnatF : nat -> F := @fnat F fzero fone fadd.

  (* ---------------- 1. range: x = 6 ∈ [0, 10) ---------------- *)

  Definition uR : nat := 10.

  Example range_weights_10 :
    range_weights uR = [1%nat; 2%nat; 4%nat; 2%nat]%list := eq_refl.

  Definition xR : F := mk_field 6.
  (* bits of 6 over the weights [1;2;4;2]: 2 + 4 = 6 *)
  Definition bR (i : nat) : nat :=
    List.nth i [0%nat; 1%nat; 1%nat; 0%nat]%list 0%nat.
  (* fixed commitment randomness (demo); s_i closes the second bit
     equation Cb_i = Cb_i^{b_i}·B^{s_i}: s = 0 for b = 1, s = r
     for b = 0 *)
  Definition rR (i : nat) : F := mk_field (Z.of_nat (21 + i)).
  Definition sR (i : nat) : F :=
    if Nat.eqb (bR i) 1 then fzero else rR i.
  (* the published bit commitments  Cb_i = A^{b_i}·B^{r_i} *)
  Definition CbR (i : nat) : G :=
    gmul (gpow gen (fnatF (bR i))) (gpow genB (rR i)).

  Definition genvR : string -> G :=
    fun s =>
      if String.eqb s "A" then gen
      else if String.eqb s "B" then genB
      else if String.eqb s (bit_C "x" 0) then CbR 0
      else if String.eqb s (bit_C "x" 1) then CbR 1
      else if String.eqb s (bit_C "x" 2) then CbR 2
      else if String.eqb s (bit_C "x" 3) then CbR 3
      else gone.

  Definition wenvR : string -> F :=
    fun s =>
      if String.eqb s "x" then xR
      else if String.eqb s (bit_b "x" 0) then fnatF (bR 0)
      else if String.eqb s (bit_b "x" 1) then fnatF (bR 1)
      else if String.eqb s (bit_b "x" 2) then fnatF (bR 2)
      else if String.eqb s (bit_b "x" 3) then fnatF (bR 3)
      else if String.eqb s (bit_r "x" 0) then rR 0
      else if String.eqb s (bit_r "x" 1) then rR 1
      else if String.eqb s (bit_r "x" 2) then rR 2
      else if String.eqb s (bit_r "x" 3) then rR 3
      else if String.eqb s (bit_s "x" 0) then sR 0
      else if String.eqb s (bit_s "x" 1) then sR 1
      else if String.eqb s (bit_s "x" 2) then sR 2
      else if String.eqb s (bit_s "x" 3) then sR 3
      else fzero.

  Definition privsR : Vector.t string 13 :=
    ["x";
     bit_b "x" 0; bit_b "x" 1; bit_b "x" 2; bit_b "x" 3;
     bit_r "x" 0; bit_r "x" 1; bit_r "x" 2; bit_r "x" 3;
     bit_s "x" 0; bit_s "x" 1; bit_s "x" 2; bit_s "x" 3].

  Definition stmtR : @stmt F :=
    @range_stmt F fzero fone fadd fopp "A" "B" "x" uR.

  (* the checkers accept, by computation *)
  Example range_wf : wf_stmt privsR stmtR = true := eq_refl.
  Example range_nodup :
    nodupb (Vector.to_list privsR) = true := eq_refl.
  Example range_disj : disj_inv stmtR = true := eq_refl.

  (* the same checks, as a runtime boolean for the driver *)
  Definition range_checks : bool :=
    andb (wf_stmt privsR stmtR)
      (andb (nodupb (Vector.to_list privsR)) (disj_inv stmtR)).

  Definition relR : @comp_rel G :=
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 13
      privsR genvR penvF stmtR.
  Definition witR : @comp_witness F G relR :=
    @compile_witness F 13 privsR wenvR.

  Definition range_rand
    (u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : F) :
    @comp_rand F G relR :=
    [u1; u2; u3; u4; u5; u6; u7; u8; u9; u10; u11; u12; u13].
  Definition range_prove (us : @comp_rand F G relR) (c : F) :
    @comp_transcript F G relR :=
    @comp_prove F fadd fmul fsub fopp G gone gmul gpow relR witR us c.
  Definition range_verify (c : F) (t : @comp_transcript F G relR) :
    bool :=
    @comp_verify F fsub G gone gmul gpow gdec relR c t.

  (* Why Nizk.ann_to_list exists.  This statement compiles to a single
     leaf of 9 equations, so its announcement is 9 group elements: a
     Fiat-Shamir instantiation that reached in with Vector.hd would
     bind 1 of them and leave 8 free.  ann_to_list returns all 9, and
     Nizk.ann_to_list_inj proves that is everything. *)
  Example range_ann_size : ann_size relR = 9%nat := eq_refl.

  (* -------- 2. not-equals through the surface pipeline -------- *)

  Definition nq_surfaceI : @sstmt F :=
    @NotEqualsExample.nq_stmt F fone fadd.
  (* the extracted elaborator runs in the executable; the fallback
     branch is dead (nq_elab_ok below) *)
  Definition nq_elabI : @stmt F :=
    match @elab F fzero fone "A" "B" nq_surfaceI with
    | Some s => s
    | None => SLeaf []%list
    end.
  Example nq_elab_ok :
    match @elab F fzero fone "A" "B" nq_surfaceI with
    | Some _ => true | None => false
    end = true := eq_refl.

  Definition privsQ : Vector.t string 5 :=
    ["x"; "r"; r_name "x"; neq_j "x"; neq_s "x"].

  Example nq_wf : wf_stmt privsQ nq_elabI = true := eq_refl.
  Example nq_nodup :
    nodupb (Vector.to_list privsQ) = true := eq_refl.
  Example nq_disj : disj_inv nq_elabI = true := eq_refl.

  (* elaboration success and the checks, as a runtime boolean *)
  Definition nq_checks : bool :=
    andb (match @elab F fzero fone "A" "B" nq_surfaceI with
          | Some _ => true | None => false end)
      (andb (wf_stmt privsQ nq_elabI)
        (andb (nodupb (Vector.to_list privsQ)) (disj_inv nq_elabI))).

  (* honest witness x = 2 (so 2x−5 = −1 ≠ 1), r = 9, commitment
     randomness 11; the lowering's auxiliary witnesses are
     j = L(x)⁻¹ and s = −r·j for L(x) = 2x−6 *)
  Definition xQ : F := mk_field 2.
  Definition rQ : F := mk_field 9.
  Definition rcQ : F := mk_field 11.
  Definition LQ : F := fsub (fmul (mk_field 2) xQ) (mk_field 6).
  Definition jQ : F := finv LQ.
  Definition sQ : F := fopp (fmul rcQ jQ).
  (* instance points:  C = A^{3·2+1}·B^9,  C' = A^{L(x)}·B^{11} *)
  Definition CQ : G := gmul (gpow gen (mk_field 7)) (gpow genB rQ).
  Definition CcQ : G := gmul (gpow gen LQ) (gpow genB rcQ).

  Definition genvQ : string -> G :=
    fun s =>
      if String.eqb s "A" then gen
      else if String.eqb s "B" then genB
      else if String.eqb s "C" then CQ
      else if String.eqb s (c_name "x") then CcQ
      else gone.

  Definition wenvQ : string -> F :=
    fun s =>
      if String.eqb s "x" then xQ
      else if String.eqb s "r" then rQ
      else if String.eqb s (r_name "x") then rcQ
      else if String.eqb s (neq_j "x") then jQ
      else if String.eqb s (neq_s "x") then sQ
      else fzero.

  Definition relQ : @comp_rel G :=
    @compile F fadd fmul fopp G gone ginv_g gmul gpow 5
      privsQ genvQ penvF nq_elabI.
  Definition witQ : @comp_witness F G relQ :=
    @compile_witness F 5 privsQ wenvQ.

  Definition nq_rand (u1 u2 u3 u4 u5 : F) : @comp_rand F G relQ :=
    [u1; u2; u3; u4; u5].
  Definition nq_prove (us : @comp_rand F G relQ) (c : F) :
    @comp_transcript F G relQ :=
    @comp_prove F fadd fmul fsub fopp G gone gmul gpow relQ witQ us c.
  Definition nq_verify (c : F) (t : @comp_transcript F G relQ) :
    bool :=
    @comp_verify F fsub G gone gmul gpow gdec relQ c t.

  (* ------------- 3. threshold: 2-of-3 Schnorr ------------- *)

  (* node points 1, 2, 3; child i proves  H_i = G^{w_i} with
     w_i = 10·(i+1); the prover holds w_0, w_1 and simulates
     child 2 *)
  Definition xsT : list F :=
    [mk_field 1; mk_field 2; mk_field 3]%list.
  Definition wT (i : nat) : F := mk_field (Z.of_nat (10 * S i)).
  Definition pubT (i : nat) : G := gpow gen (wT i).
  Definition relT (i : nat) : @comp_rel G :=
    Leaf 1 1 [[gen]] [pubT i].
  Definition transT : Type := (Vector.t G 1 * Vector.t F 1)%type.
  Definition defaultT : transT := ([gone], [fzero]).
  Definition cvT (i : nat) (c : F) (t : transT) : bool :=
    @comp_verify F fsub G gone gmul gpow gdec (relT i) c t.

  (* the degree-1 interpolant through (0, c) and the simulated
     child's (x_2, csim); each child's challenge is its value *)
  Definition lagF : list (F * F) -> F -> F :=
    @lag_interp F fzero fone fadd fmul fsub finv.
  Definition baseT (c csim : F) : list (F * F) :=
    [(fzero, c); (mk_field 3, csim)]%list.
  Definition chalT (c csim : F) (i : nat) : F :=
    lagF (baseT c csim) (List.nth i xsT fzero).

  Definition trT (u0 u1 z2 c csim : F) (i : nat) : transT :=
    if Nat.eqb i 2
    then @comp_simulate F fsub fopp G gone gmul gpow (relT 2)
           [z2] (chalT c csim 2)
    else @comp_prove F fadd fmul fsub fopp G gone gmul gpow (relT i)
           [wT i] [if Nat.eqb i 0 then u0 else u1] (chalT c csim i).

  Definition csT (c csim : F) : list F :=
    List.map (chalT c csim) (List.seq 0 3).
  Definition tsT (u0 u1 z2 c csim : F) : list transT :=
    List.map (trT u0 u1 z2 c csim) (List.seq 0 3).

  (* u0, u1: honest commitment randomness; z2: simulator response;
     csim: the simulated child's challenge; c: verifier challenge *)
  Definition thresh_run (u0 u1 z2 csim c : F) : bool :=
    @thresh_verify F fzero fone fadd fmul fsub finv fdec transT
      cvT xsT 2 3 defaultT c (csT c csim) (tsT u0 u1 z2 c csim)
      (baseT c csim).

End CompilerFeatures.
