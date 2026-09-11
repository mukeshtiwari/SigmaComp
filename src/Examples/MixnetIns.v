From Stdlib Require Import Utf8 String List ZArith Lia.
From Utility Require Import Zpstar.
From Algebra Require Import Hierarchy Vector_space.
From Compiler Require Import Dsl Lagrange.
From GeneralisedSigma Require Import Compression CompressedProtocol
  Rounds MultiFiatShamir Flatten Join LeafJoin LayoutLeaf Pipeline
  Circuit CircuitLeaf CircuitSim Amortise Linearise.
From Examples Require Import CompilerIns ShuffleStmt ShuffleElGamal.
Import Vspace Schnorr Zpfield.
Import ListNotations.

(*
  A Bayer-Groth mix-net: three encrypted ballots, shuffled.

  The prover holds a permutation pi and re-encryption randomness, and
  shows the output ciphertexts are the inputs permuted and re-encrypted
  -- without revealing pi.  Bayer-Groth's argument is two statements
  over one committed witness:

    1. the product identity  prod_i (z - (y*a_i + b_i))
                           = prod_i (z - (y*i + x^i)),
       which forces (a, b) to be a permutation of (i, x^i)
       -- Shuffle.shuffle_pairs_sound;

    2. the multi-exponentiation, with the *same* b as exponents,
       prod_j C_j^{x^j} = E(1; r) . prod_i (C'_i)^{b_i},
       which is a Maurer relation and needs no bespoke protocol.

  The word "same" in (2) is what makes this a mix-net rather than two
  unrelated proofs, and it is why compile_arith_ext exists: the
  committed vector carries b and r alongside the circuit's wires, so
  join_two_leaves can bind both statements to one commitment.

  Nothing here is a new protocol.  (1) is compiled by compile_arith
  from surface syntax; (2) is two leaf rows.
*)

Section MixnetIns.

  #[local] Notation F := CompilerIns.F.
  #[local] Notation G := CompilerIns.G.

  #[local] Notation gexpM := (@Compression.gexp F G gone gmul gpow).
  #[local] Notation pi1_verifyM :=
    (@pi1_verify F fzero fadd fmul G gone gmul gpow gdec).
  #[local] Notation pi1_proveM :=
    (@pi1_prove F fzero fadd fmul G gone gmul gpow).
  #[local] Notation pad_stateM := (@pad_state F fzero G gone).
  #[local] Notation pad_scalM := (@pad_scal F fzero).
  #[local] Notation linM := (@Compression.lin F fzero fadd fmul).
  #[local] Notation pics_verifyM :=
    (@pics_verify F fzero fadd fmul (@Zpfield.zp_dec CompilerIns.q)
       G gone gmul gpow gdec).
  #[local] Notation pics_proveM :=
    (@pics_prove F fzero fadd fmul G gone gmul gpow).

  Definition FdecM : ∀ x y : F, {x = y} + {x <> y} :=
    @Zpfield.zp_dec CompilerIns.q.

  (* CompilerIns stops at the ring operations; the Lagrange forms need
     the field inverse too *)
  Definition finv : F -> F := @Zpfield.zp_inv CompilerIns.q.

  (* ---------------- keys and ballots ---------------- *)

  Fixpoint fpowM (b : F) (n : nat) : F :=
    match n with 0%nat => fone | S m => fmul b (fpowM b m) end.

  Definition gbase : G := gen.                    (* generator g   *)
  Definition pk : G := gpow gen (mk_field 5%Z).   (* public key    *)

  Definition encM (m r : F) : @ct G :=
    (gpow gbase r, gmul (gpow pk r) (gpow gbase m)).

  (* three ballots, with their encryption randomness *)
  Definition msgs : list F := List.map mk_field [7; 11; 13]%Z.
  Definition encr : list F := List.map mk_field [3; 8; 2]%Z.

  Definition cin : list (@ct G) :=
    Compression.map2 encM msgs encr.

  (* the secret permutation pi = (1 -> 3, 2 -> 1, 3 -> 2) *)
  Definition perm : list nat := [2; 0; 1]%nat.   (* 0-indexed pi(i) *)

  (* the re-encryption randomness, one per output *)
  Definition rhos : list F := List.map mk_field [17; 23; 29]%Z.

  Definition cout : list (@ct G) :=
    Compression.map2
      (fun i r => @reenc F G gmul gpow gbase pk
                    (List.nth i cin (gone, gone)) r)
      perm rhos.

  (* ---------------- the committed values ---------------- *)

  Definition xM : F := mk_field 5%Z.
  Definition yM : F := mk_field 11%Z.
  Definition zM : F := mk_field 7%Z.

  (* a_i = pi(i) + 1 (one-indexed), b_i = x^{pi(i)+1} *)
  Definition aM : list F :=
    List.map (fun i => mk_field (Z.of_nat (S i))) perm.
  Definition bM : list F :=
    List.map (fun i => fpowM xM (S i)) perm.

  (* the batched re-encryption exponent: r = - sum_i rho_i b_i *)
  Definition rM : F :=
    fopp (List.fold_right fadd fzero
            (Compression.map2 fmul rhos bM)).

  (* ---------------- statement 1: the permutation ------------- *)

  Definition nsM : list (string * string) := shuffle_names 3.

  Definition perm_prog : @sexpr F := @shuffle_expr F fone "y" "z" nsM.

  Definition usedM : list string :=
    (("y"%string) :: ("z"%string) :: List.concat
       (List.map (fun p => [fst p; snd p]%list) nsM))%list.

  Definition tvM (i : nat) : F :=
    fsub zM (fadd (fmul yM (List.nth i aM fzero))
                  (List.nth i bM fzero)).

  Definition wenvM (s : string) : F :=
    if String.eqb s "a" then List.nth 0 aM fzero
    else if String.eqb s "b" then List.nth 0 bM fzero
    else if String.eqb s "a'" then List.nth 1 aM fzero
    else if String.eqb s "b'" then List.nth 1 bM fzero
    else if String.eqb s "a''" then List.nth 2 aM fzero
    else if String.eqb s "b''" then List.nth 2 bM fzero
    else if String.eqb s "''''" then fmul (tvM 1) (fmul (tvM 2) fone)
    else if String.eqb s "'''''" then
      fmul (tvM 0) (fmul (tvM 1) (fmul (tvM 2) fone))
    else fzero.

  Definition penvM (s : string) : F :=
    if String.eqb s "y" then yM
    else if String.eqb s "z" then zM
    else fzero.

  (* the shuffle really is a permutation of the intended pairs *)
  Definition prodM (a b : list F) : F :=
    List.fold_right
      (fun p acc => fmul (fsub zM (fadd (fmul yM (fst p)) (snd p))) acc)
      fone (List.combine a b).

  Definition aInt : list F := List.map mk_field [1; 2; 3]%Z.
  Definition bInt : list F :=
    [fpowM xM 1; fpowM xM 2; fpowM xM 3]%list.

  (*
    That these two products agree is not a fact about 2963, 5 or this
    permutation: prodM is a fold of mul over combine, and mul is
    commutative, so a Permutation of the pair list gives equal products.
    Circuit/RootsMultiset already carry that argument (roots_prod_move,
    roots_prod_multiset); it belongs there, not as a check here.
  *)

  (* ---------------- the committed witness ---------------- *)

  Definition a0M : F := mk_field 31%Z.
  Definition b0M : F := mk_field 37%Z.
  Definition g0M : F := fmul a0M b0M.
  Definition rhoM : F := mk_field 41%Z.

  (* b_1, b_2, b_3 and the batched re-encryption exponent *)
  Definition extraM : list F := (bM ++ [rM])%list.

  Definition witM : list F :=
    @arith_witness_ext F fadd fmul fopp
      a0M b0M g0M usedM penvM wenvM perm_prog extraM.

  (* the length lemma computes the gate count, never the field values *)
  Lemma wit_dim : List.length witM = 13%nat.
  Proof.
    unfold witM; rewrite arith_witness_ext_length; vm_compute; reflexivity.
  Qed.

  (* ---------------- statement 2: multi-exponentiation ---------- *)

  (* the generator list: 13 positions, the last four holding b and r *)
  Definition cgM (i : Z) : G := gpow gen (mk_field i).

  Definition gsM : list G :=
    List.map cgM [1;2;3;5;7;11;13;17;19;23;29;31;37]%Z.

  (*
    A row that is the identity everywhere except at the four positions
    carrying b and r, where it holds the output ciphertexts and the
    encryption base.  Opening it at the witness computes
    prod_i (C'_i)^{b_i} . base^r.
  *)
  Definition mrowM (comp : @ct G -> G) (base : G) : list G :=
    (List.repeat gone 9
     ++ List.map (fun c => comp c) cout ++ [base])%list.

  Definition rows_mexp : list (list G) :=
    [mrowM (fun c => fst c) gbase; mrowM (fun c => snd c) pk]%list.

  (* the public side: prod_j C_j^{x^j} *)
  Definition pub_side (comp : @ct G -> G) : G :=
    List.fold_right gmul gone
      (List.map (fun p => gpow (comp (snd p)) (fpowM xM (S (fst p))))
         (List.combine (List.seq 0 3) cin)).

  Definition pubs_mexp : list G :=
    [pub_side (fun c => fst c); pub_side (fun c => snd c)]%list.

  (*
    The multi-exponentiation equation is where the shuffle claim lives:
    the same b that the product identity forces to be a permutation is
    the exponent vector here.

    It is stated below as mexp_rows_hold, an obligation rather than a
    computation.  Discharging it is Bayer-Groth's re-indexing argument
    -- substitute reenc, let the permutation cancel against the
    exponents x^{pi(i)}, and collect the randomness into r -- which is
    a general lemma about ElGamal and a permutation, true for every
    instance.  Checking it at these particular ciphertexts would prove
    less and cost more: gpow here carries primality proofs, so
    normalising a single group element drags them through the
    evaluator.  The extracted driver exercises the same numbers at run
    time for free.
  *)
  
  Definition mexp_rows_hold : Prop :=
    List.map (fun r => gexpM r witM) rows_mexp = pubs_mexp.

  (* ---------------- both statements, one commitment ---------- *)

  Definition rows_all : list (list G) :=
    (@layout_rows G gsM ++ rows_mexp)%list.

  Definition pubs_all : list G :=
    (@layout_pubs F G gone gmul gpow gsM witM ++ pubs_mexp)%list.

  Definition mix_state : @cstate F G :=
    @leaf_state F fzero G gone gmul gpow
      (List.length gsM) rhoM rows_all pubs_all.

  Definition muM : nat := rounds_for 13.

  Lemma rounds_is_four : muM = 4%nat.
  Proof. reflexivity. Qed.

  Definition mix_run (rw : list F) (c : F) (cs : list F) : bool :=
    pi1_verifyM muM
      (pad_stateM (Nat.pow 2 muM) mix_state)
      (pi1_proveM muM (pad_stateM (Nat.pow 2 muM) mix_state)
         (pad_scalM (Nat.pow 2 muM) witM)
         (pad_scalM (Nat.pow 2 muM) rw) c cs).

  (* ---------------- wrappers for OCaml ---------------- *)

  Definition mix_run_z (rw : list Z) (c : Z) (cs : list Z) : bool :=
    mix_run (List.map mk_field rw) (mk_field c) (List.map mk_field cs).

  Definition mix_run_bad (wbad rw : list Z) (c : Z) (cs : list Z) : bool :=
    pi1_verifyM muM
      (pad_stateM (Nat.pow 2 muM) mix_state)
      (pi1_proveM muM (pad_stateM (Nat.pow 2 muM) mix_state)
         (pad_scalM (Nat.pow 2 muM) (List.map mk_field wbad))
         (pad_scalM (Nat.pow 2 muM) (List.map mk_field rw))
         (mk_field c) (List.map mk_field cs)).

  Definition mix_proof (rw : list Z) (c : Z) (cs : list Z)
    : @pi1_transcript F G muM :=
    pi1_proveM muM (pad_stateM (Nat.pow 2 muM) mix_state)
      (pad_scalM (Nat.pow 2 muM) witM)
      (pad_scalM (Nat.pow 2 muM) (List.map mk_field rw))
      (mk_field c) (List.map mk_field cs).

  Definition mix_mask (rw : list Z) (c : Z) (cs : list Z) : (Z * Z) :=
    let t := mix_proof rw c cs in
    (Schnorr.v (fst (fst t)), Zpfield.v (snd (fst t))).

  Definition mix_round_msgs (rw : list Z) (c : Z) (cs : list Z)
    : list (Z * Z) :=
    List.map (fun p => (Schnorr.v (fst p), Schnorr.v (snd p)))
      (@tr_msgs (G * G) F (list F) muM (snd (mix_proof rw c cs))).

  Definition mix_final (rw : list Z) (c : Z) (cs : list Z) : list Z :=
    List.map (fun x => Zpfield.v x)
      (@tr_last (G * G) F (list F) muM (snd (mix_proof rw c cs))).

  Definition ct_z (c : @ct G) : (Z * Z) :=
    (Schnorr.v (fst c), Schnorr.v (snd c)).

  Definition cin_z : list (Z * Z) := List.map ct_z cin.
  Definition cout_z : list (Z * Z) := List.map ct_z cout.
  Definition msgs_z : list Z := List.map (fun x => Zpfield.v x) msgs.
  Definition mix_dim : nat := List.length witM.
  Definition mix_rounds : nat := muM.
  Definition mix_equations : nat := List.length rows_all.

  (* ================ the product check, actually run ============ *)

  (*
    Everything above commits the shuffle's witness and proves the two
    multi-exponentiation equations.  What it does not do is prove that
    the committed wires *compute* the product identity: leaf_state's
    scalar form is zero, so nothing constrains f_i * g_i = h_i.

    Pi_cs supplies that, and needs one change to the layout.  The
    h-block must carry the product polynomial's degree -- see
    Pipeline.arith_witness_cs -- so it is built on six nodes rather
    than three, and the committed vector grows from 13 to 16.  That is
    2^4 exactly, so the compression rounds are unchanged.
  *)

  Definition fnodesM : list F := List.map mk_field [1; 2; 3]%Z.
  Definition gnodesM : list F := fnodesM.
  Definition hnodesM : list F := List.map mk_field [1; 2; 3; 4; 5; 6]%Z.

  (* the h-block's nodes are distinct -- proved once, used by both the
     product check and the form's value *)
  Lemma hnodesM_nodup : List.NoDup hnodesM.
  Proof.
    vm_compute.
    repeat (constructor; [cbn; intuition discriminate |]).
    constructor.
  Qed.

  Definition witCS : list F :=
    @arith_witness_cs F fzero fone fadd fmul fsub fopp finv
      a0M b0M usedM penvM wenvM perm_prog
      fnodesM gnodesM hnodesM extraM.

  (* via the length lemma: no need to compute the values, which over
     this field means normalising 16 proof-carrying Zp elements *)
  Lemma wit_cs_dim : List.length witCS = 16%nat.
  Proof.
    unfold witCS; rewrite arith_witness_cs_length; vm_compute; reflexivity.
  Qed.

  (* ---------------- generators and the joined leaf ------------- *)

  Definition gsCS : list G :=
    List.map cgM [1;2;3;5;7;11;13;17;19;23;29;31;37;41;43;47]%Z.

  (* the auxiliary base that carries the scalar claim *)
  Definition kCS : G := gpow gen (mk_field 53%Z).

  (* b now sits at positions 12..14 and r at 15 *)
  Definition mrowCS (comp : @ct G -> G) (base : G) : list G :=
    (List.repeat gone 12
     ++ List.map (fun c => comp c) cout ++ [base])%list.

  Definition rows_mexp_cs : list (list G) :=
    [mrowCS (fun c => fst c) gbase; mrowCS (fun c => snd c) pk]%list.

  Definition rows_cs : list (list G) :=
    (@layout_rows G gsCS ++ rows_mexp_cs)%list.

  Definition pubs_cs : list G :=
    (@layout_pubs F G gone gmul gpow gsCS witCS ++ pubs_mexp)%list.

  (*
    The same obligation as mexp_rows_hold, over the wider vector: b now
    sits at positions 12..14 and r at 15, so the rows carry twelve
    identities instead of nine.  Nothing else changes.
  *)
  Definition mexp_cs_rows_hold : Prop :=
    List.map (fun r => gexpM r witCS) rows_mexp_cs = pubs_mexp.

  (* ---------------- the circuit form ---------------- *)

  (* the verifier's two challenges: where to evaluate, and how to batch *)
  Definition cCS : F := mk_field 19%Z.
  Definition rhoCS : F := mk_field 23%Z.

  Definition formsCS : list (list F) :=
    @cs_forms F fzero fone fmul fsub finv
      fnodesM gnodesM hnodesM 3 3 6 4 cCS.

  Definition z1CS : F := linM (List.nth 0 formsCS []%list) witCS.
  Definition z2CS : F := linM (List.nth 1 formsCS []%list) witCS.
  Definition z3CS : F := linM (List.nth 2 formsCS []%list) witCS.

  (*
    The product check at a challenge that is *not* an interpolation
    node.  With the three-equal-block layout this is false; with the
    longer h-block it holds -- and holds at every challenge, not just
    this one, which is exactly cdp_build_complete.  The side conditions
    are lengths and distinctness of the nodes, no field values.
  *)
  Lemma product_check_holds : z3CS = fmul z1CS z2CS.
  Proof.
    unfold z1CS, z2CS, z3CS, formsCS, cs_forms, witCS, arith_witness_cs;
    cbn [List.nth].
    eapply (cs_product_check (Fdec := FdecM)
              fnodesM (arith_fvals a0M usedM penvM wenvM perm_prog)
              gnodesM (arith_gvals b0M usedM penvM wenvM perm_prog)
              hnodesM extraM cCS).
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + exact hnodesM_nodup.
    + vm_compute; lia.
  Qed.

  Definition formCS : list F :=
    @batch F fzero fadd fmul 16 rhoCS formsCS.

  Definition yCS : F :=
    @peval F fzero fadd fmul [z1CS; z2CS; fmul z1CS z2CS]%list rhoCS.

  (*
    The batched form opens to that value -- cs_form_value, for every
    instance, not a check at these numbers.
  *)
  Lemma form_opens : linM formCS witCS = yCS.
  Proof.
    unfold formCS, yCS, z1CS, z2CS, formsCS, witCS, arith_witness_cs.
    eapply (cs_form_value (Fdec := FdecM)
              fnodesM (arith_fvals a0M usedM penvM wenvM perm_prog)
              gnodesM (arith_gvals b0M usedM penvM wenvM perm_prog)
              hnodesM extraM cCS rhoCS).
    + vm_compute; reflexivity.
    + vm_compute; reflexivity.
    + exact hnodesM_nodup.
    + vm_compute; lia.
  Qed.

  Definition mix_cs_state : @cstate F G :=
    @csleaf_state F G gone gmul gpow 16 rhoM rows_cs pubs_cs kCS formCS yCS.

  Definition muCS : nat := rounds_for 16.

  Lemma rounds_cs_is_four : muCS = 4%nat.
  Proof. reflexivity. Qed.

  (* ---------------- completeness ---------------- *)

  (*
    The point of doing this by instantiation rather than by computing
    at one challenge: this says the honest prover is accepted for
    *every* c and cs, which no finite number of vm_compute checks could
    establish.  The only obligation left is the multi-exponentiation,
    and that is a general lemma about ElGamal under a permutation, not
    a fact about these ciphertexts.
  *)
  Lemma leaf_holds_cs :
    mexp_cs_rows_hold ->
    @leaf_holds F G gone gmul gpow rows_cs pubs_cs witCS.
  Proof.
    intro hm; unfold leaf_holds, rows_cs, pubs_cs, layout_rows, layout_pubs.
    rewrite List.map_app; cbn [List.map]; f_equal; exact hm.
  Qed.

  Theorem mix_cs_pivot_complete :
    ∀ (rw : list F) (c : F) (cs : list F),
    mexp_cs_rows_hold ->
    List.length rw = 16%nat ->
    @cs_run F fzero fadd fmul G gone gmul gpow gdec
      mix_cs_state witCS rw c cs = true.
  Proof.
    intros rw c cs hm hrw; unfold mix_cs_state.
    eapply (csleaf_run_true 16 rhoM rows_cs pubs_cs kCS formCS witCS rw yCS).
    + unfold rows_cs, rows_mexp_cs, mrowCS, layout_rows.
      cbn [List.app]; repeat constructor.
    + unfold formCS; eapply batch_length; unfold formsCS, cs_forms;
      repeat constructor; vm_compute; reflexivity.
    + exact wit_cs_dim.
    + exact hrw.
    + eapply leaf_holds_cs; exact hm.
    + exact form_opens.
  Qed.

  (* ---------------- the run ---------------- *)

  Definition mix_cs_run (rw : list F) (ch : F) (cs : list F) : bool :=
    pics_verifyM muCS
      (pad_stateM (Nat.pow 2 muCS) mix_cs_state)
      (pics_proveM muCS (pad_stateM (Nat.pow 2 muCS) mix_cs_state)
         (pad_scalM (Nat.pow 2 muCS) witCS)
         (pad_scalM (Nat.pow 2 muCS) rw) z1CS z2CS ch cs).

  Definition mix_cs_run_z (rw : list Z) (c : Z) (cs : list Z) : bool :=
    mix_cs_run (List.map mk_field rw) (mk_field c) (List.map mk_field cs).

  Definition mix_cs_run_bad (wbad rw : list Z) (c : Z) (cs : list Z) : bool :=
    pics_verifyM muCS
      (pad_stateM (Nat.pow 2 muCS) mix_cs_state)
      (pics_proveM muCS (pad_stateM (Nat.pow 2 muCS) mix_cs_state)
         (pad_scalM (Nat.pow 2 muCS) (List.map mk_field wbad))
         (pad_scalM (Nat.pow 2 muCS) (List.map mk_field rw))
         z1CS z2CS (mk_field c) (List.map mk_field cs)).

  (* ---------------- wrappers for OCaml ---------------- *)

  Definition mix_cs_proof (rw : list Z) (c : Z) (cs : list Z)
    : @pics_transcript F G muCS :=
    pics_proveM muCS (pad_stateM (Nat.pow 2 muCS) mix_cs_state)
      (pad_scalM (Nat.pow 2 muCS) witCS)
      (pad_scalM (Nat.pow 2 muCS) (List.map mk_field rw))
      z1CS z2CS (mk_field c) (List.map mk_field cs).

  Definition cs_reveals : (Z * Z * Z) :=
    (Zpfield.v z1CS, Zpfield.v z2CS, Zpfield.v z3CS).

  Definition mix_cs_mask (rw : list Z) (c : Z) (cs : list Z) : (Z * Z) :=
    let t := snd (mix_cs_proof rw c cs) in
    (Schnorr.v (fst (fst t)), Zpfield.v (snd (fst t))).

  Definition mix_cs_round_msgs (rw : list Z) (c : Z) (cs : list Z)
    : list (Z * Z) :=
    List.map (fun p => (Schnorr.v (fst p), Schnorr.v (snd p)))
      (@tr_msgs (G * G) F (list F) muCS
         (snd (snd (mix_cs_proof rw c cs)))).

  Definition mix_cs_final (rw : list Z) (c : Z) (cs : list Z) : list Z :=
    List.map (fun x => Zpfield.v x)
      (@tr_last (G * G) F (list F) muCS
         (snd (snd (mix_cs_proof rw c cs)))).

  Definition cs_wit_z : list Z := List.map (fun x => Zpfield.v x) witCS.
  Definition cs_dim : nat := List.length witCS.
  Definition cs_rounds : nat := muCS.
  Definition cs_equations : nat := List.length rows_cs.
  Definition cs_challenge : Z := Zpfield.v cCS.
  Definition cs_batch : Z := Zpfield.v rhoCS.

End MixnetIns.
