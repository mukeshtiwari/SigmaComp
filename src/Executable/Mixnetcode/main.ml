(* Two lists of encrypted ballots, shown equal modulo a secret
   permutation -- a Bayer-Groth mix-net.

   The prover holds a permutation pi and fresh re-encryption
   randomness, and convinces the verifier that the output ballots are
   the input ballots permuted and re-encrypted, without revealing
   which output came from which input.

   Bayer-Groth is two statements over one committed witness:

     1. a product identity, which forces (a, b) to be a permutation of
        (i, x^i).  This one is *compiled*: it is written in the surface
        language as shuffle_expr and Pipeline.compile_arith flattens it
        into multiplication triples, evaluates them at the witness,
        lays them out as the three contiguous CDP blocks and commits
        them as one leaf.

     2. a multi-exponentiation, with the *same* b as exponents, tying
        those exponents to the actual ciphertexts.  This is an ordinary
        Maurer relation -- two leaf rows, one per ElGamal component --
        and needs no bespoke protocol.

   The word "same" is the whole argument, and it is why
   Pipeline.compile_arith_ext exists: the committed vector carries b
   and r alongside the circuit's wires, so both statements bind to one
   commitment rather than to two unrelated ones.

   Neither statement is a new protocol.  The compressed pivot runs on
   the joined leaf, so the transcript is logarithmic in the committed
   dimension. *)

open Mixnetlib
open MixnetIns

let bi = Big_int_Z.big_int_of_int
let str = Big_int_Z.string_of_big_int
let int_of = Big_int_Z.int_of_big_int
let q = 2963

(* the section arguments are erased by extraction; these are the
   projections out of the Zp / Schnorr-group records *)
let fz (x : CompilerIns.coq_F) = Zpstar.Zpfield.v CompilerIns.q x
let gz (g : CompilerIns.coq_G) = Zpstar.Schnorr.v CompilerIns.p CompilerIns.q g

let timed f =
  let t = Unix.gettimeofday () in
  let r = f () in (r, Unix.gettimeofday () -. t)

let rnd_list n = List.init n (fun _ -> bi (Random.int q))

let () =
  Random.self_init ();
  let dim = int_of mix_dim in
  let mu  = int_of mix_rounds in
  let n   = List.length cin_z in

  Printf.printf
    "A Bayer-Groth mix-net: %d encrypted ballots, shuffled  (q = %d)\n\n" n q;

  (* ---------------- the ballots ---------------- *)
  Printf.printf "-- the ballots ------------------------------------------\n";
  Printf.printf "  ElGamal over the Schnorr group, pk = g^5 = %s\n\n" (str (gz pk));
  List.iteri
    (fun i (a, b) ->
       Printf.printf "  C_%d  = (%s, %s)      encrypts g^%s\n"
         (i + 1) (str a) (str b) (str (List.nth msgs_z i)))
    cin_z;
  Printf.printf "\n";
  List.iteri
    (fun i (a, b) -> Printf.printf "  C'_%d = (%s, %s)\n" (i + 1) (str a) (str b))
    cout_z;
  Printf.printf
    "\n  C'_i = C_{pi(i)} re-encrypted.  Here pi = [%s] (one-indexed),\n"
    (String.concat "; "
       (List.map (fun i -> string_of_int (int_of i + 1)) perm));
  Printf.printf
    "  printed only because this is a demonstration: nothing below sends it.\n\n";

  (* ---------------- the two statements ---------------- *)
  Printf.printf "-- two statements, one commitment -----------------------\n";
  Printf.printf "  1. permutation   prod_i (z - (y.a_i + b_i))\n";
  Printf.printf "                 = prod_i (z - (y.i  + x^i))\n";
  Printf.printf "     written in the surface language, compiled by compile_arith\n";
  Printf.printf "  2. multi-exp     prod_j C_j^{x^j} = E(1; r) . prod_i (C'_i)^{b_i}\n";
  Printf.printf "     two leaf rows, one per ElGamal component\n\n";
  Printf.printf "  the same b is the exponent vector in both -- that, and not\n";
  Printf.printf "  either statement alone, is what makes this a mix-net\n\n";
  Printf.printf "  challenges fixed for the demo: x = 5, y = 11, z = 7\n";
  Printf.printf "  equations in the joined leaf : %s\n" (str mix_equations);
  Printf.printf "  committed dimension          : %s   (9 circuit wires, b_1..b_%d, r)\n"
    (str mix_dim) n;
  Printf.printf "  compression rounds           : %s\n\n" (str mix_rounds);

  (* ---------------- one proof, in full ---------------- *)
  Printf.printf "-- the proof --------------------------------------------\n";
  let rw = rnd_list dim and c = bi (Random.int q) and cs = rnd_list mu in
  let (ok, dt) = timed (fun () -> mix_run_z rw c cs) in
  let (a, mc) = mix_mask rw c cs in
  let rounds = mix_round_msgs rw c cs in
  let final = mix_final rw c cs in

  let w = List.map (fun x -> str (fz x)) witM in
  let slice i k = String.concat "; " (List.filteri (fun j _ -> j >= i && j < i + k) w) in
  Printf.printf "  witness (%s field elements, never sent):\n" (str mix_dim);
  Printf.printf "    f-block (left inputs)  [%s]\n" (slice 0 3);
  Printf.printf "    g-block (right inputs) [%s]\n" (slice 3 3);
  Printf.printf "    h-block (outputs)      [%s]\n" (slice 6 3);
  Printf.printf "    b = [%s]         the permuted powers of x\n" (slice 9 n);
  Printf.printf "    r = %s                  batched re-encryption exponent\n"
    (List.nth w (9 + n));
  Printf.printf "  challenges: c = %s, compression = [%s]\n"
    (str c) (String.concat "; " (List.map str cs));

  Printf.printf "\n  the transcript the prover actually sends:\n";
  Printf.printf "    masking commitment A = %s   (bound to challenge %s)\n"
    (str a) (str mc);
  List.iteri
    (fun i (x, y) ->
       Printf.printf "    round %d       (A, B) = (%s, %s)\n" (i + 1) (str x) (str y))
    rounds;
  Printf.printf "    final response       = [%s]\n"
    (String.concat "; " (List.map str final));
  Printf.printf "\n  verifier: %s   (%.4f s)\n\n"
    (if ok then "accepted" else "REJECTED") dt;

  (* ---------------- repetition, honest and dishonest ---------------- *)
  let trials = 200 in
  let bad_runs = 50 in
  let good = ref 0 in
  let (_, dt) =
    timed (fun () ->
      for _ = 1 to trials do
        if mix_run_z (rnd_list dim) (bi (Random.int q)) (rnd_list mu)
        then incr good
      done)
  in
  Printf.printf "  %d proofs with random blinding and challenges: %d accepted (%.3f s)\n"
    trials !good dt;

  let rejected = ref 0 in
  for _ = 1 to bad_runs do
    if not (mix_run_bad (rnd_list dim) (rnd_list dim)
              (bi (Random.int q)) (rnd_list mu))
    then incr rejected
  done;
  Printf.printf
    "  %d proofs from a prover who does not know pi: %d rejected\n\n"
    bad_runs !rejected;
  (* ---------------- the product check, inside the protocol -------- *)
  Printf.printf "-- statement 1, now inside the protocol -----------------\n";
  Printf.printf "  above, the permutation identity held by construction of\n";
  Printf.printf "  the instance.  Pi_cs puts it in the proof itself.\n\n";

  let csdim = int_of cs_dim and csmu = int_of cs_rounds in
  let ((z1, z2), z3) = cs_reveals in
  Printf.printf "  the h-block must carry the product polynomial's degree,\n";
  Printf.printf "  so the committed vector grows %s -> %s (still 2^%d)\n"
    (str mix_dim) (str cs_dim) csmu;
  Printf.printf "  evaluation challenge c = %s, batching challenge = %s\n\n"
    (str cs_challenge) (str cs_batch);

  Printf.printf "  the prover reveals three field elements:\n";
  Printf.printf "    z1 = f(c) = %s\n" (str z1);
  Printf.printf "    z2 = g(c) = %s\n" (str z2);
  Printf.printf "    z3 = h(c) = %s\n" (str z3);
  Printf.printf "  verifier multiplies, in the clear: %s * %s = %s   %s\n"
    (str z1) (str z2) (str z3)
    (if Big_int_Z.eq_big_int
          (Big_int_Z.mod_big_int (Big_int_Z.mult_big_int z1 z2) (bi q)) z3
     then "OK" else "MISMATCH");
  Printf.printf "  that is the only multiplication of secret-derived values\n";
  Printf.printf "  anywhere in the protocol\n\n";

  let rw2 = rnd_list csdim and c2 = bi (Random.int q) and cs2 = rnd_list csmu in
  let (ok2, dt2) = timed (fun () -> mix_cs_run_z rw2 c2 cs2) in
  List.iteri
    (fun i (x, y) ->
       Printf.printf "    round %d       (A, B) = (%s, %s)\n" (i + 1) (str x) (str y))
    (mix_cs_round_msgs rw2 c2 cs2);
  Printf.printf "    final response       = [%s]\n"
    (String.concat "; " (List.map str (mix_cs_final rw2 c2 cs2)));
  Printf.printf "  verifier: %s   (%.4f s)\n\n"
    (if ok2 then "accepted" else "REJECTED") dt2;

  let good2 = ref 0 in
  for _ = 1 to trials do
    if mix_cs_run_z (rnd_list csdim) (bi (Random.int q)) (rnd_list csmu)
    then incr good2
  done;
  let rej2 = ref 0 in
  for _ = 1 to bad_runs do
    if not (mix_cs_run_bad (rnd_list csdim) (rnd_list csdim)
              (bi (Random.int q)) (rnd_list csmu))
    then incr rej2
  done;
  Printf.printf "  %d honest Pi_cs proofs: %d accepted\n" trials !good2;
  Printf.printf "  %d from a prover without pi: %d rejected\n\n" bad_runs !rej2;

  (* ---------------- what the transcript costs ---------------- *)
  Printf.printf "-- what compression bought ------------------------------\n";
  Printf.printf "  final message: 1 field element, not %s\n" (str cs_dim);
  Printf.printf "  dimension halves each round: 16 -> 8 -> 4 -> 2 -> 1\n\n";

  (* ---------------- what is actually machine-checked ---------------- *)
  Printf.printf "-- what is machine-checked ------------------------------\n";
  Printf.printf "  for this instance, by instantiating general theorems --\n";
  Printf.printf "  not by computing at one challenge:\n";
  Printf.printf "    product_check_holds    z3 = z1*z2 at EVERY challenge\n";
  Printf.printf "    form_opens             the batched form's value\n";
  Printf.printf "    wit_cs_dim             dimension %s\n" (str cs_dim);
  Printf.printf "    mix_cs_pivot_complete  the honest prover is accepted for\n";
  Printf.printf "                           EVERY c and cs -- which the %d\n" trials;
  Printf.printf "                           runs above only sample\n";
  Printf.printf "  for every instance, proved in the library:\n";
  Printf.printf "    Circuit.cdp_build_complete    the product check is complete\n";
  Printf.printf "    CircuitLeaf.cs_product_check  ... over the wider vector\n";
  Printf.printf "    CircuitLeaf.csleaf_run_true   circuit + leaf, one commitment\n";
  Printf.printf "    CircuitZK.circuit_sound       the circuit argument is sound\n";
  Printf.printf "    CompressedPivot.pivot_sound   compression preserves soundness\n";
  Printf.printf "    CircuitSim.pics_shvzk         and reveals nothing\n";
  Printf.printf "  assumed, not proved:\n";
  Printf.printf "    mexp_cs_rows_hold, the multi-exponentiation equation. It\n";
  Printf.printf "    is a hypothesis of mix_cs_pivot_complete.  Discharging it\n";
  Printf.printf "    is Bayer-Groth's re-indexing argument -- a general lemma\n";
  Printf.printf "    about ElGamal under a permutation, provable without\n";
  Printf.printf "    computing any group element.  The runs above exercise it\n";
  Printf.printf "    at these ciphertexts.\n";
  Printf.printf "    wiring: that gate 2's input is gate 1's output is a\n";
  Printf.printf "    hypothesis of obs_hold_of_commitment, not enforced by the\n";
  Printf.printf "    product check.  A separate gap, still open.\n"
