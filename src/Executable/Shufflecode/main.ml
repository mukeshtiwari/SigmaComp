(* A Bayer-Groth shuffle, written as a program and compiled.

   The shuffle's defining identity (Bayer-Groth, Sect. 4) is

       prod_i (z - (y*a_i + b_i))  =  prod_i (z - (y*i + x^i)),

   which holds exactly when the committed pairs (a_i, b_i) are a
   permutation of the intended (i, x^i).  Shuffle.shuffle_pairs_sound
   proves that direction; this runs the prover side.

   Nothing here is hand-built.  ShuffleStmt.shuffle_expr generates the
   product chain as surface syntax, Pipeline.compile_arith takes it to
   the cstate the compressed protocol consumes, and the protocol runs
   on the result.  ShuffleExample.shuffle_run_true proves the honest
   prover verifies for *every* challenge, so the loops are
   demonstrations, not the guarantee. *)

open Shufflelib.ShuffleExample

let bi = Big_int_Z.big_int_of_int
let str = Big_int_Z.string_of_big_int
let q = 2963

let timed f = let t = Unix.gettimeofday () in let r = f () in (r, Unix.gettimeofday () -. t)
let rnd_list n = List.init n (fun _ -> bi (Random.int q))

let pairs l = String.concat ", "
    (List.map (fun (a, b) -> Printf.sprintf "(%s, %s)" (str a) (str b)) l)

let () =
  Random.self_init ();
  Printf.printf
    "A Bayer-Groth shuffle, compiled: n = 3, x = 5  (over q = 2963)\n\n";

  Printf.printf "-- the shuffle claim ------------------------------------\n";
  Printf.printf "  intended (i, x^i) : %s\n" (pairs intended_pairs_z);
  Printf.printf "  claimed  (a, b)   : %s\n" (pairs claimed_pairs_z);
  Printf.printf "  the same pairs, permuted -- so the two products agree\n\n";

  Printf.printf "-- what the compiler did --------------------------------\n";
  Printf.printf "  the DSL alone rejects it: the chain multiplies secrets\n";
  Printf.printf "  multiplication gates introduced : %s   (n - 1)\n"
    (str shuffle_gate_count);
  Printf.printf "  committed dimension (3 blocks)  : %s\n" (str shuffle_dim);
  Printf.printf "  compression rounds              : %s\n\n"
    (str shuffle_rounds);

  Printf.printf "-- the proof --------------------------------------------\n";
  let rw = rnd_list 9 and c = bi (Random.int q) and cs = rnd_list 4 in
  let (ok, dt) = timed (fun () -> shuffle_run_z rw c cs) in
  let w = List.map str shuffle_wit_z in
  let blk i = String.concat "; " [List.nth w i; List.nth w (i+1); List.nth w (i+2)] in
  Printf.printf "  witness (9 field elements, never sent):\n";
  Printf.printf "    f-block (left inputs)  [%s]\n" (blk 0);
  Printf.printf "    g-block (right inputs) [%s]\n" (blk 3);
  Printf.printf "    h-block (outputs)      [%s]\n" (blk 6);
  let (a, mc) = shuffle_mask rw c cs in
  Printf.printf "\n  the transcript the prover actually sends:\n";
  Printf.printf "    masking commitment A = %s   (bound to challenge %s)\n"
    (str a) (str mc);
  List.iteri (fun i (x, y) ->
      Printf.printf "    round %d       (A, B) = (%s, %s)\n" (i+1) (str x) (str y))
    (shuffle_round_msgs rw c cs);
  Printf.printf "    final response       = [%s]\n"
    (String.concat "; " (List.map str (shuffle_final rw c cs)));
  Printf.printf "\n  verifier: %s   (%.4f s)\n\n"
    (if ok then "accepted" else "REJECTED") dt;

  let run () = shuffle_run_z (rnd_list 9) (bi (Random.int q)) (rnd_list 4) in
  let n = 200 in
  let good = ref 0 in
  let (_, dt) = timed (fun () -> for _ = 1 to n do if run () then incr good done) in
  Printf.printf "  %d proofs with random blinding and challenges: %d accepted (%.3f s)\n"
    n !good dt;

  let bad_runs = 50 in
  let rejected = ref 0 in
  for _ = 1 to bad_runs do
    if not (shuffle_run_bad (rnd_list 9) (rnd_list 9)
              (bi (Random.int q)) (rnd_list 4))
    then incr rejected
  done;
  Printf.printf "  %d proofs from a prover with the wrong witness: %d rejected\n\n"
    bad_runs !rejected;

  Printf.printf "-- what compression bought ------------------------------\n";
  Printf.printf "  final message: 1 field element, not %s\n" (str shuffle_dim)
