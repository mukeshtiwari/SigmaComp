(* An arbitrary arithmetic statement, compiled and proved.

       I know x such that  x^3 + x + 5 = 35.

   Nothing here is hand-built.  The statement is written in the surface
   language; Pipeline.compile_arith runs the whole chain -- flatten the
   products of secrets into multiplication triples, evaluate them at
   the witness, lay them out as the three contiguous CDP blocks, commit
   them as one leaf -- and hands back the cstate together with the
   witness that opens it.  The compressed protocol runs on that pair.

   Compare Compressedcode and Shufflecode, which construct their
   commitments directly.  This one starts from syntax.

   CubicExample.cubic_run_true proves the honest prover verifies for
   *every* challenge, so the loops below are demonstrations, not the
   guarantee. *)

open Cubiclib.CubicExample

let bi = Big_int_Z.big_int_of_int
let str = Big_int_Z.string_of_big_int
let q = 2963

let timed f =
  let t = Unix.gettimeofday () in
  let r = f () in (r, Unix.gettimeofday () -. t)

let rnd_list n = List.init n (fun _ -> bi (Random.int q))

let () =
  Random.self_init ();
  Printf.printf
    "An arithmetic statement, compiled: x^3 + x + 5 = 35  (over q = 2963)\n\n";

  Printf.printf "-- what the compiler did --------------------------------\n";
  Printf.printf "  the DSL alone rejects it: it multiplies secrets\n";
  Printf.printf "  multiplication gates introduced : %s\n"
    (str cubic_gate_count);
  Printf.printf "  committed dimension (3 blocks)  : %s\n" (str cubic_dim);
  Printf.printf "  compression rounds              : %s\n\n"
    (str cubic_rounds);

  Printf.printf "-- the proof --------------------------------------------\n";
  let run () = cubic_run_z (rnd_list 9) (bi (Random.int q)) (rnd_list 4) in

  (* one proof, printed in full *)
  let rw = rnd_list 9 and c = bi (Random.int q) and cs = rnd_list 4 in
  let (ok, dt) = timed (fun () -> cubic_run_z rw c cs) in
  let (a, mc) = cubic_mask rw c cs in
  let rounds = cubic_round_msgs rw c cs in
  let final = cubic_final rw c cs in
  (* the witness is the CDP layout: three contiguous blocks, each a
     padding slot followed by one entry per multiplication gate *)
  let w = List.map str cubic_wit_z in
  let blk i = String.concat "; " [List.nth w i; List.nth w (i+1); List.nth w (i+2)] in
  Printf.printf "  witness (9 field elements, never sent):\n";
  Printf.printf "    f-block (left inputs)  [%s]\n" (blk 0);
  Printf.printf "    g-block (right inputs) [%s]\n" (blk 3);
  Printf.printf "    h-block (outputs)      [%s]\n" (blk 6);
  Printf.printf "      x = %s, gates %s = x*x and %s = %s*x\n"
    (List.nth w 1) (List.nth w 7) (List.nth w 8) (List.nth w 7);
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

  let n = 200 in
  let good = ref 0 in
  let (_, dt) = timed (fun () -> for _ = 1 to n do if run () then incr good done) in
  Printf.printf "  %d proofs with random blinding and challenges: %d accepted (%.3f s)\n"
    n !good dt;

  (* a prover who does not know x *)
  let bad_runs = 50 in
  let rejected = ref 0 in
  for _ = 1 to bad_runs do
    if not (cubic_run_bad (rnd_list 9) (rnd_list 9)
              (bi (Random.int q)) (rnd_list 4))
    then incr rejected
  done;
  Printf.printf "  %d proofs from a prover with the wrong witness: %d rejected\n\n"
    bad_runs !rejected;

  Printf.printf "-- what compression bought ------------------------------\n";
  Printf.printf "  final message: 1 field element, not %s\n" (str cubic_dim);
  Printf.printf "  dimension halves each round: 16 -> 8 -> 4 -> 2 -> 1\n"
