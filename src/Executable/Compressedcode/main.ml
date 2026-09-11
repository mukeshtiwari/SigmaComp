(* The compressed pivot Pi_2 (Attema-Cramer, CRYPTO 2020), running.

   The statement is a dimension-4 compact commitment

       Q = g1^z1 g2^z2 g3^z3 g4^z4 * k^L(z)

   with public generators, a public auxiliary generator k and a public
   linear form L = (1,2,3,4).  The prover knows z = (2,3,5,7).  Two
   rounds of compression halve the dimension twice, so the final
   message is one field element rather than four.

   Everything below is extracted from Rocq.  `run' is
   CompressedIns.run, and CompressedIns.run_true proves it returns true
   for *every* pair of challenges -- the loop is a demonstration, not
   the guarantee. *)

open Compressedlib.CompressedIns

let str = Big_int_Z.string_of_big_int
let bi = Big_int_Z.big_int_of_int

let timed f =
  let t0 = Unix.gettimeofday () in
  let r = f () in
  (r, Unix.gettimeofday () -. t0)

let () =
  Random.self_init ();
  Printf.printf
    "Compressed sigma-protocol (Pi_2) over the small Schnorr group \
     (p = 5927, q = 2963)\n\n";
  Printf.printf "  dimension n = 4, rounds mu = 2, k_i = 3\n";
  Printf.printf "  statement : Q = prod g_i^{z_i} * k^{L(z)},  L = (1,2,3,4)\n";
  Printf.printf "  witness   : z = (2,3,5,7)\n\n";

  let c1 = bi (Random.int 2963) and c2 = bi (Random.int 2963) in
  Printf.printf "  challenges: c1 = %s, c2 = %s\n" (str c1) (str c2);

  let (a1, b1) = round1_msg c1 c2 in
  Printf.printf "  round 1 sends (A, B) = (%s, %s)\n" (str a1) (str b1);
  let z = final_msg c1 c2 in
  Printf.printf "  final message: %d field element(s) [%s]\n"
    (List.length z) (String.concat "; " (List.map str z));
  Printf.printf "  (uncompressed, the final message would be 4 elements)\n\n";

  let (ok, dt) = timed (fun () -> run_z c1 c2) in
  Printf.printf "  honest proof verifies    : %b  (%.4fs)\n" ok dt;
  Printf.printf "  tampered final message   : %b (expected false)\n\n"
    (run_tampered_z c1 c2);

  (* dimension 3, padded to 4: not a power of two, so the fold cannot
     run on it directly.  CompressedIns.run3_true proves the padded run
     verifies for every challenge and every prover randomness. *)
  Printf.printf "  --- odd dimension ---\n";
  Printf.printf "  dimension n = 3, rounds_for 3 = %s, padded to 2^%s = 4\n"
    (str dim3_rounds) (str dim3_rounds);
  let rnd () = bi (Random.int 2963) in
  Printf.printf "  padded Pi_1 run verifies  : %b\n"
    (run3_z (rnd ()) (rnd ()) (rnd ()) (rnd ()) (rnd ()) (rnd ()));
  Printf.printf "  100 random runs, all accepted: %b\n\n"
    (let ok = ref true in
     for _ = 1 to 100 do
       if not (run3_z (rnd ()) (rnd ()) (rnd ()) (rnd ()) (rnd ()) (rnd ()))
       then ok := false
     done;
     !ok);

  (* CompressedIns.run_true says this cannot fail; run it anyway *)
  Printf.printf "  200 random challenge pairs, all accepted: %b\n"
    (let ok = ref true in
     for _ = 1 to 200 do
       let x = bi (Random.int 2963) and y = bi (Random.int 2963) in
       if not (run_z x y) then ok := false
     done;
     !ok)
