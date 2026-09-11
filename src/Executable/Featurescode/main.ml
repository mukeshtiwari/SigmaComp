open Compilerlib.CompilerFeatures

let str = Big_int_Z.string_of_big_int

(* demo randomness only; a deployment should use a CSPRNG as in the
   other executables *)
let rnd_field () : Compilerlib.CompilerIns.coq_F =
  Compilerlib.CompilerIns.mk_field (Big_int_Z.big_int_of_int (Random.int 2963))

let timed f =
  let t0 = Unix.gettimeofday () in
  let r = f () in
  (r, Unix.gettimeofday () -. t0)

let () =
  Random.self_init ();
  Printf.printf
    "Proven-feature demos over the small Schnorr group (p = 5927, q = 2963)\n\n";

  (* 1. range proof: committed x = 6 lies in [0, 10) *)
  Printf.printf "range proof (Dsl.range_stmt, theorem range_sound):\n";
  Printf.printf "  statement: x ∈ [0, 10) for committed x = 6\n";
  Printf.printf "  bit weights [1;2;4;2], 9 equations, 13 private scalars\n";
  Printf.printf "  checkers (wf_stmt, nodupb, disj_inv) accept: %b\n"
    range_checks;
  let us =
    range_rand (rnd_field ()) (rnd_field ()) (rnd_field ()) (rnd_field ())
      (rnd_field ()) (rnd_field ()) (rnd_field ()) (rnd_field ())
      (rnd_field ()) (rnd_field ()) (rnd_field ()) (rnd_field ())
      (rnd_field ())
  and c = rnd_field () in
  let (ok, dt) = timed (fun () -> range_verify c (range_prove us c)) in
  Printf.printf "  verified: %b  (%.3fs)\n" ok dt;
  let c' = Compilerlib.CompilerIns.fadd c
             (Compilerlib.CompilerIns.fone) in
  Printf.printf "  tampered challenge rejected: %b\n\n"
    (not (range_verify c' (range_prove us c)));

  (* 2. not-equals through the surface pipeline *)
  Printf.printf "not-equals (Dsl.elab, theorems neq_sound / neq_complete):\n";
  Printf.printf
    "  statement (sigma-compiler notequals.rs): C = (3x+1)A + rB AND 2x-5 <> 1\n";
  Printf.printf "  elaborated by the extracted elab; witness x = 2\n";
  Printf.printf "  elab + checkers accept: %b\n" nq_checks;
  let us = nq_rand (rnd_field ()) (rnd_field ()) (rnd_field ())
             (rnd_field ()) (rnd_field ())
  and c = rnd_field () in
  let (ok, dt) = timed (fun () -> nq_verify c (nq_prove us c)) in
  Printf.printf "  verified: %b  (%.3fs)\n\n" ok dt;

  (* 3. threshold: 2-of-3 Schnorr proofs *)
  Printf.printf
    "threshold (Threshold.thresh_verify, theorems thresh_complete /\n";
  Printf.printf "           comp_thresh_special_sound):\n";
  Printf.printf
    "  2-of-3: knows dlog of H_0 and H_1, simulates child 2;\n";
  Printf.printf
    "  child challenges constrained to a degree-1 curve through (0, c)\n";
  let u0 = rnd_field () and u1 = rnd_field () and z2 = rnd_field ()
  and csim = rnd_field () and c = rnd_field () in
  let (ok, dt) = timed (fun () -> thresh_run u0 u1 z2 csim c) in
  Printf.printf "  child challenges: [%s; %s; %s]  (c = %s)\n"
    (str (chalT c csim Big_int_Z.zero_big_int))
    (str (chalT c csim Big_int_Z.unit_big_int))
    (str (chalT c csim (Big_int_Z.big_int_of_int 2)))
    (str c);
  Printf.printf "  verified: %b  (%.3fs)\n" ok dt
