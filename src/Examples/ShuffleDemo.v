From Stdlib Require Import Utf8 String List.
From Examples Require Import CompilerIns.
From Compiler Require Import Dsl.
From GeneralisedSigma Require Import Flatten.
From Examples Require Import ShuffleStmt.

Import ListNotations.

(*
  The generated shuffle statement, run through the front end.

  Everything below is proved by `reflexivity', so these are the actual
  outputs of the compiler rather than claims about it.

  The point of interest is the last one.  The plan predicted that the
  product argument would flatten to n-1 multiplication triples; that is
  what the compiler in fact produces, for each n, without anything in
  ShuffleStmt.v having been written with a triple count in mind.
*)

Section ShuffleDemo.

  #[local] Notation F := CompilerIns.F.

  (* the flattener starts from the statement's own variables *)
  Definition used0 (n : nat) : list string :=
    List.concat (List.map (fun p => [fst p; snd p]%list) (shuffle_names n)).

  Fixpoint mkp_unused (n : nat) : string :=
    match n with
    | 0%nat => "p"%string
    | S m => String.append (mkp_unused m) ("'"%string)
    end.

  Definition sh (n : nat) : @sexpr F :=
    @shuffle_expr F fone ("y"%string) ("z"%string) (shuffle_names n).

  (* the generated names are the ones you would expect *)
  Example names_2 :
    shuffle_names 2 = [("a"%string, "b"%string);
                       ("a'"%string, "b'"%string)]%list.
  Proof. reflexivity. Qed.

  (*
    The DSL rejects the product chain: it multiplies secrets together,
    which is the one thing a compiled Sigma-protocol cannot express.
  *)
  Example shuffle_rejected : @snorm F fzero fone (sh 2) = None.
  Proof. reflexivity. Qed.

  (* a single factor is linear, so nothing is rejected at n = 1 *)
  Example one_factor_ok : @snorm F fzero fone (sh 1) <> None.
  Proof. cbn; discriminate. Qed.

  (*
    Flattening replaces each product of secrets by a fresh private
    variable carrying a multiplication triple.  An n-element shuffle
    needs exactly n-1 of them.
  *)
  Definition tri_count (n : nat) : nat :=
    List.length (snd (fst (@flatten F (used0 n) (sh n)))).

  Example triples_are_n_minus_one :
    List.map tri_count [0; 1; 2; 3; 4; 5]%nat = [0; 0; 1; 2; 3; 4]%nat.
  Proof. reflexivity. Qed.

  (* and what is left after flattening is accepted by the DSL *)
  Example residue_accepted :
    @snorm F fzero fone (fst (fst (@flatten F (used0 3) (sh 3)))) <> None.
  Proof. cbn; discriminate. Qed.

End ShuffleDemo.
