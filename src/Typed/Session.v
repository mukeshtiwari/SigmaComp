From Stdlib Require Import Utf8 List.

Import ListNotations.

(*
  Protocol shapes for public-coin interactive proofs.

  A proto is a tree of moves indexed by the list of their directions:

      Send A k   the prover sends a : A, the protocol continues as k a
      Coin C cs k  the verifier sends a public coin c : C, drawn
                   from the sample list cs, then k c
      Done ok    the verifier's verdict

  Later messages and the verdict may depend on earlier ones; that
  dependency is the point.  A coin carries its sample space as a
  list; transcript and accept ignore it, and it is what the
  knowledge error is read from (Knowledge.v).  There
  is no notion of prover, simulator or extractor: those are the
  packages of Package.v.

  Defined: dir, proto, coins (the number of verifier moves of a
  direction list), transcript (the type of complete runs of a
  shape), accept (the verdict of a run).

  Proved: the two unfolding equations of accept (accept_send,
  accept_coin, accept_done), all by reflexivity.  Nothing else.
*)

Inductive dir : Type := P2V | V2P.

Inductive proto : list dir -> Type :=
| Send {s : list dir} (A : Type) (k : A -> proto s) : proto (P2V :: s)
| Coin {s : list dir} (C : Type) (cs : list C) (k : C -> proto s) :
    proto (V2P :: s)
| Done (ok : bool) : proto [].

(* The number of coins of a shape: the length its arity list must
   have. *)
Fixpoint coins (s : list dir) : nat :=
  match s with
  | [] => 0
  | P2V :: s' => coins s'
  | V2P :: s' => S (coins s')
  end.

(* A complete run of a protocol shape: one value per move. *)
Fixpoint transcript {s : list dir} (p : proto s) : Type :=
  match p with
  | Send A k => {a : A & transcript (k a)}
  | Coin C _ k => {c : C & transcript (k c)}
  | Done _ => unit
  end.

(* The verdict reached at the end of a run. *)
Fixpoint accept {s : list dir} (p : proto s) : transcript p -> bool :=
  match p as p' return transcript p' -> bool with
  | Send A k => fun t => accept (k (projT1 t)) (projT2 t)
  | Coin C _ k => fun t => accept (k (projT1 t)) (projT2 t)
  | Done ok => fun _ => ok
  end.

Lemma accept_send :
  ∀ (s : list dir) (A : Type) (k : A -> proto s)
    (a : A) (t : transcript (k a)),
  accept (Send A k) (existT _ a t) = accept (k a) t.
Proof.
  intros *; reflexivity.
Qed.

Lemma accept_coin :
  ∀ (s : list dir) (C : Type) (cs : list C) (k : C -> proto s)
    (c : C) (t : transcript (k c)),
  accept (Coin C cs k) (existT _ c t) = accept (k c) t.
Proof.
  intros *; reflexivity.
Qed.

Lemma accept_done :
  ∀ (ok : bool) (t : transcript (Done ok)),
  accept (Done ok) t = ok.
Proof.
  intros *; reflexivity.
Qed.
