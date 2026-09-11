From Stdlib Require Import Utf8 List Lia String Ascii.

Import ListNotations.

(*
  Variables, abstractly.

  The DSL fixes variables to be strings.  That is good for reading
  examples and bad for generating names: every pass that introduces a
  variable -- Dsl's repair pass, Flatten's linearisation -- needs a
  fresh one, and today freshness is either pushed onto the caller
  (Flatten takes `mk : nat -> string' and asks for injectivity) or
  validated after the fact by a boolean checker rather than proved
  about the generator.

  That is sound but it does not scale: each new pass re-incurs the same
  obligation.  A small class fixes it once per variable type instead of
  once per use site.

    vdec          decidable equality
    vfresh        a name not already used
    vfresh_not_in the proof, discharged inside the instance

  Both instances are provided, so examples keep their readable string
  names while passes that need real freshness can work at any instance.
  The two proofs are different in character and both are short: for nat
  the fresh name is bigger than every element, for string it is longer.
*)

Class VarType (V : Type) := {
  vdec : ∀ x y : V, {x = y} + {x <> y};
  vfresh : list V -> V;
  vfresh_not_in : ∀ l : list V, ~ List.In (vfresh l) l
}.

(* ---------------- the pieces both instances need ---------------- *)

Lemma in_le_list_max :
  ∀ (l : list nat) (x : nat), List.In x l -> (x <= List.list_max l)%nat.
Proof.
  intros l x hx.
  assert (h : (List.list_max l <= List.list_max l)%nat) by lia.
  eapply List.list_max_le in h.
  rewrite List.Forall_forall in h; eapply h; exact hx.
Qed.

(* ---------------- nat: the fresh name is bigger ---------------- *)

#[export] Instance VarTypeNat : VarType nat.
Proof.
  refine {| vdec := PeanoNat.Nat.eq_dec;
            vfresh := fun l => S (List.list_max l) |}.
  intros l h.
  pose proof (in_le_list_max l (S (List.list_max l)) h); lia.
Defined.

(* ---------------- string: the fresh name is longer -------------- *)

Fixpoint ticks (n : nat) : string :=
  match n with
  | 0%nat => EmptyString
  | S m => String "'"%char (ticks m)
  end.

Lemma ticks_length : ∀ n : nat, String.length (ticks n) = n.
Proof.
  induction n as [| n ih]; cbn [ticks String.length]; [reflexivity |].
  rewrite ih; reflexivity.
Qed.

#[export] Instance VarTypeString : VarType string.
Proof.
  refine {| vdec := String.string_dec;
            vfresh := fun l =>
              ticks (S (List.list_max (List.map String.length l))) |}.
  intros l h.
  set (m := List.list_max (List.map String.length l)) in *.
  assert (hin : List.In (String.length (ticks (S m)))
                  (List.map String.length l))
    by (eapply (List.in_map String.length l _ h)).
  rewrite ticks_length in hin.
  pose proof (in_le_list_max (List.map String.length l) (S m) hin).
  subst m; lia.
Defined.

(* ---------------- what the class buys, stated ---------------- *)

(*
  A fresh name really is new, at either instance.  This is the lemma
  every pass wants and none of them currently has: today Flatten
  assumes an injective generator and Dsl marks generated names with '#'
  and checks afterwards.
*)
Lemma vfresh_neq :
  ∀ (V : Type) (H : VarType V) (l : list V) (x : V),
  List.In x l -> vfresh l <> x.
Proof.
  intros V H l x hx he; eapply (vfresh_not_in l).
  rewrite he; exact hx.
Qed.

(* extending the used-set keeps earlier names distinct from later ones *)
Lemma vfresh_cons_neq :
  ∀ (V : Type) (H : VarType V) (l : list V),
  vfresh (vfresh l :: l)%list <> vfresh l.
Proof.
  intros V H l.
  eapply vfresh_neq; cbn [List.In]; left; reflexivity.
Qed.
