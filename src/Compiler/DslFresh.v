From Stdlib Require Import Utf8 List Lia String Ascii Bool.
From Compiler Require Import Dsl.

Import ListNotations.
Open Scope string_scope.

(*
  The repair pass's generated names, proved fresh.

  Dsl.v generates names by suffixing: c_name x = x ++ "#C", l_name x =
  x ++ "#1", and so on.  Its own comment says the '#' marker "keeps
  generated names out of the user's namespace" and that freshness is
  "*validated* by the boolean checkers below rather than proven about
  the generator (validated-compilation style)".

  `pairs_ok' is that validator: it checks that each original differs
  from every later original and from every later copy.  This file
  proves it instead, from two conditions on the input that are local
  and obvious rather than global and structural:

    - the variables are distinct (NoDup), and
    - none of them contains '#'.

  The second is exactly what the marker is for, and it is the honest
  form of the informal claim.  Once both hold, pairs_ok is a theorem
  and the checker is confirming something already known rather than
  standing in for a proof.
*)

(* ---------------- the marker, decided ---------------- *)

Fixpoint hashfree (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c r => negb (Ascii.eqb c "#"%char) && hashfree r
  end.

Lemma hashfree_append :
  ∀ a b : string,
  hashfree (String.append a b) = (hashfree a && hashfree b)%bool.
Proof.
  induction a as [| c a ih]; intro b; cbn [String.append hashfree];
  [reflexivity |].
  rewrite ih, Bool.andb_assoc; reflexivity.
Qed.

(* a suffix that starts with '#' poisons the whole name *)
Lemma hashfree_marked :
  ∀ (x suffix : string),
  hashfree suffix = false ->
  hashfree (String.append x suffix) = false.
Proof.
  intros x suffix h; rewrite hashfree_append, h.
  eapply Bool.andb_false_r.
Qed.

(* ---------------- the generators are marked ---------------- *)

Lemma c_name_marked : ∀ x, hashfree (c_name x) = false.
Proof. intro x; unfold c_name; eapply hashfree_marked; reflexivity. Qed.

Lemma r_name_marked : ∀ x, hashfree (r_name x) = false.
Proof. intro x; unfold r_name; eapply hashfree_marked; reflexivity. Qed.

Lemma l_name_marked : ∀ x, hashfree (l_name x) = false.
Proof. intro x; unfold l_name; eapply hashfree_marked; reflexivity. Qed.

Lemma lr_name_marked : ∀ x, hashfree (lr_name x) = false.
Proof. intro x; unfold lr_name; eapply hashfree_marked; reflexivity. Qed.

Lemma rn_name_marked : ∀ x, hashfree (rn_name x) = false.
Proof. intro x; unfold rn_name; eapply hashfree_marked; reflexivity. Qed.

Lemma rr_name_marked : ∀ x, hashfree (rr_name x) = false.
Proof. intro x; unfold rr_name; eapply hashfree_marked; reflexivity. Qed.

(* so a user name is never a generated name *)
Lemma clean_neq_marked :
  ∀ (x y : string),
  hashfree x = true -> hashfree y = false -> x <> y.
Proof.
  intros x y hx hy he; subst y.
  rewrite hx in hy; discriminate.
Qed.

(* ---------------- pairs_ok, proved ---------------- *)

Lemma pairs_ok_gen :
  ∀ (gen : string -> string) (xs : list string),
  (∀ x : string, hashfree (gen x) = false) ->
  List.NoDup xs ->
  List.Forall (fun x => hashfree x = true) xs ->
  pairs_ok (List.map (fun x => (x, gen x)) xs) = true.
Proof.
  intros gen; induction xs as [| x xs ih]; intros hgen hnd hcl;
  cbn [List.map pairs_ok]; [reflexivity |].
  inversion hnd as [| ? ? hnin hnd']; subst.
  pose proof (List.Forall_inv hcl) as hx; cbv beta in hx.
  pose proof (List.Forall_inv_tail hcl) as hcl'.
  eapply Bool.andb_true_iff; split; [| eapply ih; assumption].
  rewrite List.forallb_forall; intros p hp.
  eapply List.in_map_iff in hp as (y & hy & hyin); subst p; cbn [fst snd].
  eapply Bool.andb_true_iff; split; eapply Bool.negb_true_iff.
  +
    eapply String.eqb_neq; intro he; subst y; contradiction.
  +
    eapply String.eqb_neq.
    eapply clean_neq_marked; [exact hx | eapply hgen].
Qed.

(*
  The two uses.  With distinct, unmarked source variables the repair
  pass's renaming pairs satisfy the sequential-renaming condition by
  construction.
*)
Theorem left_pairs_ok :
  ∀ (xs : list string),
  List.NoDup xs ->
  List.Forall (fun x => hashfree x = true) xs ->
  pairs_ok (left_pairs xs) = true.
Proof.
  intros xs hnd hcl; unfold left_pairs.
  eapply pairs_ok_gen; [eapply l_name_marked | exact hnd | exact hcl].
Qed.

Theorem right_pairs_ok :
  ∀ (xs : list string),
  List.NoDup xs ->
  List.Forall (fun x => hashfree x = true) xs ->
  pairs_ok (right_pairs xs) = true.
Proof.
  intros xs hnd hcl; unfold right_pairs.
  eapply pairs_ok_gen; [eapply rn_name_marked | exact hnd | exact hcl].
Qed.

(* ---------------- the generators do not collide ------------- *)

(*
  Distinct markers give distinct names, so the commitment, its
  randomness, and the two branch copies never clash with each other
  either -- the other half of what the checkers were standing in for.
*)
Lemma append_suffix_inj :
  ∀ (x a b : string),
  String.append x a = String.append x b -> a = b.
Proof.
  induction x as [| c x ih]; intros a b h; cbn [String.append] in h;
  [exact h |].
  injection h as h1; eapply ih; exact h1.
Qed.

Theorem generated_names_distinct :
  ∀ x : string,
  c_name x <> r_name x /\ l_name x <> rn_name x
  /\ l_name x <> lr_name x /\ rn_name x <> rr_name x.
Proof.
  intro x; unfold c_name, r_name, l_name, lr_name, rn_name, rr_name.
  repeat split; intro h; eapply append_suffix_inj in h; discriminate.
Qed.
