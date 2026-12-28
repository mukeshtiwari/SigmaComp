From Stdlib Require Import Utf8 List Bool String Permutation.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Package CompTyped RuleLinear DslTyped PedersenHiding.

Import ListNotations.

(*
  A run of the repaired protocol hides the shared secret.

  PedersenHiding.pedersen_hiding is about the commitment alone, and
  the zero-knowledge law of a package (pk_shvzk) is about a run in
  which the commitment is a fixed public input.  Here the two are
  combined: the commitment is sampled, and the verifier's view is
  the commitment together with the transcript of the proof about it.

  Proved:
  - run_hiding: let P be a family of packages indexed by a group
    element K (the published commitment).  If A = B ^ d, then for
    every x, every family wit of valid witnesses of the packages
    P (A^x · B^r), every x' and every challenge c, the distribution
    of

        r uniform;  s from the package's randomness;
        (K, announcement, response)  with K = A^x · B^r, honest

    is equivalent (dist_equiv, a permutation of weighted lists) to

        r uniform;  s from the package's randomness;
        (K, simulated announcement and response)  with K = A^x' · B^r.

    The right-hand side mentions neither x nor any witness.  Taking
    x' = zero it is a simulator for the whole view.  The witness
    family may depend on r in any way.
  - fin_choice: choice over the enumerated field, for a family of
    types (no axiom: the field is a finite list).
  - repair_run_hiding: the instance for DslTyped's repair.  P K is
    the package compiled from the repaired statement in the public
    environment in which the commitment's name c_name x is bound to
    K.  If for every r the original statement, with its commitment,
    is satisfiable in that environment at K = A^xv · B^r, then a
    valid witness family exists (by DslTyped.repair_realises), and
    for every valid witness family the view is equivalent to the
    simulated one.

  Hypotheses of repair_run_hiding, beyond those of repair_realises:
  A = B ^ d (the escape of the repair's soundness, as in
  pedersen_hiding), and Hsat, satisfiability at every value of the
  commitment's randomness.  Hsat is not derived here from
  satisfiability at one environment; that would need the statement
  not to mention the names c_name x and r_name x.

  Not proved: anything for a verifier that does not choose its
  challenge independently of the commitment (the challenge c is
  fixed before r is drawn: special honest-verifier); statistical or
  computational hiding when A is not a power of B.
*)
Section RunHiding.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}.

  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  #[local] Notation U := (uniform_with_replacement lf Hlfn).
  #[local] Notation com := (@commit F G gop gpow).

  (* a family of packages indexed by the published commitment *)
  Context (P : G -> sigma_pkg F).

  Definition view : Type :=
    {K : G & (pk_ann (P K) * pk_resp (P K))%type}.

  Definition real_view (A B : G) (x : F)
    (wit : ∀ r : F, pk_wit (P (com A B x r))) (c : F) : dist view :=
    Bind U (fun r =>
      Bind (pk_rdist (P (com A B x r))) (fun s =>
        Ret (existT (fun K => (pk_ann (P K) * pk_resp (P K))%type)
          (com A B x r)
          (pk_commit (P (com A B x r)) (wit r) s,
           pk_respond (P (com A B x r)) (wit r) s c)))).

  (* the simulator's side for the commitment K *)
  Definition sim_at (c : F) (K : G) : dist view :=
    Bind (pk_rdist (P K)) (fun s =>
      Ret (existT (fun K => (pk_ann (P K) * pk_resp (P K))%type)
        K (pk_sim (P K) s c))).

  Definition sim_view (A B : G) (x' : F) (c : F) : dist view :=
    Bind U (fun r => sim_at c (com A B x' r)).

  Theorem run_hiding :
    ∀ (A B : G) (d x x' : F)
      (wit : ∀ r : F, pk_wit (P (com A B x r))) (c : F),
    A = gpow B d ->
    (∀ r : F, pk_rel (P (com A B x r)) (wit r)) ->
    dist_equiv (real_view A B x wit c) (sim_view A B x' c).
  Proof.
    intros * ha hb.
    unfold dist_equiv, real_view, sim_view.
    eapply Permutation_trans.
    {
      eapply bind_perm_r.
      intros r p _.
      eapply (bind_cont_perm
        (pk_rdist (P (com A B x r))) (pk_rdist (P (com A B x r)))
        (fun s => (pk_commit (P (com A B x r)) (wit r) s,
                   pk_respond (P (com A B x r)) (wit r) s c))
        (fun s => pk_sim (P (com A B x r)) s c)
        (fun y => Ret (existT
          (fun K => (pk_ann (P K) * pk_resp (P K))%type)
          (com A B x r) y))).
      eapply pk_shvzk, hb.
    }
    exact (@pedersen_hiding_cont F zero one add mul sub div opp inv
      G gid ginv gop gpow Hvec lf Hlfn Hnd Hall view A B d x x'
      (sim_at c) ha).
  Qed.

End RunHiding.

Section FinChoice.

  Context {F : Type} (Fdec : ∀ x y : F, {x = y} + {x <> y}).

  Lemma list_choice (W : F -> Type) (Q : ∀ r : F, W r -> Prop) :
    (∀ r : F, ∃ w : W r, Q r w) ->
    ∀ l : list F,
    ∃ f : ∀ r : F, In r l -> W r, ∀ (r : F) (h : In r l), Q r (f r h).
  Proof.
    intros hq.
    induction l as [|a l ihl].
    +
      exists (fun r h => False_rect (W r) h).
      intros r [].
    +
      destruct ihl as (f & hf).
      destruct (hq a) as (w & hw).
      exists (fun r (h : In r (a :: l)) =>
        match Fdec r a with
        | left e => eq_rect a W w r (eq_sym e)
        | right ne =>
            f r (match h with
                 | or_introl e => False_ind (In r l) (ne (eq_sym e))
                 | or_intror h' => h'
                 end)
        end).
      intros r h.
      destruct (Fdec r a) as [e | ne].
      ++
        subst r; cbn; exact hw.
      ++
        eapply hf.
  Qed.

  Lemma fin_choice (lf : list F) (Hall : ∀ y : F, In y lf)
    (W : F -> Type) (Q : ∀ r : F, W r -> Prop) :
    (∀ r : F, ∃ w : W r, Q r w) ->
    ∃ f : ∀ r : F, W r, ∀ r : F, Q r (f r).
  Proof.
    intros hq.
    destruct (list_choice W Q hq lf) as (f & hf).
    exists (fun r => f r (Hall r)).
    intros r; eapply hf.
  Qed.

End FinChoice.

Section RepairHiding.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zero one add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).

  Context (An Bn x : string) (sc sa sb : @stmt F).

  (* the hypotheses of DslTyped.repair_realises *)
  Context (Hsh : shared_vars sc sa sb = [x]).
  Context (Hpc : pureb sc = true) (Hpa : pureb sa = true)
    (Hpb : pureb sb = true).
  Context (Hnd6 : NoDup [x; r_name x; l_name x; lr_name x;
    rn_name x; rr_name x]).
  Context (Hfresh : ∀ y, In y [r_name x; l_name x; lr_name x;
    rn_name x; rr_name x] ->
    ¬ In y (stmt_vars sa ++ stmt_vars sb ++ stmt_vars sc)).
  Context (Hwf :
    wf_stmt privs (@auto_repair F one An Bn sc sa sb) = true).
  Context (Hpn : nodupb (Vector.to_list privs) = true).

  #[local] Notation com := (@commit F G gop gpow).

  (* the public environment in which the commitment is K *)
  Definition with_commit (K : G) : string -> G :=
    fun y => if String.eqb y (c_name x) then K else genv y.

  (* the repaired protocol, for the commitment K *)
  Definition repaired_pkg (K : G) : sigma_pkg F :=
    @interp F zero one add mul sub div opp inv Fdec G gid ginv gop
      gpow Gdec Hvec lf Hlfn Hnd Hall
      (@compile F add mul opp G gid ginv gop gpow n privs
        (with_commit K) penv (@auto_repair F one An Bn sc sa sb)).

  (* the secret's value, and the two bases *)
  Context (xv : F) (A B : G).

  (* the original statement, with its commitment, is satisfiable
     whatever randomness the commitment uses *)
  Context (Hsat : ∀ r : F, ∃ e : string -> F,
    @shared_stmt F add mul opp G gid gop gpow
      (with_commit (com A B xv r)) penv An Bn x sc sa sb e).

  Theorem repair_run_hiding :
    ∀ d : F, A = gpow B d ->
    (∃ wit : ∀ r : F, pk_wit (repaired_pkg (com A B xv r)),
      ∀ r : F, pk_rel (repaired_pkg (com A B xv r)) (wit r)) ∧
    (∀ wit : ∀ r : F, pk_wit (repaired_pkg (com A B xv r)),
      (∀ r : F, pk_rel (repaired_pkg (com A B xv r)) (wit r)) ->
      ∀ x' c : F,
      dist_equiv
        (real_view (gop := gop) (gpow := gpow) lf Hlfn repaired_pkg A B xv wit c)
        (sim_view (gop := gop) (gpow := gpow) lf Hlfn repaired_pkg A B x' c)).
  Proof.
    intros d ha; split.
    +
      eapply (fin_choice Fdec lf Hall
        (fun r => pk_wit (repaired_pkg (com A B xv r)))
        (fun r w => pk_rel (repaired_pkg (com A B xv r)) w)).
      intros r.
      eapply (rl_complete _ _ _ _
        (@repair_realises F zero one add mul sub div opp inv Fdec
          G gid ginv gop gpow Gdec Hvec lf Hlfn Hnd Hall n privs
          (with_commit (com A B xv r)) penv An Bn x sc sa sb
          Hsh Hpc Hpa Hpb Hnd6 Hfresh Hwf Hpn)).
      exact (Hsat r).
    +
      intros wit hb x' c.
      eapply (@run_hiding F zero one add mul sub div opp inv
        G gid ginv gop gpow Hvec lf Hlfn Hnd Hall repaired_pkg
        A B d xv x' wit c ha hb).
  Qed.

End RepairHiding.
