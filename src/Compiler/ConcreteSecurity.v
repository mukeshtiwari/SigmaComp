From Stdlib Require Import Utf8 List Lia
  Permutation.
From Algebra Require Import Hierarchy.
From Probability Require Import Prob Distr.
From Compiler Require Import
  LinearRelation Composition Dsl.

Import ListNotations.

(*
  Concrete security.

  Composition.comp_special_soundness is a *qualitative* statement: two
  accepting transcripts sharing an announcement, at two different
  challenges, yield a witness.  It says nothing about probability, and
  it implies security only through the usual pen-and-paper step ("so a
  witness-less prover can answer at most one challenge, and the
  verifier picks uniformly").

  This file moves that step inside the proof assistant and attaches the
  number.  The results are:

  - comp_knowledge_error: a cheating prover is modelled as a strategy
    `respond : F -> comp_transcript r` that commits to one announcement
    (∀ c c', comp_same_announcement r (respond c) (respond c')) and
    then answers the challenge it is given.  If the compiled relation
    has no witness at all, the probability — over a challenge drawn
    uniformly from a duplicate-free challenge list lf — that the
    verifier accepts is at most 1 / |lf|.  This is the *knowledge
    error*.

  - dsl_knowledge_error: the same bound stated at the source level.
    For any statement that passes the typechecker, the no-duplicates
    check and the disjunction-invariant checker, but is actually
    *false* (no witness environment satisfies its denotation), every
    committed-announcement prover is accepted with probability at most
    1 / |lf|.

  - comp_zk_advantage_zero: the zero-knowledge counterpart.  Since
    comp_special_honest_verifier_zkp gives *literal equality* of the
    real and simulated accept-flag distributions, every distinguisher
    assigns them exactly the same probability: the advantage is 0, not
    merely negligible.

  So each compiled protocol carries the concrete triple

      completeness error 0,  knowledge error ≤ 1/|lf|,  ZK advantage 0.

  Taking lf to be the whole challenge space Z_q gives 1/q: 1/2963 for
  the small demo group of Examples/CompilerIns.v, and 2⁻²⁵⁵-ish for the
  256-bit q of the Helios group in Examples/CompilerHelios.v.

  Scope.  These are the bounds of the *interactive* protocol.  The
  Fiat-Shamir layer (Nizk.v) has a random-oracle step that this
  development leaves as its one explicit assumption, so its concrete
  ROM bound (roughly Q/q for Q hash queries) is deliberately not
  claimed here.  The `lf` list is required to be duplicate-free: a
  challenge list with repeats is a smaller challenge space, and the
  bound would be 1/|distinct elements| instead.
*)

Section Counting.

  (* The probability of an event under `uniform_with_replacement l` is
     at most (number of elements of l satisfying it) / |l|.  Distr.v
     proves only the trivial 0 ≤ p ≤ 1 bound (event_uniform_prob); this
     is the sharp version, and it is what turns "at most one answerable
     challenge" into a number. *)
  Lemma fold_right_filter_count :
    ∀ (A : Type) (e : @event A) (l : list A) (k : nat),
    leq (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
          (filter (λ '(x, _), e x)
            (map (λ x : A, (x, {| num := 1;
              denum := BinPos.Pos.of_nat k |})) l)))
        {| num := List.length (List.filter e l);
           denum := BinPos.Pos.of_nat k |} = true.
  Proof.
    intros A e l k.
    induction l as [| a l ihl].
    +
      cbn; reflexivity.
    +
      cbn [map filter List.filter].
      destruct (e a) eqn:hea.
      ++
        cbn [fold_right List.length].
        destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
          (filter (λ '(x, _), e x)
            (map (λ x : A, (x, {| num := 1;
              denum := BinPos.Pos.of_nat k |})) l)))
          as [n d] eqn:hf.
        cbn [add_prob leq] in ihl |- *.
        rewrite Pnat.Pos2Nat.inj_mul.
        eapply PeanoNat.Nat.leb_le.
        eapply PeanoNat.Nat.leb_le in ihl.
        nia.
      ++
        exact ihl.
  Qed.

  (* An event that at most one element of a duplicate-free list can
     satisfy selects at most one element. *)
  Lemma filter_length_le_one :
    ∀ (A : Type) (e : @event A) (l : list A),
    List.NoDup l ->
    (∀ x y, List.In x l -> List.In y l ->
       e x = true -> e y = true -> x = y) ->
    (List.length (List.filter e l) <= 1)%nat.
  Proof.
    intros A e l hnd huniq.
    assert (hfnd : List.NoDup (List.filter e l))
      by (eapply List.NoDup_filter; exact hnd).
    destruct (List.filter e l) as [| x rest] eqn:hf; [cbn; lia |].
    destruct rest as [| y rest']; [cbn; lia | exfalso].
    assert (hxin : List.In x (List.filter e l))
      by (rewrite hf; left; reflexivity).
    assert (hyin : List.In y (List.filter e l))
      by (rewrite hf; right; left; reflexivity).
    eapply List.filter_In in hxin, hyin.
    destruct hxin as (hxl & hxe).
    destruct hyin as (hyl & hye).
    inversion hfnd as [| ? ? hnin ?]; subst.
    eapply hnin.
    rewrite (huniq x y hxl hyl hxe hye).
    left; reflexivity.
  Qed.

  (* Consequently: a "at most one witness-element" event has
     probability at most 1/|l| under the uniform distribution. *)
  Lemma prob_of_unique_event_uniform :
    ∀ (A : Type) (e : @event A) (l : list A) (hne : l <> []),
    List.NoDup l ->
    (∀ x y, List.In x l -> List.In y l ->
       e x = true -> e y = true -> x = y) ->
    leq (prob_of_an_event e (uniform_with_replacement l hne))
        {| num := 1;
           denum := BinPos.Pos.of_nat (List.length l) |} = true.
  Proof.
    intros A e l hne hnd huniq.
    pose proof (filter_length_le_one A e l hnd huniq) as hle.
    pose proof (fold_right_filter_count A e l (List.length l)) as hcount.
    unfold prob_of_an_event, list_of_events, uniform_with_replacement.
    cbn zeta.
    destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
      (filter (λ '(x, _), e x)
        (map (λ x : A, (x, {| num := 1;
          denum := BinPos.Pos.of_nat (List.length l) |})) l)))
      as [n d] eqn:hf.
    cbn [leq] in hcount |- *.
    eapply PeanoNat.Nat.leb_le.
    eapply PeanoNat.Nat.leb_le in hcount.
    nia.
  Qed.

End Counting.

Section ConcreteSecurity.

  Context
    {F : Type} {zerof onef : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.
  Context
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}
    {Hvec : @vector_space F (@eq F) zerof onef add mul sub
      div opp inv G (@eq G) gid ginv gop gpow}.

  (* comp_same_announcement is reflexive (it is an equality of
     announcements at every leaf). *)
  Lemma comp_same_announcement_refl :
    ∀ (r : @comp_rel G) (t : @comp_transcript F G r),
    @comp_same_announcement F G r t t.
  Proof.
    induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr];
    intros t; cbn.
    + reflexivity.
    + split; [eapply ihl | eapply ihr].
    + split; [eapply ihl | eapply ihr].
  Qed.

  (*
    The committed-announcement condition below is not a contrivance:
    the prover's announcement never depends on the challenge, so any
    strategy of the form `fun c => comp_prove r w s c` — the real
    prover, honest or cheating, at fixed randomness s — satisfies it.
  *)
  Lemma comp_prove_same_announcement :
    ∀ (r : @comp_rel G) (w : @comp_witness F G r)
      (s : @comp_rand F G r) (c c' : F),
    @comp_same_announcement F G r
      (@comp_prove F add mul sub opp G gid gop gpow r w s c)
      (@comp_prove F add mul sub opp G gid gop gpow r w s c').
  Proof.
    induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr];
    intros w s c c'; cbn.
    + reflexivity.
    + split; [eapply ihl | eapply ihr].
    + destruct w as [wl | wr]; cbn; split.
      ++ eapply ihl.
      ++ eapply comp_same_announcement_refl.
      ++ eapply comp_same_announcement_refl.
      ++ eapply ihr.
  Qed.

  (*
    Knowledge error.  `respond` is the cheating prover: it has already
    committed to an announcement (all its transcripts agree there) and
    answers whatever challenge arrives.  If the relation has no witness
    at all, special soundness forbids two different challenges from
    both being answered, so at most one challenge of lf is good and the
    acceptance probability is at most 1/|lf|.
  *)
  Theorem comp_knowledge_error :
    ∀ (r : @comp_rel G)
      (respond : F -> @comp_transcript F G r)
      (lf : list F) (hne : lf <> []),
    List.NoDup lf ->
    (∀ c c', @comp_same_announcement F G r (respond c) (respond c')) ->
    ¬ (∃ w : @comp_witness F G r, @comp_rel_holds F G gid gop gpow r w) ->
    leq (prob_of_an_event
          (fun c => @comp_verify F sub G gid gop gpow Gdec r c (respond c))
          (uniform_with_replacement lf hne))
        {| num := 1;
           denum := BinPos.Pos.of_nat (List.length lf) |} = true.
  Proof.
    intros r respond lf hne hnd hsame hnow.
    eapply prob_of_unique_event_uniform; [exact hnd |].
    intros c c' hcin hc'in hcv hc'v.
    destruct (Fdec c c') as [heq | hne']; [exact heq | exfalso].
    eapply hnow.
    exact (@comp_special_soundness F zerof onef add mul sub div opp inv Fdec
      G gid ginv gop gpow Gdec Hvec r c c' (respond c) (respond c')
      hne' (hsame c c') hcv hc'v).
  Qed.

  (*
    The same bound at the source level: a *false* DSL statement that
    nonetheless passes every checker is accepted with probability at
    most 1/|lf|.  The disjunction-invariant hypothesis is not optional
    here — Examples/CheckerNecessity.v exhibits a statement that
    satisfies the other hypotheses, is false, and yet is accepted with
    probability 1.
  *)
  Theorem dsl_knowledge_error :
    ∀ (n : nat) (privs : Vector.t String.string n)
      (genv : String.string -> G) (penv : String.string -> F)
      (s : @stmt F)
      (respond : F -> @comp_transcript F G
        (@compile F add mul opp G gid ginv gop gpow n privs genv penv s))
      (lf : list F) (hne : lf <> []),
    @wf_stmt F n privs s = true ->
    nodupb (Vector.to_list privs) = true ->
    @disj_inv F s = true ->
    List.NoDup lf ->
    (∀ c c', @comp_same_announcement F G _ (respond c) (respond c')) ->
    ¬ (∃ wenv : String.string -> F,
        @stmt_denote F add mul opp G gid gop gpow genv penv wenv s) ->
    leq (prob_of_an_event
          (fun c => @comp_verify F sub G gid gop gpow Gdec _ c (respond c))
          (uniform_with_replacement lf hne))
        {| num := 1;
           denum := BinPos.Pos.of_nat (List.length lf) |} = true.
  Proof.
    intros n privs genv penv s respond lf hne hwf hnodup hdisj hnd hsame hnowenv.
    eapply comp_knowledge_error; [exact hnd | exact hsame |].
    intros (w & hw).
    eapply hnowenv.
    exact (@compile_stmt_reflect F zerof onef add mul sub div opp inv
      G gid ginv gop gpow n privs genv penv Hvec s hwf hnodup hdisj w hw).
  Qed.

  (*
    Zero-knowledge, concretely: the real and simulated accept-flag
    distributions are literally equal (comp_special_honest_verifier_zkp),
    so every distinguisher d assigns them the same probability — the
    distinguishing advantage is exactly 0.
  *)
  Theorem comp_zk_advantage_zero :
    ∀ (r : @comp_rel G) (lf : list F) (hne : lf <> [])
      (w : @comp_witness F G r) (c : F) (d : @event bool),
    @comp_rel_holds F G gid gop gpow r w ->
    prob_of_an_event d
      (List.map (fun '(t, p) =>
         (@comp_verify F sub G gid gop gpow Gdec r c t, p))
        (@comp_real_distribution F add mul sub opp G gid gop gpow
           lf hne r w c)) =
    prob_of_an_event d
      (List.map (fun '(t, p) =>
         (@comp_verify F sub G gid gop gpow Gdec r c t, p))
        (@comp_simulator_distribution F sub opp G gid gop gpow lf hne r c)).
  Proof.
    intros r lf hne w c d hw.
    rewrite (@comp_special_honest_verifier_zkp F zerof onef add mul sub div
      opp inv G gid ginv gop gpow Gdec Hvec r lf hne w c hw).
    reflexivity.
  Qed.

End ConcreteSecurity.
