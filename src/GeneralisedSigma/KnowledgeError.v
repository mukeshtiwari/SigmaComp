From Stdlib Require Import Utf8 List Lia Arith.
From Probability Require Import Prob Distr.
From Compiler Require Import ConcreteSecurity.
From GeneralisedSigma Require Import Rounds Folding.

Import ListNotations.

(*
  Stage 4, option 2: a concrete knowledge error for mu > 1.

  ConcreteSecurity.comp_knowledge_error handles the three-move case by
  a counting argument that does not survive contact with several
  rounds: it derives 1/|C| from "at most one challenge is answerable",
  and with k = 3 one gets "at most two per node", which the recursion
  then multiplies.  This file does the multiplication.

  The model.  A cheating prover is a deterministic strategy: `strat'
  chooses the round-i message from the challenges seen so far, `fin'
  chooses the final message.  The verifier draws a whole challenge
  vector uniformly from C^mu and runs Folding.verify_fold.  `runs' is
  that run, and `ncount' counts the challenge vectors it accepts.

  The soundness hypothesis is supplied as a *boolean* predicate
  E : list nat -> St -> list Chal -> bool, read as "the extractor
  succeeds at this statement, with these arities still to come, after
  this challenge history", subject to one closure rule (`Estep'): k
  children at distinct challenges drawn from C, all of which the
  extractor can handle, make the parent extractable.  That is exactly
  (k1,...,kmu)-special soundness, stated so that the counting stays
  constructive.

  Why boolean, and why the history.  `few_good_children' has to
  `filter' the challenge set by "does the extractor succeed below this
  child", and filtering needs a decision.  The natural formulation --
  `extractable' below, an existential over accepting trees -- does not
  supply one: it searches over all of Msg (which message does this node
  carry?) and all of Fin (which final message is accepted?).  Already
  at ks = [] it reduces to `exists z : Fin, base s z = true' over an
  opaque type; with Fin := nat and `base s z' reading "machine s halts
  within z steps" that is the halting problem, and with Fin genuinely
  opaque there is not even an enumeration to search, so it is not
  semi-decidable either.

  Neither search is actually needed.  The prover is a fixed
  deterministic strategy, so at history h it *will* send strat h, and
  at a leaf it *will* send fin h -- the strategy supplies both, and all
  that remains is counting how many challenges of the finite list C
  lead to a good child.  That is why E carries the history, and it is
  what makes `sextract' (Section StrategyExtractor) a plain computable
  Fixpoint.  `sextract_sound' shows it implies the tree-based
  `extractable', so `knowledge_error_not_extractable' states the bound
  with the hypothesis one would write on paper --
  `~ extractable step base ks s' -- with no extra assumption and no
  axioms.  EFromExtractable records the alternative for anyone who
  wants the unrelativised notion: a decider for it, which exists
  whenever Msg and Fin are finite.

  The result.

      ncount ks s + prod_i (|C| - k_i + 1)  <=  |C|^mu

  so a prover that cannot be extracted from is accepted with
  probability at most

      1 - prod_i (|C| - k_i + 1) / |C|.

  For mu = 1, k = 1 = 2 this is 1 - (|C| - 1)/|C| = 1/|C|, recovering
  comp_knowledge_error exactly (`knowledge_error_two_recovers_one_over_q').
  For the compression mechanism, ks = (3,...,3), it is
  1 - ((|C| - 2)/|C|)^mu (`compressed_knowledge_error').  Both are also
  available with `~ extractable' as the hypothesis
  (`knowledge_error_not_extractable',
  `compressed_knowledge_error_not_extractable').

  What this is and is not.  Read the contrapositive: acceptance
  probability above the bound implies an accepting tree exists, and
  Compression.round_extract turns such a tree into a witness by an
  explicit computation.  So what is proved is soundness with knowledge
  error 1 - prod_i (|C| - k_i + 1)/|C| in the sense that *a witness
  exists*, and the tree-to-witness half is not merely constructive but
  computable.

  It is not yet a proof of knowledge: the missing half is that the tree
  can be *found* by rewinding the prover.  That is Attema-Cramer's
  Appendix A, Section A.2, Lemma 3 -- and it is worth recording how
  close the two are.  Their threshold, their Equation 23,

      kappa = sum_i (k_i - 1) q^{mu-i} prod_{j<i} (q - k_j + 1) / q^mu

  telescopes to exactly (q^mu - prod_i (q - k_i + 1)) / q^mu, which is
  the bound proved here.  So the threshold is already done; what Lemma
  3 adds is a tree-finding algorithm that, for a prover accepted with
  probability epsilon > kappa, succeeds with probability at least
  (epsilon - kappa)^K in at most K = prod_i k_i calls.

  Note "at most K calls": A.1 and A.2 are *strict* polynomial time.
  The expected-running-time analysis -- the heavy-row argument, with
  its unbounded rewinding loop -- is a separate and additional result
  (their Theorem 8), not the one the compressed protocol needs.  So
  closing this needs finite machinery only: signed rationals (the
  functions involved take negative values, while Prob.prob is
  {num : nat; denum : positive} and non-negative by construction), a
  finite-support expectation with the law of total probability,
  Jensen's inequality in its weighted-finite-sum form, and convexity of
  one explicit function.  No infinite-support distributions and no real
  analysis.
  *)

Section ListCounting.

  Lemma filter_flat_map :
    ∀ (A B : Type) (p : B -> bool) (f : A -> list B) (l : list A),
    List.filter p (List.flat_map f l)
    = List.flat_map (fun x => List.filter p (f x)) l.
  Proof.
    induction l as [| a l ih]; cbn; [reflexivity |].
    rewrite List.filter_app, ih; reflexivity.
  Qed.

  Lemma filter_map_comm :
    ∀ (A B : Type) (g : A -> B) (p : B -> bool) (l : list A),
    List.filter p (List.map g l)
    = List.map g (List.filter (fun x => p (g x)) l).
  Proof.
    induction l as [| a l ih]; cbn; [reflexivity |].
    destruct (p (g a)); cbn; rewrite ih; reflexivity.
  Qed.

  Lemma list_sum_map_le :
    ∀ (A : Type) (f g : A -> nat) (l : list A),
    (∀ x, List.In x l -> (f x <= g x)%nat) ->
    (List.list_sum (List.map f l) <= List.list_sum (List.map g l))%nat.
  Proof.
    intros A f g l; unfold List.list_sum.
    induction l as [| a l ih]; intros h; cbn; [lia |].
    pose proof (h a (or_introl eq_refl)) as h1.
    assert (h2 : ∀ x, List.In x l -> (f x <= g x)%nat)
      by (intros x hx; eapply h; right; exact hx).
    specialize (ih h2); lia.
  Qed.

  Lemma list_sum_map_add :
    ∀ (A : Type) (f g : A -> nat) (l : list A),
    List.list_sum (List.map (fun x => (f x + g x)%nat) l)
    = (List.list_sum (List.map f l) + List.list_sum (List.map g l))%nat.
  Proof.
    intros A f g l; unfold List.list_sum.
    induction l as [| a l ih]; cbn; [reflexivity | lia].
  Qed.

  Lemma list_sum_map_const :
    ∀ (A : Type) (n : nat) (l : list A),
    List.list_sum (List.map (fun _ => n) l) = (List.length l * n)%nat.
  Proof.
    intros A n l; unfold List.list_sum.
    induction l as [| a l ih]; cbn; [reflexivity | lia].
  Qed.

  Lemma list_sum_map_ite :
    ∀ (A : Type) (b : A -> bool) (n : nat) (l : list A),
    List.list_sum (List.map (fun x => if b x then 0%nat else n) l)
    = (List.length (List.filter (fun x => negb (b x)) l) * n)%nat.
  Proof.
    intros A b n l; unfold List.list_sum.
    induction l as [| a l ih]; cbn; [reflexivity |].
    destruct (b a); cbn; lia.
  Qed.

  Lemma filter_split_length :
    ∀ (A : Type) (b : A -> bool) (l : list A),
    (List.length (List.filter b l)
     + List.length (List.filter (fun x => negb (b x)) l)
     = List.length l)%nat.
  Proof.
    induction l as [| a l ih]; cbn; [reflexivity |].
    destruct (b a); cbn; lia.
  Qed.

  Lemma In_firstn :
    ∀ (A : Type) (n : nat) (l : list A) (x : A),
    List.In x (List.firstn n l) -> List.In x l.
  Proof.
    intros A n l x h.
    rewrite <-(List.firstn_skipn n l).
    eapply List.in_or_app; left; exact h.
  Qed.

  Lemma NoDup_firstn :
    ∀ (A : Type) (n : nat) (l : list A),
    List.NoDup l -> List.NoDup (List.firstn n l).
  Proof.
    intros A n l; revert n.
    induction l as [| a l ih]; intros [| n] hnd; cbn;
    try (constructor; fail).
    inversion hnd as [| ? ? hin hnd']; subst.
    constructor; [| eapply ih; exact hnd'].
    intro hc; eapply hin; eapply In_firstn; exact hc.
  Qed.

End ListCounting.

Section KnowledgeError.

  Context {St Msg Chal Fin : Type}.

  (* the protocol, as in Folding.v *)
  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.

  (* the challenge set: finite and duplicate-free *)
  Variable C : list Chal.
  Hypothesis Cnd : List.NoDup C.

  (* the cheating prover's deterministic strategy, as a function of the
     challenges seen so far *)
  Variable strat : list Chal -> Msg.
  Variable fin : list Chal -> Fin.

  #[local] Notation q := (List.length C).

  (* every challenge vector of a given length *)
  Fixpoint cvectors (mu : nat) : list (list Chal) :=
    match mu with
    | 0%nat => [[]%list]%list
    | S m => List.flat_map
               (fun c => List.map (fun v => (c :: v)%list) (cvectors m)) C
    end.

  Lemma cvectors_length : ∀ mu, List.length (cvectors mu) = Nat.pow q mu.
  Proof.
    induction mu as [| mu ih]; cbn; [reflexivity |].
    rewrite List.length_flat_map.
    erewrite List.map_ext by (intro c; rewrite List.length_map, ih;
                              reflexivity).
    rewrite list_sum_map_const; lia.
  Qed.

  (* running the strategy against one challenge vector *)
  Fixpoint runs (ks : list nat) (s : St) (h v : list Chal) : bool :=
    match ks, v with
    | []%list, []%list => base s (fin h)
    | (_ :: ks')%list, (c :: v')%list =>
        runs ks' (step s (strat h) c) (h ++ [c])%list v'
    | _, _ => false
    end.

  (* how many challenge vectors the verifier accepts *)
  Definition ncount (ks : list nat) (s : St) (h : list Chal) : nat :=
    List.length
      (List.filter (runs ks s h) (cvectors (List.length ks))).

  Lemma ncount_le :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    (ncount ks s h <= Nat.pow q (List.length ks))%nat.
  Proof.
    intros ks s h; unfold ncount.
    rewrite <-cvectors_length.
    eapply List.filter_length_le.
  Qed.

  (* the recursive decomposition of the count *)
  Lemma ncount_cons :
    ∀ (k : nat) (ks : list nat) (s : St) (h : list Chal),
    ncount (k :: ks)%list s h
    = List.list_sum
        (List.map
           (fun c => ncount ks (step s (strat h) c) (h ++ [c])%list) C).
  Proof.
    intros k ks s h; unfold ncount; cbn [List.length cvectors].
    rewrite filter_flat_map, List.length_flat_map.
    eapply f_equal, List.map_ext; intro c.
    rewrite filter_map_comm, !List.length_map; reflexivity.
  Qed.

  (* -------- the soundness hypothesis, stated constructively -------- *)

  (* E is indexed by the challenge history as well as the statement.
     That is not decoration: the prover is a fixed deterministic
     strategy, so at history h the message it will send is strat h and
     the final message it will send is fin h.  Carrying h is what lets
     `sextract' below be a plain computable Fixpoint rather than an
     undecidable existential -- see the section after this one. *)
  Variable E : list nat -> St -> list Chal -> bool.

  (* leaves: if the extractor fails here, the final check fails *)
  Hypothesis Ebase :
    ∀ (s : St) (h : list Chal),
    E []%list s h = false -> base s (fin h) = false.

  (* nodes: k children at distinct challenges of C, all extractable,
     make the parent extractable.  This is (k1,...,kmu)-special
     soundness. *)
  Hypothesis Estep :
    ∀ (k : nat) (ks : list nat) (s : St) (h cs : list Chal),
    List.NoDup cs -> List.length cs = k -> List.incl cs C ->
    (∀ c, List.In c cs ->
       E ks (step s (strat h) c) (h ++ [c])%list = true) ->
    E (k :: ks)%list s h = true.

  (* the product bound *)
  Definition kerr (ks : list nat) : nat :=
    List.fold_right (fun k acc => ((q - k + 1) * acc)%nat) 1%nat ks.

  Lemma kerr_cons :
    ∀ (k : nat) (ks : list nat),
    kerr (k :: ks)%list = ((q - k + 1) * kerr ks)%nat.
  Proof. reflexivity. Qed.

  (* At most k-1 of the challenges can lead to an extractable child,
     or the parent would be extractable. *)
  Lemma few_good_children :
    ∀ (k : nat) (ks : list nat) (s : St) (h : list Chal),
    E (k :: ks)%list s h = false ->
    (List.length
       (List.filter
          (fun c => E ks (step s (strat h) c) (h ++ [c])%list) C)
     <= k - 1)%nat.
  Proof.
    intros k ks s h hE.
    set (Gd := List.filter
                 (fun c => E ks (step s (strat h) c) (h ++ [c])%list) C).
    destruct (Nat.le_gt_cases k (List.length Gd)) as [hge | hlt];
    [exfalso | lia].
    (* k good children: build them and contradict hE *)
    assert (hnd : List.NoDup (List.firstn k Gd))
      by (eapply NoDup_firstn, List.NoDup_filter; exact Cnd).
    assert (hlen : List.length (List.firstn k Gd) = k)
      by (rewrite List.length_firstn; lia).
    assert (hin : ∀ c, List.In c (List.firstn k Gd) -> List.In c Gd)
      by (intros c hc; eapply In_firstn; exact hc).
    assert (hincl : List.incl (List.firstn k Gd) C).
    {
      intros c hc; eapply hin in hc; unfold Gd in hc.
      eapply List.filter_In in hc; exact (proj1 hc).
    }
    assert (hall : ∀ c, List.In c (List.firstn k Gd) ->
                        E ks (step s (strat h) c) (h ++ [c])%list = true).
    {
      intros c hc; eapply hin in hc; unfold Gd in hc.
      eapply List.filter_In in hc; exact (proj2 hc).
    }
    rewrite (Estep k ks s h (List.firstn k Gd) hnd hlen hincl hall) in hE.
    discriminate.
  Qed.

  (*
    The counting theorem.  If the extractor fails at s, then the number
    of accepted challenge vectors falls short of the whole space by at
    least prod_i (q - k_i + 1).
  *)
  Theorem knowledge_error_count :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    E ks s h = false ->
    (ncount ks s h + kerr ks <= Nat.pow q (List.length ks))%nat.
  Proof.
    induction ks as [| k ks ih]; intros s h hks hE.
    +
      unfold ncount, kerr; cbn [cvectors List.length List.fold_right].
      cbn [List.filter runs].
      rewrite (Ebase s h hE); cbn; lia.
    +
      pose proof (List.Forall_inv hks) as (hk1 & hkq).
      pose proof (List.Forall_inv_tail hks) as hks'.
      rewrite ncount_cons, kerr_cons.
      set (g := fun c =>
                  if E ks (step s (strat h) c) (h ++ [c])%list
                  then 0%nat else kerr ks).
      (* pointwise: each child contributes at most q^{mu-1}, and the
         non-extractable ones contribute kerr ks less *)
      assert (hpt : ∀ c, List.In c C ->
        (ncount ks (step s (strat h) c) (h ++ [c])%list + g c
         <= Nat.pow q (List.length ks))%nat).
      {
        intros c hc; unfold g.
        destruct (E ks (step s (strat h) c) (h ++ [c])%list) eqn:hEc.
        + rewrite Nat.add_0_r; eapply ncount_le.
        + eapply ih; [exact hks' | exact hEc].
      }
      assert (hsum :
        (List.list_sum (List.map
           (fun c => ncount ks (step s (strat h) c) (h ++ [c])%list) C)
         + List.list_sum (List.map g C)
         <= q * Nat.pow q (List.length ks))%nat).
      {
        rewrite <-list_sum_map_add.
        eapply Nat.le_trans;
          [eapply (list_sum_map_le _ _ (fun _ => Nat.pow q (List.length ks)));
           exact hpt |].
        rewrite list_sum_map_const; lia.
      }
      (* and the g-sum is at least (q - k + 1) * kerr ks *)
      assert (hg : ((q - k + 1) * kerr ks <= List.list_sum (List.map g C))%nat).
      {
        unfold g; rewrite list_sum_map_ite.
        pose proof (few_good_children k ks s h hE) as hfew.
        pose proof (filter_split_length _
          (fun c => E ks (step s (strat h) c) (h ++ [c])%list) C)
          as hsplit.
        eapply Nat.mul_le_mono_r; lia.
      }
      cbn [List.length]; rewrite Nat.pow_succ_r'; lia.
  Qed.


  (* -------- kerr, computed -------- *)

  Lemma kerr_repeat :
    ∀ (k mu : nat),
    kerr (List.repeat k mu) = Nat.pow (q - k + 1) mu.
  Proof.
    intros k mu; induction mu as [| mu ih]; [reflexivity |].
    cbn [List.repeat].
    rewrite kerr_cons, ih, Nat.pow_succ_r'; reflexivity.
  Qed.

  (* -------- the bound as a probability -------- *)

  (*
    ConcreteSecurity.prob_of_unique_event_uniform is the m = 1 case of
    this; the counting for mu > 1 needs the general m.
  *)
  Lemma prob_of_bounded_event_uniform :
    ∀ (A : Type) (e : @event A) (l : list A) (hne : l <> []%list) (m : nat),
    (List.length (List.filter e l) <= m)%nat ->
    leq (prob_of_an_event e (uniform_with_replacement l hne))
        {| num := m;
           denum := BinPos.Pos.of_nat (List.length l) |} = true.
  Proof.
    intros A e l hne m hle.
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

  (*
    The knowledge error for mu rounds.  A prover the extractor cannot
    handle is accepted, over a uniformly drawn challenge *vector*, with
    probability at most

        (|C|^mu - prod_i (|C| - k_i + 1)) / |C|^mu
      = 1 - prod_i (|C| - k_i + 1)/|C|.
  *)
  Theorem multiround_knowledge_error :
    ∀ (ks : list nat) (s : St) (hne : cvectors (List.length ks) <> []%list),
    List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat) ks ->
    E ks s []%list = false ->
    leq (prob_of_an_event (runs ks s []%list)
          (uniform_with_replacement (cvectors (List.length ks)) hne))
        {| num := (Nat.pow q (List.length ks) - kerr ks)%nat;
           denum := BinPos.Pos.of_nat (Nat.pow q (List.length ks)) |}
        = true.
  Proof.
    intros ks s hne hks hE.
    pose proof (knowledge_error_count ks s []%list hks hE) as hc.
    unfold ncount in hc.
    rewrite <-(cvectors_length (List.length ks)).
    eapply prob_of_bounded_event_uniform.
    rewrite cvectors_length; lia.
  Qed.

  (* Sanity: mu = 1, k = 2 is exactly ConcreteSecurity's 1/|C|. *)
  Corollary knowledge_error_two_recovers_one_over_q :
    ∀ (s : St) (hne : cvectors (List.length [2]%list) <> []%list),
    (2 <= q)%nat ->
    E [2]%list s []%list = false ->
    leq (prob_of_an_event (runs [2]%list s []%list)
          (uniform_with_replacement (cvectors (List.length [2]%list)) hne))
        {| num := 1%nat; denum := BinPos.Pos.of_nat q |} = true.
  Proof.
    intros s hne hq hE.
    assert (hall : List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat)
                     [2]%list) by (constructor; [split; lia | constructor]).
    pose proof (multiround_knowledge_error [2]%list s hne hall hE) as h.
    cbn [List.length Nat.pow kerr List.fold_right] in h |- *.
    replace (q * 1 - (q - 2 + 1) * 1)%nat with 1%nat in h by lia.
    replace (q * 1)%nat with q in h by lia.
    exact h.
  Qed.

  (* The compression mechanism: ks = (3,...,3), so the bound is
     1 - ((|C| - 2)/|C|)^mu. *)
  Corollary compressed_knowledge_error :
    ∀ (mu : nat) (s : St)
      (hne : cvectors (List.length (List.repeat 3 mu)) <> []%list),
    (3 <= q)%nat ->
    E (List.repeat 3 mu) s []%list = false ->
    leq (prob_of_an_event (runs (List.repeat 3 mu) s []%list)
          (uniform_with_replacement
             (cvectors (List.length (List.repeat 3 mu))) hne))
        {| num := (Nat.pow q mu - Nat.pow (q - 2) mu)%nat;
           denum := BinPos.Pos.of_nat (Nat.pow q mu) |} = true.
  Proof.
    intros mu s hne hq hE.
    assert (hall : List.Forall (fun k => (1 <= k)%nat /\ (k <= q)%nat)
                     (List.repeat 3 mu)).
    {
      eapply List.Forall_forall; intros x hx.
      eapply List.repeat_spec in hx; subst x; lia.
    }
    pose proof (multiround_knowledge_error (List.repeat 3 mu) s hne hall hE)
      as h.
    (* rewrite the arithmetic only: List.length (List.repeat 3 mu) also
       occurs under `cvectors', where hne depends on it *)
    replace (Nat.pow q (List.length (List.repeat 3 mu)))
      with (Nat.pow q mu) in h
      by (rewrite List.repeat_length; reflexivity).
    replace (kerr (List.repeat 3 mu)) with (Nat.pow (q - 2) mu) in h
      by (rewrite kerr_repeat; replace (q - 3 + 1)%nat with (q - 2)%nat by lia;
          reflexivity).
    exact h.
  Qed.

  (* -------- the intended reading of E -------- *)

  (* The tree-based notion: an accepting, well-formed (k1,...,kmu)-tree
     exists at this statement. *)
  Definition extractable (ks : list nat) (s : St) : Prop :=
    ∃ t : @ttree Msg Chal Fin ks,
      wf_tree ks t /\ tree_accepting_at step base ks s t.

  Lemma build_children :
    ∀ (ks : list nat) (s : St) (a : Msg) (cs : list Chal),
    (∀ c, List.In c cs -> extractable ks (step s a c)) ->
    ∃ l : list (Chal * @ttree Msg Chal Fin ks),
      List.map fst l = cs
      /\ List.Forall (fun ct => wf_tree ks (snd ct)) l
      /\ List.Forall (fun ct => tree_accepting_at step base ks
                                 (step s a (fst ct)) (snd ct)) l.
  Proof.
    intros ks s a cs; induction cs as [| c cs ih]; intros hall.
    + exists []%list; split; [reflexivity | split; constructor].
    +
      destruct (hall c (or_introl eq_refl)) as (t & hwf & hacc).
      destruct (ih (fun c' hc' => hall c' (or_intror hc')))
        as (l & hm & hw & ha).
      exists ((c, t) :: l)%list.
      split; [| split].
      ++ rewrite <-hm; reflexivity.
      ++ constructor; [cbn [snd]; exact hwf | exact hw].
      ++ constructor; [cbn [fst snd]; exact hacc | exact ha].
  Qed.

  (* k extractable children at distinct challenges make the parent
     extractable -- (k1,...,kmu)-special soundness, in tree form. *)
  Lemma extractable_step :
    ∀ (k : nat) (ks : list nat) (s : St) (a : Msg) (cs : list Chal),
    List.NoDup cs -> List.length cs = k ->
    (∀ c, List.In c cs -> extractable ks (step s a c)) ->
    extractable (k :: ks)%list s.
  Proof.
    intros k ks s a cs hnd hlen hall.
    destruct (build_children ks s a cs hall) as (l & hm & hw & ha).
    (* rewriting happens in the hypotheses: `cbn' on the goal would
       unfold List.map to its fixpoint and lose the rewrite target *)
    exists (a, l); repeat split.
    + rewrite <-hm, List.length_map in hlen; exact hlen.
    + rewrite <-hm in hnd; exact hnd.
    + exact hw.
    + exact ha.
  Qed.

End KnowledgeError.

Section StrategyExtractor.

  (*
    The decision the counting needs, computed -- no axioms.

    `extractable' is an existential over *all* trees, so it searches
    over all of Msg (which message does the node carry?) and all of Fin
    (which final message is accepted?).  Those are the two unbounded
    searches, and they are what makes it undecidable for opaque types.

    But the counting never needs them.  The prover is a fixed
    deterministic strategy: at history h it will send strat h, and at a
    leaf it will send fin h.  Nothing has to be searched for -- the
    strategy hands both over.  What remains is "how many challenges of
    C lead to a good child", and C is a finite list.  So the extractor
    predicate is a plain Fixpoint:

      sextract []       s h = base s (fin h)
      sextract (k::ks') s h = k <=? |{c in C : sextract ks' (step s (strat h) c) (h++[c])}|

    This is why E carries the history.  sextract discharges Ebase and
    Estep by computation, and sextract_sound shows it implies the
    tree-based `extractable' of Rounds.v, so
    knowledge_error_not_extractable states the bound with the
    hypothesis one would write on paper -- `~ extractable' -- and is
    closed under the global context.

    The minimal extra assumption needed is therefore *none*.  If one
    insists on the unrelativised `extractable', the missing ingredients
    are exactly deciders for the two searches the strategy would
    otherwise supply: `exists z : Fin, base s z = true' at the leaf and
    `exists a : Msg, ...' at a node -- for instance finite enumerations
    of Fin and Msg.  EFromExtractable below packages that alternative.
  *)

  Context {St Msg Chal Fin : Type}.
  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.
  Variable C : list Chal.
  Hypothesis Cnd : List.NoDup C.
  Variable strat : list Chal -> Msg.
  Variable fin : list Chal -> Fin.

  Fixpoint sextract (ks : list nat) (s : St) (h : list Chal) : bool :=
    match ks with
    | []%list => base s (fin h)
    | (k :: ks')%list =>
        Nat.leb k
          (List.length
             (List.filter
                (fun c => sextract ks' (step s (strat h) c) (h ++ [c])%list)
                C))
    end.

  Lemma sextract_base :
    ∀ (s : St) (h : list Chal),
    sextract []%list s h = false -> base s (fin h) = false.
  Proof. intros s h hE; exact hE. Qed.

  Lemma sextract_step :
    ∀ (k : nat) (ks : list nat) (s : St) (h cs : list Chal),
    List.NoDup cs -> List.length cs = k -> List.incl cs C ->
    (∀ c, List.In c cs ->
       sextract ks (step s (strat h) c) (h ++ [c])%list = true) ->
    sextract (k :: ks)%list s h = true.
  Proof.
    intros k ks s h cs hnd hlen hincl hall.
    cbn [sextract]; eapply Nat.leb_le.
    rewrite <-hlen.
    eapply List.NoDup_incl_length; [exact hnd |].
    intros c hc; eapply List.filter_In; split;
    [eapply hincl; exact hc | eapply hall; exact hc].
  Qed.

  (* what the computable predicate certifies is the real thing *)
  Lemma sextract_sound :
    ∀ (ks : list nat) (s : St) (h : list Chal),
    sextract ks s h = true -> extractable step base ks s.
  Proof.
    induction ks as [| k ks ih]; intros s h hs; cbn [sextract] in hs.
    + exists (fin h); split; [exact I | exact hs].
    +
      eapply Nat.leb_le in hs.
      set (Gd := List.filter
                   (fun c => sextract ks (step s (strat h) c)
                               (h ++ [c])%list) C) in *.
      eapply (extractable_step step base k ks s (strat h)
                (List.firstn k Gd)).
      ++ eapply NoDup_firstn, List.NoDup_filter; exact Cnd.
      ++ rewrite List.length_firstn; lia.
      ++
        intros c hc.
        eapply In_firstn in hc; unfold Gd in hc.
        eapply List.filter_In in hc.
        eapply (ih (step s (strat h) c) (h ++ [c])%list); exact (proj2 hc).
  Qed.

  (*
    The bound, stated the way one would state it on paper, and
    axiom-free: a prover from whom no accepting (k1,...,kmu)-tree can
    be extracted is accepted with probability at most
    1 - prod_i (|C| - k_i + 1)/|C|.
  *)
  Theorem knowledge_error_not_extractable :
    ∀ (ks : list nat) (s : St)
      (hne : cvectors C (List.length ks) <> []%list),
    List.Forall
      (fun k => (1 <= k)%nat /\ (k <= List.length C)%nat) ks ->
    ~ extractable step base ks s ->
    leq (prob_of_an_event (runs step base strat fin ks s []%list)
          (uniform_with_replacement (cvectors C (List.length ks)) hne))
        {| num := (Nat.pow (List.length C) (List.length ks)
                   - kerr C ks)%nat;
           denum := BinPos.Pos.of_nat
                      (Nat.pow (List.length C) (List.length ks)) |}
        = true.
  Proof.
    intros ks s hne hks hnex.
    eapply (multiround_knowledge_error step base C Cnd strat fin
              sextract sextract_base sextract_step ks s hne hks).
    destruct (sextract ks s []%list) eqn:he; [exfalso | reflexivity].
    eapply hnex, sextract_sound; exact he.
  Qed.

  (* and for the compression mechanism, ks = (3,...,3) *)
  Corollary compressed_knowledge_error_not_extractable :
    ∀ (mu : nat) (s : St)
      (hne : cvectors C (List.length (List.repeat 3 mu)) <> []%list),
    (3 <= List.length C)%nat ->
    ~ extractable step base (List.repeat 3 mu) s ->
    leq (prob_of_an_event
          (runs step base strat fin (List.repeat 3 mu) s []%list)
          (uniform_with_replacement
             (cvectors C (List.length (List.repeat 3 mu))) hne))
        {| num := (Nat.pow (List.length C) mu
                   - Nat.pow (List.length C - 2) mu)%nat;
           denum := BinPos.Pos.of_nat (Nat.pow (List.length C) mu) |}
        = true.
  Proof.
    intros mu s hne hq hnex.
    eapply (compressed_knowledge_error step base C Cnd strat fin
              sextract sextract_base sextract_step mu s hne hq).
    destruct (sextract (List.repeat 3 mu) s []%list) eqn:he;
    [exfalso | reflexivity].
    eapply hnex, sextract_sound; exact he.
  Qed.

End StrategyExtractor.

Section EFromExtractable.

  (*
    The alternative, for the unrelativised `extractable': any decision
    procedure for it -- and for a protocol with finite message,
    challenge and final-message spaces there is one, the tree space for
    a fixed ks being finite -- also discharges the two hypotheses.
    StrategyExtractor above is strictly better, since it needs no such
    procedure; this is kept because it is what one reaches for first,
    and because it makes precise which searches the strategy was
    silently discharging.
  *)

  Context {St Msg Chal Fin : Type}.
  Variable step : St -> Msg -> Chal -> St.
  Variable base : St -> Fin -> bool.
  Variable strat : list Chal -> Msg.
  Variable fin : list Chal -> Fin.

  Variable dec :
    ∀ (ks : list nat) (s : St),
    {extractable step base ks s} + {~ extractable step base ks s}.

  Definition Edec (ks : list nat) (s : St) (h : list Chal) : bool :=
    if dec ks s then true else false.

  Lemma Edec_base :
    ∀ (s : St) (h : list Chal),
    Edec []%list s h = false -> base s (fin h) = false.
  Proof.
    intros s h hE; unfold Edec in hE.
    destruct (dec []%list s) as [hy | hn]; [discriminate |].
    destruct (base s (fin h)) eqn:hb; [| reflexivity].
    exfalso; eapply hn; exists (fin h); split; [exact I | exact hb].
  Qed.

  Lemma Edec_step :
    ∀ (k : nat) (ks : list nat) (s : St) (h cs : list Chal),
    List.NoDup cs -> List.length cs = k ->
    (∀ c, List.In c cs ->
       Edec ks (step s (strat h) c) (h ++ [c])%list = true) ->
    Edec (k :: ks)%list s h = true.
  Proof.
    intros k ks s h cs hnd hlen hall; unfold Edec.
    destruct (dec (k :: ks)%list s) as [hy | hn]; [reflexivity | exfalso].
    eapply hn.
    eapply (extractable_step step base k ks s (strat h) cs hnd hlen).
    intros c hc.
    pose proof (hall c hc) as hh; unfold Edec in hh.
    destruct (dec ks (step s (strat h) c)) as [hy' | hn'];
    [exact hy' | discriminate].
  Qed.

End EFromExtractable.

