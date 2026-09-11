From Stdlib Require Import Utf8 List Lia Arith.
From Algebra Require Import Hierarchy.
From Compiler Require Import
  LinearRelation Composition Dsl Lagrange Threshold.

Import ListNotations.

(*
  Bridging the two threshold constructions.

  This development contained two unconnected accounts of t-of-n
  thresholds:

  - Dsl.thresh_stmt encodes THRESH(t, l) inside the statement language,
    as the OR over every t-element subsequence of l of the AND of that
    subsequence.  It is correct (Dsl.thresh_stmt_denote) but its size is
    C(|l|, t) — exponential in the middle (see the sizes computed at the
    bottom of this file: 12870 branches for 8-of-16).

  - Threshold.v implements the Shamir challenge-sharing protocol, whose
    proof carries one transcript per party — n children, not C(n, t)
    branches — and proves thresh_complete and thresh_special_sound
    against its own relation, Threshold.thresh_holds.

  Nothing related the two: thresh_stmt was referenced only by its own
  denotation lemma, and Dsl.v's comment still called the Shamir encoding
  "the future optimization".  So the DSL could express a threshold but
  only compiled it to the exponential form, while the polynomial-size
  protocol that was already verified could not be reached from the front
  end.

  The bridge is thresh_stmt_iff_thresh_holds:

      stmt_denote wenv (thresh_stmt thr l)
        <->
      thresh_holds (fun i => stmt_denote wenv (nth i l)) thr |l|

  i.e. the DSL's combinatorial encoding and Threshold.v's index-set
  relation denote *exactly the same thing*.  Neither direction is
  immediate: → must recover the positions of a subsequence
  (subseq_indices), and ← must turn an index set back into a genuine
  subsequence of l, which is what select_at is for (filtering by
  position keeps the elements in order, which a list of indices does
  not).

  thresh_shamir_dsl_sound is the payoff: from two accepting Shamir
  threshold transcripts with different top challenges, plus a per-child
  extractor, the DSL-level threshold statement holds.  The prover pays
  n transcripts and the conclusion is still the C(n, t)-sized statement.
*)

Section Select.

  Context {A : Type}.

  (*
    Selection by *position*.  Given a predicate on indices, keep the
    elements whose position satisfies it.  Unlike a list of indices this
    is order-preserving by construction, which is what makes it a
    subsequence.
  *)
  Fixpoint select_at (f : nat -> bool) (k : nat) (l : list A) : list A :=
    match l with
    | []%list => []%list
    | (x :: xs)%list =>
        if f k then (x :: select_at f (S k) xs)%list
        else select_at f (S k) xs
    end.

  Lemma select_at_subseq :
    ∀ (l : list A) (f : nat -> bool) (k : nat),
    subseq (select_at f k l) l.
  Proof.
    induction l as [| x xs ihl]; intros f k; cbn.
    + constructor.
    + destruct (f k).
      ++ eapply sub_take; eapply ihl.
      ++ eapply sub_skip; eapply ihl.
  Qed.

  Lemma select_at_forall :
    ∀ (P : A -> Prop) (l : list A) (f : nat -> bool) (k : nat) (d : A),
    (∀ i, (i < List.length l)%nat -> f (k + i)%nat = true ->
       P (List.nth i l d)) ->
    List.Forall P (select_at f k l).
  Proof.
    induction l as [| x xs ihl]; intros f k d hp; cbn.
    + constructor.
    + destruct (f k) eqn:hfk.
      ++
        constructor.
        +++
          specialize (hp 0%nat).
          cbn in hp.
          rewrite PeanoNat.Nat.add_0_r in hp.
          eapply hp; [lia | exact hfk].
        +++
          eapply (ihl f (S k) d).
          intros i hi hfi.
          specialize (hp (S i)).
          cbn in hp.
          eapply hp; [lia |].
          rewrite <-PeanoNat.Nat.add_succ_comm; exact hfi.
      ++
        eapply (ihl f (S k) d).
        intros i hi hfi.
        specialize (hp (S i)).
        cbn in hp.
        eapply hp; [lia |].
        rewrite <-PeanoNat.Nat.add_succ_comm; exact hfi.
  Qed.

  Lemma select_at_length :
    ∀ (l : list A) (f : nat -> bool) (k : nat),
    List.length (select_at f k l)
    = List.length (List.filter f (List.seq k (List.length l))).
  Proof.
    induction l as [| x xs ihl]; intros f k; cbn.
    + reflexivity.
    + destruct (f k) eqn:hfk; cbn; rewrite ihl; reflexivity.
  Qed.

  Lemma subseq_trans :
    ∀ (l₁ l₂ l₃ : list A), subseq l₁ l₂ -> subseq l₂ l₃ -> subseq l₁ l₃.
  Proof.
    intros l₁ l₂ l₃ h12 h23.
    revert l₁ h12.
    induction h23 as [l | x a b hab ih | x a b hab ih]; intros l₁ h12.
    + inversion h12; subst; constructor.
    +
      inversion h12 as [| ? ? ? hc | ? ? ? hc]; subst.
      ++ constructor.
      ++ eapply sub_take; eapply ih; exact hc.
      ++ eapply sub_skip; eapply ih; exact hc.
    + eapply sub_skip; eapply ih; exact h12.
  Qed.

  Lemma subseq_firstn :
    ∀ (l : list A) (n : nat), subseq (List.firstn n l) l.
  Proof.
    induction l as [| x xs ih]; intros [| n']; cbn.
    + constructor.
    + constructor.
    + constructor.
    + eapply sub_take; eapply ih.
  Qed.

  Lemma forall_firstn :
    ∀ (P : A -> Prop) (l : list A) (n : nat),
    List.Forall P l -> List.Forall P (List.firstn n l).
  Proof.
    intros P l.
    induction l as [| x xs ih]; intros [| n'] hall; cbn.
    + constructor.
    + constructor.
    + constructor.
    +
      inversion hall as [| ? ? hpx hrest]; subst.
      constructor; [exact hpx | eapply ih; exact hrest].
  Qed.

End Select.

(* The positions of a subsequence: every subsequence of l₂ is the image
   of a duplicate-free list of in-range indices.  This is the direction
   that turns Dsl's subsequence-based threshold into Threshold.v's
   index-set relation. *)
Lemma subseq_indices :
  ∀ (A : Type) (l₁ l₂ : list A) (d : A),
  subseq l₁ l₂ ->
  ∃ idxs : list nat,
    List.NoDup idxs ∧
    List.length idxs = List.length l₁ ∧
    List.map (fun i => List.nth i l₂ d) idxs = l₁ ∧
    (∀ i, List.In i idxs -> (i < List.length l₂)%nat).
Proof.
  intros A l₁ l₂ d hsub.
  induction hsub as [l | x a b hab ih | x a b hab ih].
  +
    exists []%list.
    split; [constructor | split; [reflexivity | split; [reflexivity |]]].
    intros i hi; destruct hi.
  +
    destruct ih as (idxs & hnd & hlen & hmap & hbnd).
    exists (0 :: List.map S idxs)%list.
    split; [| split; [| split]].
    ++
      constructor.
      +++
        intro hf.
        eapply List.in_map_iff in hf.
        destruct hf as (y & hy & _); discriminate hy.
      +++
        eapply FinFun.Injective_map_NoDup; [| exact hnd].
        intros u v huv; injection huv; auto.
    ++
      cbn; rewrite List.length_map, hlen; reflexivity.
    ++
      cbn; f_equal.
      rewrite List.map_map; cbn; exact hmap.
    ++
      intros i hi.
      destruct hi as [hi | hi]; [subst; cbn; lia |].
      eapply List.in_map_iff in hi.
      destruct hi as (y & hy & hyin); subst.
      cbn; specialize (hbnd y hyin); lia.
  +
    destruct ih as (idxs & hnd & hlen & hmap & hbnd).
    exists (List.map S idxs).
    split; [| split; [| split]].
    ++
      eapply FinFun.Injective_map_NoDup; [| exact hnd].
      intros u v huv; injection huv; auto.
    ++
      rewrite List.length_map, hlen; reflexivity.
    ++
      rewrite List.map_map; cbn; exact hmap.
    ++
      intros i hi.
      eapply List.in_map_iff in hi.
      destruct hi as (y & hy & hyin); subst.
      cbn; specialize (hbnd y hyin); lia.
Qed.

Section Bridge.

  Context
    {F : Type} {add mul : F -> F -> F} {opp : F -> F}
    {G : Type} {gid : G} {gop : G -> G -> G} {gpow : G -> F -> G}.
  Variable genv : String.string -> G.
  Variable penv : String.string -> F.

  Definition memb (i : nat) (idxs : list nat) : bool :=
    List.existsb (Nat.eqb i) idxs.

  Lemma memb_true_iff : ∀ i idxs, memb i idxs = true <-> List.In i idxs.
  Proof.
    intros i idxs; unfold memb; split.
    + intro ha.
      eapply List.existsb_exists in ha.
      destruct ha as (j & hj & hij).
      eapply PeanoNat.Nat.eqb_eq in hij; subst; exact hj.
    + intro ha.
      eapply List.existsb_exists.
      exists i; split; [exact ha | eapply PeanoNat.Nat.eqb_refl].
  Qed.

  (* The default statement for out-of-range indices; SLeaf [] is the
     empty conjunction, which holds vacuously.  It is never reached for
     the in-range indices the theorems below quantify over. *)
  Definition dflt_stmt : @stmt F := SLeaf []%list.

  (*
    Threshold.v ⟹ Dsl.  An index set witnessing the threshold relation
    is turned into a genuine length-thr subsequence of l: select the
    positions in the index set (select_at keeps them in order), note
    that at least thr positions survive because the index set is
    duplicate-free and in range, then truncate to exactly thr.
  *)
  Theorem thresh_holds_to_thresh_stmt :
    ∀ (thr : nat) (l : list (@stmt F)) (wenv : String.string -> F),
    thresh_holds
      (fun i => @stmt_denote F add mul opp G gid gop gpow genv penv wenv
                  (List.nth i l dflt_stmt))
      thr (List.length l) ->
    @stmt_denote F add mul opp G gid gop gpow genv penv wenv
      (thresh_stmt thr l).
  Proof.
    intros thr l wenv (idxs & hnd & hthr & hall).
    set (f := fun i => memb i idxs).
    set (c := select_at f 0 l).
    assert (hincl : List.incl idxs
      (List.filter f (List.seq 0 (List.length l)))).
    {
      intros i hi.
      eapply List.filter_In; split.
      + eapply List.in_seq; split; [lia | cbn]; eapply (proj1 (hall i hi)).
      + unfold f; eapply memb_true_iff; exact hi.
    }
    assert (hfnd : List.NoDup (List.filter f (List.seq 0 (List.length l))))
      by (eapply List.NoDup_filter; eapply List.seq_NoDup).
    assert (hlen_idx : (List.length idxs <= List.length c)%nat).
    {
      unfold c; rewrite select_at_length.
      eapply List.NoDup_incl_length; [exact hnd | exact hincl].
    }
    assert (hcl : (List.length c <= List.length l)%nat).
    {
      unfold c; rewrite select_at_length.
      rewrite <-(List.length_seq (List.length l) 0) at 2.
      eapply List.NoDup_incl_length; [exact hfnd |].
      intros i hi; eapply (proj1 (List.filter_In _ _ _) hi).
    }
    eapply (proj2 (thresh_stmt_denote genv penv thr l wenv ltac:(lia))).
    exists (List.firstn thr c).
    split; [| split].
    +
      eapply subseq_trans; [eapply subseq_firstn | eapply select_at_subseq].
    +
      eapply List.firstn_length_le; lia.
    +
      eapply forall_firstn.
      unfold c.
      eapply (select_at_forall _ l f 0 dflt_stmt).
      intros i hi hfi.
      assert (hin : List.In i idxs) by (eapply memb_true_iff; exact hfi).
      exact (proj2 (hall i hin)).
  Qed.

  (* Dsl ⟹ Threshold.v, by reading the positions off the subsequence. *)
  Theorem thresh_stmt_to_thresh_holds :
    ∀ (thr : nat) (l : list (@stmt F)) (wenv : String.string -> F),
    (thr <= List.length l)%nat ->
    @stmt_denote F add mul opp G gid gop gpow genv penv wenv
      (thresh_stmt thr l) ->
    thresh_holds
      (fun i => @stmt_denote F add mul opp G gid gop gpow genv penv wenv
                  (List.nth i l dflt_stmt))
      thr (List.length l).
  Proof.
    intros thr l wenv hthr hd.
    eapply (proj1 (thresh_stmt_denote genv penv thr l wenv hthr)) in hd.
    destruct hd as (c & hsub & hlen & hall).
    destruct (subseq_indices _ c l dflt_stmt hsub)
      as (idxs & hnd & hilen & hmap & hbnd).
    unfold thresh_holds.
    exists idxs.
    split; [exact hnd | split].
    + rewrite hilen, hlen; lia.
    +
      intros i hi.
      split; [eapply hbnd; exact hi |].
      eapply (proj1 (List.Forall_forall _ c) hall).
      rewrite <-hmap.
      eapply (List.in_map (fun i0 : nat => List.nth i0 l dflt_stmt)); exact hi.
  Qed.

  (* The bridge: the two encodings denote the same relation. *)
  Theorem thresh_stmt_iff_thresh_holds :
    ∀ (thr : nat) (l : list (@stmt F)) (wenv : String.string -> F),
    (thr <= List.length l)%nat ->
    (@stmt_denote F add mul opp G gid gop gpow genv penv wenv
       (thresh_stmt thr l)
     <->
     thresh_holds
       (fun i => @stmt_denote F add mul opp G gid gop gpow genv penv wenv
                   (List.nth i l dflt_stmt))
       thr (List.length l)).
  Proof.
    intros thr l wenv hthr; split.
    + eapply thresh_stmt_to_thresh_holds; exact hthr.
    + eapply thresh_holds_to_thresh_stmt.
  Qed.

End Bridge.

Section Payoff.

  Context
    {F : Type} {zerof onef : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zerof onef opp add sub mul inv div}.
  Context
    {G : Type} {gid : G} {gop : G -> G -> G} {gpow : G -> F -> G}.
  Variable genv : String.string -> G.
  Variable penv : String.string -> F.

  (*
    The Shamir threshold protocol proves the DSL threshold statement.

    Two accepting transcripts of Threshold.thresh_verify at different
    top challenges, sharing per-child announcements, together with a
    per-child extractor (the child_special_sound obligation, here
    delivering a DSL denotation), yield stmt_denote of thresh_stmt.

    The point is the asymmetry: the prover and verifier handle n child
    transcripts, while the statement concluded is the one whose direct
    encoding has C(n, thr) branches.
  *)
  Theorem thresh_shamir_dsl_sound :
    ∀ (T : Type)
      (child_verify : nat -> F -> T -> bool)
      (child_same : nat -> T -> T -> Prop)
      (wenv : String.string -> F)
      (l : list (@stmt F)) (thr : nat)
      (xs : list F) (default : T) (c c' : F)
      (cs cs' : list F) (ts ts' : list T) (base base' : list (F * F)),
    List.NoDup xs ->
    (∀ (i : nat) (cc cc' : F) (t t' : T),
       cc <> cc' -> child_same i t t' ->
       child_verify i cc t = true -> child_verify i cc' t' = true ->
       @stmt_denote F add mul opp G gid gop gpow genv penv wenv
         (List.nth i l (@dflt_stmt F))) ->
    (thr <= List.length l)%nat ->
    c <> c' ->
    (∀ i, (i < List.length l)%nat ->
       child_same i (List.nth i ts default) (List.nth i ts' default)) ->
    @thresh_verify F zerof onef add mul sub inv Fdec T
      child_verify xs thr (List.length l) default c cs ts base = true ->
    @thresh_verify F zerof onef add mul sub inv Fdec T
      child_verify xs thr (List.length l) default c' cs' ts' base' = true ->
    @stmt_denote F add mul opp G gid gop gpow genv penv wenv
      (thresh_stmt thr l).
  Proof.
    intros T child_verify child_same wenv l thr xs default c c'
      cs cs' ts ts' base base' hxs hext hthr hcc hsame hv hv'.
    eapply (thresh_holds_to_thresh_stmt genv penv thr l wenv).
    exact (@thresh_special_sound F zerof onef add mul sub div opp inv Fdec
      Hfield T child_verify
      (fun i => @stmt_denote F add mul opp G gid gop gpow genv penv wenv
                  (List.nth i l (@dflt_stmt F)))
      child_same hext xs hxs thr (List.length l) default c c'
      cs cs' ts ts' base base' hthr hcc hsame hv hv').
  Qed.

End Payoff.

(*
  What the bridge buys, by computation: the number of OR branches in
  the direct DSL encoding of THRESH(t, n).  The Shamir protocol of
  Threshold.v carries n child transcripts instead.
*)
Example thresh_branches_3_of_5 :
  List.length (combs 3 (List.seq 0 5)) = 10%nat := eq_refl.
Example thresh_branches_5_of_10 :
  List.length (combs 5 (List.seq 0 10)) = 252%nat := eq_refl.
Example thresh_branches_8_of_16 :
  List.length (combs 8 (List.seq 0 16)) = 12870%nat := eq_refl.
