From Stdlib Require Import Setoid
  setoid_ring.Field Lia Vector Utf8
  Psatz Bool Pnat BinNatDef
  BinPos Permutation FinFun.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Utility Require Import
  Util.
From ExtLib.Structures Require Import
  Monad.
From Crypto Require Import
  Sigma.
From Compiler Require Import
  LinearRelation Composition.

Import MonadNotation
  VectorNotations.

#[local] Open Scope monad_scope.

(*
  Transcript-level special honest-verifier zero-knowledge for the
  composed protocol of Composition.v.

  Why this file exists.  The older theorems

      linear_relation_special_honest_verifier_zkp   (LinearRelation.v)
      comp_special_honest_verifier_zkp              (Composition.v)
      compile_protocol_zkp                          (Dsl.v)

  and everything derived from them (comp_zk_advantage_zero,
  pivot_zk) equate the real and the simulated distribution only
  *after every transcript has been mapped to its accept bit*.  Both
  sides are then a list of (true, 1/N) of the same length, so the
  equality follows from completeness of the prover, completeness of
  the simulator, and equal sample-space size.  It does not say that
  the transcripts themselves are identically distributed: a
  "simulator" that always output one fixed accepting transcript
  would satisfy the same statement.  Those theorems are therefore
  strictly weaker than SHVZK.

  What is proved here.  For every node of the statement tree there
  is a bijection on prover randomness,

      comp_shift r w c : comp_rand r -> comp_rand r

  (inverse comp_unshift) that turns the honest prover into the
  simulator, pointwise:

      comp_prove r w s c = comp_simulate r (comp_shift r w c s) c.

  Because the shift permutes the randomness distribution, the two
  transcript distributions are permutations of one another
  (dist_equiv), which is perfect SHVZK on transcripts:

      comp_shvzk_transcript             (headline, whole tree)
      linear_relation_shvzk_transcript  (leaf corollary, stated on
                                         LinearRelation.v's own
                                         distributions)

  The new hypotheses are real.  The accept-bit theorems hold for any
  non-empty sample list lf.  Transcript-level equality needs lf to
  enumerate the field exactly once,

      List.NoDup lf   and   ∀ x : F, List.In x lf,

  because u ↦ u + c·x has to map the sample space onto itself.  No
  file in Examples/ instantiates lf: every use of the distributions
  in the repository (Dsl.v, ConcreteSecurity.v, Pivot.v,
  Examples/ConcreteBounds.v) is parametric in lf, so nothing existing
  is contradicted; an instantiation that wants this theorem has to
  supply a duplicate-free enumeration of its field.

  What is not proved here.  Nothing about the accept-bit theorems is
  changed or re-derived.  The advantage statement over transcript
  events, comp_zk_transcript_advantage_zero, is the counterpart of
  ConcreteSecurity.comp_zk_advantage_zero with event
  (comp_transcript r) in place of event bool; it holds with Leibniz
  equality on prob.  The DSL-level corollary lives in
  DslTranscriptZK.v.
*)

Section TranscriptZK.

  (* Underlying Field of Vector Space *)
  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}.

  (* Vector Element *)
  Context
    {G : Type}
    {gid : G}
    {ginv : G -> G}
    {gop : G -> G -> G}
    {gpow : G -> F -> G}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  #[local] Infix "^" := gpow.
  #[local] Infix "*" := mul.
  #[local] Infix "/" := div.
  #[local] Infix "+" := add.
  #[local] Infix "-" := sub.

  #[local] Notation "( a ; c ; r )" := (mk_sigma _ _ _ a c r).

  (* Section-closed constants of LinearRelation.v / Composition.v,
     applied to this section's group structure. *)
  #[local] Notation comp_witnessC :=
    (@comp_witness F G).
  #[local] Notation comp_randC :=
    (@comp_rand F G).
  #[local] Notation comp_rel_holdsC :=
    (@comp_rel_holds F G gid gop gpow).
  #[local] Notation comp_proveC :=
    (@comp_prove F add mul sub opp G gid gop gpow).
  #[local] Notation comp_simulateC :=
    (@comp_simulate F sub opp G gid gop gpow).
  #[local] Notation comp_rand_distributionC :=
    (@comp_rand_distribution F G).
  #[local] Notation comp_real_distributionC :=
    (@comp_real_distribution F add mul sub opp G gid gop gpow).
  #[local] Notation comp_simulator_distributionC :=
    (@comp_simulator_distribution F sub opp G gid gop gpow).
  #[local] Notation mat_evalC :=
    (@mat_eval F G gid gop gpow _ _).
  #[local] Notation real_proofC :=
    (@construct_linear_relation_real_proof F add mul G gid gop gpow _ _).
  #[local] Notation sim_proofC :=
    (@construct_linear_relation_simulator_proof F opp G gid gop gpow _ _).
  #[local] Notation linear_real_distributionC :=
    (@linear_relation_real_distribution F add mul G gid gop gpow _ _).
  #[local] Notation linear_simulator_distributionC :=
    (@linear_relation_simulator_distribution F opp G gid gop gpow _ _).

  Section Def.

    (* The randomness bijection.  At a leaf the simulator's response
       is the honest response u + c·x.  At an OR node the honest
       branch is shifted at its own sub-challenge c - e, and the
       stored challenge is re-read as the left child's: with a left
       witness the prover drew the *right* challenge e, so the
       simulator's stored (left) challenge is c - e. *)
    Fixpoint comp_shift (r : @comp_rel G) :
      comp_witnessC r -> F -> comp_randC r -> comp_randC r :=
      match r with
      | Leaf m n mat pub => fun xs c us =>
          zip_with (fun u x => u + c * x) us xs
      | CAnd rl rr => fun w c s =>
          (comp_shift rl (fst w) c (fst s),
           comp_shift rr (snd w) c (snd s))
      | COr rl rr => fun w c s =>
          match w with
          | inl wl =>
              (comp_shift rl wl (c - snd s) (fst (fst s)),
               snd (fst s),
               c - snd s)
          | inr wr =>
              (fst (fst s),
               comp_shift rr wr (c - snd s) (snd (fst s)),
               snd s)
          end
      end.

    (* Its inverse. *)
    Fixpoint comp_unshift (r : @comp_rel G) :
      comp_witnessC r -> F -> comp_randC r -> comp_randC r :=
      match r with
      | Leaf m n mat pub => fun xs c zs =>
          zip_with (fun z x => z - c * x) zs xs
      | CAnd rl rr => fun w c s =>
          (comp_unshift rl (fst w) c (fst s),
           comp_unshift rr (snd w) c (snd s))
      | COr rl rr => fun w c s =>
          match w with
          | inl wl =>
              (comp_unshift rl wl (snd s) (fst (fst s)),
               snd (fst s),
               c - snd s)
          | inr wr =>
              (fst (fst s),
               comp_unshift rr wr (c - snd s) (snd (fst s)),
               snd s)
          end
      end.

  End Def.

  Section Proofs.

    Context
      {Hvec : @vector_space F (@eq F) zero one add mul sub
        div opp inv G (@eq G) gid ginv gop gpow}.
    Add Field field : (@field_theory_for_stdlib_tactic F
      eq zero one opp add mul sub inv div vector_space_field).

    (* ---------- T0.1: honest transcript = simulated one ---------- *)

    Theorem comp_prove_is_simulate_shift :
      ∀ (r : @comp_rel G) (w : comp_witnessC r)
        (s : comp_randC r) (c : F),
      comp_rel_holdsC r w ->
      comp_proveC r w s c = comp_simulateC r (comp_shift r w c s) c.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros * ha; cbn in ha |- *.
        f_equal.
        rewrite <-ha.
        eapply Vector.eq_nth_iff.
        intros i ? <-.
        unfold mat_eval.
        rewrite nth_zip_with, !(Vector.nth_map _ _ i i eq_refl).
        rewrite row_eval_response.
        rewrite <-associative.
        rewrite <-smul_distributive_fadd.
        assert (hb : c + opp c = zero). field.
        rewrite hb, field_zero, right_identity.
        reflexivity.
      +
        intros * ha; cbn in ha |- *.
        destruct ha as (hal & har).
        rewrite <-(ihl _ _ _ hal), <-(ihr _ _ _ har).
        reflexivity.
      +
        intros * ha; cbn in ha |- *.
        destruct w as [wl | wr]; cbn.
        ++
          assert (hb : c - (c - snd s) = snd s). field.
          rewrite hb, <-(ihl _ _ _ ha).
          reflexivity.
        ++
          rewrite <-(ihr _ _ _ ha).
          reflexivity.
    Qed.

    (* ---------- T0.2: the shift is a bijection ---------- *)

    Lemma comp_unshift_shift :
      ∀ (r : @comp_rel G) (w : comp_witnessC r) (c : F)
        (s : comp_randC r),
      comp_unshift r w c (comp_shift r w c s) = s.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros *; cbn.
        eapply Vector.eq_nth_iff.
        intros i ? <-.
        rewrite !nth_zip_with.
        field.
      +
        intros *; cbn.
        destruct s as (sl & sr); cbn.
        rewrite ihl, ihr; reflexivity.
      +
        intros *; cbn.
        destruct s as ((sl & sr) & e).
        assert (ha : c - (c - e) = e). field.
        destruct w as [wl | wr]; cbn.
        ++
          rewrite ihl, ha; reflexivity.
        ++
          rewrite ihr; reflexivity.
    Qed.

    Lemma comp_shift_unshift :
      ∀ (r : @comp_rel G) (w : comp_witnessC r) (c : F)
        (s : comp_randC r),
      comp_shift r w c (comp_unshift r w c s) = s.
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros *; cbn.
        eapply Vector.eq_nth_iff.
        intros i ? <-.
        rewrite !nth_zip_with.
        field.
      +
        intros *; cbn.
        destruct s as (sl & sr); cbn.
        rewrite ihl, ihr; reflexivity.
      +
        intros *; cbn.
        destruct s as ((sl & sr) & e).
        assert (ha : c - (c - e) = e). field.
        destruct w as [wl | wr]; cbn.
        ++
          rewrite ha, ihl; reflexivity.
        ++
          rewrite ihr; reflexivity.
    Qed.

    (* ---------- T0.3: the randomness is enumerated once ---------- *)

    Lemma comp_rand_distribution_fst_full :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil),
      (∀ x : F, List.In x lf) ->
      ∀ s : comp_randC r,
      List.In s (List.map fst (comp_rand_distributionC lf Hlfn r)).
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros * ha s; cbn.
        eapply repeat_vector_fst_full.
        rewrite uniform_fst; exact ha.
      +
        intros * ha (sl & sr).
        change (comp_rand_distributionC lf Hlfn (CAnd rl rr)) with
          (Bind (comp_rand_distributionC lf Hlfn rl) (fun sl =>
           Bind (comp_rand_distributionC lf Hlfn rr) (fun sr =>
           Ret (sl, sr)))).
        rewrite bind_bind_ret_fst.
        eapply in_prod with (g := pair).
        eapply ihl; exact ha.
        eapply ihr; exact ha.
      +
        intros * ha ((sl & sr) & e).
        change (comp_rand_distributionC lf Hlfn (COr rl rr)) with
          (Bind (comp_rand_distributionC lf Hlfn rl) (fun sl =>
           Bind (comp_rand_distributionC lf Hlfn rr) (fun sr =>
           Bind (uniform_with_replacement lf Hlfn) (fun c₁ =>
           Ret (sl, sr, c₁))))).
        rewrite bind_fst.
        eapply List.in_flat_map.
        exists sl; split.
        eapply ihl; exact ha.
        rewrite bind_bind_ret_fst.
        eapply in_prod with (g := fun sr c₁ => (sl, sr, c₁)).
        eapply ihr; exact ha.
        rewrite uniform_fst; eapply ha.
    Qed.

    Lemma comp_rand_distribution_full :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil),
      (∀ x : F, List.In x lf) ->
      ∀ s : comp_randC r,
      ∃ p, List.In (s, p) (comp_rand_distributionC lf Hlfn r).
    Proof.
      intros * ha s.
      pose proof (comp_rand_distribution_fst_full r lf Hlfn ha s) as hb.
      eapply List.in_map_iff in hb.
      destruct hb as ((s' & p) & hb & hc).
      cbn in hb; subst s'.
      exists p; exact hc.
    Qed.

    Lemma comp_rand_distribution_nodup :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil),
      List.NoDup lf ->
      List.NoDup (List.map fst (comp_rand_distributionC lf Hlfn r)).
    Proof.
      induction r as [m n mat pub | rl ihl rr ihr | rl ihl rr ihr].
      +
        intros * ha; cbn.
        eapply repeat_vector_fst_nodup.
        rewrite uniform_fst; exact ha.
      +
        intros * ha.
        change (comp_rand_distributionC lf Hlfn (CAnd rl rr)) with
          (Bind (comp_rand_distributionC lf Hlfn rl) (fun sl =>
           Bind (comp_rand_distributionC lf Hlfn rr) (fun sr =>
           Ret (sl, sr)))).
        rewrite bind_bind_ret_fst.
        eapply nodup_prod with (g := pair).
        eapply ihl; exact ha.
        eapply ihr; exact ha.
        intros a b a' b' hb.
        inversion hb; split; reflexivity.
      +
        intros * ha.
        change (comp_rand_distributionC lf Hlfn (COr rl rr)) with
          (Bind (comp_rand_distributionC lf Hlfn rl) (fun sl =>
           Bind (comp_rand_distributionC lf Hlfn rr) (fun sr =>
           Bind (uniform_with_replacement lf Hlfn) (fun c₁ =>
           Ret (sl, sr, c₁))))).
        rewrite bind_fst.
        eapply nodup_flat_map.
        ++
          eapply ihl; exact ha.
        ++
          intros sl hb.
          rewrite bind_bind_ret_fst.
          eapply nodup_prod with (g := fun sr c₁ => (sl, sr, c₁)).
          eapply ihr; exact ha.
          rewrite uniform_fst; exact ha.
          intros a b a' b' hc.
          inversion hc; split; reflexivity.
        ++
          intros sl sl' t hb hc hd he.
          rewrite bind_bind_ret_fst in hd, he.
          eapply List.in_flat_map in hd, he.
          destruct hd as (sr & hd & hf).
          destruct he as (sr' & he & hg).
          eapply List.in_map_iff in hf, hg.
          destruct hf as (e & hf & hh).
          destruct hg as (e' & hg & hi).
          rewrite <-hg in hf.
          inversion hf; reflexivity.
    Qed.

    (* ---------- T0.4: the shift permutes the randomness ---------- *)

    Lemma comp_shift_preserves_rand :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil)
        (w : comp_witnessC r) (c : F),
      List.NoDup lf -> (∀ x : F, List.In x lf) ->
      Permutation
        (List.map (fun '(s, p) => (comp_shift r w c s, p))
          (comp_rand_distributionC lf Hlfn r))
        (comp_rand_distributionC lf Hlfn r).
    Proof.
      intros * ha hb.
      pose proof (comp_rand_distribution_nodup r lf Hlfn ha) as hc.
      eapply NoDup_Permutation.
      +
        eapply List.NoDup_map_inv with (f := fst).
        rewrite List.map_map.
        rewrite List.map_ext with
          (g := fun x => comp_shift r w c (fst x)).
        2: { intros (s, p); reflexivity. }
        rewrite <-List.map_map with (g := comp_shift r w c).
        eapply Injective_map_NoDup.
        intros s s' hd.
        eapply f_equal with (f := comp_unshift r w c) in hd.
        rewrite !comp_unshift_shift in hd.
        exact hd.
        exact hc.
      +
        eapply List.NoDup_map_inv with (f := fst).
        exact hc.
      +
        intros (t, p); split; intro hd.
        ++
          eapply List.in_map_iff in hd.
          destruct hd as ((s & q) & hd & he).
          inversion hd; subst; clear hd.
          destruct (comp_rand_distribution_full r lf Hlfn hb
            (comp_shift r w c s)) as (q & hf).
          rewrite (comp_rand_distribution_prob _ _ _ _ _ he).
          rewrite <-(comp_rand_distribution_prob _ _ _ _ _ hf).
          exact hf.
        ++
          destruct (comp_rand_distribution_full r lf Hlfn hb
            (comp_unshift r w c t)) as (q & he).
          eapply List.in_map_iff.
          exists (comp_unshift r w c t, q); split.
          rewrite comp_shift_unshift.
          rewrite (comp_rand_distribution_prob _ _ _ _ _ hd).
          rewrite (comp_rand_distribution_prob _ _ _ _ _ he).
          reflexivity.
          exact he.
    Qed.

    (* ---------- T0.6: transcript-level SHVZK (headline) ---------- *)

    (* The real and the simulated transcript distributions are equal
       as distributions on transcripts (permutations of one another),
       not merely after mapping transcripts to their accept bit. *)
    Theorem comp_shvzk_transcript :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil)
        (w : comp_witnessC r) (c : F),
      List.NoDup lf -> (∀ x : F, List.In x lf) ->
      comp_rel_holdsC r w ->
      dist_equiv (comp_real_distributionC lf Hlfn r w c)
        (comp_simulator_distributionC lf Hlfn r c).
    Proof.
      intros * ha hb hc.
      unfold dist_equiv, comp_real_distribution,
        comp_simulator_distribution.
      eapply bind_ret_perm with (σ := comp_shift r w c).
      +
        eapply comp_shift_preserves_rand.
        exact ha. exact hb.
      +
        intro s.
        eapply comp_prove_is_simulate_shift.
        exact hc.
    Qed.

    (* ---------- T0.7: the leaf, on LinearRelation.v's terms ------ *)

    Theorem linear_relation_shvzk_transcript :
      ∀ (m n : nat) (lf : list F) (Hlfn : lf <> List.nil)
        (mat : Vector.t (Vector.t G n) m) (pub : Vector.t G m)
        (xs : Vector.t F n) (c : F),
      List.NoDup lf -> (∀ x : F, List.In x lf) ->
      pub = mat_evalC mat xs ->
      dist_equiv
        (linear_real_distributionC lf Hlfn mat xs c)
        (linear_simulator_distributionC lf Hlfn mat pub c).
    Proof.
      intros * ha hb hc.
      unfold dist_equiv, linear_relation_real_distribution,
        linear_relation_simulator_distribution.
      eapply bind_ret_perm with
        (σ := comp_shift (Leaf m n mat pub) xs c).
      +
        eapply (comp_shift_preserves_rand (Leaf m n mat pub)).
        exact ha. exact hb.
      +
        intro us.
        pose proof (comp_prove_is_simulate_shift
          (Leaf m n mat pub) xs us c (eq_sym hc)) as hd.
        cbn in hd.
        injection hd as hd.
        unfold construct_linear_relation_real_proof,
          construct_linear_relation_simulator_proof; cbn.
        rewrite hd; reflexivity.
    Qed.

    (* ---------- Stretch: advantage over transcript events -------- *)

    (* Every distinguisher that looks at the whole transcript (not
       just at the accept bit) assigns the real and the simulated
       distribution exactly the same probability.  The equality is
       Leibniz equality on prob, not prob_equiv. *)
    Theorem comp_zk_transcript_advantage_zero :
      ∀ (r : @comp_rel G) (lf : list F) (Hlfn : lf <> List.nil)
        (w : comp_witnessC r) (c : F)
        (d : @event (@comp_transcript F G r)),
      List.NoDup lf -> (∀ x : F, List.In x lf) ->
      comp_rel_holdsC r w ->
      prob_of_an_event d (comp_real_distributionC lf Hlfn r w c) =
      prob_of_an_event d (comp_simulator_distributionC lf Hlfn r c).
    Proof.
      intros * ha hb hc.
      eapply prob_of_an_event_perm.
      eapply comp_shvzk_transcript.
      exact ha. exact hb. exact hc.
    Qed.

  End Proofs.
End TranscriptZK.

