From Stdlib Require Import Utf8 List Bool String Lia Arith Permutation.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From GeneralisedSigma Require Import
  KnowledgeError Extractor.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package CompTyped Tree RuleSeq RuleRewind Knowledge
  Linear RuleLinear DslTyped Syntax.

Import ListNotations.

(*
  The calculus: protocols over Σ-expressions, the judgement, and
  adequacy.

      π ::= PSig e              a Σ-expression: three moves
          | PSeq e (t => π)     run e; continue with a protocol that
                                may depend on e's transcript t

  The continuation is a Rocq function (higher-order syntax).  A term
  has a shape (pshape), an arity list computed from its shape
  (parity: one 2 per coin), and a judgement

      pty Δ π R        "Γ ; Δ ⊢ π :: [R ; parity π]"

  where R is the proposition a rewinding extractor establishes.

  Proved (adequacy collects them):
  - pty_sound (T6.6): a derivable judgement's shape is sound at its
    arity list for R.  Induction on the derivation; the cases are
    Tree.pkg_proto_sound with Syntax.sty_adequate, and
    RuleRewind.pseq_sound.
  - pty_knowledge_error, pty_cost (T6.7): a prover for a false R is
    accepted on at most q^n − (q−1)^n of the q^n coin vectors, and
    an extractor's tree has 2^n leaves (n the number of coins).
  - prot_shvzk (T6.8): for every term, typed or not, and every valid
    witness, the honest transcript distribution equals the
    simulated one, at any coin vector.  Induction on the term; the
    step is pk_shvzk under Distr.bind_cont_perm.
  - prot_complete (T6.9): the honest run is accepted, also as a run
    of the shape (to_tr, accept_to_tr).
  - pty_sig_of_stmt, pty_two (T6.11): compiled DSL statements are
    terms, and so is a two-stage protocol.

  Supporting: uguard (a verdict guard on uniform shapes), peq
  (shapes equal up to pointwise-equal continuations) and peq_sound
  — erase (pshape (PSeq e k)) is RuleRewind.pseq of the two shapes
  only up to peq, because shapes contain functions.

  Restrictions:
  - arities are (2, …, 2): every stage is a three-move package.
    The compressed pivot (arity 3) is not a term; see PivotTyped.v.
  - a tail's witness may depend on the head's transcript, not on
    the head's randomness (RuleSeq.seq_shvzk allows the latter for
    two stages), and pvalid asks it to be valid at every transcript.
  - prot_complete is about the run for given randomness (prun); it
    is not derived from the distribution preal.
  - no operational semantics: this is a typed syntax with a
    denotation.
*)

(* ---------------- shapes up to pointwise equality ---------------- *)

Inductive peq : ∀ s : list dir, proto s -> proto s -> Prop :=
| peq_send (s : list dir) (A : Type) (k k' : A -> proto s) :
    (∀ a, peq s (k a) (k' a)) -> peq _ (Send A k) (Send A k')
| peq_coin (s : list dir) (C : Type) (cs : list C)
    (k k' : C -> proto s) :
    (∀ c, peq s (k c) (k' c)) -> peq _ (Coin C cs k) (Coin C cs k')
| peq_done (ok : bool) : peq _ (Done ok) (Done ok).

Lemma peq_sym :
  ∀ (s : list dir) (p p' : proto s), peq s p p' -> peq s p' p.
Proof.
  induction 1 as [s A k k' ha iha | s C cs k k' ha iha | ok];
  constructor; assumption.
Qed.

Lemma peq_dtree :
  ∀ (s : list dir) (p p' : proto s),
  peq s p p' ->
  ∀ (ks : list nat) (t : dtree p ks),
  dwf p ks t -> daccept p ks t ->
  ∃ t' : dtree p' ks, dwf p' ks t' ∧ daccept p' ks t'.
Proof.
  induction 1 as [s A k k' ha iha | s C cs k k' ha iha | ok];
  intros ks t hb hc.
  +
    cbn in t, hb, hc.
    destruct (iha (projT1 t) ks (projT2 t) hb hc) as (t' & hd & he).
    exists (existT _ (projT1 t) t'); split; assumption.
  +
    destruct ks as [|k₁ ks]; cbn in t, hb, hc.
    contradiction.
    destruct hb as (hb & hd & he).
    destruct (list_sig_map
      (fun c => dtree (k c) ks) (fun c => dtree (k' c) ks)
      (fun c x => dwf (k c) ks x ∧ daccept (k c) ks x)
      (fun c y => dwf (k' c) ks y ∧ daccept (k' c) ks y)
      (fun c x hf => iha c ks x (proj1 hf) (proj2 hf)) t
      (fun ct hf => conj (he ct hf) (hc ct hf))) as (l & hf & hg).
    exists l; cbn; split; [split; [| split] |].
    ++
      pose proof (f_equal (@List.length C) hf) as hl.
      rewrite !length_map in hl; exact (eq_trans hl hb).
    ++
      refine (eq_ind_r (fun m => NoDup m) hd _); exact hf.
    ++
      intros ct hh; exact (proj1 (hg ct hh)).
    ++
      intros ct hh; exact (proj2 (hg ct hh)).
  +
    exists t; split; assumption.
Qed.

Lemma peq_sound :
  ∀ (s : list dir) (p p' : proto s) (ks : list nat) (R : Prop),
  peq s p p' -> proto_sound p ks R -> proto_sound p' ks R.
Proof.
  intros * ha hb t' hc hd.
  destruct (peq_dtree s p' p (peq_sym s p p' ha) ks t' hc hd)
    as (t & he & hf).
  eapply (hb t he hf).
Qed.

(* ---------------- a verdict guard on uniform shapes ---------------- *)

Fixpoint uguard {C : Type} {s : list dir} (b : bool)
  (u : uproto C s) : uproto C s :=
  match u with
  | USend A k => USend A (fun a => uguard b (k a))
  | UCoin k => UCoin (fun c => uguard b (k c))
  | UDone ok => UDone (b && ok)
  end.

Lemma peq_guard :
  ∀ (C : Type) (cs : list C) (s : list dir) (b : bool)
    (u : uproto C s),
  peq s (erase cs (uguard b u)) (pguard b (erase cs u)).
Proof.
  induction u as [s A k ih | s k ih | ok]; cbn; constructor; assumption.
Qed.

Fixpoint guard_tr {C : Type} (cs : list C) {s : list dir} (b : bool)
  (u : uproto C s) :
  transcript (erase cs u) -> transcript (erase cs (uguard b u)) :=
  match u as u0 in uproto _ s0 return
    transcript (erase cs u0) -> transcript (erase cs (uguard b u0)) with
  | USend A k => fun t =>
      existT _ (projT1 t) (guard_tr cs b (k (projT1 t)) (projT2 t))
  | UCoin k => fun t =>
      existT _ (projT1 t) (guard_tr cs b (k (projT1 t)) (projT2 t))
  | UDone ok => fun t => t
  end.

Lemma accept_guard_tr :
  ∀ (C : Type) (cs : list C) (s : list dir) (b : bool)
    (u : uproto C s) (t : transcript (erase cs u)),
  accept (erase cs (uguard b u)) (guard_tr cs b u t) =
  b && accept (erase cs u) t.
Proof.
  induction u as [s A k ih | s k ih | ok]; intros t; cbn.
  +
    eapply ih.
  +
    eapply ih.
  +
    reflexivity.
Qed.

Section Calculus.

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

  (* Γ *)
  Context {n : nat} (privs : Vector.t string n).
  Context (genv : string -> G) (penv : string -> F).
  Context (Hpn : nodupb (Vector.to_list privs) = true).

  #[local] Notation sexp := (@sexp F).
  #[local] Notation spkgC :=
    (@spkg F zero one add mul sub div opp inv Fdec G gid ginv gop gpow
      Gdec Hvec lf Hlfn Hnd Hall n privs genv penv).
  #[local] Notation sdenC :=
    (@sden F add mul opp G gid gop gpow genv penv).
  #[local] Notation styC :=
    (@sty F add mul opp G gid gop gpow n privs genv penv).
  #[local] Notation brkC := (@brk_holds F G gpow genv).
  #[local] Notation q := (List.length lf).

  (* what extraction from a Σ-expression yields *)
  Definition sat (e : sexp) : Prop :=
    (∃ w, sdenC e w) ∨ brkC (sbrk e).

  #[local] Notation tr3 e :=
    (pk_ann (spkgC e) * F * pk_resp (spkgC e))%type.
  #[local] Notation ok3 e t :=
    (pk_verify (spkgC e) (fst (fst t)) (snd (fst t)) (snd t)).

  Inductive prot : list dir -> Type :=
  | PSig (e : sexp) : prot [P2V; V2P; P2V]
  | PSeq {s : list dir} (e : sexp) (k : tr3 e -> prot s) :
      prot (P2V :: V2P :: P2V :: s).

  (* the shape S *)
  Fixpoint pshape {s : list dir} (π : prot s) : uproto F s :=
    match π with
    | PSig e => upkg (spkgC e)
    | PSeq e k =>
        USend (pk_ann (spkgC e)) (fun a =>
        UCoin (fun c =>
        USend (pk_resp (spkgC e)) (fun z =>
        uguard (pk_verify (spkgC e) a c z) (pshape (k (a, c, z))))))
    end.

  (* the arity list ks: every coin is rewound twice *)
  Definition parity (s : list dir) : list nat := repeat 2 (coins s).

  Lemma parity_length : ∀ s : list dir, List.length (parity s) = coins s.
  Proof.
    intros s; eapply repeat_length.
  Qed.

  (* Γ ; Δ ⊢ π :: [R ; parity] *)
  Inductive pty : ∀ s : list dir, list string -> prot s -> Prop -> Prop :=
  | pty_sig (Δ : list string) (e : sexp) :
      styC Δ e -> pty _ Δ (PSig e) (sat e)
  | pty_seq (s : list dir) (Δ₁ Δ₂ : list string) (e : sexp)
      (k : tr3 e -> prot s) (R' : tr3 e -> Prop) :
      styC Δ₁ e -> (∀ t, pty s Δ₂ (k t) (R' t)) ->
      pty _ (Δ₁ ++ Δ₂) (PSeq e k)
        (sat e ∧ ∃ t : tr3 e, ok3 e t = true ∧ R' t).

  Lemma sig_sound :
    ∀ (Δ : list string) (e : sexp),
    styC Δ e -> proto_sound (pkg_proto lf (spkgC e)) [2] (sat e).
  Proof.
    intros * ha t hb hc.
    eapply (rl_sound _ _ _ _ (sty_adequate lf Hlfn Hnd Hall privs genv
      penv Hpn Δ e ha)).
    eapply (pkg_proto_sound lf (spkgC e) t hb hc).
  Qed.

  (* T6.6: adequacy, soundness half. *)
  Theorem pty_sound :
    ∀ (s : list dir) (Δ : list string) (π : prot s) (R : Prop),
    pty s Δ π R -> proto_sound (erase lf (pshape π)) (parity s) R.
  Proof.
    induction 1 as [Δ e ha | s Δ₁ Δ₂ e k R' ha hb ihb].
    +
      eapply sig_sound; exact ha.
    +
      eapply (peq_sound _
        (pseq (pkg_proto lf (spkgC e))
          (fun r => erase lf (pshape (k (pkg_run (spkgC e) lf r)))))).
      {
        cbn; constructor; intro a.
        constructor; intro c.
        constructor; intro z.
        eapply peq_sym, peq_guard.
      }
      change (parity (P2V :: V2P :: P2V :: s)) with ([2] ++ parity s).
      intros t hc hd.
      destruct (pseq_sound _ _ (pkg_proto lf (spkgC e))
        (fun r => erase lf (pshape (k (pkg_run (spkgC e) lf r))))
        [2] (parity s) (sat e)
        (fun r => R' (pkg_run (spkgC e) lf r))
        eq_refl ltac:(repeat constructor)
        ltac:(eapply Forall_forall; intros j hj;
              eapply repeat_spec in hj; subst j; lia)
        (sig_sound Δ₁ e ha)
        (fun r _ => ihb (pkg_run (spkgC e) lf r)) t hc hd)
        as (he & r & hf & hg).
      split; [exact he |].
      destruct r as (a & c & z & []).
      exists (a, c, z); split; [exact hf | exact hg].
  Qed.

  (* ---------------- T6.7: knowledge error and cost ---------------- *)

  Lemma parity_kerr :
    ∀ s : list dir, 2 <= q ->
    kerr lf (parity s) = Nat.pow (q - 1) (coins s).
  Proof.
    intros s ha; unfold parity.
    rewrite kerr_repeat.
    replace (q - 2 + 1) with (q - 1) by lia.
    reflexivity.
  Qed.

  Theorem pty_knowledge_error :
    ∀ (s : list dir) (Δ : list string) (π : prot s) (R : Prop)
      (hne : cvectors lf (List.length (parity s)) <> []),
    2 <= q -> pty s Δ π R -> ¬ R ->
    ∀ σ : strategy (pshape π),
    leq (prob_of_an_event (run (pshape π) σ)
          (uniform_with_replacement
            (cvectors lf (List.length (parity s))) hne))
        {| num := Nat.pow q (List.length (parity s)) -
                  Nat.pow (q - 1) (coins s);
           denum := BinPos.Pos.of_nat
             (Nat.pow q (List.length (parity s))) |} = true.
  Proof.
    intros * ha hb hc σ.
    rewrite <-(parity_kerr s ha).
    eapply (proto_knowledge_error lf s (pshape π) (parity s) R hne Hnd
      (parity_length s)).
    +
      eapply Forall_forall; intros j hj.
      eapply repeat_spec in hj; subst j; lia.
    +
      eapply pty_sound; exact hb.
    +
      exact hc.
  Qed.

  Theorem pty_cost :
    ∀ (s : list dir) (π : prot s)
      (t : dtree (erase lf (pshape π)) (parity s)),
    dwf _ (parity s) t -> dleaves _ (parity s) t = Nat.pow 2 (coins s).
  Proof.
    intros * ha.
    rewrite (dleaves_eq_K s _ (parity s) t (parity_length s) ha).
    unfold parity.
    induction (coins s) as [|m ih]; cbn [repeat Kprod Nat.pow];
    [reflexivity | rewrite ih; reflexivity].
  Qed.

  (* ---------------- T6.8: simulation ---------------- *)

  (* transcripts, by recursion on the term *)
  Fixpoint ptrans {s : list dir} (π : prot s) : Type :=
    match π with
    | PSig e => tr3 e
    | PSeq e k => {t : tr3 e & ptrans (k t)}
    end.

  (* a witness for every stage, the later ones chosen from the
     transcript so far *)
  Fixpoint pwit {s : list dir} (π : prot s) : Type :=
    match π with
    | PSig e => pk_wit (spkgC e)
    | PSeq e k => (pk_wit (spkgC e) * (∀ t, pwit (k t)))%type
    end.

  Fixpoint pvalid {s : list dir} (π : prot s) : pwit π -> Prop :=
    match π as π0 return pwit π0 -> Prop with
    | PSig e => fun w => pk_rel (spkgC e) w
    | PSeq e k => fun w =>
        pk_rel (spkgC e) (fst w) ∧ ∀ t, pvalid (k t) (snd w t)
    end.

  (* the honest run, as a distribution; coins are read from cs *)
  Fixpoint preal {s : list dir} (π : prot s) :
    pwit π -> list F -> dist (ptrans π) :=
    match π as π0 return pwit π0 -> list F -> dist (ptrans π0) with
    | PSig e => fun w cs =>
        Bind (pk_rdist (spkgC e)) (fun r =>
          Ret (pk_commit (spkgC e) w r, hd zero cs,
               pk_respond (spkgC e) w r (hd zero cs)))
    | PSeq e k => fun w cs =>
        Bind (pk_rdist (spkgC e)) (fun r =>
          Bind (preal (k (pk_commit (spkgC e) (fst w) r, hd zero cs,
                  pk_respond (spkgC e) (fst w) r (hd zero cs)))
                 (snd w _) (tl cs))
            (fun u => Ret (existT (fun t => ptrans (k t))
              (pk_commit (spkgC e) (fst w) r, hd zero cs,
               pk_respond (spkgC e) (fst w) r (hd zero cs)) u)))
    end.

  (* the simulated run: no witness *)
  Fixpoint psim {s : list dir} (π : prot s) :
    list F -> dist (ptrans π) :=
    match π as π0 return list F -> dist (ptrans π0) with
    | PSig e => fun cs =>
        Bind (pk_rdist (spkgC e)) (fun r =>
          Ret (fst (pk_sim (spkgC e) r (hd zero cs)), hd zero cs,
               snd (pk_sim (spkgC e) r (hd zero cs))))
    | PSeq e k => fun cs =>
        Bind (pk_rdist (spkgC e)) (fun r =>
          Bind (psim (k (fst (pk_sim (spkgC e) r (hd zero cs)),
                  hd zero cs,
                  snd (pk_sim (spkgC e) r (hd zero cs)))) (tl cs))
            (fun u => Ret (existT (fun t => ptrans (k t))
              (fst (pk_sim (spkgC e) r (hd zero cs)), hd zero cs,
               snd (pk_sim (spkgC e) r (hd zero cs))) u)))
    end.

  Theorem prot_shvzk :
    ∀ (s : list dir) (π : prot s) (w : pwit π) (cs : list F),
    pvalid π w -> dist_equiv (preal π w cs) (psim π cs).
  Proof.
    unfold dist_equiv.
    induction π as [e | s e k ih]; intros w cs ha.
    +
      cbn in ha |- *.
      eapply (bind_cont_perm (pk_rdist (spkgC e)) (pk_rdist (spkgC e))
        (fun r => (pk_commit (spkgC e) w r,
                   pk_respond (spkgC e) w r (hd zero cs)))
        (fun r => pk_sim (spkgC e) r (hd zero cs))
        (fun y => Ret (fst y, hd zero cs, snd y))).
      eapply pk_shvzk; exact ha.
    +
      cbn in ha; destruct ha as (ha & hb).
      cbn [preal psim].
      eapply Permutation_trans.
      {
        eapply bind_perm_r.
        intros r p hc.
        eapply bind_perm_l.
        eapply ih, hb.
      }
      eapply (bind_cont_perm (pk_rdist (spkgC e)) (pk_rdist (spkgC e))
        (fun r => (pk_commit (spkgC e) (fst w) r,
                   pk_respond (spkgC e) (fst w) r (hd zero cs)))
        (fun r => pk_sim (spkgC e) r (hd zero cs))
        (fun y => Bind (psim (k (fst y, hd zero cs, snd y)) (tl cs))
          (fun u => Ret (existT (fun t => ptrans (k t))
            (fst y, hd zero cs, snd y) u)))).
      eapply pk_shvzk; exact ha.
  Qed.

  (* ---------------- T6.9: completeness ---------------- *)

  Fixpoint prand {s : list dir} (π : prot s) : Type :=
    match π with
    | PSig e => pk_rand (spkgC e)
    | PSeq e k => (pk_rand (spkgC e) * (∀ t, prand (k t)))%type
    end.

  (* the honest run for given randomness *)
  Fixpoint prun {s : list dir} (π : prot s) :
    pwit π -> prand π -> list F -> ptrans π :=
    match π as π0 return pwit π0 -> prand π0 -> list F -> ptrans π0 with
    | PSig e => fun w r cs =>
        (pk_commit (spkgC e) w r, hd zero cs,
         pk_respond (spkgC e) w r (hd zero cs))
    | PSeq e k => fun w r cs =>
        existT (fun t => ptrans (k t))
          (pk_commit (spkgC e) (fst w) (fst r), hd zero cs,
           pk_respond (spkgC e) (fst w) (fst r) (hd zero cs))
          (prun (k _) (snd w _) (snd r _) (tl cs))
    end.

  Fixpoint paccept {s : list dir} (π : prot s) : ptrans π -> bool :=
    match π as π0 return ptrans π0 -> bool with
    | PSig e => fun t => ok3 e t
    | PSeq e k => fun u =>
        ok3 e (projT1 u) && paccept (k (projT1 u)) (projT2 u)
    end.

  Theorem prot_complete :
    ∀ (s : list dir) (π : prot s) (w : pwit π) (r : prand π)
      (cs : list F),
    pvalid π w -> paccept π (prun π w r cs) = true.
  Proof.
    induction π as [e | s e k ih]; intros w r cs ha.
    +
      cbn in ha |- *.
      eapply pk_complete; exact ha.
    +
      cbn in ha; destruct ha as (ha & hb).
      cbn.
      eapply andb_true_iff; split.
      eapply pk_complete; exact ha.
      eapply ih, hb.
  Qed.

  (* a transcript of the term is a run of its shape *)
  Fixpoint to_tr {s : list dir} (π : prot s) :
    ptrans π -> transcript (erase lf (pshape π)) :=
    match π as π0 in prot s0 return
      ptrans π0 -> transcript (erase lf (pshape π0)) with
    | PSig e => fun t =>
        existT _ (fst (fst t)) (existT _ (snd (fst t))
          (existT _ (snd t) tt))
    | PSeq e k => fun u =>
        match u with
        | existT _ t v =>
            match t as t0 return
              ptrans (k t0) ->
              transcript (erase lf (pshape (PSeq e k))) with
            | (a, c, z) => fun v =>
                existT _ a (existT _ c (existT _ z
                  (guard_tr lf (pk_verify (spkgC e) a c z)
                    (pshape (k (a, c, z))) (to_tr (k (a, c, z)) v))))
            end v
        end
    end.

  Lemma accept_to_tr :
    ∀ (s : list dir) (π : prot s) (u : ptrans π),
    accept (erase lf (pshape π)) (to_tr π u) = paccept π u.
  Proof.
    induction π as [e | s e k ih]; intros u.
    +
      destruct u as ((a & c) & z); reflexivity.
    +
      destruct u as (((a & c) & z) & v).
      cbn.
      rewrite accept_guard_tr, ih; reflexivity.
  Qed.

  Corollary prot_complete_shape :
    ∀ (s : list dir) (π : prot s) (w : pwit π) (r : prand π)
      (cs : list F),
    pvalid π w ->
    accept (erase lf (pshape π)) (to_tr π (prun π w r cs)) = true.
  Proof.
    intros * ha.
    rewrite accept_to_tr; eapply prot_complete; exact ha.
  Qed.

  (* ---------------- T6.10: adequacy ---------------- *)

  Theorem adequacy :
    ∀ (s : list dir) (Δ : list string) (π : prot s) (R : Prop),
    pty s Δ π R ->
    (* complete *)
    (∀ (w : pwit π) (r : prand π) (cs : list F), pvalid π w ->
      accept (erase lf (pshape π)) (to_tr π (prun π w r cs)) = true) ∧
    (* sound at the arities of the term *)
    proto_sound (erase lf (pshape π)) (parity s) R ∧
    (* zero-knowledge: the simulator is indistinguishable *)
    (∀ (w : pwit π) (cs : list F), pvalid π w ->
      dist_equiv (preal π w cs) (psim π cs)) ∧
    (* knowledge error from the arities *)
    (∀ (hne : cvectors lf (List.length (parity s)) <> []),
      2 <= q -> ¬ R ->
      ∀ σ : strategy (pshape π),
      leq (prob_of_an_event (run (pshape π) σ)
            (uniform_with_replacement
              (cvectors lf (List.length (parity s))) hne))
          {| num := Nat.pow q (List.length (parity s)) -
                    Nat.pow (q - 1) (coins s);
             denum := BinPos.Pos.of_nat
               (Nat.pow q (List.length (parity s))) |} = true) ∧
    (* extractor cost from the arities *)
    (∀ t : dtree (erase lf (pshape π)) (parity s),
      dwf _ (parity s) t ->
      dleaves _ (parity s) t = Nat.pow 2 (coins s)).
  Proof.
    intros * ha.
    split; [| split; [| split; [| split]]].
    +
      intros; eapply prot_complete_shape; assumption.
    +
      eapply pty_sound; exact ha.
    +
      intros; eapply prot_shvzk; assumption.
    +
      intros hne hb hc σ.
      eapply (pty_knowledge_error s Δ π R hne hb ha hc σ).
    +
      eapply pty_cost.
  Qed.

  (* ---------------- T6.11: terms ---------------- *)

  (* a statement the compiler accepts is a term *)
  Theorem pty_sig_of_stmt :
    ∀ st : @stmt F,
    wf_stmt privs st = true -> disj_inv st = true ->
    pty _ (stmt_vars st) (PSig (of_stmt st)) (sat (of_stmt st)).
  Proof.
    intros st ha hb.
    eapply pty_sig, of_stmt_sty; assumption.
  Qed.

  (* two stages *)
  Theorem pty_two :
    ∀ (Δ₁ Δ₂ : list string) (e e' : sexp),
    styC Δ₁ e -> styC Δ₂ e' ->
    pty _ (Δ₁ ++ Δ₂) (PSeq e (fun _ => PSig e'))
      (sat e ∧ ∃ t : tr3 e, ok3 e t = true ∧ sat e').
  Proof.
    intros * ha hb.
    eapply (pty_seq _ Δ₁ Δ₂ e (fun _ => PSig e') (fun _ => sat e') ha).
    intros t; eapply pty_sig; exact hb.
  Qed.

End Calculus.
