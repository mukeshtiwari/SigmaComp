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
          | PPrim M             a primitive multi-round protocol
          | PFin A chk          a last message with a decidable check
          | PCoin k (c => π)    a coin of arity k
          | PRed k ρ (a c => π) a reduction stage: a message of the
                                stage ρ, a coin of arity k, the rest

  The continuation is a Rocq function (higher-order syntax).  A
  primitive M : mpkg s ks is a multi-round package: a shape with
  its prover, simulator and the proofs that it is sound at ks,
  complete and zero-knowledge — the multi-round analogue of
  Package.sigma_pkg.  It is how protocols that are not built from
  three-move stages enter (the compressed pivot, PivotTerm.v).

  A term is indexed by its directions s and its arity list ks.
  The judgement is

      pty Δ π R        "Γ ; Δ ⊢ π :: [R ; ks]"

  where R is the proposition a rewinding extractor establishes.
  The rules pty_coin and pty_red take, as a premise, the special
  soundness of the stage as a reduction: k answers for the rest at
  pairwise distinct coins give R.  pty_sub weakens R.  With them a
  protocol whose rounds have different arities is typed round by
  round (PivotDerived.v: the compressed pivot, 2 :: 2 :: 3 … 3).

  Proved (adequacy collects them):
  - pty_sound (T6.6): a derivable judgement's shape is sound at its
    arity list for R.  Induction on the derivation; the cases are
    Tree.pkg_proto_sound with Syntax.sty_adequate,
    RuleRewind.pseq_sound, and the primitive's own proof.
  - pty_knowledge_error, pty_cost (T6.7): a prover for a false R is
    accepted on at most q^n − ∏(q − kᵢ + 1) of the q^n coin vectors,
    and an extractor's tree has ∏ kᵢ leaves.  kerr_two and
    Kprod_two give (q−1)^n and 2^n when every arity is 2.
  - zero-knowledge is a judgement of its own, zk π V: one
    simulator, given the coins only, reproduces the honest
    transcript distribution of every witness in V.  It is not a
    consequence of typing: PFin and a fold round built with PRed are
    proofs of knowledge and reveal their witness.  Its rules:
    zk_sig, zk_seq, zk_prim, zk_coin, zk_sub, and the mask rule
    zk_hide — a reduction stage is zero-knowledge, whatever follows,
    when the value it hands on is distributed independently of the
    witness and determines the message and the rest of the run.
    prot_shvzk (T6.8, T7.10): a term built from PSig, PSeq and PPrim
    only is zero-knowledge on every valid witness; a later stage's
    witness may depend on the earlier stage's randomness.
  - preal_accepts (T6.9): every transcript in the support of the
    honest run is accepted — also as a run of the shape
    (preal_accepts_shape, via to_tr and accept_to_tr).
  - preal_ne, honest_run_accepted: when every stage has some
    randomness (plive) the honest run has a transcript, and it is
    accepted; so completeness is not vacuous.
  - pty_sig_of_stmt, pty_two (T6.11): compiled DSL statements are
    terms, and so is a two-stage protocol.

  Supporting: uguard (a verdict guard on uniform shapes), peq
  (shapes equal up to pointwise-equal continuations) and peq_sound
  — erase (pshape (PSeq e k)) is RuleRewind.pseq of the two shapes
  only up to peq, because shapes contain functions.

  Restrictions:
  - adequacy has no zero-knowledge conjunct; see zk above.
  - the premises of pty_coin, pty_red and pty_sub are proofs, not
    syntactic checks.
  - zk is Type-valued (it carries the simulator) and stated for
    fixed coins: perfect, special, honest-verifier.
  - PPrim is a leaf: nothing is sequenced after a primitive.
  - pty_seq, pty_coin and pty_red ask, as a side condition, that the tail's arity list
    has one positive entry per coin (warity); a continuation's
    domain may be empty, so this cannot be read off a tail.
  - honest_run_accepted needs plive: Σ-stages always have
    randomness, but a primitive's or a reduction stage's
    distribution must be shown non-empty by its user.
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

Lemma bind_in :
  ∀ (A B : Type) (d : dist A) (f : A -> dist B) (b : B) (p : prob),
  In (b, p) (Bind d f) ->
  ∃ (a : A) (pa pb : prob), In (a, pa) d ∧ In (b, pb) (f a).
Proof.
  induction d as [|(a, pa) d ih]; intros f b p ha; cbn in ha.
  +
    contradiction.
  +
    eapply in_app_or in ha; destruct ha as [ha | ha].
    ++
      eapply in_map_iff in ha; destruct ha as ((b' & pb) & hb & hc).
      inversion hb; subst.
      exists a, pa, pb; split; [left; reflexivity | exact hc].
    ++
      destruct (ih f b p ha) as (a' & pa' & pb & hb & hc).
      exists a', pa', pb; split; [right; exact hb | exact hc].
Qed.

Definition warity (s : list dir) (ks : list nat) : Prop :=
  List.length ks = coins s ∧ Forall (fun k => 1 <= k) ks.

(* the prover's side of one reduction stage: a message computed
   from the witness and fresh randomness *)
Record rstage : Type := {
  rs_msg : Type;
  rs_wit : Type;
  rs_rand : Type;
  rs_rdist : dist rs_rand;
  rs_commit : rs_wit -> rs_rand -> rs_msg;
  rs_rel : rs_wit -> Prop
}.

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
    (@sty F zero add mul opp Fdec G gid gop gpow lf n privs genv penv).
  #[local] Notation brkC := (@brk_holds F G gpow genv).
  #[local] Notation q := (List.length lf).

  (* what extraction from a Σ-expression yields *)
  Definition sat (e : sexp) : Prop :=
    (∃ w, sdenC e w) ∨ brkC (sbrk e).

  #[local] Notation tr3 e :=
    (pk_ann (spkgC e) * F * pk_resp (spkgC e))%type.
  #[local] Notation ok3 e t :=
    (pk_verify (spkgC e) (fst (fst t)) (snd (fst t)) (snd t)).
  (* the honest and the simulated three-move transcript *)
  #[local] Notation rtr e w r c :=
    (pk_commit (spkgC e) w r, c, pk_respond (spkgC e) w r c).
  #[local] Notation str e r c :=
    (fst (pk_sim (spkgC e) r c), c, snd (pk_sim (spkgC e) r c)).

  (* A multi-round package: a primitive protocol with its theorems. *)
  Record mpkg (s : list dir) (ks : list nat) : Type := {
    mp_shape : uproto F s;
    mp_R : Prop;
    mp_wit : Type;
    mp_rel : mp_wit -> Prop;
    mp_rand : Type;
    mp_rdist : dist mp_rand;
    (* the coins are read from the list *)
    mp_real : mp_wit -> mp_rand -> list F ->
      transcript (erase lf mp_shape);
    mp_sim : mp_rand -> list F -> transcript (erase lf mp_shape);

    mp_arity : warity s ks;
    mp_sound : proto_sound (erase lf mp_shape) ks mp_R;
    mp_complete : ∀ (w : mp_wit) (r : mp_rand) (cs : list F),
      mp_rel w -> accept (erase lf mp_shape) (mp_real w r cs) = true;
    mp_shvzk : ∀ (w : mp_wit) (cs : list F),
      mp_rel w ->
      dist_equiv
        (Bind mp_rdist (fun r => Ret (mp_real w r cs)))
        (Bind mp_rdist (fun r => Ret (mp_sim r cs)))
  }.

  Arguments mp_shape {s ks} _.
  Arguments mp_R {s ks} _.
  Arguments mp_wit {s ks} _.
  Arguments mp_rel {s ks} _ _.
  Arguments mp_rand {s ks} _.
  Arguments mp_rdist {s ks} _.
  Arguments mp_real {s ks} _ _ _ _.
  Arguments mp_sim {s ks} _ _ _.
  Arguments mp_arity {s ks} _.
  Arguments mp_sound {s ks} _.
  Arguments mp_complete {s ks} _ _ _ _ _.
  Arguments mp_shvzk {s ks} _ _ _ _.

  Inductive prot : list dir -> list nat -> Type :=
  | PSig (e : sexp) : prot [P2V; V2P; P2V] [2]
  | PSeq {s : list dir} {ks : list nat} (e : sexp)
      (k : tr3 e -> prot s ks) :
      prot (P2V :: V2P :: P2V :: s) (2 :: ks)
  | PPrim {s : list dir} {ks : list nat} (M : mpkg s ks) : prot s ks
  (* a last message with a decidable check *)
  | PFin (A : Type) (chk : A -> bool) : prot [P2V] []
  (* a coin of arity k; the rest depends on it *)
  | PCoin {s : list dir} {ks : list nat} (k : nat)
      (κ : F -> prot s ks) : prot (V2P :: s) (k :: ks)
  (* a reduction stage: a message, a coin of arity k, the rest *)
  | PRed {s : list dir} {ks : list nat} (k : nat) (ρ : rstage)
      (κ : rs_msg ρ -> F -> prot s ks) :
      prot (P2V :: V2P :: s) (k :: ks).

  (* the shape S *)
  Fixpoint pshape {s : list dir} {ks : list nat} (π : prot s ks) :
    uproto F s :=
    match π with
    | PSig e => upkg (spkgC e)
    | PSeq e k =>
        USend (pk_ann (spkgC e)) (fun a =>
        UCoin (fun c =>
        USend (pk_resp (spkgC e)) (fun z =>
        uguard (pk_verify (spkgC e) a c z) (pshape (k (a, c, z))))))
    | PPrim M => mp_shape M
    | PFin A chk => USend A (fun z => UDone (chk z))
    | PCoin _ κ => UCoin (fun c => pshape (κ c))
    | PRed _ ρ κ =>
        USend (rs_msg ρ) (fun a => UCoin (fun c => pshape (κ a c)))
    end.

  (* Γ ; Δ ⊢ π :: [R ; ks] *)
  Inductive pty : ∀ (s : list dir) (ks : list nat),
    list string -> prot s ks -> Prop -> Prop :=
  | pty_sig (Δ : list string) (e : sexp) :
      styC Δ e -> pty _ _ Δ (PSig e) (sat e)
  | pty_seq (s : list dir) (ks : list nat) (Δ₁ Δ₂ : list string)
      (e : sexp) (k : tr3 e -> prot s ks) (R' : tr3 e -> Prop) :
      styC Δ₁ e -> warity s ks ->
      (∀ t, pty s ks Δ₂ (k t) (R' t)) ->
      pty _ _ (Δ₁ ++ Δ₂) (PSeq e k)
        (sat e ∧ ∃ t : tr3 e, ok3 e t = true ∧ R' t)
  | pty_prim (s : list dir) (ks : list nat) (Δ : list string)
      (M : mpkg s ks) : pty s ks Δ (PPrim M) (mp_R M)
  | pty_fin (Δ : list string) (A : Type) (chk : A -> bool) :
      pty _ _ Δ (PFin A chk) (∃ z : A, chk z = true)
  (* k answers for the rest, at distinct coins, give R *)
  | pty_coin (s : list dir) (ks : list nat) (Δ : list string)
      (k : nat) (κ : F -> prot s ks) (R' : F -> Prop) (R : Prop) :
      1 <= k -> warity s ks ->
      (∀ c, pty s ks Δ (κ c) (R' c)) ->
      (∀ cs : list F, NoDup cs -> List.length cs = k ->
        (∀ c, In c cs -> R' c) -> R) ->
      pty _ _ Δ (PCoin k κ) R
  | pty_red (s : list dir) (ks : list nat) (Δ : list string)
      (k : nat) (ρ : rstage) (κ : rs_msg ρ -> F -> prot s ks)
      (R' : rs_msg ρ -> F -> Prop) (R : Prop) :
      1 <= k -> warity s ks ->
      (∀ a c, pty s ks Δ (κ a c) (R' a c)) ->
      (∀ (a : rs_msg ρ) (cs : list F), NoDup cs ->
        List.length cs = k -> (∀ c, In c cs -> R' a c) -> R) ->
      pty _ _ Δ (PRed k ρ κ) R
  | pty_sub (s : list dir) (ks : list nat) (Δ : list string)
      (π : prot s ks) (R R' : Prop) :
      pty s ks Δ π R -> (R -> R') -> pty s ks Δ π R'.

  Lemma pty_arity :
    ∀ (s : list dir) (ks : list nat) (Δ : list string) (π : prot s ks)
      (R : Prop),
    pty s ks Δ π R -> warity s ks.
  Proof.
    induction 1 as [Δ e ha | s ks Δ₁ Δ₂ e k R' ha (hb & hc) hx ihd |
      s ks Δ M | Δ A chk |
      s ks Δ k κ R' R hk (hb & hc) hx ihd hp |
      s ks Δ k ρ κ R' R hk (hb & hc) hx ihd hp |
      s ks Δ π R R' hx ihd hp].
    +
      split; [reflexivity | repeat constructor].
    +
      split; [cbn; rewrite hb; reflexivity |
        constructor; [lia | exact hc]].
    +
      exact (mp_arity M).
    +
      split; [reflexivity | constructor].
    +
      split; [cbn; rewrite hb; reflexivity |
        constructor; [exact hk | exact hc]].
    +
      split; [cbn; rewrite hb; reflexivity |
        constructor; [exact hk | exact hc]].
    +
      exact ihd.
  Qed.

  (* k answers at distinct coins *)
  Lemma coin_sound :
    ∀ (s : list dir) (ks : list nat) (k : nat)
      (f : F -> proto s) (R' : F -> Prop) (R : Prop),
    (∀ c, proto_sound (f c) ks (R' c)) ->
    (∀ cs : list F, NoDup cs -> List.length cs = k ->
      (∀ c, In c cs -> R' c) -> R) ->
    proto_sound (Coin F lf f) (k :: ks) R.
  Proof.
    intros * ha hb t hc hx.
    cbn in t, hc, hx.
    destruct hc as (hc & he & hf).
    eapply (hb (map (@projT1 F _) t) he).
    +
      rewrite length_map; exact hc.
    +
      intros c hg.
      eapply in_map_iff in hg.
      destruct hg as (ct & hg & hh); subst c.
      eapply (ha (projT1 ct) (projT2 ct)); [eapply hf | eapply hx];
      exact hh.
  Qed.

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
    ∀ (s : list dir) (ks : list nat) (Δ : list string) (π : prot s ks)
      (R : Prop),
    pty s ks Δ π R -> proto_sound (erase lf (pshape π)) ks R.
  Proof.
    induction 1 as [Δ e ha | s ks Δ₁ Δ₂ e k R' ha (hw & hp) hb ihb |
      s ks Δ M | Δ A chk |
      s ks Δ k κ R' R hk hw hb ihb hp |
      s ks Δ k ρ κ R' R hk hw hb ihb hp |
      s ks Δ π R R' hb ihb hp].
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
      change (2 :: ks) with ([2] ++ ks).
      intros t hc hd.
      destruct (pseq_sound _ _ (pkg_proto lf (spkgC e))
        (fun r => erase lf (pshape (k (pkg_run (spkgC e) lf r))))
        [2] ks (sat e)
        (fun r => R' (pkg_run (spkgC e) lf r))
        eq_refl ltac:(repeat constructor) hp
        (sig_sound Δ₁ e ha)
        (fun r _ => ihb (pkg_run (spkgC e) lf r)) t hc hd)
        as (he & r & hf & hg).
      split; [exact he |].
      destruct r as (a & c & z & []).
      exists (a, c, z); split; [exact hf | exact hg].
    +
      exact (mp_sound M).
    +
      intros (z & []) _ hb.
      exists z; exact hb.
    +
      eapply (coin_sound _ ks k
        (fun c => erase lf (pshape (κ c))) R' R ihb hp).
    +
      intros (a & t) hc hx.
      eapply (coin_sound _ ks k
        (fun c => erase lf (pshape (κ a c))) (R' a) R (ihb a) (hp a)
        t hc hx).
    +
      intros t hc hx; eapply hp, (ihb t hc hx).
  Qed.

  (* ---------------- T6.7: knowledge error and cost ---------------- *)

  Theorem pty_knowledge_error :
    ∀ (s : list dir) (ks : list nat) (Δ : list string) (π : prot s ks)
      (R : Prop) (hne : cvectors lf (List.length ks) <> []),
    Forall (fun k => k <= q) ks -> pty s ks Δ π R -> ¬ R ->
    ∀ σ : strategy (pshape π),
    leq (prob_of_an_event (run (pshape π) σ)
          (uniform_with_replacement
            (cvectors lf (List.length ks)) hne))
        {| num := Nat.pow q (List.length ks) - kerr lf ks;
           denum := BinPos.Pos.of_nat
             (Nat.pow q (List.length ks)) |} = true.
  Proof.
    intros * ha hb hc σ.
    destruct (pty_arity s ks Δ π R hb) as (hd & he).
    eapply (proto_knowledge_error lf s (pshape π) ks R hne Hnd hd).
    +
      rewrite Forall_forall in ha, he |- *.
      intros j hj; split; [eapply he | eapply ha]; exact hj.
    +
      eapply pty_sound; exact hb.
    +
      exact hc.
  Qed.

  Theorem pty_cost :
    ∀ (s : list dir) (ks : list nat) (Δ : list string) (π : prot s ks)
      (R : Prop) (t : dtree (erase lf (pshape π)) ks),
    pty s ks Δ π R ->
    dwf _ ks t -> dleaves _ ks t = Kprod ks.
  Proof.
    intros * ha hb.
    eapply (dleaves_eq_K s _ ks t
      (proj1 (pty_arity s ks Δ π R ha)) hb).
  Qed.

  (* when every arity is 2 *)
  Lemma kerr_two :
    ∀ m : nat, 2 <= q -> kerr lf (repeat 2 m) = Nat.pow (q - 1) m.
  Proof.
    intros m ha.
    rewrite kerr_repeat.
    replace (q - 2 + 1) with (q - 1) by lia.
    reflexivity.
  Qed.

  Lemma Kprod_two : ∀ m : nat, Kprod (repeat 2 m) = Nat.pow 2 m.
  Proof.
    induction m as [|m ih]; cbn [repeat Kprod Nat.pow];
    [reflexivity | rewrite ih; reflexivity].
  Qed.

  (* ---------------- T6.8: simulation ---------------- *)

  (* transcripts, by recursion on the term *)
  Fixpoint ptrans {s : list dir} {ks : list nat} (π : prot s ks) :
    Type :=
    match π with
    | PSig e => tr3 e
    | PSeq e k => {t : tr3 e & ptrans (k t)}
    | PPrim M => transcript (erase lf (mp_shape M))
    | PFin A _ => A
    | PCoin _ κ => {c : F & ptrans (κ c)}
    | PRed _ ρ κ => {a : rs_msg ρ & {c : F & ptrans (κ a c)}}
    end.

  (* a witness for every stage; a later one is chosen from the
     earlier stage's randomness, at the coins cs *)
  Fixpoint pwit {s : list dir} {ks : list nat} (π : prot s ks) :
    list F -> Type :=
    match π with
    | PSig e => fun _ => pk_wit (spkgC e)
    | PSeq e k => fun cs =>
        {w : pk_wit (spkgC e) &
          ∀ r : pk_rand (spkgC e),
            pwit (k (rtr e w r (hd zero cs))) (tl cs)}
    | PPrim M => fun _ => mp_wit M
    | PFin A _ => fun _ => A
    | PCoin _ κ => fun cs => pwit (κ (hd zero cs)) (tl cs)
    | PRed _ ρ κ => fun cs =>
        {w : rs_wit ρ &
          ∀ r : rs_rand ρ,
            pwit (κ (rs_commit ρ w r) (hd zero cs)) (tl cs)}
    end.

  Fixpoint pvalid {s : list dir} {ks : list nat} (π : prot s ks) :
    ∀ cs : list F, pwit π cs -> Prop :=
    match π as π0 return ∀ cs : list F, pwit π0 cs -> Prop with
    | PSig e => fun _ w => pk_rel (spkgC e) w
    | PSeq e k => fun cs w =>
        pk_rel (spkgC e) (projT1 w) ∧
        ∀ r, pvalid (k _) (tl cs) (projT2 w r)
    | PPrim M => fun _ w => mp_rel M w
    | PFin _ chk => fun _ z => chk z = true
    | PCoin _ κ => fun cs w => pvalid (κ (hd zero cs)) (tl cs) w
    | PRed _ ρ κ => fun cs w =>
        rs_rel ρ (projT1 w) ∧
        ∀ r, pvalid (κ _ _) (tl cs) (projT2 w r)
    end.

  (* the honest run, as a distribution; coins are read from cs *)
  Fixpoint preal {s : list dir} {ks : list nat} (π : prot s ks) :
    ∀ cs : list F, pwit π cs -> dist (ptrans π) :=
    match π as π0 return
      ∀ cs : list F, pwit π0 cs -> dist (ptrans π0) with
    | PSig e => fun cs w =>
        Bind (pk_rdist (spkgC e)) (fun r => Ret (rtr e w r (hd zero cs)))
    | PSeq e k => fun cs w =>
        Bind (pk_rdist (spkgC e)) (fun r =>
          Bind (preal (k (rtr e (projT1 w) r (hd zero cs))) (tl cs)
                 (projT2 w r))
            (fun u => Ret (existT (fun t => ptrans (k t))
              (rtr e (projT1 w) r (hd zero cs)) u)))
    | PPrim M => fun cs w =>
        Bind (mp_rdist M) (fun r => Ret (mp_real M w r cs))
    | PFin _ _ => fun _ z => Ret z
    | PCoin _ κ => fun cs w =>
        Bind (preal (κ (hd zero cs)) (tl cs) w)
          (fun u => Ret (existT (fun c => ptrans (κ c)) (hd zero cs) u))
    | PRed _ ρ κ => fun cs w =>
        Bind (rs_rdist ρ) (fun r =>
          Bind (preal (κ (rs_commit ρ (projT1 w) r) (hd zero cs))
                 (tl cs) (projT2 w r))
            (fun u => Ret (existT (fun a => {c : F & ptrans (κ a c)})
              (rs_commit ρ (projT1 w) r)
              (existT (fun c => ptrans (κ _ c)) (hd zero cs) u))))
    end.

  (* π is zero-knowledge on the witnesses in V: one simulator,
     which sees the coins only, reproduces every honest run *)
  Definition zk {s : list dir} {ks : list nat} (π : prot s ks)
    (V : ∀ cs : list F, pwit π cs -> Prop) : Type :=
    {sim : list F -> dist (ptrans π) |
      ∀ (cs : list F) (w : pwit π cs), V cs w ->
        dist_equiv (preal π cs w) (sim cs)}.

  Definition zk_sig (e : sexp) : zk (PSig e) (pvalid (PSig e)).
  Proof.
    exists (fun cs =>
      Bind (pk_rdist (spkgC e)) (fun r => Ret (str e r (hd zero cs)))).
    intros cs w ha.
    cbn in ha |- *.
    eapply (bind_cont_perm (pk_rdist (spkgC e)) (pk_rdist (spkgC e))
      (fun r => (pk_commit (spkgC e) w r,
                 pk_respond (spkgC e) w r (hd zero cs)))
      (fun r => pk_sim (spkgC e) r (hd zero cs))
      (fun y => Ret (fst y, hd zero cs, snd y))).
    eapply pk_shvzk; exact ha.
  Defined.

  Definition zk_seq {s : list dir} {ks : list nat} (e : sexp)
    (k : tr3 e -> prot s ks) :
    (∀ t, zk (k t) (pvalid (k t))) ->
    zk (PSeq e k) (pvalid (PSeq e k)).
  Proof.
    intros X.
    exists (fun cs =>
      Bind (pk_rdist (spkgC e)) (fun r =>
        Bind (proj1_sig (X (str e r (hd zero cs))) (tl cs))
          (fun u => Ret (existT (fun t => ptrans (k t))
            (str e r (hd zero cs)) u)))).
    intros cs (w & f) ha.
    cbn in ha; destruct ha as (ha & hb).
    cbn [preal projT1 projT2].
    eapply Permutation_trans.
    {
      eapply bind_perm_r.
      intros r p hc.
      eapply bind_perm_l.
      eapply (proj2_sig (X _)), hb.
    }
    eapply (bind_cont_perm (pk_rdist (spkgC e)) (pk_rdist (spkgC e))
      (fun r => (pk_commit (spkgC e) w r,
                 pk_respond (spkgC e) w r (hd zero cs)))
      (fun r => pk_sim (spkgC e) r (hd zero cs))
      (fun y => Bind (proj1_sig (X (fst y, hd zero cs, snd y)) (tl cs))
        (fun u => Ret (existT (fun t => ptrans (k t))
          (fst y, hd zero cs, snd y) u)))).
    eapply pk_shvzk; exact ha.
  Defined.

  Definition zk_prim {s : list dir} {ks : list nat} (M : mpkg s ks) :
    zk (PPrim M) (pvalid (PPrim M)).
  Proof.
    exists (fun cs => Bind (mp_rdist M) (fun r => Ret (mp_sim M r cs))).
    intros cs w ha.
    eapply (mp_shvzk M w cs ha).
  Defined.

  Definition zk_coin {s : list dir} {ks : list nat} (k : nat)
    (κ : F -> prot s ks)
    (V : ∀ (c : F) (cs : list F), pwit (κ c) cs -> Prop) :
    (∀ c, zk (κ c) (V c)) ->
    zk (PCoin k κ) (fun cs w => V (hd zero cs) (tl cs) w).
  Proof.
    intros X.
    exists (fun cs =>
      Bind (proj1_sig (X (hd zero cs)) (tl cs))
        (fun u => Ret (existT (fun c => ptrans (κ c)) (hd zero cs) u))).
    intros cs w ha.
    cbn [preal].
    eapply bind_perm_l.
    eapply (proj2_sig (X _)), ha.
  Defined.

  Definition zk_sub {s : list dir} {ks : list nat} (π : prot s ks)
    (V V' : ∀ cs : list F, pwit π cs -> Prop) :
    zk π V -> (∀ cs w, V' cs w -> V cs w) -> zk π V'.
  Proof.
    intros (sim & ha) hb.
    exists sim.
    intros cs w hc; eapply ha, hb, hc.
  Defined.

  (* The mask rule.  A reduction stage is zero-knowledge, whatever
     the rest is, when (1) the value nxt handed to the rest is
     distributed as D', independently of the witness, and (2) the
     stage's message together with the rest's honest run is a
     function S of that value alone. *)
  Definition zk_hide {s : list dir} {ks : list nat} (k : nat)
    (ρ : rstage) (κ : rs_msg ρ -> F -> prot s ks)
    (V : ∀ cs : list F, pwit (PRed k ρ κ) cs -> Prop)
    (W' : Type) (D' : list F -> dist W')
    (nxt : rs_wit ρ -> rs_rand ρ -> F -> W')
    (S : list F -> W' -> dist (ptrans (PRed k ρ κ))) :
    (∀ (cs : list F) (w : pwit (PRed k ρ κ) cs), V cs w ->
      Permutation
        (Bind (rs_rdist ρ)
          (fun r => Ret (nxt (projT1 w) r (hd zero cs))))
        (Bind (D' cs) (fun x => Ret x))) ->
    (∀ (cs : list F) (w : pwit (PRed k ρ κ) cs), V cs w ->
      ∀ r : rs_rand ρ,
      Permutation
        (Bind (preal (κ (rs_commit ρ (projT1 w) r) (hd zero cs))
                (tl cs) (projT2 w r))
          (fun u => Ret (existT (fun a => {c : F & ptrans (κ a c)})
            (rs_commit ρ (projT1 w) r)
            (existT (fun c => ptrans (κ _ c)) (hd zero cs) u))))
        (S cs (nxt (projT1 w) r (hd zero cs)))) ->
    zk (PRed k ρ κ) V.
  Proof.
    intros ha hb.
    exists (fun cs => Bind (D' cs) (S cs)).
    intros cs w hc.
    unfold dist_equiv.
    cbn [preal].
    eapply Permutation_trans.
    {
      eapply bind_perm_r.
      intros r p _.
      eapply (hb cs w hc r).
    }
    eapply (bind_cont_perm (rs_rdist ρ) (D' cs)
      (fun r => nxt (projT1 w) r (hd zero cs)) (fun x => x) (S cs)).
    eapply (ha cs w hc).
  Defined.

  (* terms built from Σ-stages and primitives *)
  Inductive sigma_only : ∀ (s : list dir) (ks : list nat),
    prot s ks -> Type :=
  | so_sig (e : sexp) : sigma_only _ _ (PSig e)
  | so_seq (s : list dir) (ks : list nat) (e : sexp)
      (k : tr3 e -> prot s ks) :
      (∀ t, sigma_only s ks (k t)) -> sigma_only _ _ (PSeq e k)
  | so_prim (s : list dir) (ks : list nat) (M : mpkg s ks) :
      sigma_only s ks (PPrim M).

  (* T6.8, T7.10: such a term is zero-knowledge on every valid
     witness *)
  Definition prot_shvzk :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks),
    sigma_only s ks π -> zk π (pvalid π).
  Proof.
    induction 1 as [e | s ks e k ha ih | s ks M].
    +
      eapply zk_sig.
    +
      eapply zk_seq; exact ih.
    +
      eapply zk_prim.
  Defined.

  (* ---------------- T6.9: completeness ---------------- *)

  Fixpoint paccept {s : list dir} {ks : list nat} (π : prot s ks) :
    ptrans π -> bool :=
    match π as π0 return ptrans π0 -> bool with
    | PSig e => fun t => ok3 e t
    | PSeq e k => fun u =>
        ok3 e (projT1 u) && paccept (k (projT1 u)) (projT2 u)
    | PPrim M => fun u => accept (erase lf (mp_shape M)) u
    | PFin _ chk => fun z => chk z
    | PCoin _ κ => fun u => paccept (κ (projT1 u)) (projT2 u)
    | PRed _ ρ κ => fun u =>
        paccept (κ (projT1 u) (projT1 (projT2 u))) (projT2 (projT2 u))
    end.

  (* every transcript the honest run can produce is accepted *)
  Theorem preal_accepts :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks) (cs : list F)
      (w : pwit π cs),
    pvalid π cs w ->
    ∀ (u : ptrans π) (p : prob),
    In (u, p) (preal π cs w) -> paccept π u = true.
  Proof.
    induction π as [e | s ks e k ih | s ks M | A chk | s ks k κ ih |
      s ks k ρ κ ih]; intros cs w ha u p hb.
    +
      cbn in ha, hb |- *.
      destruct (bind_in _ _ _ _ _ _ hb) as (r & pa & pb & _ & hc).
      destruct hc as [hc | []]; inversion hc; subst.
      eapply pk_complete; exact ha.
    +
      destruct w as (w & f).
      cbn in ha; destruct ha as (ha & hc).
      cbn [preal projT1 projT2] in hb.
      destruct (bind_in _ _ _ _ _ _ hb) as (r & pa & pb & _ & hx).
      destruct (bind_in _ _ _ _ _ _ hx) as (v & pv & pw & he & hf).
      destruct hf as [hf | []].
      assert (hg : u = existT (fun t => ptrans (k t))
        (rtr e w r (hd zero cs)) v) by (inversion hf; reflexivity).
      subst u; cbn.
      eapply andb_true_iff; split.
      eapply pk_complete; exact ha.
      eapply (ih _ (tl cs) (f r) (hc r) v pv he).
    +
      cbn in ha, hb |- *.
      destruct (bind_in _ _ _ _ _ _ hb) as (r & pa & pb & _ & hc).
      destruct hc as [hc | []]; inversion hc; subst.
      eapply mp_complete; exact ha.
    +
      cbn in ha, hb |- *.
      destruct hb as [hb | []]; inversion hb; subst.
      exact ha.
    +
      cbn [preal] in hb.
      destruct (bind_in _ _ _ _ _ _ hb) as (v & pv & pw & hc & hx).
      destruct hx as [hx | []].
      assert (hg : u = existT (fun c => ptrans (κ c)) (hd zero cs) v)
        by (inversion hx; reflexivity).
      subst u; cbn.
      eapply (ih _ (tl cs) w ha v pv hc).
    +
      destruct w as (w & f).
      cbn in ha; destruct ha as (ha & hc).
      cbn [preal projT1 projT2] in hb.
      destruct (bind_in _ _ _ _ _ _ hb) as (r & pa & pb & _ & hx).
      destruct (bind_in _ _ _ _ _ _ hx) as (v & pv & pw & he & hf).
      destruct hf as [hf | []].
      assert (hg : u = existT (fun a => {c : F & ptrans (κ a c)})
        (rs_commit ρ w r)
        (existT (fun c => ptrans (κ _ c)) (hd zero cs) v))
        by (inversion hf; reflexivity).
      subst u; cbn.
      eapply (ih _ _ (tl cs) (f r) (hc r) v pv he).
  Qed.

  (* a transcript of the term is a run of its shape *)
  Fixpoint to_tr {s : list dir} {ks : list nat} (π : prot s ks) :
    ptrans π -> transcript (erase lf (pshape π)) :=
    match π as π0 in prot s0 ks0 return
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
    | PPrim M => fun u => u
    | PFin _ _ => fun z => existT _ z tt
    | PCoin _ κ => fun u =>
        existT _ (projT1 u) (to_tr (κ (projT1 u)) (projT2 u))
    | PRed _ ρ κ => fun u =>
        existT _ (projT1 u) (existT _ (projT1 (projT2 u))
          (to_tr (κ (projT1 u) (projT1 (projT2 u)))
            (projT2 (projT2 u))))
    end.

  Lemma accept_to_tr :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks) (u : ptrans π),
    accept (erase lf (pshape π)) (to_tr π u) = paccept π u.
  Proof.
    induction π as [e | s ks e k ih | s ks M | A chk | s ks k κ ih |
      s ks k ρ κ ih]; intros u.
    +
      destruct u as ((a & c) & z); reflexivity.
    +
      destruct u as (((a & c) & z) & v).
      cbn.
      rewrite accept_guard_tr, ih; reflexivity.
    +
      reflexivity.
    +
      reflexivity.
    +
      destruct u as (c & v); cbn; eapply ih.
    +
      destruct u as (a & c & v); cbn; eapply ih.
  Qed.

  Corollary preal_accepts_shape :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks) (cs : list F)
      (w : pwit π cs),
    pvalid π cs w ->
    ∀ (u : ptrans π) (p : prob),
    In (u, p) (preal π cs w) ->
    accept (erase lf (pshape π)) (to_tr π u) = true.
  Proof.
    intros * ha u p hb.
    rewrite accept_to_tr; eapply preal_accepts; eassumption.
  Qed.

  (* ---------------- the honest run exists ---------------- *)

  (* every stage that draws randomness has some.  Σ-stages always
     do (Syntax.spkg_rdist_ne); primitives and reduction stages are
     asked. *)
  Fixpoint plive {s : list dir} {ks : list nat} (π : prot s ks) :
    ∀ cs : list F, pwit π cs -> Prop :=
    match π as π0 return ∀ cs : list F, pwit π0 cs -> Prop with
    | PSig e => fun _ _ => True
    | PSeq e k => fun cs w =>
        ∀ r, plive (k _) (tl cs) (projT2 w r)
    | PPrim M => fun _ _ => mp_rdist M <> []
    | PFin _ _ => fun _ _ => True
    | PCoin _ κ => fun cs w => plive (κ (hd zero cs)) (tl cs) w
    | PRed _ ρ κ => fun cs w =>
        rs_rdist ρ <> [] ∧
        ∀ r, plive (κ _ _) (tl cs) (projT2 w r)
    end.

  Theorem preal_ne :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks) (cs : list F)
      (w : pwit π cs),
    plive π cs w -> preal π cs w <> [].
  Proof.
    induction π as [e | s ks e k ih | s ks M | A chk | s ks k κ ih |
      s ks k ρ κ ih]; intros cs w ha; cbn [preal].
    +
      eapply bind_ne; [eapply spkg_rdist_ne | intros r; eapply ret_ne].
    +
      destruct w as (w & f); cbn in ha.
      eapply bind_ne; [eapply spkg_rdist_ne | intros r].
      eapply bind_ne; [eapply ih, ha | intros u; eapply ret_ne].
    +
      eapply bind_ne; [exact ha | intros r; eapply ret_ne].
    +
      eapply ret_ne.
    +
      eapply bind_ne; [eapply ih, ha | intros u; eapply ret_ne].
    +
      destruct w as (w & f); cbn in ha; destruct ha as (ha & hb).
      eapply bind_ne; [exact ha | intros r].
      eapply bind_ne; [eapply ih, hb | intros u; eapply ret_ne].
  Qed.

  (* so completeness is not vacuous: there is an honest run, and it
     is accepted *)
  Corollary honest_run_accepted :
    ∀ (s : list dir) (ks : list nat) (π : prot s ks) (cs : list F)
      (w : pwit π cs),
    pvalid π cs w -> plive π cs w ->
    ∃ (u : ptrans π) (p : prob),
      In (u, p) (preal π cs w) ∧
      accept (erase lf (pshape π)) (to_tr π u) = true.
  Proof.
    intros * ha hb.
    pose proof (preal_ne s ks π cs w hb) as hc.
    destruct (preal π cs w) as [|(u, p) l] eqn:he; [congruence |].
    exists u, p; split; [left; reflexivity |].
    eapply (preal_accepts_shape s ks π cs w ha u p).
    rewrite he; left; reflexivity.
  Qed.

  (* ---------------- T6.10: adequacy ---------------- *)

  Theorem adequacy :
    ∀ (s : list dir) (ks : list nat) (Δ : list string) (π : prot s ks)
      (R : Prop),
    pty s ks Δ π R ->
    (* complete: the honest run is accepted *)
    (∀ (cs : list F) (w : pwit π cs), pvalid π cs w ->
      ∀ (u : ptrans π) (p : prob), In (u, p) (preal π cs w) ->
      accept (erase lf (pshape π)) (to_tr π u) = true) ∧
    (* sound at the arities of the term *)
    proto_sound (erase lf (pshape π)) ks R ∧
    (* knowledge error from the arities *)
    (∀ (hne : cvectors lf (List.length ks) <> []),
      Forall (fun k => k <= q) ks -> ¬ R ->
      ∀ σ : strategy (pshape π),
      leq (prob_of_an_event (run (pshape π) σ)
            (uniform_with_replacement
              (cvectors lf (List.length ks)) hne))
          {| num := Nat.pow q (List.length ks) - kerr lf ks;
             denum := BinPos.Pos.of_nat
               (Nat.pow q (List.length ks)) |} = true) ∧
    (* extractor cost from the arities *)
    (∀ t : dtree (erase lf (pshape π)) ks,
      dwf _ ks t -> dleaves _ ks t = Kprod ks).
  Proof.
    intros * ha.
    split; [| split; [| split]].
    +
      intros cs w hb u p hc.
      eapply (preal_accepts_shape s ks π cs w hb u p hc).
    +
      eapply pty_sound; exact ha.
    +
      intros hne hb hc σ.
      eapply (pty_knowledge_error s ks Δ π R hne hb ha hc σ).
    +
      intros t hb; eapply (pty_cost s ks Δ π R t ha hb).
  Qed.

  (* ---------------- T6.11: terms ---------------- *)

  (* a statement the compiler accepts is a term *)
  Theorem pty_sig_of_stmt :
    ∀ st : @stmt F,
    wf_stmt privs st = true -> disj_inv st = true ->
    pty _ _ (stmt_vars st) (PSig (of_stmt st)) (sat (of_stmt st)).
  Proof.
    intros st ha hb.
    eapply pty_sig, of_stmt_sty; assumption.
  Qed.

  (* two stages *)
  Theorem pty_two :
    ∀ (Δ₁ Δ₂ : list string) (e e' : sexp),
    styC Δ₁ e -> styC Δ₂ e' ->
    pty _ _ (Δ₁ ++ Δ₂) (PSeq e (fun _ => PSig e'))
      (sat e ∧ ∃ t : tr3 e, ok3 e t = true ∧ sat e').
  Proof.
    intros * ha hb.
    eapply (pty_seq _ _ Δ₁ Δ₂ e (fun _ => PSig e') (fun _ => sat e') ha).
    split; [reflexivity | repeat constructor].
    intros t; eapply pty_sig; exact hb.
  Qed.

End Calculus.

Arguments mp_shape {F lf s ks} _.
Arguments mp_R {F lf s ks} _.
Arguments mp_wit {F lf s ks} _.
Arguments mp_rel {F lf s ks} _ _.
Arguments mp_rand {F lf s ks} _.
Arguments mp_rdist {F lf s ks} _.
Arguments mp_real {F lf s ks} _ _ _ _.
Arguments mp_sim {F lf s ks} _ _ _.
