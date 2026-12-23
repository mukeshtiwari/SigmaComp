From Stdlib Require Import Utf8 List Lia Arith Bool QArith.
From Probability Require Import
  Prob Distr Convex.
From GeneralisedSigma Require Import
  Rounds Folding KnowledgeError TreeExtraction Extractor.
From Typed Require Import
  Session Package Tree RuleSeq RuleRewind.

Import ListNotations.
#[local] Open Scope nat_scope.

(*
  Knowledge error and extractor success, read off a protocol shape.

  The inputs are a shape, an arity list ks, and soundness of the
  shape at ks (Tree.proto_sound).  The outputs are the bounds of
  GeneralisedSigma/KnowledgeError.v and Extractor.v.  Nothing there
  is re-proved: a shape together with a deterministic prover is
  embedded into Folding's (step, base) model.

  Uniform coins.  KnowledgeError.v fixes one challenge type and one
  challenge list for all rounds, so the results here are for shapes
  whose coins all have the same type C: `uproto C s', with
  `erase cs u : proto s' the shape itself, every coin drawn from cs.
  Package shapes and the sequencing of two packages over the same
  challenge type are of this form by reflexivity (erase_upkg,
  erase_useq).

  The embedding.  Fix a prover strategy σ : strategy u — one message
  per Send, for every coin history.  With the prover's moves
  resolved, what is left is a game tree over coins (`game C').  That
  is the state: step feeds a coin, base reads the verdict, and the
  message types of the Folding model are unit, since the strategy
  already supplied the messages.

  Proved:
  - run_play: the run against a coin vector is the verdict of the
    transcript the strategy produces.
  - runs_embed (T3.6): KnowledgeError.runs on the embedded state is
    that run.
  - extractable_dtree (T3.7): an accepting tree in the embedded
    model is a well-formed accepting dtree of the shape.
  - proto_knowledge_error (T3.8, headline): if the shape is sound at
    ks for R and R is false, every prover is accepted on at most
    |cs|^μ − ∏ (|cs| − k_i + 1) of the |cs|^μ coin vectors.
  - pkg_knowledge_error, seq_knowledge_error (T3.9): 1/|lc| for a
    package with no witness; the [2; 2] bound for seq_proto.
  - proto_extractor_success (T3.10): the tree-finding extractor
    succeeds with probability at least max(eps − κ, 0)^K, with eps
    the prover's acceptance rate (proto_eps).
  The extractor's cost, K = ∏ ks prover runs, is Tree.dleaves_eq_K.

  Not proved here: per-round coin sets (ExtractorRounds.v), so
  seq_knowledge_error asks for one challenge type and list in both
  halves; a randomised prover (RandomisedExtractor.v); any
  expected-time extractor.  The prover is deterministic and
  unbounded.
*)

(* Shapes whose coins all have type C. *)
Inductive uproto (C : Type) : list dir -> Type :=
| USend {s : list dir} (A : Type) (k : A -> uproto C s) :
    uproto C (P2V :: s)
| UCoin {s : list dir} (k : C -> uproto C s) : uproto C (V2P :: s)
| UDone (ok : bool) : uproto C [].

Arguments USend {C s} A k.
Arguments UCoin {C s} k.
Arguments UDone {C} ok.

Fixpoint erase {C : Type} (cs : list C) {s : list dir}
  (u : uproto C s) : proto s :=
  match u with
  | USend A k => Send A (fun a => erase cs (k a))
  | UCoin k => Coin C cs (fun c => erase cs (k c))
  | UDone ok => Done ok
  end.

(* A deterministic prover. *)
Fixpoint strategy {C : Type} {s : list dir} (u : uproto C s) : Type :=
  match u with
  | USend A k => {a : A & strategy (k a)}
  | UCoin k => ∀ c : C, strategy (k c)
  | UDone _ => unit
  end.

(* What is left of a shape once the prover's moves are fixed. *)
Inductive game (C : Type) : Type :=
| GDone (ok : bool)
| GCoin (k : C -> game C).

Arguments GDone {C} ok.
Arguments GCoin {C} k.

Section Knowledge.

  Context {C : Type} (cs : list C).

  Fixpoint to_game {s : list dir} (u : uproto C s) :
    strategy u -> game C :=
    match u with
    | USend A k => fun σ => to_game (k (projT1 σ)) (projT2 σ)
    | UCoin k => fun σ => GCoin (fun c => to_game (k c) (σ c))
    | UDone ok => fun _ => GDone ok
    end.

  (* The verdict of the run against a coin vector; false when the
     vector has the wrong length. *)
  Fixpoint run {s : list dir} (u : uproto C s) :
    strategy u -> list C -> bool :=
    match u with
    | USend A k => fun σ v => run (k (projT1 σ)) (projT2 σ) v
    | UCoin k => fun σ v =>
        match v with
        | [] => false
        | c :: v' => run (k c) (σ c) v'
        end
    | UDone ok => fun _ v =>
        match v with
        | [] => ok
        | _ :: _ => false
        end
    end.

  (* The transcript of that run. *)
  Fixpoint play {s : list dir} (u : uproto C s) :
    strategy u -> list C -> option (transcript (erase cs u)) :=
    match u as u' return
      strategy u' -> list C -> option (transcript (erase cs u')) with
    | USend A k => fun σ v =>
        match play (k (projT1 σ)) (projT2 σ) v with
        | Some t => Some (existT _ (projT1 σ) t)
        | None => None
        end
    | UCoin k => fun σ v =>
        match v with
        | [] => None
        | c :: v' =>
            match play (k c) (σ c) v' with
            | Some t => Some (existT _ c t)
            | None => None
            end
        end
    | UDone ok => fun _ v =>
        match v with
        | [] => Some tt
        | _ :: _ => None
        end
    end.

  Lemma run_play :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u) (v : list C),
    run u σ v =
    match play u σ v with
    | Some t => accept (erase cs u) t
    | None => false
    end.
  Proof.
    induction u as [s A k ih | s k ih | ok]; intros σ v; cbn.
    +
      rewrite ih.
      destruct (play (k (projT1 σ)) (projT2 σ) v); reflexivity.
    +
      destruct v as [|c v]; [reflexivity |].
      rewrite ih.
      destruct (play (k c) (σ c) v); reflexivity.
    +
      destruct v; reflexivity.
  Qed.

  (* ---------------- The embedding ---------------- *)

  Definition gstep (g : game C) (_ : unit) (c : C) : game C :=
    match g with
    | GDone _ => GDone false
    | GCoin k => k c
    end.

  Definition gbase (g : game C) (_ : unit) : bool :=
    match g with
    | GDone ok => ok
    | GCoin _ => false
    end.

  #[local] Notation ustrat := (fun _ : list C => tt).

  (* T3.6 *)
  Lemma runs_embed :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u)
      (ks : list nat) (h v : list C),
    length ks = coins s ->
    runs gstep gbase ustrat ustrat ks (to_game u σ) h v = run u σ v.
  Proof.
    induction u as [s A k ih | s k ih | ok]; intros σ ks h v ha.
    +
      cbn in ha |- *.
      eapply ih; exact ha.
    +
      destruct ks as [|k₁ ks]; cbn in ha; [discriminate |].
      destruct v as [|c v]; cbn.
      reflexivity.
      eapply ih; lia.
    +
      destruct ks as [|k₁ ks]; cbn in ha; [| discriminate].
      destruct v; reflexivity.
  Qed.

  Lemma list_pair_sig {X : Type} (Y : C -> Type)
    (Pre : C -> X -> Prop) (Post : ∀ c, Y c -> Prop) :
    (∀ c x, Pre c x -> ∃ y, Post c y) ->
    ∀ l : list (C * X),
    (∀ cx, In cx l -> Pre (fst cx) (snd cx)) ->
    ∃ l' : list {c : C & Y c},
      map (@projT1 C Y) l' = map fst l ∧
      (∀ ct, In ct l' -> Post (projT1 ct) (projT2 ct)).
  Proof.
    intros ha.
    induction l as [|(c & x) l ihl]; intros hb.
    +
      exists []; split; [reflexivity | intros ct []].
    +
      destruct (ha c x (hb _ (or_introl eq_refl))) as (y & hc).
      destruct (ihl (fun ct hd => hb ct (or_intror hd)))
        as (l' & hd & he).
      exists (existT _ c y :: l'); split.
      cbn; rewrite hd; reflexivity.
      intros ct [hf | hf].
      subst ct; exact hc.
      eapply he; exact hf.
  Qed.

  (* T3.7 *)
  Lemma tree_dtree :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u)
      (ks : list nat) (t : @ttree unit C unit ks),
    length ks = coins s ->
    wf_tree ks t ->
    tree_accepting_at gstep gbase ks (to_game u σ) t ->
    ∃ t' : dtree (erase cs u) ks,
      dwf (erase cs u) ks t' ∧ daccept (erase cs u) ks t'.
  Proof.
    induction u as [s A k ih | s k ih | ok]; intros σ ks t ha hb hc.
    +
      cbn in ha, hc.
      destruct (ih (projT1 σ) (projT2 σ) ks t ha hb hc) as (t' & hd & he).
      exists (existT _ (projT1 σ) t'); split; assumption.
    +
      destruct ks as [|k₁ ks]; cbn in ha; [discriminate |].
      destruct t as (a & l).
      cbn in hb, hc.
      destruct hb as (hb & hd & he).
      rewrite Forall_forall in he, hc.
      destruct (list_pair_sig
        (fun c => dtree (erase cs (k c)) ks)
        (fun c x => wf_tree ks x ∧
          tree_accepting_at gstep gbase ks (to_game (k c) (σ c)) x)
        (fun c y => dwf (erase cs (k c)) ks y ∧
                    daccept (erase cs (k c)) ks y)
        (fun c x hf => ih c (σ c) ks x ltac:(lia) (proj1 hf) (proj2 hf))
        l (fun cx hf => conj (he cx hf) (hc cx hf))) as (l' & hf & hg).
      exists l'; cbn; split; [split; [| split] |].
      ++
        pose proof (f_equal (@length C) hf) as hl.
        rewrite !length_map in hl; exact (eq_trans hl hb).
      ++
        refine (eq_ind_r (fun m => NoDup m) hd _); exact hf.
      ++
        intros ct hh; exact (proj1 (hg ct hh)).
      ++
        intros ct hh; exact (proj2 (hg ct hh)).
    +
      destruct ks as [|k₁ ks]; cbn in ha; [| discriminate].
      cbn in hc |- *.
      exists tt; split; [exact I | exact hc].
  Qed.

  Lemma extractable_dtree :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u) (ks : list nat),
    length ks = coins s ->
    extractable gstep gbase ks (to_game u σ) ->
    ∃ t' : dtree (erase cs u) ks,
      dwf (erase cs u) ks t' ∧ daccept (erase cs u) ks t'.
  Proof.
    intros * ha (t & hb & hc).
    eapply tree_dtree; eassumption.
  Qed.

  Lemma prob_of_an_event_ext {X : Type} :
    ∀ (e e' : X -> bool) (xs : dist X),
    (∀ a, e a = e' a) ->
    prob_of_an_event e xs = prob_of_an_event e' xs.
  Proof.
    intros * ha.
    unfold prob_of_an_event, list_of_events.
    f_equal.
    eapply filter_ext.
    intros (a, p); eapply ha.
  Qed.

  (* T3.8: the knowledge error of a shape, from its arities. *)
  Theorem proto_knowledge_error :
    ∀ (s : list dir) (u : uproto C s) (ks : list nat) (R : Prop)
      (hne : cvectors cs (length ks) <> []),
    NoDup cs -> length ks = coins s ->
    Forall (fun k => 1 <= k ∧ k <= length cs) ks ->
    proto_sound (erase cs u) ks R -> ¬ R ->
    ∀ σ : strategy u,
    leq (prob_of_an_event (run u σ)
          (uniform_with_replacement (cvectors cs (length ks)) hne))
        {| num := Nat.pow (length cs) (length ks) - kerr cs ks;
           denum := Pos.of_nat (Nat.pow (length cs) (length ks)) |}
      = true.
  Proof.
    intros * ha hb hc hd he σ.
    rewrite (prob_of_an_event_ext (run u σ)
      (runs gstep gbase ustrat ustrat ks (to_game u σ) [])).
    2: { intro v; symmetry; eapply runs_embed; exact hb. }
    eapply (knowledge_error_not_extractable gstep gbase cs ha
      ustrat ustrat ks (to_game u σ) hne hc).
    intro hf.
    destruct (extractable_dtree s u σ ks hb hf) as (t & hg & hh).
    eapply he, (hd t hg hh).
  Qed.

  (* ---------------- Extractor success ---------------- *)

  Context {Cdec : ∀ x y : C, {x = y} + {x <> y}}.

  (* The prover's acceptance rate: accepted coin vectors over all. *)
  Definition proto_eps {s : list dir} (u : uproto C s)
    (σ : strategy u) : Q :=
    (qn (length (filter (run u σ) (cvectors cs (coins s)))) /
     qpow (qn (length cs)) (coins s))%Q.

  Lemma eps_embed :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u) (ks : list nat),
    length ks = coins s ->
    eps gstep gbase cs ustrat ustrat ks (to_game u σ) [] = proto_eps u σ.
  Proof.
    intros * ha.
    unfold eps, proto_eps, ncount.
    rewrite ha.
    rewrite (filter_ext _ (run u σ)).
    reflexivity.
    intro v; eapply runs_embed; exact ha.
  Qed.

  (* T3.10: the tree-finding extractor of Attema-Cramer's Lemma 3,
     run against the shape and a deterministic prover. *)
  Theorem proto_extractor_success :
    ∀ (s : list dir) (u : uproto C s) (σ : strategy u) (ks : list nat),
    NoDup cs -> 0 < length cs -> length ks = coins s ->
    Forall (fun k => 1 <= k ∧ k <= length cs) ks ->
    (shift_pow (kappa (qn (length cs)) ks) (Kprod ks) (proto_eps u σ) <=
     esucc (Cdec := Cdec) gstep gbase cs ustrat ustrat ks
       (to_game u σ) [])%Q.
  Proof.
    intros * ha hb hc hd.
    rewrite <-(eps_embed s u σ ks hc).
    eapply (esucc_lower (Cdec := Cdec) gstep gbase cs ha hb
      ustrat ustrat ks (to_game u σ) [] hd).
  Qed.

End Knowledge.

(* ---------------- Instances ---------------- *)

Section Instances.

  Context {C : Type} (lc : list C).

  Definition upkg (P : sigma_pkg C) : uproto C [P2V; V2P; P2V] :=
    USend (pk_ann P) (fun a =>
    UCoin (fun c =>
    USend (pk_resp P) (fun z =>
    UDone (pk_verify P a c z)))).

  Lemma erase_upkg :
    ∀ P : sigma_pkg C, erase lc (upkg P) = pkg_proto lc P.
  Proof.
    intros P; reflexivity.
  Qed.

  (* T3.9: a package with no witness is accepted with probability at
     most 1/|lc|. *)
  Theorem pkg_knowledge_error :
    ∀ (P : sigma_pkg C) (hne : cvectors lc 1 <> []),
    NoDup lc -> 2 <= length lc ->
    ¬ (∃ w : pk_wit P, pk_rel P w) ->
    ∀ σ : strategy (upkg P),
    leq (prob_of_an_event (run (upkg P) σ)
          (uniform_with_replacement (cvectors lc 1) hne))
        {| num := 1; denum := Pos.of_nat (length lc) |} = true.
  Proof.
    intros * ha hb hc σ.
    pose proof (proto_knowledge_error lc _ (upkg P) [2]
      (∃ w : pk_wit P, pk_rel P w) hne ha eq_refl
      ltac:(constructor; [split; lia | constructor])
      (pkg_proto_sound lc P) hc σ) as hd.
    cbn [length Nat.pow kerr fold_right] in hd.
    replace (length lc * 1 - (length lc - 2 + 1) * 1) with 1 in hd
      by lia.
    replace (length lc * 1) with (length lc) in hd by lia.
    exact hd.
  Qed.

  Context (P : sigma_pkg C).
  Context (Q : pk_ann P * C * pk_resp P -> sigma_pkg C).

  Definition useq : uproto C [P2V; V2P; P2V; P2V; V2P; P2V] :=
    USend (pk_ann P) (fun a =>
    UCoin (fun c =>
    USend (pk_resp P) (fun z =>
    USend (pk_ann (Q (a, c, z))) (fun a' =>
    UCoin (fun d =>
    USend (pk_resp (Q (a, c, z))) (fun z' =>
    UDone (pk_verify P a c z && pk_verify (Q (a, c, z)) a' d z'))))))).

  Lemma erase_useq : erase lc useq = seq_proto P Q lc lc.
  Proof.
    reflexivity.
  Qed.

  (* T3.9: sequential composition at [2; 2].  If P has no witness, or
     no accepting transcript of P selects a true statement, a prover
     wins on at most |lc|² − (|lc| − 1)² of the |lc|² coin pairs. *)
  Theorem seq_knowledge_error :
    ∀ (hne : cvectors lc 2 <> []),
    NoDup lc -> 2 <= length lc ->
    ¬ ((∃ w : pk_wit P, pk_rel P w) ∧
       ∃ (a : pk_ann P) (c : C) (z : pk_resp P),
         pk_verify P a c z = true ∧
         ∃ w' : pk_wit (Q (a, c, z)), pk_rel (Q (a, c, z)) w') ->
    ∀ σ : strategy useq,
    leq (prob_of_an_event (run useq σ)
          (uniform_with_replacement (cvectors lc 2) hne))
        {| num := length lc * length lc -
                  (length lc - 1) * (length lc - 1);
           denum := Pos.of_nat (length lc * length lc) |} = true.
  Proof.
    intros * ha hb hc σ.
    pose proof (proto_knowledge_error lc _ useq [2; 2] _ hne ha eq_refl
      ltac:(repeat constructor; lia)
      (seq_proto_sound P Q lc lc) hc σ) as hd.
    cbn [length Nat.pow kerr fold_right] in hd.
    replace (length lc * (length lc * 1)) with (length lc * length lc)
      in hd by lia.
    replace ((length lc - 2 + 1) * ((length lc - 2 + 1) * 1)) with
      ((length lc - 1) * (length lc - 1)) in hd.
    exact hd.
    replace (length lc - 2 + 1) with (length lc - 1) by lia.
    lia.
  Qed.

End Instances.
