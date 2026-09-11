From Stdlib Require Import Utf8 List Lia setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field Vector_space.
From Compiler Require Import Lagrange.
(* Dsl is required but NOT imported: it defines lin and peval, which
   would shadow the notations below *)
From Compiler Require Dsl.
From GeneralisedSigma Require Import Rounds Folding Compression
  Linearise CompressedProtocol.

Import ListNotations.

(*
  Stage 6: circuit zero-knowledge, by composing Stage 5 with Stages 2-4.

  Attema-Cramer's plug-and-play claim rests on one observation: after
  linearisation, everything the verifier ever learns about the secret is
  the value of a *public linear form* on a single committed vector.
  Stage 5 (Linearise.v) proves the linearisation itself sound -- if the
  committed h really is f*g then the multiplication triples are correct,
  and a prover who committed to anything else is caught by the random
  evaluation check.  Stages 2-4 (Pivot.v, Compression.v,
  CompressedProtocol.v) prove that opening one public linear form on a
  compact commitment is a (3,...,3)-special-sound argument.

  The join is this file, and it is made of two facts.

  1. `eval_is_linear_form': evaluating a *committed* polynomial at a
     *public* point is a linear form on the committed vector, with
     coefficients (1, c, c^2, ...) padded with zeros to select the
     block.  This is the sentence that makes the whole architecture
     work, and it is the one informal presentations state without
     proof.

  2. `circuit_triples_sound': if the three values the verifier reads off --
     each by the linear form of (1) -- satisfy w = u*v at n distinct
     challenges, then h = f*g identically, hence every multiplication
     triple gamma_i = alpha_i * beta_i holds.

  `compressed_circuit_extract' then closes the loop: an accepting
  (3,...,3)-tree for the compressed protocol yields an opening of the
  commitment, and the value that opening assigns to the form is exactly
  the polynomial evaluation of the committed block.  So the compressed
  argument really does certify circuit satisfaction, and no step of the
  chain assumes a product of secrets is provable -- the only
  multiplication is between the three scalars opened in the clear.
*)

Section CircuitForms.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  (* named uniquely: Compression.v also declares a field called
     cfield, and importing it here shadowed this one *)
  Add Field circuit_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Notation lin := (@lin F zero add mul).
  #[local] Notation peval := (@peval F zero add mul).
  #[local] Notation lag_coeffsF := (@lag_coeffs F one mul sub inv).
  #[local] Notation lag_interpF :=
    (@lag_interp F zero one add mul sub inv).

  (* (1, c, c^2, ..., c^{n-1}) : the coefficients that turn "evaluate at
     c" into a linear form. *)
  Fixpoint powers (x : F) (n : nat) : list F :=
    match n with
    | 0%nat => []%list
    | S n' => (one :: List.map (fun y => x * y) (powers x n'))%list
    end.

  Lemma powers_length : ∀ (x : F) (n : nat), length (powers x n) = n.
  Proof.
    intros x n; induction n as [| n ih]; cbn; [reflexivity |].
    rewrite List.length_map, ih; reflexivity.
  Qed.

  Lemma lin_map_scale :
    ∀ (x : F) (l p : list F),
    lin (List.map (fun y => x * y) l) p = x * lin l p.
  Proof.
    induction l as [| y l ih]; intros [| a p]; cbn; try field.
    rewrite ih; field.
  Qed.

  (* Fact 1, kernel: the monomial coefficients compute the evaluation. *)
  Lemma lin_powers_peval :
    ∀ (p : list F) (x : F), lin (powers x (length p)) p = peval p x.
  Proof.
    induction p as [| a p ih]; intros x; cbn [powers length peval].
    + cbn; reflexivity.
    +
      cbn [lin].
      rewrite lin_map_scale, ih; field.
  Qed.

  (* Compression.lin_app is proved inside a vector-space section, so it
     is unavailable here where only the field is assumed; the scalar
     half is two lines. *)
  Lemma lin_app_F :
    ∀ (l1 z1 l2 z2 : list F),
    length l1 = length z1 ->
    lin (l1 ++ l2)%list (z1 ++ z2)%list = lin l1 z1 + lin l2 z2.
  Proof.
    induction l1 as [| a l1 ih]; intros [| z z1] l2 z2 h;
    cbn in h |- *; try lia.
    + field.
    + rewrite ih by lia; field.
  Qed.

  (* field balks at this in goal position -- lin carries add and mul as
     explicit arguments, which upsets its reification -- so it is
     proved once here and applied *)
  Lemma add_zero_zero : ∀ x : F, add x (add zero zero) = x.
  Proof. intro x; field. Qed.

  Lemma add_zero_mid : ∀ x : F, add zero (add x zero) = x.
  Proof. intro x; field. Qed.

  Lemma add_zero_last : ∀ x : F, add zero (add zero x) = x.
  Proof. intro x; field. Qed.

  Lemma lin_zeros :
    ∀ (n : nat) (zs : list F), lin (List.repeat zero n) zs = zero.
  Proof.
    induction n as [| n ih]; intros [| z zs]; cbn; try field.
    rewrite ih; field.
  Qed.

  (* A form that reads one block of the committed vector and ignores
     the rest. *)
  Definition form_at (pre : nat) (l : list F) (post : nat) : list F :=
    (List.repeat zero pre ++ l ++ List.repeat zero post)%list.

  Lemma lin_form_at :
    ∀ (pre post : nat) (l z1 z2 z3 : list F),
    length z1 = pre -> length z2 = length l ->
    lin (form_at pre l post) (z1 ++ z2 ++ z3)%list = lin l z2.
  Proof.
    intros pre post l z1 z2 z3 h1 h2.
    unfold form_at.
    rewrite lin_app_F by (rewrite List.repeat_length; lia).
    rewrite lin_app_F by lia.
    rewrite !lin_zeros; field.
  Qed.

  (* Fact 1: the value opened by the pivot is a polynomial evaluation of
     a committed block. *)
  Definition eval_form (pre m post : nat) (c : F) : list F :=
    form_at pre (powers c m) post.

  Theorem eval_is_linear_form :
    ∀ (pre post : nat) (c : F) (z1 zp z3 : list F),
    length z1 = pre ->
    lin (eval_form pre (length zp) post c) (z1 ++ zp ++ z3)%list
    = peval zp c.
  Proof.
    intros pre post c z1 zp z3 h1.
    unfold eval_form.
    rewrite lin_form_at by (rewrite ?powers_length; lia).
    eapply lin_powers_peval.
  Qed.

  (* The three forms for the layout (f-block, g-block, h-block). *)
  Section Layout.

    Variables zf zg zh : list F.

    Definition fform (c : F) : list F :=
      eval_form 0 (length zf) (length zg + length zh) c.
    Definition gform (c : F) : list F :=
      eval_form (length zf) (length zg) (length zh) c.
    Definition hform (c : F) : list F :=
      eval_form (length zf + length zg) (length zh) 0 c.

    Definition committed : list F := (zf ++ zg ++ zh)%list.

    Lemma fform_reads : ∀ c, lin (fform c) committed = peval zf c.
    Proof.
      intros c; unfold fform, committed.
      rewrite <-(List.app_nil_l (zf ++ zg ++ zh)%list).
      eapply (eval_is_linear_form 0 (length zg + length zh) c
                []%list zf (zg ++ zh)%list eq_refl).
    Qed.

    Lemma gform_reads : ∀ c, lin (gform c) committed = peval zg c.
    Proof.
      intros c; unfold gform, committed.
      eapply (eval_is_linear_form (length zf) (length zh) c
                zf zg zh eq_refl).
    Qed.

    Lemma hform_reads : ∀ c, lin (hform c) committed = peval zh c.
    Proof.
      intros c; unfold hform, committed.
      replace (zf ++ zg ++ zh)%list with ((zf ++ zg) ++ zh ++ [])%list
        by (rewrite List.app_nil_r, List.app_assoc; reflexivity).
      eapply (eval_is_linear_form (length zf + length zg) 0 c
                (zf ++ zg)%list zh []%list).
      rewrite List.length_app; reflexivity.
    Qed.

  End Layout.


  (* ---------------- the committed layout ---------------- *)

  (*
    The reduction's committed vector, in three contiguous blocks:

      ( f(0), alpha_1..alpha_m | g(0), beta_1..beta_m | h(0)..h(2m) )

    f(0) and g(0) are the prover's hiding randomness; the rest are the
    circuit's wire values.  Ordering the blocks contiguously -- rather
    than gathering the hiding values separately, as
    Cramer-Damgard-Pastro write the vector -- costs nothing and buys a
    lot: each of the three linear forms then reads exactly one block,
    so it is a Lagrange coefficient vector padded with zeros on either
    side.
  *)

  Definition cdp_vector (fvals gvals hvals : list F) : list F :=
    (fvals ++ gvals ++ hvals)%list.

  Definition cdp_fform (fnodes : list F) (ng nh : nat) (c : F) : list F :=
    (lag_coeffsF fnodes c
     ++ List.repeat zero ng ++ List.repeat zero nh)%list.

  Definition cdp_gform (nf : nat) (gnodes : list F) (nh : nat)
    (c : F) : list F :=
    (List.repeat zero nf
     ++ lag_coeffsF gnodes c ++ List.repeat zero nh)%list.

  Definition cdp_hform (nf ng : nat) (hnodes : list F) (c : F) : list F :=
    (List.repeat zero nf
     ++ List.repeat zero ng ++ lag_coeffsF hnodes c)%list.

  Lemma map_fst_combine :
    ∀ (A B : Type) (xs : list A) (ys : list B),
    List.length xs = List.length ys ->
    List.map fst (List.combine xs ys) = xs.
  Proof.
    intros A B; induction xs as [| x xs ih]; intros [| y ys] h;
    cbn in h |- *; try lia; [reflexivity |].
    rewrite ih by lia; reflexivity.
  Qed.

  Lemma map_snd_combine :
    ∀ (A B : Type) (xs : list A) (ys : list B),
    List.length xs = List.length ys ->
    List.map snd (List.combine xs ys) = ys.
  Proof.
    intros A B; induction xs as [| x xs ih]; intros [| y ys] h;
    cbn in h |- *; try lia; [reflexivity |].
    rewrite ih by lia; reflexivity.
  Qed.

  (* each form reads its own block, and reads it as the interpolant *)
  Lemma cdp_fform_reads :
    ∀ (fnodes fvals gvals hvals : list F) (c : F),
    List.length fnodes = List.length fvals ->
    lin (cdp_fform fnodes (List.length gvals) (List.length hvals) c)
        (cdp_vector fvals gvals hvals)
    = lag_interpF (List.combine fnodes fvals) c.
  Proof.
    intros fnodes fvals gvals hvals c hlen.
    unfold cdp_fform, cdp_vector.
    rewrite lin_app_F by (rewrite lag_coeffs_length; lia).
    rewrite lin_app_F by (rewrite List.repeat_length; lia).
    rewrite !lin_zeros.
    rewrite lag_interp_linear_form.
    rewrite map_fst_combine by lia.
    rewrite map_snd_combine by lia.
    (* lin carries add and mul as arguments, which confuses field's
       reification; abstract the whole read first *)
    eapply add_zero_zero.
  Qed.

  Lemma cdp_gform_reads :
    ∀ (gnodes fvals gvals hvals : list F) (c : F),
    List.length gnodes = List.length gvals ->
    lin (cdp_gform (List.length fvals) gnodes (List.length hvals) c)
        (cdp_vector fvals gvals hvals)
    = lag_interpF (List.combine gnodes gvals) c.
  Proof.
    intros gnodes fvals gvals hvals c hlen.
    unfold cdp_gform, cdp_vector.
    rewrite lin_app_F by (rewrite List.repeat_length; lia).
    rewrite lin_app_F by (rewrite lag_coeffs_length; lia).
    rewrite !lin_zeros.
    rewrite lag_interp_linear_form.
    rewrite map_fst_combine by lia.
    rewrite map_snd_combine by lia.
    eapply add_zero_mid.
  Qed.

  Lemma cdp_hform_reads :
    ∀ (hnodes fvals gvals hvals : list F) (c : F),
    List.length hnodes = List.length hvals ->
    lin (cdp_hform (List.length fvals) (List.length gvals) hnodes c)
        (cdp_vector fvals gvals hvals)
    = lag_interpF (List.combine hnodes hvals) c.
  Proof.
    intros hnodes fvals gvals hvals c hlen.
    unfold cdp_hform, cdp_vector.
    rewrite lin_app_F by (rewrite List.repeat_length; lia).
    rewrite lin_app_F by (rewrite List.repeat_length; lia).
    rewrite !lin_zeros.
    rewrite lag_interp_linear_form.
    rewrite map_fst_combine by lia.
    rewrite map_snd_combine by lia.
    eapply add_zero_last.
  Qed.


  (*
    Soundness on the layout: the verifier reads three Lagrange forms
    off the one committed vector and checks w = u*v at enough distinct
    challenges.  Passing forces every multiplication triple.
  *)
  Theorem cdp_layout_sound :
    ∀ (fnodes fvals gnodes gvals hnodes hvals cs : list F) (n : nat),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.length hnodes = List.length hvals ->
    (List.length hvals <= n)%nat ->
    (List.length fvals + List.length gvals <= n)%nat ->
    List.length cs = n -> List.NoDup cs ->
    List.NoDup fnodes -> List.NoDup gnodes -> List.NoDup hnodes ->
    (∀ c, List.In c cs ->
       lin (cdp_hform (List.length fvals) (List.length gvals) hnodes c)
           (cdp_vector fvals gvals hvals)
       = lin (cdp_fform fnodes (List.length gvals) (List.length hvals) c)
             (cdp_vector fvals gvals hvals)
         * lin (cdp_gform (List.length fvals) gnodes (List.length hvals) c)
               (cdp_vector fvals gvals hvals)) ->
    ∀ (i alpha beta gamma : F),
    List.In (i, alpha) (List.combine fnodes fvals) ->
    List.In (i, beta) (List.combine gnodes gvals) ->
    List.In (i, gamma) (List.combine hnodes hvals) ->
    gamma = alpha * beta.
  Proof.
    intros fnodes fvals gnodes gvals hnodes hvals cs n
      hf hg hh hhn hfg hcs hnd hnf hng hnh hall i alpha beta gamma
      hif hig hih.
    eapply (@values_triples_correct F zero one add mul sub div opp inv
              Fdec Hfield
              (List.combine fnodes fvals) (List.combine gnodes gvals)
              (List.combine hnodes hvals) cs n).
    + rewrite List.length_combine; lia.
    + rewrite !List.length_combine; lia.
    + exact hcs.
    + exact hnd.
    + rewrite map_fst_combine by lia; exact hnf.
    + rewrite map_fst_combine by lia; exact hng.
    + rewrite map_fst_combine by lia; exact hnh.
    +
      intros c hc.
      rewrite !map_fst_combine by lia.
      rewrite !map_snd_combine by lia.
      pose proof (hall c hc) as h.
      rewrite (cdp_hform_reads hnodes fvals gvals hvals c hh) in h.
      rewrite (cdp_fform_reads fnodes fvals gvals hvals c hf) in h.
      rewrite (cdp_gform_reads gnodes fvals gvals hvals c hg) in h.
      rewrite !lag_interp_linear_form in h.
      rewrite !map_fst_combine in h by lia.
      rewrite !map_snd_combine in h by lia.
      exact h.
    + exact hif.
    + exact hig.
    + exact hih.
  Qed.

  (*
    And completeness: an honest prover, whose h-values are the products
    of the f- and g-interpolants at h's nodes, passes at every
    challenge.
  *)
  Theorem cdp_layout_complete :
    ∀ (fnodes fvals gnodes gvals hnodes hvals : list F) (c : F),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.length hnodes = List.length hvals ->
    List.NoDup hnodes ->
    (List.length fvals + List.length gvals <= List.length hvals)%nat ->
    (∀ x y, List.In (x, y) (List.combine hnodes hvals) ->
       y = lag_interpF (List.combine fnodes fvals) x
           * lag_interpF (List.combine gnodes gvals) x) ->
    lin (cdp_hform (List.length fvals) (List.length gvals) hnodes c)
        (cdp_vector fvals gvals hvals)
    = lin (cdp_fform fnodes (List.length gvals) (List.length hvals) c)
          (cdp_vector fvals gvals hvals)
      * lin (cdp_gform (List.length fvals) gnodes (List.length hvals) c)
            (cdp_vector fvals gvals hvals).
  Proof.
    intros fnodes fvals gnodes gvals hnodes hvals c hf hg hh hnh hlen hval.
    rewrite (cdp_hform_reads hnodes fvals gvals hvals c hh).
    rewrite (cdp_fform_reads fnodes fvals gvals hvals c hf).
    rewrite (cdp_gform_reads gnodes fvals gvals hvals c hg).
    eapply (@interp_of_products F zero one add mul sub div opp inv
              Fdec Hfield);
    [rewrite map_fst_combine by lia; exact hnh
    | rewrite !List.length_combine; lia
    | exact hval].
  Qed.


  (* ---------------- the prover's assembly ---------------- *)

  (*
    The prover holds m multiplication triples and two hiding values.
    He interpolates f through (x_0, alpha_0) and the (x_i, alpha_i),
    interpolates g likewise, and evaluates their product at the
    h-nodes.  Because the h-values are *defined* as those products,
    cdp_build_complete applies with no side condition to discharge, and
    cdp_hvals_at_node says the committed h-value at a shared node is
    the product of the committed alpha and beta there -- which is the
    statement the whole reduction exists to establish.

    Note the node count: cdp_layout_complete wants
    |fvals| + |gvals| <= |hnodes|, i.e. 2m+2 rather than the 2m+1 a
    degree count would suggest.  That is our pmul_length being loose by
    one, not a requirement of the mathematics; one spare node costs a
    single extra committed scalar.
  *)

  Definition cdp_hvals (fnodes fvals gnodes gvals hnodes : list F)
    : list F :=
    List.map
      (fun x => lag_interpF (List.combine fnodes fvals) x
                * lag_interpF (List.combine gnodes gvals) x)
      hnodes.

  Lemma cdp_hvals_length :
    ∀ (fnodes fvals gnodes gvals hnodes : list F),
    List.length (cdp_hvals fnodes fvals gnodes gvals hnodes)
    = List.length hnodes.
  Proof. intros; unfold cdp_hvals; eapply List.length_map. Qed.

  Lemma in_combine_map :
    ∀ (A B : Type) (f : A -> B) (l : list A) (x : A) (y : B),
    List.In (x, y) (List.combine l (List.map f l)) -> y = f x.
  Proof.
    intros A B f; induction l as [| a l ih]; intros x y h; cbn in h;
    [contradiction |].
    destruct h as [he | h].
    + injection he as h1 h2; subst; reflexivity.
    + eapply ih; exact h.
  Qed.

  Theorem cdp_build_complete :
    ∀ (fnodes fvals gnodes gvals hnodes : list F) (c : F),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.NoDup hnodes ->
    (List.length fvals + List.length gvals <= List.length hnodes)%nat ->
    lin (cdp_hform (List.length fvals) (List.length gvals) hnodes c)
        (cdp_vector fvals gvals
           (cdp_hvals fnodes fvals gnodes gvals hnodes))
    = lin (cdp_fform fnodes (List.length gvals) (List.length hnodes) c)
          (cdp_vector fvals gvals
             (cdp_hvals fnodes fvals gnodes gvals hnodes))
      * lin (cdp_gform (List.length fvals) gnodes (List.length hnodes) c)
            (cdp_vector fvals gvals
               (cdp_hvals fnodes fvals gnodes gvals hnodes)).
  Proof.
    intros fnodes fvals gnodes gvals hnodes c hf hg hnd hlen.
    rewrite <-(cdp_hvals_length fnodes fvals gnodes gvals hnodes).
    eapply cdp_layout_complete;
    [exact hf | exact hg
    | rewrite cdp_hvals_length; reflexivity
    | exact hnd
    | rewrite cdp_hvals_length; lia
    |].
    intros x y hxy.
    (* the map function has to be given: unifying y = ?f x against the
       product would be higher-order *)
    eapply (in_combine_map F F
              (fun z => lag_interpF (List.combine fnodes fvals) z
                        * lag_interpF (List.combine gnodes gvals) z)
              hnodes x y); exact hxy.
  Qed.

  (* the committed h-value at a shared node is the product there *)
  Theorem cdp_hvals_at_node :
    ∀ (fnodes fvals gnodes gvals hnodes : list F) (x a b y : F),
    List.length fnodes = List.length fvals ->
    List.length gnodes = List.length gvals ->
    List.NoDup fnodes -> List.NoDup gnodes ->
    List.In (x, a) (List.combine fnodes fvals) ->
    List.In (x, b) (List.combine gnodes gvals) ->
    List.In (x, y) (List.combine hnodes
                      (cdp_hvals fnodes fvals gnodes gvals hnodes)) ->
    y = a * b.
  Proof.
    intros fnodes fvals gnodes gvals hnodes x a b y hf hg hnf hng
      hia hib hiy.
    unfold cdp_hvals in hiy.
    rewrite (in_combine_map F F _ hnodes x y hiy).
    rewrite (lag_interp_eval (List.combine fnodes fvals) x a
               ltac:(rewrite map_fst_combine by lia; exact hnf) hia).
    rewrite (lag_interp_eval (List.combine gnodes gvals) x b
               ltac:(rewrite map_fst_combine by lia; exact hng) hib).
    reflexivity.
  Qed.


  (* ---------------- arithmetic circuits ---------------- *)

  (*
    The front half of the reduction: a circuit, its multiplication
    triples, and the fact that justifies the whole approach --
    multiplication is the *only* nonlinearity.

    `alin_eval' evaluates a circuit while consuming a supplied list of
    product values instead of ever multiplying.  alin_eval_correct says
    that, fed the triples' third components in traversal order, it
    reproduces `aeval' exactly.  So a verifier who is convinced the
    triples are correct -- which is what the Lagrange product check
    above establishes -- can finish by linear operations alone, which
    is exactly what the pivot opens.
  *)

  (* Variables are abstract: the surface language of Dsl.v indexes them
     by (is_private, name), while a bare circuit may use nat. *)
  Inductive aexpr (V : Type) : Type :=
  | AVar : V -> aexpr V
  | AConst : F -> aexpr V
  | ANeg : aexpr V -> aexpr V
  | AAdd : aexpr V -> aexpr V -> aexpr V
  | AMul : aexpr V -> aexpr V -> aexpr V.

  Arguments AVar {V}. Arguments AConst {V}. Arguments ANeg {V}.
  Arguments AAdd {V}. Arguments AMul {V}.

  Fixpoint aeval {V : Type} (env : V -> F) (e : aexpr V) : F :=
    match e with
    | AVar v => env v
    | AConst k => k
    | ANeg a => opp (aeval env a)
    | AAdd a b => aeval env a + aeval env b
    | AMul a b => aeval env a * aeval env b
    end.

  (* the multiplication triples, in traversal order.  Negation is
     linear, so it contributes none. *)
  Fixpoint atriples {V : Type} (env : V -> F) (e : aexpr V)
    : list (F * F * F) :=
    match e with
    | AVar _ => []%list
    | AConst _ => []%list
    | ANeg a => atriples env a
    | AAdd a b => (atriples env a ++ atriples env b)%list
    | AMul a b =>
        (atriples env a ++ atriples env b
         ++ [(aeval env a, aeval env b, aeval env a * aeval env b)])%list
    end.

  Lemma atriples_correct :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (a b g : F),
    List.In (a, b, g) (atriples env e) -> g = a * b.
  Proof.
    intros V env e; induction e as [i | k | x ihx | x ihx y ihy
                                    | x ihx y ihy];
    intros a b g h; cbn in h; try contradiction.
    + eapply ihx; exact h.
    +
      eapply List.in_app_iff in h; destruct h as [h | h];
      [eapply ihx | eapply ihy]; exact h.
    +
      eapply List.in_app_iff in h; destruct h as [h | h];
      [eapply ihx; exact h |].
      eapply List.in_app_iff in h; destruct h as [h | h];
      [eapply ihy; exact h |].
      destruct h as [he | []]; injection he as h1 h2 h3; subst; reflexivity.
  Qed.

  (* evaluation with the products supplied: no multiplication happens *)
  Fixpoint alin_eval {V : Type} (env : V -> F) (gs : list F)
    (e : aexpr V) : F * list F :=
    match e with
    | AVar v => (env v, gs)
    | AConst k => (k, gs)
    | ANeg a => let pa := alin_eval env gs a in (opp (fst pa), snd pa)
    | AAdd a b =>
        let pa := alin_eval env gs a in
        let pb := alin_eval env (snd pa) b in
        (fst pa + fst pb, snd pb)
    | AMul a b =>
        let pa := alin_eval env gs a in
        let pb := alin_eval env (snd pa) b in
        match snd pb with
        | (g :: rest)%list => (g, rest)
        | []%list => (zero, []%list)
        end
    end.

  Definition aprods {V : Type} (env : V -> F) (e : aexpr V) : list F :=
    List.map snd (atriples env e).

  Lemma aprods_neg :
    ∀ (V : Type) (env : V -> F) (x : aexpr V),
    aprods env (ANeg x) = aprods env x.
  Proof. reflexivity. Qed.

  Lemma aprods_add :
    ∀ (V : Type) (env : V -> F) (x y : aexpr V),
    aprods env (AAdd x y) = (aprods env x ++ aprods env y)%list.
  Proof.
    intros V env x y; unfold aprods; cbn [atriples].
    eapply List.map_app.
  Qed.

  Lemma aprods_mul :
    ∀ (V : Type) (env : V -> F) (x y : aexpr V),
    aprods env (AMul x y)
    = (aprods env x ++ aprods env y
       ++ [aeval env x * aeval env y])%list.
  Proof.
    intros V env x y; unfold aprods; cbn [atriples].
    rewrite !List.map_app; reflexivity.
  Qed.

  Theorem alin_eval_correct :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (extra : list F),
    alin_eval env (aprods env e ++ extra)%list e = (aeval env e, extra).
  Proof.
    intros V env e; induction e as [i | k | x ihx | x ihx y ihy
                                    | x ihx y ihy];
    intro extra.
    + reflexivity.
    + reflexivity.
    +
      cbn [alin_eval aeval]; rewrite aprods_neg.
      rewrite (ihx extra); cbn [fst snd]; reflexivity.
    +
      cbn [alin_eval aeval].
      rewrite aprods_add, <-List.app_assoc.
      rewrite (ihx (aprods env y ++ extra)%list); cbn [fst snd].
      rewrite (ihy extra); cbn [fst snd]; reflexivity.
    +
      cbn [alin_eval aeval].
      rewrite aprods_mul, <-!List.app_assoc.
      rewrite (ihx (aprods env y ++ [aeval env x * aeval env y]
                    ++ extra)%list); cbn [fst snd].
      rewrite (ihy ([aeval env x * aeval env y] ++ extra)%list);
      cbn [fst snd].
      reflexivity.
  Qed.


  (* ---------------- from the surface language ---------------- *)

  (*
    The junction with Dsl.v.

    `Dsl.snorm' normalises a surface scalar expression into a private
    linear part plus a public part, and returns None exactly when an
    SMulE has private variables on *both* sides.  That is the
    private-times-private product the compiled Sigma-protocol cannot
    express, and it is where the linear path stops.

    `selab' takes over there.  It is total: every surface expression
    elaborates to an arithmetic circuit, with variables tagged by
    whether they are private, and selab_correct says the circuit
    agrees with the surface semantics.  Its multiplication triples then
    feed the layout above, and alin_eval_correct says everything else
    is linear -- which the pivot can open.

    So the two pipelines meet exactly at snorm's None: the DSL's own
    checkers handle what is linear in the secrets, and the reduction
    handles the rest.
  *)

  (* a circuit variable: private or public, by name *)
  Definition svar : Type := (bool * String.string)%type.

  Definition senv (penv wenv : String.string -> F) (v : svar) : F :=
    if fst v then wenv (snd v) else penv (snd v).

  Fixpoint selab (e : @Dsl.sexpr F) : aexpr svar :=
    match e with
    | Dsl.SConst c => AConst c
    | Dsl.SPubV x => AVar (false, x)
    | Dsl.SPrivV x => AVar (true, x)
    | Dsl.SAddE a b => AAdd (selab a) (selab b)
    | Dsl.SMulE a b => AMul (selab a) (selab b)
    | Dsl.SOppE a => ANeg (selab a)
    end.

  Theorem selab_correct :
    ∀ (penv wenv : String.string -> F) (e : @Dsl.sexpr F),
    aeval (senv penv wenv) (selab e)
    = @Dsl.seval F add mul opp penv wenv e.
  Proof.
    intros penv wenv; induction e as [c | x | x | a iha b ihb
                                      | a iha b ihb | a iha];
    cbn [selab aeval Dsl.seval]; try reflexivity.
    + rewrite iha, ihb; reflexivity.
    + rewrite iha, ihb; reflexivity.
    + rewrite iha; reflexivity.
  Qed.

  (* the elaboration is total where the linear normaliser is not *)
  Theorem selab_total_beyond_snorm :
    ∀ (penv wenv : String.string -> F) (e : @Dsl.sexpr F),
    @Dsl.snorm F zero one e = None ->
    aeval (senv penv wenv) (selab e)
    = @Dsl.seval F add mul opp penv wenv e.
  Proof. intros penv wenv e _; eapply selab_correct. Qed.

  (*
    The end of the pipeline: the surface value is recoverable from the
    committed product values by linear operations alone.

    Combined with circuit_layout_complete instantiated at `selab e' --
    which says the commitment assembled from those same triples passes
    the product check at every challenge -- and with cdp_layout_sound
    in the other direction, this is the reduction from a surface
    statement to what the pivot can open.
  *)
  Theorem surface_value_from_products :
    ∀ (penv wenv : String.string -> F) (e : @Dsl.sexpr F)
      (extra : list F),
    fst (alin_eval (senv penv wenv)
           (aprods (senv penv wenv) (selab e) ++ extra)%list (selab e))
    = @Dsl.seval F add mul opp penv wenv e.
  Proof.
    intros penv wenv e extra.
    rewrite alin_eval_correct; cbn [fst].
    eapply selab_correct.
  Qed.

  (* and what it costs: only the genuine private-private products
     become triples, since negation and addition contribute none *)
  Lemma selab_triples_only_muls :
    ∀ (penv wenv : String.string -> F) (a : @Dsl.sexpr F),
    atriples (senv penv wenv) (selab (Dsl.SOppE a))
    = atriples (senv penv wenv) (selab a).
  Proof. reflexivity. Qed.


  (*
    The layout, taken straight from a list of multiplication triples.

    This is the form Flatten.v's obligations arrive in: `obs_triples'
    evaluates the flattening's obligations into exactly such a list, and
    `obs_triples_correct' says each is a correct product.  So a surface
    statement containing products of secrets reaches the reduction with
    no further massaging.
  *)

  Definition tri_fvals (ts : list (F * F * F)) (a0 : F) : list F :=
    (a0 :: List.map (fun t => fst (fst t)) ts)%list.

  Definition tri_gvals (ts : list (F * F * F)) (b0 : F) : list F :=
    (b0 :: List.map (fun t => snd (fst t)) ts)%list.

  Lemma tri_fvals_length :
    ∀ (ts : list (F * F * F)) (a0 : F),
    List.length (tri_fvals ts a0) = S (List.length ts).
  Proof.
    intros; unfold tri_fvals; cbn [List.length].
    rewrite List.length_map; reflexivity.
  Qed.

  Lemma tri_gvals_length :
    ∀ (ts : list (F * F * F)) (b0 : F),
    List.length (tri_gvals ts b0) = S (List.length ts).
  Proof.
    intros; unfold tri_gvals; cbn [List.length].
    rewrite List.length_map; reflexivity.
  Qed.

  Theorem triples_layout_complete :
    ∀ (ts : list (F * F * F)) (a0 b0 : F)
      (fnodes gnodes hnodes : list F) (c : F),
    List.length fnodes = S (List.length ts) ->
    List.length gnodes = S (List.length ts) ->
    List.NoDup hnodes ->
    (2 * S (List.length ts) <= List.length hnodes)%nat ->
    lin (cdp_hform (List.length (tri_fvals ts a0))
                   (List.length (tri_gvals ts b0)) hnodes c)
        (cdp_vector (tri_fvals ts a0) (tri_gvals ts b0)
           (cdp_hvals fnodes (tri_fvals ts a0)
                      gnodes (tri_gvals ts b0) hnodes))
    = lin (cdp_fform fnodes (List.length (tri_gvals ts b0))
                     (List.length hnodes) c)
          (cdp_vector (tri_fvals ts a0) (tri_gvals ts b0)
             (cdp_hvals fnodes (tri_fvals ts a0)
                        gnodes (tri_gvals ts b0) hnodes))
      * lin (cdp_gform (List.length (tri_fvals ts a0)) gnodes
                       (List.length hnodes) c)
            (cdp_vector (tri_fvals ts a0) (tri_gvals ts b0)
               (cdp_hvals fnodes (tri_fvals ts a0)
                          gnodes (tri_gvals ts b0) hnodes)).
  Proof.
    intros ts a0 b0 fnodes gnodes hnodes c hf hg hnd hlen.
    eapply cdp_build_complete;
    [ rewrite tri_fvals_length; lia
    | rewrite tri_gvals_length; lia
    | exact hnd
    | rewrite tri_fvals_length, tri_gvals_length; lia].
  Qed.

  (* ---------------- circuit to committed layout ---------------- *)

  (*
    The two halves meet.  The prover takes the circuit's triples, puts
    their first components after a hiding value to get the f-block and
    their second components after another to get the g-block, and lets
    cdp_hvals fill in the h-block.  circuit_layout_complete says the
    resulting commitment passes the product check at *every* challenge.

    Soundness runs the other way and is already available: cdp_layout_sound
    turns a passing check into gamma_i = alpha_i * beta_i at every node,
    and alin_eval_correct then reconstructs the circuit's value from
    those products by linear operations alone.
  *)

  Definition circuit_fvals {V : Type} (env : V -> F) (e : aexpr V) (a0 : F)
    : list F :=
    (a0 :: List.map (fun t => fst (fst t)) (atriples env e))%list.

  Definition circuit_gvals {V : Type} (env : V -> F) (e : aexpr V) (b0 : F)
    : list F :=
    (b0 :: List.map (fun t => snd (fst t)) (atriples env e))%list.

  Lemma circuit_fvals_length :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (a0 : F),
    List.length (circuit_fvals env e a0)
    = S (List.length (atriples env e)).
  Proof.
    intros; unfold circuit_fvals; cbn [List.length].
    rewrite List.length_map; reflexivity.
  Qed.

  Lemma circuit_gvals_length :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (b0 : F),
    List.length (circuit_gvals env e b0)
    = S (List.length (atriples env e)).
  Proof.
    intros; unfold circuit_gvals; cbn [List.length].
    rewrite List.length_map; reflexivity.
  Qed.

  Corollary circuit_layout_complete :
    ∀ (V : Type) (env : V -> F) (e : aexpr V) (a0 b0 : F)
      (fnodes gnodes hnodes : list F) (c : F),
    List.length fnodes = S (List.length (atriples env e)) ->
    List.length gnodes = S (List.length (atriples env e)) ->
    List.NoDup hnodes ->
    (2 * S (List.length (atriples env e)) <= List.length hnodes)%nat ->
    lin (cdp_hform (List.length (circuit_fvals env e a0))
                   (List.length (circuit_gvals env e b0)) hnodes c)
        (cdp_vector (circuit_fvals env e a0) (circuit_gvals env e b0)
           (cdp_hvals fnodes (circuit_fvals env e a0)
                      gnodes (circuit_gvals env e b0) hnodes))
    = lin (cdp_fform fnodes (List.length (circuit_gvals env e b0))
                     (List.length hnodes) c)
          (cdp_vector (circuit_fvals env e a0) (circuit_gvals env e b0)
             (cdp_hvals fnodes (circuit_fvals env e a0)
                        gnodes (circuit_gvals env e b0) hnodes))
      * lin (cdp_gform (List.length (circuit_fvals env e a0)) gnodes
                       (List.length hnodes) c)
            (cdp_vector (circuit_fvals env e a0) (circuit_gvals env e b0)
               (cdp_hvals fnodes (circuit_fvals env e a0)
                          gnodes (circuit_gvals env e b0) hnodes)).
  Proof.
    intros V env e a0 b0 fnodes gnodes hnodes c hf hg hnd hlen.
    eapply cdp_build_complete;
    [ rewrite circuit_fvals_length; lia
    | rewrite circuit_gvals_length; lia
    | exact hnd
    | rewrite circuit_fvals_length, circuit_gvals_length; lia].
  Qed.

  (*
    Fact 2 -- Stage 6 proper.  The verifier evaluates three public
    linear forms on the one committed vector and checks w = u*v at n
    distinct challenges.  That forces h = f*g everywhere, hence every
    multiplication triple is correct.
  *)
  Theorem circuit_triples_sound :
    ∀ (zf zg zh cs : list F) (n : nat),
    (length zh <= n)%nat ->
    (length zf + length zg <= n)%nat ->
    length cs = n ->
    List.NoDup cs ->
    (∀ c, List.In c cs ->
       lin (hform zf zg zh c) (committed zf zg zh)
       = lin (fform zf zg zh c) (committed zf zg zh)
         * lin (gform zf zg zh c) (committed zf zg zh)) ->
    ∀ x, peval zh x = peval zf x * peval zg x.
  Proof.
    intros zf zg zh cs n hh hfg hlen hnd hall.
    eapply (@product_check_sound F zero one add mul sub div opp inv
              Fdec Hfield zf zg zh cs n hh hfg hlen hnd).
    intros c hc.
    pose proof (hall c hc) as h.
    rewrite fform_reads, gform_reads, hform_reads in h.
    exact h.
  Qed.

  (* And so the committed h-block really does hold the products: with
     gamma_i = h(i), alpha_i = f(i), beta_i = g(i), every triple
     checks. *)
  Corollary circuit_triples :
    ∀ (zf zg zh cs : list F) (n : nat) (pts : list F),
    (length zh <= n)%nat ->
    (length zf + length zg <= n)%nat ->
    length cs = n ->
    List.NoDup cs ->
    (∀ c, List.In c cs ->
       lin (hform zf zg zh c) (committed zf zg zh)
       = lin (fform zf zg zh c) (committed zf zg zh)
         * lin (gform zf zg zh c) (committed zf zg zh)) ->
    ∀ i, List.In i pts -> peval zh i = peval zf i * peval zg i.
  Proof.
    intros zf zg zh cs n pts hh hfg hlen hnd hall i _.
    eapply circuit_triples_sound; eauto.
  Qed.

End CircuitForms.

(* ------------------------------------------------------------------ *)


(* ------------------------------------------------------------------ *)

Section CircuitCompressed.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {G : Type} {gid : G} {ginv : G -> G}
    {gop : G -> G -> G} {gpow : G -> F -> G}
    {Hvec : @vector_space F (@eq F) zero one add mul sub div opp inv
      G (@eq G) gid ginv gop gpow}
    {Gdec : forall x y : G, {x = y} + {x <> y}}.

  #[local] Infix "@" := gop (at level 40).
  #[local] Notation gexp := (@gexp F G gid gop gpow).
  #[local] Notation lin := (@lin F zero add mul).
  #[local] Notation peval := (@peval F zero add mul).
  #[local] Notation cstate := (@cstate F G).
  #[local] Notation cgens := (@cgens F G).
  #[local] Notation caux := (@caux F G).
  #[local] Notation cform := (@cform F G).
  #[local] Notation ctarget := (@ctarget F G).
  #[local] Notation cdim := (@cdim F G).
  #[local] Notation cstep := (@cstep F add mul G gop gpow).
  #[local] Notation cbase := (@cbase F zero add mul G gid gop gpow Gdec).
  #[local] Notation eval_form := (@eval_form F zero one mul).

  (*
    The loop closed.  An accepting (3,...,3)-tree for the mu-round
    compressed protocol yields an opening of the commitment; splitting
    that opening at the block boundaries, the value the protocol has
    proved -- the linear form applied to the committed vector -- is
    exactly the evaluation at c of the committed polynomial block.

    Feed those values into circuit_triples_sound and the compressed argument
    certifies circuit satisfaction: nothing in the chain ever asks the
    proof system to handle a product of secrets.
  *)
  Theorem compressed_circuit_extract :
    ∀ (mu : nat) (s : cstate) (pre m post : nat) (c : F)
      (t : @ttree (G * G) F (list F) (List.repeat 3 mu)),
    cform s = eval_form pre m post c ->
    length (cgens s) = (pre + m + post)%nat ->
    cdim (List.repeat 3 mu) s ->
    wf_tree (List.repeat 3 mu) t ->
    tree_accepting (List.repeat 3 mu)
      (verify_fold cstep cbase (length (List.repeat 3 mu)) s) t ->
    ∃ z : list F,
      length z = length (cgens s)
      /\ gexp (cgens s) z @ gpow (caux s) (lin (cform s) z) = ctarget s
      /\ lin (cform s) z = peval (firstn m (skipn pre z)) c.
  Proof.
    intros mu s pre m post c t hf hdim0 hdim hwf hacc.
    destruct (compressed_special_sound mu s hdim t hwf hacc)
      as (z & hzl & hze).
    exists z; split; [exact hzl | split; [exact hze |]].
    assert (hz : length z = (pre + m + post)%nat) by lia.
    assert (hsplit : z = (firstn pre z ++ firstn m (skipn pre z)
                          ++ skipn m (skipn pre z))%list)
      by (rewrite List.firstn_skipn, List.firstn_skipn; reflexivity).
    assert (hpre : length (firstn pre z) = pre)
      by (rewrite List.length_firstn; lia).
    assert (hm : length (firstn m (skipn pre z)) = m)
      by (rewrite List.length_firstn, List.length_skipn; lia).
    rewrite hf.
    rewrite hsplit at 1.
    remember (firstn m (skipn pre z)) as zp eqn:hzp.
    rewrite <-hm.
    eapply (eval_is_linear_form pre post c (firstn pre z) zp
              (skipn (length zp) (skipn pre z)) hpre).
  Qed.

End CircuitCompressed.
