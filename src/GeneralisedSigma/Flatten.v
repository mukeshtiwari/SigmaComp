From Stdlib Require Import Utf8 List Lia String
  setoid_ring.Field.
From Algebra Require Import Hierarchy Group Monoid
  Ring Integral_domain Field.
From Compiler Require Import Dsl VarType.

Import ListNotations.

(*
  The wiring between the two pipelines.

  Dsl.snorm normalises a surface scalar expression into a private
  linear part plus a public part, and fails on exactly one thing: an
  SMulE whose two sides both mention private variables.  That is the
  product of secrets the compiled Sigma-protocol cannot express.

  The standard move fixes it.  Replace each such product by a *fresh
  private variable*, and record the obligation that the fresh variable
  equals the product.  What is left is linear in the (now larger)
  secret vector, so the existing compiler handles it unchanged
  (`flat_snorm'), and the obligations are exactly the multiplication
  triples the linearisation reduction of Circuit.v discharges.

  So `flatten' is the join: it turns a statement the DSL rejects into
  one it accepts, plus a list of triples.
*)

Section Flatten.

  Context
    {F : Type} {zero one : F}
    {add mul sub div : F -> F -> F} {opp inv : F -> F}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  Add Field flatten_field : (@field_theory_for_stdlib_tactic F
    eq zero one opp add mul sub inv div Hfield).

  #[local] Infix "+" := add.
  #[local] Infix "*" := mul.
  #[local] Notation sexprF := (@sexpr F).
  #[local] Notation snormF := (@snorm F zero one).
  #[local] Notation sevalF := (@seval F add mul opp).

  (* ---------------- which expressions are linear ---------------- *)

  Fixpoint has_priv (e : sexprF) : bool :=
    match e with
    | SConst _ => false
    | SPubV _ => false
    | SPrivV _ => true
    | SAddE a b => has_priv a || has_priv b
    | SMulE a b => has_priv a || has_priv b
    | SOppE a => has_priv a
    end.

  (* an expression with no private variables normalises with an empty
     private part -- which is what lets snorm push a public factor
     through a product *)
  Lemma no_priv_snorm :
    ∀ (e : sexprF),
    has_priv e = false -> ∃ p, snormF e = Some ([]%list, p).
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intro h; cbn in h |- *.
    + eexists; reflexivity.
    + eexists; reflexivity.
    + discriminate.
    +
      eapply Bool.orb_false_iff in h; destruct h as (ha & hb).
      destruct (iha ha) as (pa & hpa); destruct (ihb hb) as (pb & hpb).
      rewrite hpa, hpb; cbn; eexists; reflexivity.
    +
      eapply Bool.orb_false_iff in h; destruct h as (ha & hb).
      destruct (iha ha) as (pa & hpa); destruct (ihb hb) as (pb & hpb).
      rewrite hpa, hpb; cbn; eexists; reflexivity.
    +
      destruct (iha h) as (pa & hpa).
      rewrite hpa; cbn; eexists; reflexivity.
  Qed.

  (* the syntactic shape the compiler accepts: every product has a
     side free of private variables *)
  Fixpoint flatb (e : sexprF) : bool :=
    match e with
    | SConst _ => true
    | SPubV _ => true
    | SPrivV _ => true
    | SAddE a b => flatb a && flatb b
    | SOppE a => flatb a
    | SMulE a b =>
        flatb a && flatb b
        && (negb (has_priv a) || negb (has_priv b))
    end.

  Theorem flat_snorm :
    ∀ (e : sexprF), flatb e = true -> ∃ l, snormF e = Some l.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intro h; cbn in h |- *.
    + eexists; reflexivity.
    + eexists; reflexivity.
    + eexists; reflexivity.
    +
      eapply Bool.andb_true_iff in h; destruct h as (ha & hb).
      destruct (iha ha) as ((la, pa) & hpa).
      destruct (ihb hb) as ((lb, pb) & hpb).
      rewrite hpa, hpb; eexists; reflexivity.
    +
      eapply Bool.andb_true_iff in h; destruct h as (h & hside).
      eapply Bool.andb_true_iff in h; destruct h as (ha & hb).
      destruct (iha ha) as ((la, pa) & hpa).
      destruct (ihb hb) as ((lb, pb) & hpb).
      rewrite hpa, hpb.
      eapply Bool.orb_true_iff in hside; destruct hside as [hs | hs];
      eapply Bool.negb_true_iff in hs.
      ++
        destruct (no_priv_snorm a hs) as (pa' & hpa').
        rewrite hpa' in hpa; injection hpa as h1 h2; subst la.
        eexists; reflexivity.
      ++
        destruct (no_priv_snorm b hs) as (pb' & hpb').
        rewrite hpb' in hpb; injection hpb as h1 h2; subst lb.
        destruct la; eexists; reflexivity.
    +
      destruct (iha h) as ((la, pa) & hpa).
      rewrite hpa; eexists; reflexivity.
  Qed.


  (* ---------------- the flattening ---------------- *)

  (*
    Fresh private-variable names.  This used to be a `Variable mk :
    nat -> string' with the caller responsible for the generated names
    not clashing with the declared ones -- an obligation every pass
    that introduces variables had to re-incur.

    Threading the *used set* instead of a counter removes it:
    VarType.vfresh returns a name provably outside the list it is given,
    so freshness is a theorem (flatten_fresh below) rather than a
    hypothesis.  The change is only in the type of the threaded value;
    every proof below is unchanged.
  *)
  Fixpoint flatten (n : list String.string) (e : sexprF)
    : sexprF * list (sexprF * sexprF * String.string)
      * list String.string :=
    match e with
    | SConst c => (SConst c, []%list, n)
    | SPubV x => (SPubV x, []%list, n)
    | SPrivV x => (SPrivV x, []%list, n)
    | SOppE a =>
        let '(a', oa, n1) := flatten n a in
        (SOppE a', oa, n1)
    | SAddE a b =>
        let '(a', oa, n1) := flatten n a in
        let '(b', ob, n2) := flatten n1 b in
        (SAddE a' b', (oa ++ ob)%list, n2)
    | SMulE a b =>
        let '(a', oa, n1) := flatten n a in
        let '(b', ob, n2) := flatten n1 b in
        if andb (has_priv a') (has_priv b')
        then let v := vfresh n2 in
             (SPrivV v, (oa ++ ob ++ [(a', b', v)])%list, (v :: n2)%list)
        else (SMulE a' b', (oa ++ ob)%list, n2)
    end.

  (* ---------------- freshness, now a theorem ---------------- *)

  (* the used-set only grows *)
  Lemma flatten_used_grows :
    ∀ (e : sexprF) (n : list String.string) (e' : sexprF)
      (obs : list (sexprF * sexprF * String.string))
      (n' : list String.string),
    flatten n e = (e', obs, n') -> List.incl n n'.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; eapply List.incl_refl.
    + injection h as h1 h2 h3; subst; eapply List.incl_refl.
    + injection h as h1 h2 h3; subst; eapply List.incl_refl.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst.
      eapply List.incl_tran; [eapply iha; exact hna | eapply ihb; exact hnb].
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      assert (hgrow : List.incl n n2)
        by (eapply List.incl_tran;
            [eapply iha; exact hna | eapply ihb; exact hnb]).
      destruct (andb (has_priv a2) (has_priv b2));
      injection h as h1 h2 h3; subst; [| exact hgrow].
      eapply List.incl_tran; [exact hgrow | eapply List.incl_tl, List.incl_refl].
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; eapply iha; exact hna.
  Qed.

  (*
    The point of the change.  Every variable the flattening introduces
    is outside the set it was given -- so a caller who passes the
    statement's declared variables gets non-clashing names by
    construction, with no side condition to discharge and no
    after-the-fact check.  With `mk' this was a hypothesis on the
    caller; here it is a consequence of VarType.vfresh_not_in.
  *)
  Theorem flatten_fresh :
    ∀ (e : sexprF) (n : list String.string) (e' : sexprF)
      (obs : list (sexprF * sexprF * String.string))
      (n' : list String.string),
    flatten n e = (e', obs, n') ->
    List.Forall (fun o => ~ List.In (snd o) n) obs.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; constructor.
    + injection h as h1 h2 h3; subst; constructor.
    + injection h as h1 h2 h3; subst; constructor.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst.
      eapply List.Forall_app; split.
      - eapply iha; exact hna.
      -
        pose proof (iha n a2 oa n1 hna) as _.
        pose proof (flatten_used_grows a n a2 oa n1 hna) as hg.
        eapply List.Forall_impl; [| eapply ihb; exact hnb].
        intros o ho hin; cbv beta in ho; eapply ho, hg, hin.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      pose proof (flatten_used_grows a n a2 oa n1 hna) as hg1.
      pose proof (flatten_used_grows b n1 b2 ob n2 hnb) as hg2.
      assert (hab : List.Forall (fun o => ~ List.In (snd o) n) (oa ++ ob)%list).
      {
        eapply List.Forall_app; split.
        + eapply iha; exact hna.
        +
          eapply List.Forall_impl; [| eapply ihb; exact hnb].
          intros o ho hin; cbv beta in ho; eapply ho, hg1, hin.
      }
      destruct (andb (has_priv a2) (has_priv b2));
      injection h as h1 h2 h3; subst; [| exact hab].
      eapply List.Forall_app; split.
      - eapply iha; exact hna.
      -
        eapply List.Forall_app; split.
        *
          eapply List.Forall_impl; [| eapply ihb; exact hnb].
          intros o ho hin; cbv beta in ho; eapply ho, hg1, hin.
        *
          constructor; [| constructor].
          cbn [snd]; intro hin.
          eapply (vfresh_not_in n2), hg2, hg1, hin.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; eapply iha; exact hna.
  Qed.

  (* what the flattening leaves behind is linear, so the existing
     compiler accepts it *)
  Theorem flatten_flat :
    ∀ (e : sexprF) (n : list String.string) (e' : sexprF)
      (obs : list (sexprF * sexprF * String.string)) (n' : list String.string),
    flatten n e = (e', obs, n') -> flatb e' = true.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      destruct (andb (has_priv a2) (has_priv b2)) eqn:hguard.
      ++ injection h as h1 h2 h3; subst; reflexivity.
      ++
        injection h as h1 h2 h3; subst; cbn.
        rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); cbn.
        eapply Bool.andb_false_iff in hguard.
        destruct hguard as [hg | hg]; rewrite hg; cbn;
        [reflexivity | eapply Bool.orb_true_r].
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      eapply (iha _ _ _ _ hna).
  Qed.

  (* the obligations: each fresh variable holds the product it names *)
  Definition obs_hold (penv wenv : String.string -> F)
    (obs : list (sexprF * sexprF * String.string)) : Prop :=
    List.Forall
      (fun o => wenv (snd o)
                = sevalF penv wenv (fst (fst o))
                  * sevalF penv wenv (snd (fst o))) obs.

  (* and with them satisfied, nothing changed *)
  Theorem flatten_correct :
    ∀ (e : sexprF) (n : list String.string) (penv wenv : String.string -> F)
      (e' : sexprF) (obs : list (sexprF * sexprF * String.string))
      (n' : list String.string),
    flatten n e = (e', obs, n') ->
    obs_hold penv wenv obs ->
    sevalF penv wenv e' = sevalF penv wenv e.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intros n penv wenv e' obs n' h ho; cbn in h.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst.
      unfold obs_hold in ho; eapply List.Forall_app in ho.
      destruct ho as (hoa & hob).
      cbn [seval].
      rewrite (iha _ penv wenv _ _ _ hna hoa).
      rewrite (ihb _ penv wenv _ _ _ hnb hob).
      reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      destruct (andb (has_priv a2) (has_priv b2)) eqn:hguard.
      ++
        injection h as h1 h2 h3; subst.
        unfold obs_hold in ho; eapply List.Forall_app in ho.
        destruct ho as (hoa & ho2); eapply List.Forall_app in ho2.
        destruct ho2 as (hob & hox).
        inversion hox as [| ? ? hx ?]; subst; cbn in hx.
        cbn [seval]; rewrite hx.
        rewrite (iha _ penv wenv _ _ _ hna hoa).
        rewrite (ihb _ penv wenv _ _ _ hnb hob).
        reflexivity.
      ++
        injection h as h1 h2 h3; subst.
        unfold obs_hold in ho; eapply List.Forall_app in ho.
        destruct ho as (hoa & hob).
        cbn [seval].
        rewrite (iha _ penv wenv _ _ _ hna hoa).
        rewrite (ihb _ penv wenv _ _ _ hnb hob).
        reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst.
      cbn [seval].
      rewrite (iha _ penv wenv _ _ _ hna ho); reflexivity.
  Qed.

  (* the two halves, together: a rejected expression becomes an
     accepted one plus a list of multiplication triples *)
  Corollary flatten_compiles :
    ∀ (e : sexprF) (n : list String.string) (e' : sexprF)
      (obs : list (sexprF * sexprF * String.string)) (n' : list String.string),
    flatten n e = (e', obs, n') -> ∃ l, snormF e' = Some l.
  Proof.
    intros e n e' obs n' h.
    eapply flat_snorm, (flatten_flat e n e' obs n' h).
  Qed.


  (* ---------------- lifting to statements ---------------- *)

  (*
    gnorm rejects two things.  One is a scalar snorm cannot normalise,
    which the flattening above fixes.  The other is a private scalar
    applied to a point expression that *already* carries private
    exponents -- writing G^x and then raising it to y.  That is a
    product of secrets too, but between a scalar and an exponent rather
    than between two scalars, and the flattening cannot reach it.

    It does not need to.  The natural way to write the statement puts
    the product in the scalar,

      R = GSmulE (SMulE (SPrivV "x") (SPrivV "y")) (GPointV "G"),

    where the point argument is public; gnorm's second branch handles
    that, so flattening the scalar is enough.  `gsafe' below is the
    syntactic shape where that holds, and it is preserved by the lift.
  *)

  (* the point expression carries no private exponents *)
  Fixpoint g_pure (e : gexpr) : bool :=
    match e with
    | GIdE => true
    | GPointV _ => true
    | GAddE a b => andb (g_pure a) (g_pure b)
    | GInvE a => g_pure a
    | GSmulE sc a => andb (negb (has_priv sc)) (g_pure a)
    end.

  (* a private scalar is only ever applied to a public point *)
  Fixpoint gsafe (e : gexpr) : bool :=
    match e with
    | GIdE => true
    | GPointV _ => true
    | GAddE a b => andb (gsafe a) (gsafe b)
    | GInvE a => gsafe a
    | GSmulE sc a =>
        andb (gsafe a) (orb (negb (has_priv sc)) (g_pure a))
    end.

  (* flattening a scalar leaves its private-ness alone: a product of
     secrets becomes a fresh secret *)
  Lemma flatten_has_priv :
    ∀ (e : sexprF) (n : list String.string) (e' : sexprF)
      (obs : list (sexprF * sexprF * String.string)) (n' : list String.string),
    flatten n e = (e', obs, n') -> has_priv e' = has_priv e.
  Proof.
    induction e as [c | x | x | a iha b ihb | a iha b ihb | a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (flatten n1 b) as ((b2, ob), n2) eqn:hnb.
      destruct (andb (has_priv a2) (has_priv b2)) eqn:hguard.
      ++
        injection h as h1 h2 h3; subst; cbn.
        eapply Bool.andb_true_iff in hguard; destruct hguard as (ha & hb).
        rewrite (iha _ _ _ _ hna) in ha; rewrite ha; reflexivity.
      ++
        injection h as h1 h2 h3; subst; cbn.
        rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); reflexivity.
    +
      destruct (flatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      eapply (iha _ _ _ _ hna).
  Qed.

  Fixpoint gflatten (n : list String.string) (e : gexpr)
    : gexpr * list (sexprF * sexprF * String.string)
      * list String.string :=
    match e with
    | GIdE => (GIdE, []%list, n)
    | GPointV P => (GPointV P, []%list, n)
    | GAddE a b =>
        let '(a', oa, n1) := gflatten n a in
        let '(b', ob, n2) := gflatten n1 b in
        (GAddE a' b', (oa ++ ob)%list, n2)
    | GInvE a =>
        let '(a', oa, n1) := gflatten n a in
        (GInvE a', oa, n1)
    | GSmulE sc a =>
        let '(sc', os, n1) := flatten n sc in
        let '(a', oa, n2) := gflatten n1 a in
        (GSmulE sc' a', (os ++ oa)%list, n2)
    end.

  Fixpoint sflatten (n : list String.string) (s : sstmt)
    : sstmt * list (sexprF * sexprF * String.string)
      * list String.string :=
    match s with
    | SSEq l r =>
        let '(l', ol, n1) := gflatten n l in
        let '(r', orr, n2) := gflatten n1 r in
        (SSEq l' r', (ol ++ orr)%list, n2)
    | SSNeq a b =>
        let '(a', oa, n1) := flatten n a in
        let '(b', ob, n2) := flatten n1 b in
        (SSNeq a' b', (oa ++ ob)%list, n2)
    | SSAndS a b =>
        let '(a', oa, n1) := sflatten n a in
        let '(b', ob, n2) := sflatten n1 b in
        (SSAndS a' b', (oa ++ ob)%list, n2)
    | SSOrS a b =>
        let '(a', oa, n1) := sflatten n a in
        let '(b', ob, n2) := sflatten n1 b in
        (SSOrS a' b', (oa ++ ob)%list, n2)
    end.

  (* the lift preserves purity and safety, since it never changes which
     subexpressions are private *)
  Lemma gflatten_pure :
    ∀ (e : gexpr) (n : list String.string) (e' : gexpr)
      (obs : list (sexprF * sexprF * String.string)) (n' : list String.string),
    gflatten n e = (e', obs, n') -> g_pure e' = g_pure e.
  Proof.
    induction e as [| P | a iha b ihb | a iha | sc a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    +
      destruct (gflatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (gflatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); reflexivity.
    +
      destruct (gflatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      eapply (iha _ _ _ _ hna).
    +
      destruct (flatten n sc) as ((sc2, os), n1) eqn:hns.
      destruct (gflatten n1 a) as ((a2, oa), n2) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (flatten_has_priv _ _ _ _ _ hns).
      rewrite (iha _ _ _ _ hna); reflexivity.
  Qed.

  Theorem gflatten_safe :
    ∀ (e : gexpr) (n : list String.string) (e' : gexpr)
      (obs : list (sexprF * sexprF * String.string)) (n' : list String.string),
    gflatten n e = (e', obs, n') -> gsafe e' = gsafe e.
  Proof.
    induction e as [| P | a iha b ihb | a iha | sc a iha];
    intros n e' obs n' h; cbn in h.
    + injection h as h1 h2 h3; subst; reflexivity.
    + injection h as h1 h2 h3; subst; reflexivity.
    +
      destruct (gflatten n a) as ((a2, oa), n1) eqn:hna.
      destruct (gflatten n1 b) as ((b2, ob), n2) eqn:hnb.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (iha _ _ _ _ hna), (ihb _ _ _ _ hnb); reflexivity.
    +
      destruct (gflatten n a) as ((a2, oa), n1) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      eapply (iha _ _ _ _ hna).
    +
      destruct (flatten n sc) as ((sc2, os), n1) eqn:hns.
      destruct (gflatten n1 a) as ((a2, oa), n2) eqn:hna.
      injection h as h1 h2 h3; subst; cbn.
      rewrite (flatten_has_priv _ _ _ _ _ hns).
      rewrite (iha _ _ _ _ hna), (gflatten_pure _ _ _ _ _ hna).
      reflexivity.
  Qed.


  (* ---------------- the obligations are triples ---------------- *)

  (*
    The connector to the reduction.  Evaluated under a witness
    environment, the flattening's obligations are exactly a list of
    multiplication triples (alpha, beta, gamma) -- the input the CDP
    layout of Circuit.v consumes -- and `obs_hold' is precisely the
    statement that every one of them is a correct product.
  *)
  Definition obs_triples (penv wenv : String.string -> F)
    (obs : list (sexprF * sexprF * String.string)) : list (F * F * F) :=
    List.map
      (fun o => (sevalF penv wenv (fst (fst o)),
                 sevalF penv wenv (snd (fst o)),
                 wenv (snd o)))
      obs.

  Lemma obs_triples_length :
    ∀ (penv wenv : String.string -> F)
      (obs : list (sexprF * sexprF * String.string)),
    List.length (obs_triples penv wenv obs) = List.length obs.
  Proof. intros; unfold obs_triples; eapply List.length_map. Qed.

  Theorem obs_triples_correct :
    ∀ (penv wenv : String.string -> F)
      (obs : list (sexprF * sexprF * String.string)),
    obs_hold penv wenv obs ->
    ∀ a b g : F,
    List.In (a, b, g) (obs_triples penv wenv obs) -> g = a * b.
  Proof.
    intros penv wenv obs ho a b g hin.
    unfold obs_triples in hin.
    eapply List.in_map_iff in hin.
    destruct hin as (o & heq & hino).
    injection heq as h1 h2 h3; subst.
    unfold obs_hold in ho; rewrite List.Forall_forall in ho.
    exact (ho o hino).
  Qed.

  (* and conversely: a witness environment that gets every product
     right satisfies the obligations, so the prover can always meet
     them by defining the fresh variables *)
  Theorem obs_hold_of_triples :
    ∀ (penv wenv : String.string -> F)
      (obs : list (sexprF * sexprF * String.string)),
    (∀ a b g : F,
       List.In (a, b, g) (obs_triples penv wenv obs) -> g = a * b) ->
    obs_hold penv wenv obs.
  Proof.
    intros penv wenv obs h.
    unfold obs_hold; eapply List.Forall_forall; intros o hino.
    eapply (h (sevalF penv wenv (fst (fst o)))
              (sevalF penv wenv (snd (fst o))) (wenv (snd o))).
    unfold obs_triples; eapply List.in_map_iff.
    exists o; split; [reflexivity | exact hino].
  Qed.

End Flatten.
