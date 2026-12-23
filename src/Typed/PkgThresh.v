From Stdlib Require Import Setoid
  setoid_ring.Field Lia List Utf8 Bool Arith Permutation FinFun.
From Stdlib Require Vector.
From Algebra Require Import
  Hierarchy Group Monoid
  Field Integral_domain
  Ring Vector_space.
From Probability Require Import
  Prob Distr.
From Compiler Require Import
  Lagrange Threshold.
From Typed Require Import
  Session Package.

Import ListNotations.

(*
  The threshold rule: thr-out-of-n over a heterogeneous family of
  packages P : nat -> sigma_pkg F, by Shamir challenge sharing.

      pkg_thresh … : sigma_pkg F

  Child i sits at node x i (pairwise distinct, non-zero for i < n).
  The children's challenges are the values at the nodes of a
  polynomial of degree ≤ n - thr whose value at zero is the top-level
  challenge.  The prover holds witnesses for exactly thr children
  (the witness is an option per child); it draws the n - thr
  challenges of the children it simulates, interpolates them
  together with (0, c), and answers its own children at the
  interpolated challenges.

  Wire format.  Threshold.thresh_verify takes the interpolation base
  as part of the proof, and the honest prover of
  Threshold.thresh_complete sends base0 — the points of the
  *simulated* children — which reveals which children were proved.
  That protocol is not zero-knowledge.  Here the response carries
  the polynomial in canonical form instead: its values at the first
  n - thr nodes.  The verifier interpolates those with (0, c) and
  checks every child at the interpolated challenge.

  Proved, for arbitrary packages:
  - pkg_thresh is total (thr_complete, thr_sim_accepts, thr_sound,
    thr_shvzk).
  - thr_sound reuses the Shamir counting core
    Threshold.threshold_extraction: two accepting responses at
    distinct challenges disagree on at least thr children, each of
    which yields a witness by the child's pk_sound.
  - thr_shvzk (T2.10) is the typing rule for simulation at a
    threshold node.  Two steps: every honest child is replaced by
    its simulator (pk_shvzk of the child, th_real_sim); then the
    drawn challenges are re-indexed from "values at the simulated
    nodes" to "values at the first n - thr nodes", a bijection of
    F^(n-thr) by uniqueness of low-degree interpolants (rebase,
    base_inj).  As in TranscriptZK.v this needs the sample list to
    enumerate the field without repetition.

  Not proved here: any relation to the monotone THRESH expansion of
  Dsl.v; agreement with Threshold.thresh_verify (the wire formats
  differ, see above).  The witness relation asks for *exactly* thr
  valid witnesses: a prover holding more drops some.
*)

(* Generic list and distribution facts used below. *)
Section Generic.

  Lemma combine_map_fst {A B : Type} :
    ∀ (l : list A) (l' : list B),
    length l = length l' -> map fst (combine l l') = l.
  Proof.
    induction l as [|a l ihl]; intros [|b l'] ha; cbn in ha |- *;
    try reflexivity; try discriminate.
    rewrite ihl; [reflexivity | lia].
  Qed.

  Lemma combine_map_snd {A B : Type} :
    ∀ (l : list A) (l' : list B),
    length l = length l' -> map snd (combine l l') = l'.
  Proof.
    induction l as [|a l ihl]; intros [|b l'] ha; cbn in ha |- *;
    try reflexivity; try discriminate.
    rewrite ihl; [reflexivity | lia].
  Qed.

  Lemma in_combine_map {A B : Type} :
    ∀ (g : A -> B) (l : list A) (a : A),
    In a l -> In (a, g a) (combine l (map g l)).
  Proof.
    induction l as [|b l ihl]; intros a ha; cbn in ha |- *.
    +
      contradiction.
    +
      destruct ha as [ha | ha].
      left; rewrite ha; reflexivity.
      right; eapply ihl; exact ha.
  Qed.

  Lemma in_combine_ex {A B : Type} :
    ∀ (l : list A) (l' : list B) (a : A),
    length l = length l' -> In a l -> ∃ b, In (a, b) (combine l l').
  Proof.
    induction l as [|a' l ihl]; intros [|b' l'] a ha hb;
    cbn in ha, hb |- *; try contradiction; try discriminate.
    destruct hb as [hb | hb].
    +
      exists b'; left; rewrite hb; reflexivity.
    +
      destruct (ihl l' a ltac:(lia) hb) as (b & hc).
      exists b; right; exact hc.
  Qed.

  Lemma nth_map_seq {A : Type} :
    ∀ (f : nat -> A) (n i : nat) (dflt : A),
    (i < n)%nat -> nth i (map f (seq 0 n)) dflt = f i.
  Proof.
    intros * ha.
    rewrite (nth_indep _ _ (f 0)).
    rewrite map_nth, seq_nth; [reflexivity | exact ha].
    rewrite length_map, length_seq; exact ha.
  Qed.

  (* An injective self-map permutes a duplicate-free, full,
     equiprobable distribution. *)
  Lemma dist_perm_inj {A : Type} :
    ∀ (d : dist A) (σ : A -> A),
    NoDup (map fst d) ->
    (∀ a, In a (map fst d)) ->
    (∀ a p a' p', In (a, p) d -> In (a', p') d -> p = p') ->
    (∀ a a', σ a = σ a' -> a = a') ->
    Permutation (map (fun '(a, p) => (σ a, p)) d) d.
  Proof.
    intros * ha hb hc hd.
    eapply NoDup_Permutation_bis.
    +
      eapply NoDup_map_inv with (f := fst).
      rewrite map_map.
      rewrite map_ext with (g := fun y => σ (fst y)).
      2: { intros (a, p); reflexivity. }
      rewrite <-map_map with (g := σ).
      eapply Injective_map_NoDup.
      intros a a' he; eapply hd; exact he.
      exact ha.
    +
      rewrite length_map; constructor.
    +
      intros (t, p) he.
      eapply in_map_iff in he.
      destruct he as ((a & q) & he & hf).
      inversion he; subst; clear he.
      pose proof (hb (σ a)) as hg.
      eapply in_map_iff in hg.
      destruct hg as ((b & q) & hg & hh).
      cbn in hg; subst b.
      rewrite (hc a p (σ a) q hf hh).
      exact hh.
  Qed.

End Generic.

(* Heterogeneous prefix products: one component per child below k. *)
Fixpoint hp (T : nat -> Type) (k : nat) : Type :=
  match k with
  | 0 => unit
  | S j => (hp T j * T j)%type
  end.

Section PkgThresh.

  Context
    {F : Type}
    {zero one : F}
    {add mul sub div : F -> F -> F}
    {opp inv : F -> F}
    {Fdec : forall x y : F, {x = y} + {x <> y}}
    {Hfield : @field F (@eq F) zero one opp add sub mul inv div}.

  (* The children, their interpolation nodes, and the threshold. *)
  Context (P : nat -> sigma_pkg F) (x : nat -> F) (n thr : nat).
  Context (Hthr : (thr <= n)%nat).
  Context (x_inj : ∀ i j, (i < n)%nat -> (j < n)%nat ->
    x i = x j -> i = j).
  Context (x_nz : ∀ i, (i < n)%nat -> x i <> zero).

  (* A duplicate-free enumeration of the field. *)
  Context (lf : list F) (Hlfn : lf <> [])
    (Hnd : NoDup lf) (Hall : ∀ y : F, In y lf).

  #[local] Notation LI := (@lag_interp F zero one add mul sub inv).
  #[local] Notation d := (n - thr)%nat.
  #[local] Notation W := (hp (fun i => option (pk_wit (P i)))).
  #[local] Notation A := (hp (fun i => pk_ann (P i))).
  #[local] Notation Z := (hp (fun i => pk_resp (P i))).
  #[local] Notation R := (hp (fun i => pk_rand (P i))).
  #[local] Notation Uv :=
    (repeat_dist_ntimes_vector (uniform_with_replacement lf Hlfn) d).

  (* ---------------- Interpolation through (0, c) ---------------- *)

  Definition base (nodes : list F) (c : F) (vals : list F) :
    list (F * F) :=
    (zero, c) :: combine nodes vals.

  Lemma base_fst :
    ∀ (nodes vals : list F) (c : F),
    length nodes = length vals ->
    map fst (base nodes c vals) = zero :: nodes.
  Proof.
    intros * ha.
    unfold base; cbn.
    rewrite combine_map_fst; [reflexivity | exact ha].
  Qed.

  Lemma base_length :
    ∀ (nodes vals : list F) (c : F),
    length nodes = length vals ->
    length (base nodes c vals) = S (length nodes).
  Proof.
    intros * ha.
    unfold base; cbn.
    rewrite length_combine, <-ha, Nat.min_id; reflexivity.
  Qed.

  Lemma base_zero :
    ∀ (nodes vals : list F) (c : F),
    NoDup (zero :: nodes) -> length nodes = length vals ->
    LI (base nodes c vals) zero = c.
  Proof.
    intros * ha hb.
    eapply (@lag_interp_eval F zero one add mul sub div opp inv Hfield).
    rewrite base_fst; assumption.
    left; reflexivity.
  Qed.

  (* The value at a node does not depend on the top challenge. *)
  Lemma base_node_indep :
    ∀ (nodes vals : list F) (c c' y : F),
    NoDup (zero :: nodes) -> length nodes = length vals ->
    In y nodes ->
    LI (base nodes c vals) y = LI (base nodes c' vals) y.
  Proof.
    intros * ha hb hc.
    destruct (in_combine_ex nodes vals y hb hc) as (u & hd).
    rewrite (@lag_interp_eval F zero one add mul sub div opp inv Hfield
      (base nodes c vals) y u).
    rewrite (@lag_interp_eval F zero one add mul sub div opp inv Hfield
      (base nodes c' vals) y u).
    reflexivity.
    rewrite base_fst; assumption.
    right; exact hd.
    rewrite base_fst; assumption.
    right; exact hd.
  Qed.

  (* Re-basing: reading an interpolant off at another set of nodes
     and interpolating again gives the same function. *)
  Lemma rebase :
    ∀ (nodes₁ nodes₂ vals : list F) (c : F),
    NoDup (zero :: nodes₁) -> NoDup (zero :: nodes₂) ->
    length nodes₁ = length vals -> length nodes₂ = length nodes₁ ->
    ∀ y : F,
    LI (base nodes₂ c (map (LI (base nodes₁ c vals)) nodes₂)) y =
    LI (base nodes₁ c vals) y.
  Proof.
    intros * ha hb hc hd y.
    assert (he : length nodes₂ =
      length (map (LI (base nodes₁ c vals)) nodes₂)).
    rewrite length_map; reflexivity.
    eapply (@lag_interp_unique F zero one add mul sub div opp inv
      Fdec Hfield _ _ (zero :: nodes₂) hb).
    +
      rewrite base_length; [cbn; lia | exact he].
    +
      rewrite base_length; [cbn; lia | exact hc].
    +
      intros a [hf | hf].
      ++
        subst a.
        rewrite !base_zero; try assumption.
        reflexivity.
      ++
        eapply (@lag_interp_eval F zero one add mul sub div opp inv
          Hfield).
        rewrite base_fst; assumption.
        right.
        eapply in_combine_map; exact hf.
  Qed.

  (* An interpolant through (0, c) determines its values. *)
  Lemma base_inj :
    ∀ (nodes v₁ v₂ : list F) (c : F),
    NoDup (zero :: nodes) ->
    length nodes = length v₁ -> length nodes = length v₂ ->
    (∀ y, LI (base nodes c v₁) y = LI (base nodes c v₂) y) ->
    v₁ = v₂.
  Proof.
    intros * ha hb hc hd.
    assert (he : ∀ v, length nodes = length v ->
      map (LI (base nodes c v)) nodes = v).
    {
      intros v hv.
      set (g := LI (base nodes c v)).
      transitivity (map snd (combine nodes v)).
      2: { eapply combine_map_snd; exact hv. }
      transitivity (map g (map fst (combine nodes v))).
      rewrite combine_map_fst; [reflexivity | exact hv].
      rewrite map_map.
      eapply map_ext_in.
      intros (a, b) hf; cbn [fst snd]; unfold g.
      eapply (@lag_interp_eval F zero one add mul sub div opp inv
        Hfield).
      rewrite base_fst; assumption.
      right; exact hf.
    }
    rewrite <-(he v₁ hb), <-(he v₂ hc).
    eapply map_ext; intro y; eapply hd.
  Qed.

  (* ---------------- Nodes ---------------- *)

  (* The first k nodes, as a list and as a vector. *)
  Fixpoint lnodes (k : nat) : list F :=
    match k with
    | 0 => []
    | S j => x j :: lnodes j
    end.

  Fixpoint vnodes (k : nat) : Vector.t F k :=
    match k with
    | 0 => Vector.nil F
    | S j => Vector.cons F (x j) j (vnodes j)
    end.

  Lemma vnodes_to_list :
    ∀ k : nat, Vector.to_list (vnodes k) = lnodes k.
  Proof.
    induction k as [|k ihk].
    +
      reflexivity.
    +
      cbn [vnodes lnodes].
      rewrite Vector.to_list_cons, ihk; reflexivity.
  Qed.

  (* The nodes of the children the prover simulates: those without
     a witness. *)
  Fixpoint sims (k : nat) : W k -> list F :=
    match k with
    | 0 => fun _ => []
    | S j => fun w =>
        match snd w with
        | None => x j :: sims j (fst w)
        | Some _ => sims j (fst w)
        end
    end.

  (* Number of children with a witness. *)
  Fixpoint somes (k : nat) : W k -> nat :=
    match k with
    | 0 => fun _ => 0
    | S j => fun w =>
        match snd w with
        | None => somes j (fst w)
        | Some _ => S (somes j (fst w))
        end
    end.

  Lemma sims_somes :
    ∀ (k : nat) (w : W k), (length (sims k w) + somes k w = k)%nat.
  Proof.
    induction k as [|k ihk]; intros w; cbn.
    +
      reflexivity.
    +
      pose proof (ihk (fst w)) as ha.
      destruct (snd w); cbn; lia.
  Qed.

  Lemma lnodes_in :
    ∀ (k : nat) (y : F), In y (lnodes k) -> ∃ j, (j < k)%nat ∧ y = x j.
  Proof.
    induction k as [|k ihk]; intros y ha; cbn in ha.
    +
      contradiction.
    +
      destruct ha as [ha | ha].
      exists k; split; [lia | symmetry; exact ha].
      destruct (ihk y ha) as (j & hb & hc).
      exists j; split; [lia | exact hc].
  Qed.

  Lemma sims_in :
    ∀ (k : nat) (w : W k) (y : F),
    In y (sims k w) -> In y (lnodes k).
  Proof.
    induction k as [|k ihk]; intros w y ha; cbn in ha |- *.
    +
      contradiction.
    +
      destruct (snd w).
      right; eapply ihk; exact ha.
      destruct ha as [ha | ha].
      left; exact ha.
      right; eapply ihk; exact ha.
  Qed.

  Lemma sims_mono :
    ∀ (k : nat) (w : W (S k)) (y : F),
    In y (sims k (fst w)) -> In y (sims (S k) w).
  Proof.
    intros * ha; cbn.
    destruct (snd w); [exact ha | right; exact ha].
  Qed.

  Lemma lnodes_not_zero :
    ∀ k : nat, (k <= n)%nat -> ~ In zero (lnodes k).
  Proof.
    intros k ha hb.
    destruct (lnodes_in k zero hb) as (j & hc & hd).
    eapply (x_nz j); [lia | symmetry; exact hd].
  Qed.

  Lemma lnodes_nodup :
    ∀ k : nat, (k <= n)%nat -> NoDup (lnodes k).
  Proof.
    induction k as [|k ihk]; intros ha; cbn.
    +
      constructor.
    +
      constructor.
      intro hb.
      destruct (lnodes_in k (x k) hb) as (j & hc & hd).
      pose proof (x_inj k j ltac:(lia) ltac:(lia) hd).
      lia.
      eapply ihk; lia.
  Qed.

  Lemma sims_nodup :
    ∀ (k : nat) (w : W k), (k <= n)%nat -> NoDup (sims k w).
  Proof.
    induction k as [|k ihk]; intros w ha; cbn.
    +
      constructor.
    +
      destruct (snd w).
      eapply ihk; lia.
      constructor.
      intro hb.
      eapply sims_in in hb.
      destruct (lnodes_in k (x k) hb) as (j & hc & hd).
      pose proof (x_inj k j ltac:(lia) ltac:(lia) hd).
      lia.
      eapply ihk; lia.
  Qed.

  Lemma zero_lnodes_nodup :
    ∀ k : nat, (k <= n)%nat -> NoDup (zero :: lnodes k).
  Proof.
    intros k ha.
    constructor.
    eapply lnodes_not_zero; exact ha.
    eapply lnodes_nodup; exact ha.
  Qed.

  Lemma zero_sims_nodup :
    ∀ (w : W n), NoDup (zero :: sims n w).
  Proof.
    intros w.
    constructor.
    intro ha.
    eapply sims_in in ha.
    eapply (lnodes_not_zero n); [lia | exact ha].
    eapply sims_nodup; lia.
  Qed.

  Lemma lnodes_length : ∀ k : nat, length (lnodes k) = k.
  Proof.
    induction k as [|k ihk]; cbn; [reflexivity | rewrite ihk; reflexivity].
  Qed.

  (* ---------------- The children, by recursion ---------------- *)

  (* All claimed witnesses are witnesses. *)
  Fixpoint valid (k : nat) : W k -> Prop :=
    match k with
    | 0 => fun _ => True
    | S j => fun w =>
        valid j (fst w) ∧
        match snd w with
        | Some v => pk_rel (P j) v
        | None => True
        end
    end.

  (* γ₀ gives the pre-drawn challenge of a simulated child, γ the
     challenge at which an honest child answers. *)
  Fixpoint th_commit (k : nat) : W k -> R k -> (nat -> F) -> A k :=
    match k with
    | 0 => fun _ _ _ => tt
    | S j => fun w s γ₀ =>
        (th_commit j (fst w) (fst s) γ₀,
         match snd w with
         | Some v => pk_commit (P j) v (snd s)
         | None => fst (pk_sim (P j) (snd s) (γ₀ j))
         end)
    end.

  Fixpoint th_respond (k : nat) :
    W k -> R k -> (nat -> F) -> (nat -> F) -> Z k :=
    match k with
    | 0 => fun _ _ _ _ => tt
    | S j => fun w s γ₀ γ =>
        (th_respond j (fst w) (fst s) γ₀ γ,
         match snd w with
         | Some v => pk_respond (P j) v (snd s) (γ j)
         | None => snd (pk_sim (P j) (snd s) (γ₀ j))
         end)
    end.

  Definition glue {j : nat} (y : A j * Z j)
    (u : pk_ann (P j) * pk_resp (P j)) : A (S j) * Z (S j) :=
    ((fst y, fst u), (snd y, snd u)).

  Fixpoint th_sim (k : nat) : R k -> (nat -> F) -> A k * Z k :=
    match k with
    | 0 => fun _ _ => (tt, tt)
    | S j => fun s γ =>
        glue (th_sim j (fst s) γ) (pk_sim (P j) (snd s) (γ j))
    end.

  Fixpoint th_verify (k : nat) : A k -> Z k -> (nat -> F) -> bool :=
    match k with
    | 0 => fun _ _ _ => true
    | S j => fun a z γ =>
        th_verify j (fst a) (fst z) γ &&
        pk_verify (P j) (snd a) (γ j) (snd z)
    end.

  Fixpoint th_rd (k : nat) : dist (R k) :=
    match k with
    | 0 => Ret tt
    | S j =>
        Bind (th_rd j) (fun s =>
        Bind (pk_rdist (P j)) (fun t => Ret (s, t)))
    end.

  Lemma th_sim_ext :
    ∀ (k : nat) (s : R k) (γ γ' : nat -> F),
    (∀ j, (j < k)%nat -> γ j = γ' j) ->
    th_sim k s γ = th_sim k s γ'.
  Proof.
    induction k as [|k ihk]; intros * ha; cbn.
    +
      reflexivity.
    +
      rewrite (ihk (fst s) γ γ'), (ha k); try lia.
      reflexivity.
      intros j hb; eapply ha; lia.
  Qed.

  Lemma th_complete :
    ∀ (k : nat) (w : W k) (s : R k) (γ₀ γ γv : nat -> F),
    valid k w ->
    (∀ j, (j < k)%nat -> γv j = γ j) ->
    (∀ j, (j < k)%nat -> In (x j) (sims k w) -> γv j = γ₀ j) ->
    th_verify k (th_commit k w s γ₀) (th_respond k w s γ₀ γ) γv = true.
  Proof.
    induction k as [|k ihk]; intros * ha hb hc; cbn in ha |- *.
    +
      reflexivity.
    +
      destruct ha as (ha & hd).
      eapply andb_true_iff; split.
      ++
        eapply ihk.
        exact ha.
        intros j he; eapply hb; lia.
        intros j he hf; eapply hc; [lia | eapply sims_mono; exact hf].
      ++
        destruct (snd w) as [v |] eqn:he.
        +++
          rewrite (hb k ltac:(lia)).
          eapply pk_complete; exact hd.
        +++
          rewrite (hc k ltac:(lia)).
          eapply pk_sim_accepts.
          cbn; rewrite he; left; reflexivity.
  Qed.

  Lemma th_sim_accepts :
    ∀ (k : nat) (s : R k) (γ : nat -> F),
    th_verify k (fst (th_sim k s γ)) (snd (th_sim k s γ)) γ = true.
  Proof.
    induction k as [|k ihk]; intros *; cbn.
    +
      reflexivity.
    +
      eapply andb_true_iff; split.
      eapply ihk.
      eapply pk_sim_accepts.
  Qed.

  (* Replace every honest child by its simulator. *)
  Lemma th_real_sim :
    ∀ (k : nat) (w : W k) (γ₀ γ : nat -> F),
    valid k w ->
    (∀ j, (j < k)%nat -> In (x j) (sims k w) -> γ₀ j = γ j) ->
    Permutation
      (Bind (th_rd k) (fun s =>
        Ret (th_commit k w s γ₀, th_respond k w s γ₀ γ)))
      (Bind (th_rd k) (fun s => Ret (th_sim k s γ))).
  Proof.
    induction k as [|k ihk]; intros * ha hb; cbn in ha.
    +
      cbn; eapply Permutation_refl.
    +
      destruct ha as (ha & hc).
      eapply Permutation_trans.
      eapply Permutation_refl'.
      exact (bind_prod (th_rd k) (pk_rdist (P k)) (fun s =>
        Ret (th_commit (S k) w s γ₀, th_respond (S k) w s γ₀ γ))).
      eapply Permutation_sym.
      eapply Permutation_trans.
      eapply Permutation_refl'.
      exact (bind_prod (th_rd k) (pk_rdist (P k)) (fun s =>
        Ret (th_sim (S k) s γ))).
      eapply Permutation_sym.
      cbn beta.
      (* the first k children *)
      eapply Permutation_trans.
      eapply (bind_cont_perm (th_rd k) (th_rd k)
        (fun s => (th_commit k (fst w) s γ₀,
                   th_respond k (fst w) s γ₀ γ))
        (fun s => th_sim k s γ)
        (fun y => Bind (pk_rdist (P k)) (fun t => Ret (glue y
          (match snd w with
           | Some v => pk_commit (P k) v t
           | None => fst (pk_sim (P k) t (γ₀ k))
           end,
           match snd w with
           | Some v => pk_respond (P k) v t (γ k)
           | None => snd (pk_sim (P k) t (γ₀ k))
           end))))).
      eapply ihk.
      exact ha.
      intros j hd he; eapply hb; [lia | eapply sims_mono; exact he].
      (* child k *)
      eapply bind_perm_r.
      intros s p hd.
      destruct (snd w) as [v |] eqn:he.
      ++
        eapply (bind_cont_perm (pk_rdist (P k)) (pk_rdist (P k))
          (fun t => (pk_commit (P k) v t, pk_respond (P k) v t (γ k)))
          (fun t => pk_sim (P k) t (γ k))
          (fun u => Ret (glue (th_sim k s γ) u))).
        eapply pk_shvzk; exact hc.
      ++
        rewrite (hb k ltac:(lia)).
        eapply Permutation_refl.
        cbn; rewrite he; left; reflexivity.
  Qed.

  (* ---------------- The package ---------------- *)

  (* Challenge of child j on the polynomial through (0, c) and the
     given values at the given nodes. *)
  Definition ch (nodes : list F) (c : F) (e : Vector.t F d) (j : nat) :
    F :=
    LI (base nodes c (Vector.to_list e)) (x j).

  (* The canonical form of the prover's polynomial: its values at
     the first n - thr nodes. *)
  Definition canon (w : W n) (c : F) (e : Vector.t F d) :
    Vector.t F d :=
    Vector.map (LI (base (sims n w) c (Vector.to_list e))) (vnodes d).

  Definition thr_rel (w : W n) : Prop :=
    length (sims n w) = d ∧ valid n w.

  Definition thr_commit (w : W n) (s : R n * Vector.t F d) : A n :=
    th_commit n w (fst s) (ch (sims n w) zero (snd s)).

  Definition thr_respond (w : W n) (s : R n * Vector.t F d) (c : F) :
    Z n * Vector.t F d :=
    (th_respond n w (fst s) (ch (sims n w) zero (snd s))
       (ch (sims n w) c (snd s)),
     canon w c (snd s)).

  Definition thr_sim (s : R n * Vector.t F d) (c : F) :
    A n * (Z n * Vector.t F d) :=
    (fst (th_sim n (fst s) (ch (lnodes d) c (snd s))),
     (snd (th_sim n (fst s) (ch (lnodes d) c (snd s))), snd s)).

  Definition thr_verify (a : A n) (c : F) (z : Z n * Vector.t F d) :
    bool :=
    th_verify n a (fst z) (ch (lnodes d) c (snd z)).

  Definition thr_rdist : dist (R n * Vector.t F d) :=
    Bind (th_rd n) (fun s => Bind Uv (fun e => Ret (s, e))).

  (* The verifier's polynomial is the prover's. *)
  Lemma ch_canon :
    ∀ (w : W n) (c : F) (e : Vector.t F d) (j : nat),
    length (sims n w) = d ->
    ch (lnodes d) c (canon w c e) j = ch (sims n w) c e j.
  Proof.
    intros * ha.
    unfold ch, canon.
    rewrite Vector.to_list_map, vnodes_to_list.
    eapply rebase.
    +
      eapply zero_sims_nodup.
    +
      eapply zero_lnodes_nodup; lia.
    +
      rewrite Vector.length_to_list; exact ha.
    +
      rewrite lnodes_length, ha; reflexivity.
  Qed.

  (* A simulated child's challenge does not depend on c. *)
  Lemma ch_sim_indep :
    ∀ (w : W n) (c c' : F) (e : Vector.t F d) (j : nat),
    length (sims n w) = d -> In (x j) (sims n w) ->
    ch (sims n w) c e j = ch (sims n w) c' e j.
  Proof.
    intros * ha hb.
    unfold ch.
    eapply base_node_indep.
    eapply zero_sims_nodup.
    rewrite Vector.length_to_list; exact ha.
    exact hb.
  Qed.

  Lemma thr_complete :
    ∀ (w : W n) (s : R n * Vector.t F d) (c : F),
    thr_rel w ->
    thr_verify (thr_commit w s) c (thr_respond w s c) = true.
  Proof.
    intros * (ha & hb).
    unfold thr_verify, thr_commit, thr_respond; cbn.
    eapply th_complete.
    +
      exact hb.
    +
      intros j hc.
      eapply ch_canon; exact ha.
    +
      intros j hc hd.
      rewrite (ch_canon w c (snd s) j ha).
      eapply ch_sim_indep; assumption.
  Qed.

  Lemma thr_sim_accepts :
    ∀ (s : R n * Vector.t F d) (c : F),
    thr_verify (fst (thr_sim s c)) c (snd (thr_sim s c)) = true.
  Proof.
    intros *.
    unfold thr_verify, thr_sim; cbn.
    eapply th_sim_accepts.
  Qed.

  (* ---------------- Special soundness ---------------- *)

  Section Sound.

    Context (γ γ' : nat -> F).

    (* Number of children below k whose two challenges differ. *)
    Fixpoint dcount (k : nat) : nat :=
      match k with
      | 0 => 0
      | S j =>
          (dcount j + (if Fdec (γ j) (γ' j) then 0 else 1))%nat
      end.

    Lemma dcount_filter :
      ∀ k : nat, (k <= n)%nat ->
      length (filter (fun i => negb
        (@agreeb F zero Fdec (map γ (seq 0 n)) (map γ' (seq 0 n)) i))
        (seq 0 k)) = dcount k.
    Proof.
      induction k as [|k ihk]; intros ha.
      +
        reflexivity.
      +
        rewrite seq_S, filter_app, length_app, ihk; [| lia].
        cbn.
        unfold agreeb.
        rewrite !nth_map_seq; try lia.
        destruct (Fdec (γ k) (γ' k)); reflexivity.
    Qed.

    (* Every child whose challenges differ yields a witness; keep
       exactly m of them. *)
    Lemma th_extract :
      ∀ (k : nat) (a : A k) (z z' : Z k) (m : nat),
      th_verify k a z γ = true -> th_verify k a z' γ' = true ->
      (m <= dcount k)%nat ->
      ∃ w : W k, somes k w = m ∧ valid k w.
    Proof.
      induction k as [|k ihk]; intros * ha hb hc; cbn in ha, hb, hc.
      +
        exists tt; cbn; split; [lia | exact I].
      +
        eapply andb_true_iff in ha, hb.
        destruct ha as (hal & har).
        destruct hb as (hbl & hbr).
        destruct (Fdec (γ k) (γ' k)) as [hd | hd].
        ++
          destruct (ihk (fst a) (fst z) (fst z') m hal hbl ltac:(lia))
            as (w & he & hf).
          exists (w, None); cbn.
          split; [exact he | split; [exact hf | exact I]].
        ++
          destruct m as [|m].
          +++
            destruct (ihk (fst a) (fst z) (fst z') 0%nat hal hbl
              ltac:(lia)) as (w & he & hf).
            exists (w, None); cbn.
            split; [exact he | split; [exact hf | exact I]].
          +++
            destruct (ihk (fst a) (fst z) (fst z') m hal hbl
              ltac:(lia)) as (w & he & hf).
            destruct (pk_sound (P k) _ _ _ _ _ hd har hbr) as (v & hv).
            exists (w, Some v); cbn.
            split; [rewrite he; reflexivity | split; assumption].
    Qed.

  End Sound.

  Lemma thr_sound :
    ∀ (a : A n) (c c' : F) (z z' : Z n * Vector.t F d),
    c <> c' ->
    thr_verify a c z = true -> thr_verify a c' z' = true ->
    ∃ w : W n, thr_rel w.
  Proof.
    intros a c c' (z & e) (z' & e') ha hb hc.
    unfold thr_verify in hb, hc; cbn in hb, hc.
    set (γ := ch (lnodes d) c e) in *.
    set (γ' := ch (lnodes d) c' e') in *.
    assert (hK : NoDup (zero :: lnodes d)).
    eapply zero_lnodes_nodup; lia.
    assert (hd : (thr <= dcount γ γ' n)%nat).
    {
      rewrite <-(dcount_filter γ γ' n (le_n n)).
      eapply (@threshold_extraction F zero one add mul sub div opp inv
        Fdec Hfield n thr (map x (seq 0 n))
        (map γ (seq 0 n)) (map γ' (seq 0 n))
        (base (lnodes d) c (Vector.to_list e))
        (base (lnodes d) c' (Vector.to_list e')) c c' Hthr).
      +
        eapply Injective_map_NoDup_in.
        intros i j hi hj he.
        eapply in_seq in hi, hj.
        eapply x_inj; [lia | lia | exact he].
        eapply seq_NoDup.
      +
        rewrite length_map, length_seq; reflexivity.
      +
        rewrite base_length.
        rewrite lnodes_length; reflexivity.
        rewrite lnodes_length, Vector.length_to_list; reflexivity.
      +
        rewrite base_length.
        rewrite lnodes_length; reflexivity.
        rewrite lnodes_length, Vector.length_to_list; reflexivity.
      +
        eapply base_zero.
        exact hK.
        rewrite lnodes_length, Vector.length_to_list; reflexivity.
      +
        eapply base_zero.
        exact hK.
        rewrite lnodes_length, Vector.length_to_list; reflexivity.
      +
        intros i hi.
        rewrite !nth_map_seq; try assumption.
        reflexivity.
      +
        intros i hi.
        rewrite !nth_map_seq; try assumption.
        reflexivity.
      +
        exact ha.
    }
    destruct (th_extract γ γ' n a z z' thr hb hc hd) as (w & he & hf).
    exists w; split.
    pose proof (sims_somes n w); lia.
    exact hf.
  Qed.

  (* ---------------- SHVZK ---------------- *)

  Lemma Uv_fst_full :
    ∀ e : Vector.t F d, In e (map fst Uv).
  Proof.
    eapply repeat_vector_fst_full.
    rewrite uniform_fst; exact Hall.
  Qed.

  (* Re-reading the polynomial at the first n - thr nodes is
     injective on the drawn challenges. *)
  Lemma canon_inj :
    ∀ (w : W n) (c : F) (e e' : Vector.t F d),
    length (sims n w) = d ->
    canon w c e = canon w c e' -> e = e'.
  Proof.
    intros * ha hb.
    eapply Vector.to_list_inj.
    eapply (base_inj (sims n w) _ _ c).
    +
      eapply zero_sims_nodup.
    +
      rewrite Vector.length_to_list; exact ha.
    +
      rewrite Vector.length_to_list; exact ha.
    +
      intro y.
      pose proof (rebase (sims n w) (lnodes d) (Vector.to_list e) c
        (zero_sims_nodup w) (zero_lnodes_nodup d ltac:(lia))
        ltac:(rewrite Vector.length_to_list; exact ha)
        ltac:(rewrite lnodes_length, ha; reflexivity) y) as hc.
      pose proof (rebase (sims n w) (lnodes d) (Vector.to_list e') c
        (zero_sims_nodup w) (zero_lnodes_nodup d ltac:(lia))
        ltac:(rewrite Vector.length_to_list; exact ha)
        ltac:(rewrite lnodes_length, ha; reflexivity) y) as hd.
      rewrite <-hc, <-hd.
      unfold canon in hb.
      eapply f_equal with (f := @Vector.to_list F d) in hb.
      rewrite !Vector.to_list_map, vnodes_to_list in hb.
      rewrite hb; reflexivity.
  Qed.

  Lemma Uv_reindex {X : Type} :
    ∀ (w : W n) (c : F) (k : Vector.t F d -> dist X),
    length (sims n w) = d ->
    Permutation (Bind Uv (fun e => k (canon w c e))) (Bind Uv k).
  Proof.
    intros * ha.
    eapply (bind_cont_perm Uv Uv (canon w c) (fun e => e) k).
    rewrite !bind_ret_map_id.
    assert (hb : map (fun '(a, p) => (a, p)) Uv = Uv).
    {
      erewrite map_ext.
      eapply map_id.
      intros (a, p); reflexivity.
    }
    rewrite hb.
    eapply dist_perm_inj.
    +
      eapply repeat_vector_fst_nodup.
      rewrite uniform_fst; exact Hnd.
    +
      eapply Uv_fst_full.
    +
      intros a p a' p' hc hd.
      rewrite (uniform_probability_multidraw_prob _ _ _ _ _ hc).
      rewrite (uniform_probability_multidraw_prob _ _ _ _ _ hd).
      reflexivity.
    +
      intros a a' hc.
      eapply canon_inj; [exact ha | exact hc].
  Qed.

  Lemma thr_shvzk :
    ∀ (w : W n) (c : F),
    thr_rel w ->
    dist_equiv
      (Bind thr_rdist (fun s => Ret (thr_commit w s, thr_respond w s c)))
      (Bind thr_rdist (fun s => Ret (thr_sim s c))).
  Proof.
    intros * (ha & hb).
    unfold dist_equiv, thr_rdist.
    rewrite !bind_prod.
    (* draw the challenges first, on both sides *)
    eapply Permutation_trans.
    eapply bind_comm.
    eapply Permutation_sym.
    eapply Permutation_trans.
    eapply bind_comm.
    eapply Permutation_sym.
    (* simulate every honest child *)
    eapply Permutation_trans with (l' :=
      Bind Uv (fun e => Bind (th_rd n) (fun s =>
        Ret (fst (th_sim n s (ch (sims n w) c e)),
             (snd (th_sim n s (ch (sims n w) c e)), canon w c e))))).
    {
      eapply bind_perm_r.
      intros e p hc.
      eapply (bind_cont_perm (th_rd n) (th_rd n)
        (fun s => (th_commit n w s (ch (sims n w) zero e),
                   th_respond n w s (ch (sims n w) zero e)
                     (ch (sims n w) c e)))
        (fun s => th_sim n s (ch (sims n w) c e))
        (fun y => Ret (fst y, (snd y, canon w c e)))).
      eapply th_real_sim.
      exact hb.
      intros j hd he.
      eapply ch_sim_indep; assumption.
    }
    (* the prover's polynomial, read at the canonical nodes *)
    rewrite (bind_ext Uv _ (fun e =>
      (fun e' => Bind (th_rd n) (fun s =>
        Ret (fst (th_sim n s (ch (lnodes d) c e')),
             (snd (th_sim n s (ch (lnodes d) c e')), e'))))
      (canon w c e))).
    2: {
      intro e; cbn beta.
      eapply bind_ext; intro s.
      rewrite (th_sim_ext n s (ch (lnodes d) c (canon w c e))
        (ch (sims n w) c e)).
      reflexivity.
      intros j hc; eapply ch_canon; exact ha.
    }
    eapply (Uv_reindex w c (fun e' => Bind (th_rd n) (fun s =>
      Ret (fst (th_sim n s (ch (lnodes d) c e')),
           (snd (th_sim n s (ch (lnodes d) c e')), e')))) ha).
  Qed.

  Definition pkg_thresh : sigma_pkg F :=
    {|
      pk_wit := W n;
      pk_ann := A n;
      pk_resp := Z n * Vector.t F d;
      pk_rand := R n * Vector.t F d;
      pk_rel := thr_rel;
      pk_commit := thr_commit;
      pk_respond := thr_respond;
      pk_sim := thr_sim;
      pk_verify := thr_verify;
      pk_rdist := thr_rdist;
      pk_complete := thr_complete;
      pk_sim_accepts := thr_sim_accepts;
      pk_sound := thr_sound;
      pk_shvzk := thr_shvzk
    |}.

  Lemma th_rd_ne :
    (∀ j : nat, pk_rdist (P j) <> []) -> ∀ k : nat, th_rd k <> [].
  Proof.
    intros ha; induction k as [|k ih]; cbn [th_rd].
    +
      eapply ret_ne.
    +
      eapply bind_ne; [exact ih | intros s].
      eapply bind_ne; [eapply ha | intros t; eapply ret_ne].
  Qed.

  Lemma pkg_thresh_rdist_ne :
    (∀ j : nat, pk_rdist (P j) <> []) -> pk_rdist pkg_thresh <> [].
  Proof.
    intros ha; cbn; unfold thr_rdist.
    eapply bind_ne; [eapply th_rd_ne, ha | intros s].
    eapply bind_ne; [| intros e; eapply ret_ne].
    eapply repeat_dist_ntimes_nonempty_vec, uniform_ne.
  Qed.

End PkgThresh.
