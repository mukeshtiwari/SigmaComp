From Stdlib Require Import 
  Utf8 PeanoNat FunctionalExtensionality
  BinNatDef List Pnat BinPos Lia 
  Morphisms SetoidClass Permutation 
  Relation_Definitions FinFun.
From Utility Require Import Util. 
From Probability Require Import Prob.
From ExtLib.Structures Require Import 
  Monad Functor Applicative
  MonadLaws FunctorLaws.


Import ListNotations.
Section Distr.

 

  (* Probability Distribution on a type A *)
  Definition dist (A : Type) : Type := list (A * prob).

    
  (* Equality on probability distributions. Two probability 
    distributions are equal when they are Permutation of 
    each other.
  *)

  Definition dist_equiv {A : Type} : relation (dist A) := 
    fun xs ys => Permutation xs ys.

   
  Local Infix "=r=" := dist_equiv 
    (at level 70, no associativity).


  (* dist_equiv is Equivalence relation *)  
  Global Instance dist_refl {A : Type} : 
    Reflexive (@dist_equiv A).
  Proof.
    unfold dist_equiv; eauto.
  Qed.


  Global Instance dist_sym {A : Type} : 
    Symmetric (@dist_equiv A).
  Proof.
    unfold dist_equiv, 
    Symmetric.
    intros * Ha.
    eapply Permutation_sym; 
    assumption.
  Qed.
   
  

  Global Instance dist_trans {A : Type} : 
    Transitive (@dist_equiv A).
  Proof.
    unfold dist_equiv, 
    Transitive.
    intros * Ha Hb.
    eapply Permutation_trans;
    [exact Ha | exact Hb].
  Qed.


  Global Instance dist_Equiv {A : Type} : 
    Equivalence (@dist_equiv A).
  Proof.
    constructor; 
    [apply dist_refl | 
     apply dist_sym | 
     apply dist_trans].
  Qed.
  
  (* end of equivalence relation *) 
  

  Global Instance cons_proper {A : Type} (d : A * prob) 
    : Proper (dist_equiv ==> dist_equiv) (cons d).
  Proof.
    intros x y Hxy.
    unfold dist_equiv in * |- *.
    eapply Permutation_cons;
    [exact eq_refl | exact Hxy].
  Qed.
  


  Global Instance app_proper {A : Type} (ys : dist A) : 
    Proper (dist_equiv ==> dist_equiv) (fun xs => xs ++ ys).
  Proof.
    intros x y Hxy. 
    unfold dist_equiv in * |- *.
    eapply Permutation_app_tail; 
    assumption.
  Qed.

  
  Global Instance app_end_proper {A : Type} (ys : dist A) : 
    Proper (dist_equiv ==> dist_equiv) (fun xs => ys ++ xs).
  Proof.
    intros x y Hxy. 
    unfold dist_equiv in * |- *.
    eapply Permutation_app;
    [eapply Permutation_refl | exact Hxy].
  Qed.


  Lemma dist_equiv_inv_perm {A : Type} : 
    forall (xs ys : dist A) a, xs =r= ys -> 
    cons a xs =r= ys ++ [a].
  Proof.
    unfold dist_equiv.
    intros * Ha.
    pose proof (@Permutation_elt _ [] xs ys [] a) as Hb.
    rewrite app_nil_r, app_nil_l in Hb.
    exact (Hb Ha).
  Qed.
    


  Lemma dist_equiv_first_last {A : Type} : 
    forall (xs : dist A) a, cons a xs =r= xs ++ [a].
  Proof.
    intros ? ?.
    assert (Ht: xs =r= xs). 
    reflexivity.
    exact (dist_equiv_inv_perm xs xs a Ht).
  Qed.

 

  Lemma dist_equiv_inv_comm {A : Type} : 
    forall (xs ys : dist A), xs ++ ys =r= ys ++ xs.
  Proof.
    unfold dist_equiv.
    intros ? ?.
    eapply Permutation_app_comm.
  Qed.
  

  (* Probability Monad *)
  Definition Ret {A : Type} (x : A) : dist A := [(x, one)].

  Fixpoint Bind {A B : Type} (xs : dist A)  
    (f : A -> dist B) : dist B := 
    match xs with 
    | [] => [] 
    | (ax, px) :: tx => 
      (List.map 
        (fun '(ut, pt) => (ut, mul_prob px pt)) (f ax)) ++ 
      Bind tx f
    end.

  Global Instance distmonad : Monad dist. 
  Proof.
    constructor.
    + exact @Ret.
    + exact @Bind.
  Defined.


  Lemma bind_ret_left : forall (A B : Type) 
    (a : A) (f : A -> dist B), Bind (Ret a) f = f a.
  Proof.
    intros ? ? ? f.
    unfold Bind, Ret.
    rewrite app_nil_r.
    induction (f a) as [ |(bx, px) ts IHn]. 
    + simpl; reflexivity. 
    + simpl; repeat f_equal. 
      destruct px; 
      repeat f_equal; 
      try lia.
      apply IHn.
  Qed.

  Lemma bind_ret_right : forall (A B : Type) 
    (a : dist A), Bind a Ret = a.
  Proof.
    intros ? ? a.
    unfold Bind, Ret, mul_prob.
    induction a as [| (bx, px) ts IHn]. 
    + simpl; reflexivity.
    + simpl; repeat f_equal. 
      destruct px; 
      repeat f_equal; 
      try lia.
      apply IHn.
  Qed.


  Lemma bind_map : ∀ (A B C : Type) 
    (ax : A)  (f : A -> dist B) 
    (g : B -> dist C)
    (ts : dist A) (px : prob), 
    Bind (map (λ '(ut, pt), 
      (ut, mul_prob px pt)) (f ax) ++ Bind ts f) g =
    map (λ '(ut, pt), (ut, mul_prob px pt)) 
      (Bind (f ax) g) ++ Bind (Bind ts f) g.
  Proof.
    intros ? ? ? ? ?.
    induction (f ax) as [| (axx, pxx) tss IHn].
    + simpl; 
      intros ? ? p; 
      reflexivity.
    + intros ? ? ?. 
      simpl. 
      rewrite IHn.
      rewrite app_assoc. 
      eapply app_inv_tail_iff.
      rewrite map_app, map_map.
      apply app_inv_tail_iff,
      map_ext. 
      intros [ut pt].
      rewrite mul_prob_assoc.
      reflexivity.
  Qed.



  Lemma bind_assoc : ∀ (A B C : Type) 
    (am : dist A) (f : A -> dist B) (g : B -> dist C), 
    Bind (Bind am f) g = Bind am (fun a => Bind (f a) g).
  Proof.
    intros ? ? ?. 
    induction am as [| (ax, px) ts IHn].
    + simpl. 
      reflexivity.
    + intros ? ?. 
      simpl. 
      rewrite <-IHn.
      rewrite bind_map; 
      reflexivity.
  Qed.



  Global Instance distmonad_law : MonadLaws distmonad.
  Proof.
    constructor; intros.
    + apply bind_ret_left.
    + apply bind_ret_right; 
      exact A.
    + apply bind_assoc.
  Defined.


  (* Uniform distribution u*)
  Definition uniform_with_replacement {A : Type} : 
    forall (l : list A), l <> [] -> dist A.
  Proof.
    intros ? H.
    remember (Pos.of_nat (List.length l)) as len.
    exact (List.map (fun x =>  (x, mk_prob 1 len)) l).
  Defined.


  (* function that adds all the probabilities  *)
  Definition sum_of_uniform_with_replacement {A : Type} : 
    dist A -> prob.
  Proof.
    intros d.
    exact (List.fold_right 
      (fun '(_, y) acc => add_prob acc y)
      zero d).
  Defined.


  Definition prob_equiv : relation prob := 
    fun p q => prob_eq p q = true.
  
  Local Infix "=p=" := prob_equiv 
    (at level 70, no associativity).
  
    

  Global Instance prob_R : Reflexive (prob_equiv).
  Proof.
    intro x. 
    apply prob_eq_refl.
  Qed.

  Global Instance prob_S : Symmetric (prob_equiv).
  Proof.
    intros [ax px] [ay py] Hxy; subst.
    unfold prob_equiv, prob_eq in * |- *.
    apply PeanoNat.Nat.eqb_eq in Hxy.
    apply PeanoNat.Nat.eqb_eq. nia.
  Qed.

  Global Instance prob_T : Transitive (prob_equiv).
  Proof.
    intros [ax px] [bx qx] [cx rx] Hx Hy.
    unfold prob_equiv, prob_eq in * |- *.
    apply PeanoNat.Nat.eqb_eq in Hx, Hy.
    apply PeanoNat.Nat.eqb_eq. nia.
  Qed.

  
  Global Instance prob_Equiv : Equivalence (prob_equiv).
  Proof.
    constructor; [apply prob_R | apply prob_S | apply prob_T].
  Qed.


  Global Instance add_proper : 
    Proper (prob_equiv ==> prob_equiv ==> prob_equiv) (@add_prob).
  Proof.
    intros [ax px] [bx qx] Hxy [ux uy] [vx vy] Huv.
    unfold add_prob, prob_equiv, prob_eq in * |- *.
    apply PeanoNat.Nat.eqb_eq in Hxy, Huv.
    apply PeanoNat.Nat.eqb_eq.
    repeat rewrite Pos2Nat.inj_mul, 
      PeanoNat.Nat.mul_assoc.
    repeat rewrite PeanoNat.Nat.mul_add_distr_r.
    assert (Ht₁: ax * Pos.to_nat uy * Pos.to_nat qx * Pos.to_nat vy = 
      ax * Pos.to_nat qx * Pos.to_nat uy * Pos.to_nat vy) by nia.
    rewrite Ht₁, Hxy; 
    clear Ht₁.
    assert (Ht₁: ux * Pos.to_nat px * Pos.to_nat qx * Pos.to_nat vy = 
      ux * Pos.to_nat vy * Pos.to_nat px * Pos.to_nat qx) by nia.
    rewrite Ht₁, Huv;
    clear Ht₁. 
    nia.
  Qed.


  Global Instance mul_proper : 
    Proper (prob_equiv ==> prob_equiv ==> prob_equiv) (@mul_prob).
  Proof.
    intros [ax px] [bx qx] Hxy [ux uy] [vx vy] Huv.
    unfold mul_prob, prob_equiv, prob_eq in * |- *.
    apply PeanoNat.Nat.eqb_eq in Hxy, Huv.
    apply PeanoNat.Nat.eqb_eq.
    repeat rewrite Pos2Nat.inj_mul, 
      PeanoNat.Nat.mul_assoc.
    nia.
  Qed.


  Definition prop_Eqdec : 
    forall p q : prob, {p =p= q} + {~(p =p= q)}.
  Proof.
    intros [px qx] [py qy]; 
    unfold add_prob, prob_equiv, prob_eq in * |- *.
    destruct (Nat.eqb (px * Pos.to_nat qy) (py * Pos.to_nat qx)).
    + left; reflexivity.
    + right; intro H; inversion H.
  Defined.


  Lemma one_prob : 
    forall a b, mk_prob a b =p= one <-> a = Pos.to_nat b.
  Proof.
    intros ? ?; simpl; split; intro H.
    unfold one in H.
    unfold prob_equiv, prob_eq in  H.
    apply PeanoNat.Nat.eqb_eq in H. nia.
    unfold one.
    unfold prob_equiv, prob_eq.
    apply PeanoNat.Nat.eqb_eq. 
    nia.
  Qed.

  Lemma eq_prob : 
    forall p, p =p= one <-> num p = Pos.to_nat (denum p).
  Proof.
    intros [ap bp]; simpl; split; intro H.
    apply one_prob in H. nia.
    apply one_prob. nia.
  Qed.


  Lemma fold_right_map_add : forall (A : Type) (l : list A) (k : nat),
    fold_right (λ '(_, y) (acc : prob), add_prob acc y) zero
    (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat k |})) l) =p=
    mk_prob (List.length l) (Pos.of_nat k).
  Proof.
    intros ?. 
    induction l.
    + intros ?; reflexivity.
    + intros ?.  
      rewrite map_cons.
      simpl; specialize (IHl k).
      rewrite add_prob_comm.
      remember (fold_right (λ '(_, y) (acc : prob), add_prob acc y) zero
        (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat k |})) l)) as Hf.
      destruct Hf. simpl.
      apply PeanoNat.Nat.eqb_eq.
      apply PeanoNat.Nat.eqb_eq in IHl.
      rewrite IHl. nia.
  Qed.


  Lemma uniform_with_replacement_adds_to_one {A : Type} : 
    forall (l : list A) (d : dist A) (H₁ : l <> []) 
    (H₂ : d = uniform_with_replacement l H₁), 
    sum_of_uniform_with_replacement d =p= one.
  Proof.
    unfold uniform_with_replacement, 
    sum_of_uniform_with_replacement.
    intros ? ? Hl Hd. 
    subst.
    rewrite fold_right_map_add.
    unfold prob_equiv, one,
    prob_eq.
    apply PeanoNat.Nat.eqb_eq.
    rewrite Nat2Pos.id; try nia. 
    assert (Hw: exists w, length l = S w).
    destruct l. 
    unfold not in Hl; 
    specialize (Hl eq_refl); 
    inversion Hl.
    eexists; simpl;
    eauto.
    destruct Hw as [w Hw]. 
    rewrite Hw.
    nia.
  Qed.
    



  Lemma prob_list : ∀ (A : Type) 
    (xf : A) (pf : prob) (plv : positive) (la : list A), 
    In (xf, pf) (map 
      (λ x : A, (x, {| num := 1; denum := plv |})) la) <->
    In xf la ∧ pf = mk_prob 1 plv.
  Proof.
    intros ? ? ? ? ?.
    revert xf pf plv.
    induction la.
    + intros ? ? ?; 
      split; intro Hin.
      inversion Hin.
      inversion Hin; 
      inversion H.
    + intros ? ? ?; 
      split; 
      intro Hin.
      rewrite map_cons in Hin.
      destruct Hin eqn:Hf.
      inversion e. 
      firstorder.
      pose proof (proj1 (IHla xf pf plv) i) as Hind.
      firstorder.
      rewrite map_cons. simpl.
      destruct Hin as [[Hla | Hlb] Hr].
      ++ left; subst; reflexivity.
      ++ right; apply IHla; firstorder.
  Qed.



  Lemma perm_membership : ∀ (A : Type) 
    (la lb : list A), Permutation la lb -> 
    (∀ x, In x la <-> In x lb) /\ 
    (List.length la = List.length lb).
  Proof.
    intros ? ? ?; split.
    intros x. 
    split; intros Hin.
    apply Permutation_in with (l := la);
    assumption.
    apply Permutation_in with (l := lb).
    apply Permutation_sym; assumption. 
    assumption.
    apply Permutation_length;
    assumption.
  Qed.


  Lemma inject_in_list : ∀ (A : Type) 
    (l : list A) (x : A) (pf : prob), 
    In (x, pf) (map (λ y : A, (y, pf)) l) <-> In x l.
  Proof.
    intros ?.
    induction l.
    + intros ? ?; 
      split; 
      intro Hin.
      inversion Hin.
      inversion Hin.
    + intros ? ?; 
      split; 
      intro Hin.
      rewrite map_cons in Hin.
      simpl. simpl in Hin.
      destruct Hin as [Hl | Hr].
      ++ left; inversion Hl; subst;
         reflexivity.
      ++ right; apply IHl with pf;
         exact Hr.
      ++ rewrite map_cons.
         simpl in Hin.
         simpl. destruct Hin.
         -
         left; subst;
         reflexivity.
         -
         right; apply IHl;
         exact H.
  Qed.

  

  Global Instance proper_fn {A : Type} : 
    Proper (eq ==> @dist_equiv A) (fun x => Ret x).
  Proof.
    intros x y Hxy.
    rewrite Hxy.
    reflexivity.
  Qed.



  Global Instance subrel_eq_respect {A B : Type} 
    (Ra : relation A) 
    (Rb : relation B) 
    (sa : subrelation Ra eq) 
    (sb : subrelation eq Rb) : 
    subrelation eq (respectful Ra Rb).
  Proof. 
    intros f g Hfg.
    subst. 
    intros a a' Raa'. 
    apply sb.
    f_equal. 
    apply (sa _ _ Raa'). 
  Qed.
  
  Global Instance pointwise_eq_ext {A B : Type} 
    (Rb : relation B) 
    (sb : subrelation Rb eq) : 
    subrelation (pointwise_relation A Rb) eq.
  Proof.
    intros f g Hfg.
    unfold pointwise_relation in Hfg.
    apply functional_extensionality.
    intros. apply sb, Hfg.
  Qed.


  (* joining two probability distribution *)
  Fixpoint join_with {A B C : Type} (f : A -> B -> C) 
    (xs : dist A) (ys : dist B) : dist C :=
    match xs with 
    | [] => [] 
    | (ax, px) :: tx =>  
      List.map (fun '(ut, pt) => (f ax ut, mul_prob px pt)) ys 
      ++ join_with f tx ys
    end.


  Fixpoint fmap {A B : Type} (f : A -> B) (xs : dist A) : dist B :=
    match xs with 
    | [] => []
    | (ax, px) :: tx => (f ax, px) :: fmap f tx 
    end.


  Lemma fmap_identity : ∀ (T : Type) (x : dist T), fmap id x = x.
  Proof.
    intro T. 
    induction x; 
    simpl; 
    try reflexivity.
    destruct a. 
    rewrite IHx. 
    reflexivity.
  Qed.


  Lemma fmap_compose : ∀ (T U V : Type) 
    (f : T → U) (g : U → V) (x : dist T),
    fmap (PreFun.compose g f) x = fmap g (fmap f x).
  Proof.
    intros ? ? ? ? ?. 
    induction x; 
    simpl; try reflexivity.
    destruct a; simpl. 
    rewrite IHx; 
    reflexivity.
  Qed.


  Global Instance dist_functor : Functor dist.
  Proof.
    constructor. 
    intros ? ? f Ha. 
    exact (@fmap A B f Ha).
  Defined.


  Global Instance dist_functor_law : 
    FunctorLaws dist_functor.
  Proof.
    constructor.
    + apply fmap_identity.
    + apply fmap_compose.
  Defined. 


  Fixpoint repeat_dist_ntimes_vector {A : Type} (d : dist A) 
    (n : nat) : dist (Vector.t A n) := 
  match n with 
  | 0 => Ret (@Vector.nil A)
  | S n' => 
    Bind d (fun u => 
      Bind (repeat_dist_ntimes_vector d n')
      (fun v => Ret (Vector.cons _ u _ v)))
  end.


  Lemma repeat_dist_ntimes_nonempty_vec {A : Type} :
    forall (n : nat) (d : dist A), 
    d <> [] -> 
    repeat_dist_ntimes_vector d n <> [].
  Proof.
    induction n;
    intros * Ha Hb; cbn.
    +
      cbv in Hb.
      congruence.
    +
      cbn in Hb.
      eapply IHn with d;
      try assumption.
      specialize (IHn d Ha).
      remember (repeat_dist_ntimes_vector d n) as ds.
      assert (Hc : ∃ d' ds', ds = d' :: ds').
      destruct ds as [|dw dws];
      [congruence| exists dw, dws; exact eq_refl].
      destruct Hc as (d' & ds' & Hd).
      rewrite Hd in Hb; clear Hd;
      cbn in Hb.
      assert (Hc : ∃ dh dt, d = dh :: dt).
      destruct d as [|dha dta];
      [congruence | exists dha, dta; exact eq_refl].
      destruct Hc as (dh & Ht & Hc);
      rewrite Hc in Hb;
      cbn in Hb.
      destruct dh as (dha, dhb);
      destruct d' as (dl, dt);
      cbn in Hb.
      congruence.
  Qed.
  

  Lemma bind_membership_elim_vec  {A : Type} {n : nat} : 
    ∀ (d : dist A) (f : A -> dist (Vector.t A (1 + n)))
    (a : Vector.t A (1 + n))  (b : prob), 
    In (a, b) (Bind d f) ->
    ∃ ldl dx dy ldr  fdl fdx fdy fdr,
    d = ldl ++ [(dx, dy)] ++ ldr ∧
    (f dx) = fdl ++ [(fdx, fdy)] ++ fdr ∧ 
    b = mul_prob dy fdy.
  Proof.
    induction d as [|(u, v) d IHd];
    intros * Ha.
    +
      simpl in Ha;
      inversion Ha.
    +
      (* destruct d *)
      destruct d as [|(uh, vh) d].
      ++
        simpl in Ha;
        rewrite app_nil_r in Ha.
        eapply in_map_iff in Ha.
        destruct Ha as ((xl, xp) & Ha & Hb).
        exists [], u, v, [].
        inversion Ha; subst; 
        clear Ha.
        eapply in_split in Hb.
        destruct Hb as (la & lb & Hb).
        rewrite Hb.
        repeat eexists.
      ++
        (* induction case *)
        remember ((uh, vh) :: d) as uvhd.
        simpl in Ha;
        eapply in_app_or in Ha;
        destruct Ha as [Ha | Ha].
        +++
          exists [], u, v, uvhd.
          eapply in_map_iff in Ha.
          destruct Ha as ((xl, xp) & Ha & Hb).
          inversion Ha; subst;
          clear Ha.
          eapply in_split in Hb.
          destruct Hb as (la & lb & Hb).
          rewrite Hb.
          repeat eexists.
        +++
          (* induction case *)
          destruct (IHd f a b Ha) as 
          (ldl & dx & dy & ldr & fdl & fdx & fdy & fdr & 
          Hb & Hc & Hd).
          exists ((u, v) :: ldl), dx, dy,
          ldr, fdl, fdx, fdy, fdr.
          split; auto.
          cbn.
          f_equal.
          exact Hb.
  Qed.
  



 
  
  Lemma bind_strip_head_elem_vec {A : Type} {n : nat} : 
    forall (da : dist (Vector.t A n)) dx 
    (ls : list (Vector.t A (1 + n) * prob)),  
    da <> [] ->
    Bind da (λ v : Vector.t A n, [(Vector.cons A dx n v, one)]) = ls ->
    da = List.map (fun '(x, y) => (Vector.tl x, y)) ls.
  Proof.
    induction da as [|(u, v) da IHd].
    +
      intros * Ha Hb.
      congruence.
    +
      (* destruct da *)
      destruct da as [|(du, dv) da].
      ++
        intros * Ha Hb.
        cbn in * |- *.
        rewrite <-Hb.
        cbn.
        f_equal; f_equal.
        rewrite mul_prob_comm.
        unfold mul_prob, one.
        destruct v; cbn; 
        f_equal; nia.
      ++
        (** induction case **)
        remember ((du, dv) :: da) as dha.
        intros * Ha Hb.
        cbn in * |- *.
        rewrite <-Hb.
        cbn.
        f_equal; f_equal.
        rewrite mul_prob_comm.
        unfold mul_prob, one.
        destruct v; cbn; 
        f_equal; nia.
        eapply IHd.
        rewrite Heqdha.
        intros Hf; congruence.
        eauto.
  Qed.
  
        
  

  (* 
    Let's assume d is a uniform and non-empty distribution.
  *)
  Lemma repeat_dist_ntimes_vector_prob {A : Type} : 
    forall (n : nat) (d d' : dist A) (a : Vector.t A n)
    (b : prob) (p : A) (q : positive),
    d = (p, mk_prob 1 q) :: d' -> 
    (forall x y, In (x, y) d -> y = mk_prob 1 q) -> 
    In (a, b) (repeat_dist_ntimes_vector d n) ->
    b = mk_prob 1 (Pos.of_nat (Nat.pow (Pos.to_nat q) n)).
  Proof.
    induction n.
    +
       intros * Ha Hb Hc.
      cbn in Hc.
      destruct Hc as [Hc | Hc]; 
      inversion Hc; subst;
      try reflexivity.
    +
      intros  * Ha Hb Hc.
      cbn in * |- *.
      remember ((repeat_dist_ntimes_vector d n)) as ds.
      remember ((λ u : A, Bind ds 
        (λ v : Vector.t A n, Ret (Vector.cons A u n v)))) as f.
      eapply  bind_membership_elim_vec in Hc.
      destruct Hc as (ldl & dx & dy & ldr & fdl & fdx & 
      fdy & fdr & Hc & Hd & He).
      subst.
      assert (He : 
      {| num := 1; denum := Pos.of_nat (Pos.to_nat q * Nat.pow (Pos.to_nat q) n) |} = 
      mul_prob ({| num := 1; denum := q|}) 
        ({| num := 1; denum := Pos.of_nat (Nat.pow (Pos.to_nat q) n)|})).
      unfold mul_prob; f_equal.
      rewrite Nat2Pos.inj_mul, Pos2Nat.id.
      reflexivity.
      nia. 
      eapply PeanoNat.Nat.pow_nonzero; nia.
      rewrite He; clear He.
      f_equal.
      eapply Hb.
      rewrite Hc.
      instantiate (1 := dx).
      eapply in_app_iff; right; left;
      reflexivity.
      eapply IHn;
      try assumption.
      apply eq_sym; exact Hc.
      intros ? ? He.
      eapply Hb; 
      rewrite Hc.
      instantiate (1 := x).
      exact He.
      rewrite Hc in Hd.
      remember ((repeat_dist_ntimes_vector (ldl ++ [(dx, dy)] ++ ldr) n)) 
      as da.
      unfold Ret in Hd.
      remember (fdl ++ [(fdx, fdy)] ++ fdr) as ls.
       (* Everything works upto this point *)
      eapply bind_strip_head_elem_vec in Hd.
      rewrite Hd.
      eapply in_map_iff.
      exists (fdx, fdy).
      split. eauto.
      rewrite Heqls.
      eapply in_app_iff; right; left;
      reflexivity.
      rewrite Heqda.
      eapply repeat_dist_ntimes_nonempty_vec.
      intro Hf.
      congruence.
  Qed.



  Lemma uniform_with_replacement_non_empty {A : Type} : 
    forall (lf : list A) (Hlf : lf <> []),
    uniform_with_replacement lf Hlf ≠ [].
  Proof.
    intros [|hlf lf] ?.
    +
      intro Ha; congruence.
    +
      intros Ha; 
      unfold uniform_with_replacement in Ha;
      cbn in Ha;
      congruence.
  Qed.



  Lemma uniform_probability {A : Type} : 
    forall (lf : list A)  (Hlf : lf <> []) a b, 
    In (a, b) (uniform_with_replacement lf Hlf) ->
    b = mk_prob 1 (Pos.of_nat (List.length lf)).
  Proof.
    intros * Ha.
    unfold uniform_with_replacement in Ha.
    apply prob_list in Ha.
    destruct Ha as [_ Ha].
    exact Ha.
  Qed.



  Lemma uniform_probability_multidraw_prob {A : Type} :
    forall n lf (a : Vector.t A n) b (Hlf : lf <> []), 
    In (a, b) (repeat_dist_ntimes_vector 
      (uniform_with_replacement lf Hlf) n) ->
    b = mk_prob 1 (Pos.of_nat 
      (Nat.pow (List.length lf) n)).
  Proof.
    intros * Ha.
    assert (Hb : (length lf) = 
    Pos.to_nat (Pos.of_nat (length lf))).
    rewrite Nat2Pos.id. reflexivity.
    destruct lf; 
    [congruence | cbn; nia].
    rewrite Hb; clear Hb.
    assert (Hb : ∃ lfh lft, lf = lfh :: lft).
    destruct lf as [|lfh lft];
    [congruence | exists lfh, lft; reflexivity].
    destruct Hb as (lfh & lft & Hb);
    generalize dependent Hlf.
    rewrite Hb.
    intros * Ha.
    eapply repeat_dist_ntimes_vector_prob with 
    (d := (uniform_with_replacement (lfh :: lft) Hlf))
    (p := lfh) (d' := map
    (λ x : A,
       (x, {|
          num := 1;
          denum :=
            match length lft with
            | 0%nat => 1
            | S _ => Pos.succ (Pos.of_nat (length lft))
            end
        |})) lft).
    unfold uniform_with_replacement; cbn.
    reflexivity.
    eapply uniform_probability.
    exact Ha.
  Qed.


  Theorem distribution_length : 
    forall (A B : Type) (f : A -> B) (d : dist A) , 
    List.length (Bind d (fun u => Ret (f u))) = List.length d.
  Proof.
    intros ? ?. 
    induction d as [|(u, v) d IHd].
    + simpl; reflexivity.
    + simpl; rewrite IHd; reflexivity.
  Qed.  


End Distr.


Section Event.

  Context 
    {A : Type}
    (Hdec: forall x y : A, {x = y} + {x <> y}).


  (* event as a boolean function (computable) *)
  Definition event := A -> bool.


  (* complement of an evant *)
  Definition comp_event (e : event) := 
    fun x => negb (e x).

  (* list of event in the probability distribution *)
  Definition list_of_events (e : event) (xs : dist A) : dist A  := 
    List.filter (fun '(x, y) => e x) xs. 

  (* sum of the probabilities in the distribution *)
  Definition prob_of_an_event (e : event ) (xs : dist A) : prob := 
    List.fold_right (fun '(tx, bx) ax => add_prob ax bx) 
    zero (list_of_events e xs).
  
  
  Definition union_of_events (e₁ e₂ : event) (xs : dist A) : dist A :=
    List.filter (fun '(x, y) => orb (e₁ x) (e₂ x)) xs.

  Definition intersection_of_events (e₁ e₂ : event) 
    (xs : dist A) : dist A := 
    List.filter (fun '(x, y) => andb (e₁ x) (e₂ x)) xs.
  
  (* Non dependent function that sums all the probabilites  *)
  Fixpoint rec_sum_prob (l : dist A) : prob :=
    match l with 
    | [] => zero
    | (_, h) :: t => add_prob h (rec_sum_prob t)
    end. 


  Local Infix "=r=" := dist_equiv 
  (at level 70, no associativity).


  (* A ∪ B =r= A + B - A ∩ B *)
  Theorem union_intersection_proof : 
    forall (xs : dist A) (e1 e2 : event), 
    (union_of_events e1 e2 xs ++ intersection_of_events e1 e2 xs) =r= 
    (list_of_events e1 xs ++ list_of_events e2 xs).
  Proof.
    intros ?.
    unfold union_of_events, 
    intersection_of_events,
    list_of_events.
    induction xs.
    + simpl; 
      intros ? ?;
      reflexivity.
    + simpl; intros ? ?. 
      destruct a as [ap bp].
      destruct (e1 ap) eqn:He1; 
      destruct (e2 ap) eqn:He2; 
      simpl.
      apply cons_proper.
      rewrite dist_equiv_inv_comm.
      assert (Hf: filter (λ '(x, _), e1 x) xs ++ (ap, bp) :: filter (λ '(x, _), e2 x) xs  =r= 
        (ap, bp) :: filter (λ '(x, _), e2 x) xs ++ filter (λ '(x, _), e1 x) xs).
      rewrite dist_equiv_inv_comm. 
      reflexivity.
      rewrite Hf; simpl. 
      apply cons_proper.
      rewrite dist_equiv_inv_comm. 
      clear Hf.
      assert (Hf: filter (λ '(x, _), e2 x) xs ++ filter (λ '(x, _), e1 x) xs =r=
        filter (λ '(x, _), e1 x) xs ++ filter (λ '(x, _), e2 x) xs).
      rewrite dist_equiv_inv_comm; reflexivity.
      rewrite Hf, IHxs; reflexivity.
      apply cons_proper, IHxs; reflexivity.
      assert (Hf: filter (λ '(x, _), e1 x) xs ++ (ap, bp) :: filter (λ '(x, _), e2 x) xs =r= 
        (ap, bp) :: filter (λ '(x, _), e2 x) xs ++ filter (λ '(x, _), e1 x) xs).
      rewrite dist_equiv_inv_comm; reflexivity.
      rewrite Hf.
      apply cons_proper.
      clear Hf.
      assert (Hf : filter (λ '(x, _), e2 x) xs ++ filter (λ '(x, _), e1 x) xs =r= 
        filter (λ '(x, _), e1 x) xs ++ filter (λ '(x, _), e2 x) xs).
      rewrite dist_equiv_inv_comm.
      reflexivity.
      rewrite Hf, IHxs; reflexivity.
      apply IHxs.
  Qed.


  (* Event and its complement preservs the universe (modulo =r=)*)
  Lemma universe_event_comp_event : 
    forall (l : dist A) (f : event),
    List.filter (fun '(x, _) => f x) l ++ 
    List.filter (fun '(x, _) => comp_event f x) l =r= l.
  Proof.
    intros ?; 
    unfold comp_event.
    induction l.
    + simpl; intros ?; 
      reflexivity.
    + destruct a as (a & ap); 
      simpl; intros ?.
      refine (match (f a) as a' return f a = a' -> _ with 
        | true => fun Ht => _  
        | false => fun Hf => _ 
      end eq_refl).
      rewrite Ht; simpl;
      rewrite IHl; reflexivity.
      rewrite Hf; simpl.
      rewrite dist_equiv_inv_comm.
      simpl. 
      apply cons_proper.
      rewrite dist_equiv_inv_comm.
      rewrite IHl; reflexivity.
  Qed.

  Local Infix "=p=" := prob_equiv 
    (at level 70, no associativity).

 


  Lemma sum_prob_event_comp_event : 
    forall (l : dist A) (f : event),
    rec_sum_prob l =p= 
    add_prob (prob_of_an_event f l) (prob_of_an_event (comp_event f) l).
  Proof.
    intros ?. 
    unfold prob_of_an_event, comp_event.
    induction l; 
    intros ?; 
    simpl in * |- *.
    + subst; simpl; reflexivity.
    + destruct a as (ap & bp).
      destruct (f ap) eqn:Hf.
      simpl. 
      assert (Hft: add_prob
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events f l)) bp =
        add_prob bp
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events f l))). 
      rewrite add_prob_comm;
      reflexivity.
      rewrite Hft; 
      clear Hft.
      rewrite add_prob_assoc.
      apply add_proper.
      reflexivity. 
      apply IHl.
      simpl.
      assert (Hft: (add_prob
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events (λ x : A, negb (f x)) l)) bp) = 
        (add_prob bp
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events (λ x : A, negb (f x)) l)))). 
      rewrite add_prob_comm.
      reflexivity.
      rewrite Hft; clear Hft.
      assert (Hft:
      add_prob
      (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events f l))
      (add_prob bp
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events (λ x : A, negb (f x)) l))) = 
      add_prob 
      (add_prob bp
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events (λ x : A, negb (f x)) l)))
        (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (list_of_events f l))).
      rewrite add_prob_comm; 
      reflexivity.
      rewrite Hft; clear Hft.
      rewrite add_prob_assoc.
      apply add_proper.
      reflexivity. 
      rewrite add_prob_comm.  
      apply IHl.
  Qed.

  Lemma rec_sum_prob_eq_sum_of_uniform_with_replacement : 
    forall l, 
    rec_sum_prob l =p= 
    sum_of_uniform_with_replacement l.
  Proof.
    induction l as [|(ax, ay) l IHl]. 
    + simpl; reflexivity.
    + simpl. rewrite IHl.
      rewrite add_prob_comm.
      reflexivity.
  Qed.

  Lemma sum_of_uniform_prob_event_comp_event : 
    forall (l : dist A) (f : event),
    sum_of_uniform_with_replacement l =p= 
    add_prob (prob_of_an_event f l) (prob_of_an_event (comp_event f) l).
  Proof.
    intros *.
    rewrite <-rec_sum_prob_eq_sum_of_uniform_with_replacement.
    apply sum_prob_event_comp_event.
  Qed.
  
  

  Local Infix "<p=" := (leq) (at level 70).

  Lemma fold_right_filter_map_add_zero : forall (e : event) l k, 
    fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
    (filter (λ '(x, _), e x) 
      (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat k |})) l)) <p= 
      mk_prob (List.length l) (Pos.of_nat k) = true.
  Proof.
    intros ? ?.
    induction l.
    + simpl; reflexivity.
    + intros ?. 
      rewrite map_cons.
      destruct (e a) eqn:H.
      simpl. 
      rewrite H; simpl.
      rewrite add_prob_comm.
      destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (filter (λ '(x, _), e x)
        (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat k |})) l))) eqn:Hf.
      simpl in * |- *.
      apply PeanoNat.Nat.leb_le.
      specialize (IHl k). 
      rewrite Hf in IHl. 
      simpl in IHl.
      apply PeanoNat.Nat.leb_le in IHl. 
      nia.
      (* false case *)
      simpl. 
      rewrite H.
      destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
        (filter (λ '(x, _), e x)
        (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat k |})) l))) eqn:Hf.
      simpl in * |- *.
      specialize (IHl k).
      rewrite Hf in IHl. 
      simpl in IHl.
      apply PeanoNat.Nat.leb_le in IHl. 
      apply PeanoNat.Nat.leb_le. 
      nia.
  Qed.


  (* Probability of an event is bounded between 0 and 1 (included) *)
  Lemma event_uniform_prob : forall (e : event) (l : list A) 
    (H : l <> []) (xs : dist A) pevent, 
    xs = uniform_with_replacement l H -> 
    pevent = prob_of_an_event e xs -> 
    zero <p= pevent = true ∧ pevent <p= one = true.
  Proof.
    unfold uniform_with_replacement, 
    prob_of_an_event, 
    list_of_events.
    intros ? ? ? ? ? Hxs Hpevent.
    rewrite Hpevent, Hxs. 
    split.
    pose proof (fold_right_filter_map_add_zero e l (length l)) as Hf.
    destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
      (filter (λ '(x, _), e x)
      (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat (length l) |})) l))) eqn:Hff.
    simpl in * |- *; reflexivity.
    pose proof (fold_right_filter_map_add_zero e l (length l)) as Hf.
    destruct (fold_right (λ '(_, bx) (ax : prob), add_prob ax bx) zero
      (filter (λ '(x, _), e x)
      (map (λ x : A, (x, {| num := 1; denum := Pos.of_nat (length l) |})) l))) eqn:Hff.
    simpl in * |- *. 
    apply PeanoNat.Nat.leb_le. 
    apply PeanoNat.Nat.leb_le in Hf.
    nia.
  Qed.

  (* choice p a b := selects a with probablity p and 
     b with probability 1 - p *)
  Definition choice (p : prob) (a b : A) : dist A :=
    [(a, p); (b, mk_prob (Pos.to_nat (denum p) - num p) (denum p))].

  

  Lemma choice_correct : ∀ (p : prob) (a b : A), 
    zero <p= p = true -> 
    p <p= one = true -> 
    rec_sum_prob (choice p a b) =p= one.
  Proof.
    intros ? ? ? Hzero Hone.
    unfold choice. 
    destruct p as (ap & bp). 
    simpl.
    apply one_prob. 
    assert (Ht : Pos.to_nat (bp * 1) = Pos.to_nat bp) by nia.
    rewrite Ht; clear Ht.
    assert (Ht : (Pos.to_nat bp - ap) * Pos.to_nat 1 + 0 = 
      (Pos.to_nat bp - ap)).
    nia.
    rewrite Ht; clear Ht.
    rewrite PeanoNat.Nat.mul_sub_distr_r.
    assert (Ht : Pos.to_nat (bp * (bp * 1)) = Pos.to_nat (bp * bp)).
    nia. 
    rewrite Ht; clear Ht.
    rewrite Nat.add_comm, Nat.sub_add.
    nia.
    apply leq_prob in Hone.
    simpl in Hone. nia.
  Qed.


  
  


End Event.

 
Section Example.

    Export MonadNotation.
    Open Scope monad_scope.

    Eval compute in repeat_dist_ntimes_vector [(1, mk_prob 1 1)] 3.
    Fact Hneq : [1; 2; 3; 4] <> [].
    Proof.
        intro H; inversion H.
    Defined. 

    Eval compute in uniform_with_replacement [1; 2; 3; 4] Hneq.
    (*
      [(1, {| num := 1; denum := 4 |}); (2, {| num := 1; denum := 4 |});
       (3, {| num := 1; denum := 4 |}); (4, {| num := 1; denum := 4 |})]
     : dist nat
    *)
    
    (*
    Definition prob1 (l : list nat) (H : l <> []):=
      Bind (uniform_with_replacement l H) (fun x => 
        Bind (uniform_with_replacement l H) (fun y => 
          Ret (x * y, x, y))). 
    *)
    Definition prob1 (l : list nat) (H : l <> []) :=
      x <- uniform_with_replacement l H ;;
      y <- uniform_with_replacement l H ;; 
      ret  (x, y).

    (*
    Definition prob2 (l : list nat) (H : l <> []) :=
      Bind (uniform_with_replacement l H) (fun y => 
        Bind (uniform_with_replacement l H) (fun x => 
          Ret (y * x, y, x))).
    *)

    Definition prob2 (l : list nat) (H : l <> []) :=
      y <- uniform_with_replacement l H ;;
      x <- uniform_with_replacement l H ;; 
      ret  (y, x).
  
    Eval compute in prob1 [1; 2; 3; 4] Hneq.
    (*
      = [(1, 1, {| num := 1; denum := 16 |});
       (1, 2, {| num := 1; denum := 16 |});
       (1, 3, {| num := 1; denum := 16 |});
       (1, 4, {| num := 1; denum := 16 |});
       (2, 1, {| num := 1; denum := 16 |});
       (2, 2, {| num := 1; denum := 16 |});
       (2, 3, {| num := 1; denum := 16 |});
       (2, 4, {| num := 1; denum := 16 |});
       (3, 1, {| num := 1; denum := 16 |});
       (3, 2, {| num := 1; denum := 16 |});
       (3, 3, {| num := 1; denum := 16 |});
       (3, 4, {| num := 1; denum := 16 |});
       (4, 1, {| num := 1; denum := 16 |});
       (4, 2, {| num := 1; denum := 16 |});
       (4, 3, {| num := 1; denum := 16 |});
       (4, 4, {| num := 1; denum := 16 |})]
     : dist (nat * nat)

    *)

    Eval compute in prob2 [1; 2; 3; 4] Hneq.
    (*
       [(1, 1, {| num := 1; denum := 16 |});
       (1, 2, {| num := 1; denum := 16 |});
       (1, 3, {| num := 1; denum := 16 |});
       (1, 4, {| num := 1; denum := 16 |});
       (2, 1, {| num := 1; denum := 16 |});
       (2, 2, {| num := 1; denum := 16 |});
       (2, 3, {| num := 1; denum := 16 |});
       (2, 4, {| num := 1; denum := 16 |});
       (3, 1, {| num := 1; denum := 16 |});
       (3, 2, {| num := 1; denum := 16 |});
       (3, 3, {| num := 1; denum := 16 |});
       (3, 4, {| num := 1; denum := 16 |});
       (4, 1, {| num := 1; denum := 16 |});
       (4, 2, {| num := 1; denum := 16 |});
       (4, 3, {| num := 1; denum := 16 |});
       (4, 4, {| num := 1; denum := 16 |})]
     : dist (nat * nat)

    *)

    Local Infix "=r=" := dist_equiv 
    (at level 70, no associativity).

    (* Two probability distributions are same *)
    Lemma similar_distribution : forall (l : list nat) (H : l <> []),  
      @prob1 l H =r= @prob2 l H.
    Proof.
      intros *.
      unfold prob1, prob2. 
      simpl. 
      reflexivity.
    Qed.


    Eval compute in 
      (repeat_dist_ntimes_vector
        (uniform_with_replacement [1; 2; 3; 4] Hneq) 2).

   
    (*
      [([1; 1], {| num := 1; denum := 16 |});
        ([1; 2], {| num := 1; denum := 16 |});
        ([1; 3], {| num := 1; denum := 16 |});
        ([1; 4], {| num := 1; denum := 16 |});
        ([2; 1], {| num := 1; denum := 16 |});
        ([2; 2], {| num := 1; denum := 16 |});
        ([2; 3], {| num := 1; denum := 16 |});
        ([2; 4], {| num := 1; denum := 16 |});
        ([3; 1], {| num := 1; denum := 16 |});
        ([3; 2], {| num := 1; denum := 16 |});
        ([3; 3], {| num := 1; denum := 16 |});
        ([3; 4], {| num := 1; denum := 16 |});
        ([4; 1], {| num := 1; denum := 16 |});
        ([4; 2], {| num := 1; denum := 16 |});
        ([4; 3], {| num := 1; denum := 16 |});
        ([4; 4], {| num := 1; denum := 16 |})]
     : dist (list nat)

    
    *)

End Example.


(* Permutations, supports and deterministic continuations: generic
   lemmas used by Compiler/TranscriptZK.v and Typed/CompTyped.v. *)
Section DistrPerm.

  (* Binding a deterministic continuation is a map. *)
  Lemma bind_ret_map {A B : Type} :
    ∀ (d : dist A) (f : A -> B),
    Bind d (fun a => Ret (f a)) =
    List.map (fun '(a, p) => (f a, mul_prob p Prob.one)) d.
  Proof.
    induction d as [|(a, p) d ihd].
    +
      intros *; reflexivity.
    +
      intros *; cbn.
      rewrite ihd; reflexivity.
  Qed.

  (* T0.5: if σ permutes the distribution d, then post-composing
     with σ does not change the output distribution. *)
  Lemma bind_ret_perm :
    ∀ (A B : Type) (d : dist A) (σ : A -> A) (f g : A -> B),
    Permutation (List.map (fun '(a, p) => (σ a, p)) d) d ->
    (∀ a, f a = g (σ a)) ->
    Permutation (Bind d (fun a => Ret (f a)))
      (Bind d (fun a => Ret (g a))).
  Proof.
    intros * ha hb.
    rewrite !bind_ret_map.
    eapply Permutation_trans.
    2: {
      eapply Permutation_map with
        (f := fun '(a, p) => (g a, mul_prob p Prob.one)).
      exact ha.
    }
    rewrite List.map_map.
    eapply Permutation_refl'.
    eapply List.map_ext.
    intros (a, p).
    rewrite hb; reflexivity.
  Qed.

  (* The support (first components) of a Bind. *)
  Lemma bind_fst {A B : Type} :
    ∀ (d : dist A) (f : A -> dist B),
    List.map fst (Bind d f) =
    List.flat_map (fun a => List.map fst (f a)) (List.map fst d).
  Proof.
    induction d as [|(a, p) d ihd].
    +
      intros *; reflexivity.
    +
      intros *; cbn.
      rewrite List.map_app, List.map_map, ihd.
      f_equal.
      eapply List.map_ext.
      intros (b, q); reflexivity.
  Qed.

  Lemma bind_ret_fst {A B : Type} :
    ∀ (d : dist A) (f : A -> B),
    List.map fst (Bind d (fun a => Ret (f a))) =
    List.map f (List.map fst d).
  Proof.
    intros *.
    rewrite bind_ret_map, !List.map_map.
    eapply List.map_ext.
    intros (a, p); reflexivity.
  Qed.

  (* Support of a product draw. *)
  Lemma bind_bind_ret_fst {A B C : Type} :
    ∀ (da : dist A) (db : dist B) (g : A -> B -> C),
    List.map fst (Bind da (fun a => Bind db (fun b => Ret (g a b)))) =
    List.flat_map (fun a => List.map (g a) (List.map fst db))
      (List.map fst da).
  Proof.
    intros *.
    rewrite bind_fst.
    eapply List.flat_map_ext.
    intro a.
    eapply bind_ret_fst.
  Qed.

  Lemma uniform_fst {A : Type} :
    ∀ (l : list A) (Hl : l <> List.nil),
    List.map fst (uniform_with_replacement l Hl) = l.
  Proof.
    intros *.
    unfold uniform_with_replacement.
    rewrite List.map_map; cbn.
    eapply List.map_id.
  Qed.

  Lemma nodup_flat_map {A B : Type} (g : A -> list B) :
    ∀ (l : list A),
    List.NoDup l ->
    (∀ a, List.In a l -> List.NoDup (g a)) ->
    (∀ a a' b, List.In a l -> List.In a' l ->
      List.In b (g a) -> List.In b (g a') -> a = a') ->
    List.NoDup (List.flat_map g l).
  Proof.
    induction l as [|x l ihl].
    +
      intros * ha hb hc; cbn.
      constructor.
    +
      intros * ha hb hc; cbn.
      inversion ha as [|y l' hd he]; subst.
      eapply List.NoDup_app.
      ++
        eapply hb; left; reflexivity.
      ++
        eapply ihl.
        exact he.
        intros a hf. eapply hb; right; exact hf.
        intros a a' b hf hg hh hi.
        eapply (hc a a' b); try assumption.
        right; exact hf.
        right; exact hg.
      ++
        intros b hf hg.
        eapply List.in_flat_map in hg.
        destruct hg as (a & hg & hh).
        eapply hd.
        rewrite (hc x a b); try assumption.
        left; reflexivity.
        right; exact hg.
  Qed.

  Lemma nodup_prod {A B C : Type} (g : A -> B -> C) :
    ∀ (la : list A) (lb : list B),
    List.NoDup la -> List.NoDup lb ->
    (∀ a b a' b', g a b = g a' b' -> a = a' ∧ b = b') ->
    List.NoDup (List.flat_map (fun a => List.map (g a) lb) la).
  Proof.
    intros * ha hb hc.
    eapply nodup_flat_map.
    +
      exact ha.
    +
      intros a hd.
      eapply Injective_map_NoDup.
      intros b b' he.
      eapply (hc a b a b'); exact he.
      exact hb.
    +
      intros a a' c hd he hf hg.
      eapply List.in_map_iff in hf, hg.
      destruct hf as (b & hf & hh).
      destruct hg as (b' & hg & hi).
      eapply (hc a b a' b').
      rewrite hf, hg; reflexivity.
  Qed.

  Lemma in_prod {A B C : Type} (g : A -> B -> C) :
    ∀ (la : list A) (lb : list B) (a : A) (b : B),
    List.In a la -> List.In b lb ->
    List.In (g a b) (List.flat_map (fun a => List.map (g a) lb) la).
  Proof.
    intros * ha hb.
    eapply List.in_flat_map.
    exists a; split.
    exact ha.
    eapply List.in_map; exact hb.
  Qed.

  (* n independent draws from a full, duplicate-free list enumerate
     the vectors of length n exactly once. *)
  Lemma repeat_vector_fst_full {A : Type} :
    ∀ (n : nat) (d : dist A),
    (∀ x : A, List.In x (List.map fst d)) ->
    ∀ v : Vector.t A n,
    List.In v (List.map fst (repeat_dist_ntimes_vector d n)).
  Proof.
    induction n as [|n ihn].
    +
      intros * ha v.
      rewrite (vector_inv_0 v).
      left; reflexivity.
    +
      intros * ha v.
      destruct (vector_inv_S v) as (vh & vt & hb).
      subst; cbn.
      rewrite bind_bind_ret_fst.
      eapply in_prod with (g := fun u w => Vector.cons _ u _ w).
      eapply ha.
      eapply ihn; exact ha.
  Qed.

  Lemma repeat_vector_fst_nodup {A : Type} :
    ∀ (n : nat) (d : dist A),
    List.NoDup (List.map fst d) ->
    List.NoDup (List.map fst (repeat_dist_ntimes_vector d n)).
  Proof.
    induction n as [|n ihn].
    +
      intros * ha; cbn.
      constructor.
      intro hb; inversion hb.
      constructor.
    +
      intros * ha; cbn.
      rewrite bind_bind_ret_fst.
      eapply nodup_prod with (g := fun u w => Vector.cons _ u _ w).
      exact ha.
      eapply ihn; exact ha.
      intros a b a' b' hb.
      eapply Vector.cons_inj in hb.
      exact hb.
  Qed.

  (* Summing probabilities does not depend on the order of the
     summands: add_prob is commutative and associative on the nose
     (no normalisation of fractions is involved). *)
  Lemma add_prob_swap :
    ∀ (a p q : prob),
    add_prob (add_prob a p) q = add_prob (add_prob a q) p.
  Proof.
    intros (an, ad) (pn, pd) (qn, qd); cbn.
    f_equal; nia.
  Qed.

  (* The probability of an event is invariant under dist_equiv. *)
  Lemma prob_of_an_event_perm {A : Type} :
    ∀ (e : @event A) (xs ys : dist A),
    Permutation xs ys ->
    prob_of_an_event e xs = prob_of_an_event e ys.
  Proof.
    intros e xs ys ha.
    unfold prob_of_an_event, list_of_events.
    induction ha as [| (x, p) xs ys ha ihp
      | (x, p) (y, q) xs | xs ys zs ha ihp hb ihq].
    +
      reflexivity.
    +
      cbn.
      destruct (e x); cbn.
      rewrite ihp; reflexivity.
      exact ihp.
    +
      cbn.
      destruct (e x); destruct (e y); cbn; try reflexivity.
      eapply add_prob_swap.
    +
      rewrite ihp; exact ihq.
  Qed.

  (* Post-processing a deterministic continuation. *)

  Lemma bind_ret_ext {A B : Type} :
    ∀ (d : dist A) (f g : A -> B),
    (∀ a, f a = g a) ->
    Bind d (fun a => Ret (f a)) = Bind d (fun a => Ret (g a)).
  Proof.
    intros * ha.
    rewrite !bind_ret_map.
    eapply List.map_ext.
    intros (a, p).
    rewrite ha; reflexivity.
  Qed.

  Lemma bind_ret_post {A B C : Type} :
    ∀ (d : dist A) (f : A -> B) (h : B -> C),
    Bind d (fun a => Ret (h (f a))) =
    List.map (fun '(b, p) => (h b, p)) (Bind d (fun a => Ret (f a))).
  Proof.
    intros *.
    rewrite !bind_ret_map, List.map_map.
    eapply List.map_ext.
    intros (a, p); reflexivity.
  Qed.

  (* ---- Bind respects dist_equiv; independent draws commute ---- *)

  Lemma mul_prob_one_r : ∀ (p : prob), mul_prob p Prob.one = p.
  Proof.
    intros (pn, pd); cbn.
    f_equal; lia.
  Qed.

  Lemma mul_prob_swap :
    ∀ (p q r : prob),
    mul_prob p (mul_prob q r) = mul_prob q (mul_prob p r).
  Proof.
    intros (pn, pd) (qn, qd) (rn, rd); cbn.
    f_equal; lia.
  Qed.

  (* With mul_prob_one_r, binding a deterministic continuation is a
     map that leaves the probabilities alone. *)
  Lemma bind_ret_map_id {A B : Type} :
    ∀ (d : dist A) (f : A -> B),
    Bind d (fun a => Ret (f a)) =
    List.map (fun '(a, p) => (f a, p)) d.
  Proof.
    intros *.
    rewrite bind_ret_map.
    eapply List.map_ext.
    intros (a, p).
    rewrite mul_prob_one_r; reflexivity.
  Qed.

  Lemma bind_perm_l :
    ∀ (A B : Type) (d d' : dist A) (f : A -> dist B),
    Permutation d d' -> Permutation (Bind d f) (Bind d' f).
  Proof.
    intros * ha.
    induction ha as [| (x, p) xs ys ha ihp
      | (x, p) (y, q) xs | xs ys zs ha ihp hb ihq].
    +
      constructor.
    +
      cbn.
      eapply Permutation_app_head; exact ihp.
    +
      cbn.
      rewrite !List.app_assoc.
      eapply Permutation_app_tail.
      eapply Permutation_app_comm.
    +
      eapply Permutation_trans; [exact ihp | exact ihq].
  Qed.

  Lemma bind_perm_r :
    ∀ (A B : Type) (d : dist A) (f g : A -> dist B),
    (∀ a p, List.In (a, p) d -> Permutation (f a) (g a)) ->
    Permutation (Bind d f) (Bind d g).
  Proof.
    induction d as [|(a, p) d ihd].
    +
      intros * ha; constructor.
    +
      intros * ha; cbn.
      eapply Permutation_app.
      eapply Permutation_map.
      eapply (ha a p); left; reflexivity.
      eapply ihd.
      intros b q hb.
      eapply (ha b q); right; exact hb.
  Qed.

  Lemma bind_nil_r {A B : Type} :
    ∀ (d : dist A), Bind d (fun _ => @List.nil (B * prob)) = List.nil.
  Proof.
    induction d as [|(a, p) d ihd].
    +
      reflexivity.
    +
      cbn; exact ihd.
  Qed.

  Lemma bind_scale {A B : Type} :
    ∀ (d : dist A) (k : A -> dist B) (p : prob),
    Bind d (fun a =>
      List.map (fun '(u, pt) => (u, mul_prob p pt)) (k a)) =
    List.map (fun '(u, pt) => (u, mul_prob p pt)) (Bind d k).
  Proof.
    induction d as [|(a, q) d ihd].
    +
      intros *; reflexivity.
    +
      intros *; cbn.
      rewrite ihd, List.map_app, !List.map_map.
      f_equal.
      eapply List.map_ext.
      intros (u, pt).
      rewrite mul_prob_swap; reflexivity.
  Qed.

  Lemma bind_app_fun {A B : Type} :
    ∀ (d : dist A) (g h : A -> dist B),
    Permutation (Bind d (fun a => g a ++ h a)) (Bind d g ++ Bind d h).
  Proof.
    induction d as [|(a, p) d ihd].
    +
      intros *; constructor.
    +
      intros *; cbn.
      rewrite List.map_app.
      eapply Permutation_trans.
      eapply Permutation_app_head; eapply ihd.
      rewrite <-!List.app_assoc.
      eapply Permutation_app_head.
      rewrite !List.app_assoc.
      eapply Permutation_app_tail.
      eapply Permutation_app_comm.
  Qed.

  Lemma bind_comm :
    ∀ (A B C : Type) (da : dist A) (db : dist B)
      (f : A -> B -> dist C),
    Permutation
      (Bind da (fun a => Bind db (fun b => f a b)))
      (Bind db (fun b => Bind da (fun a => f a b))).
  Proof.
    induction da as [|(a, p) da ihd].
    +
      intros *; cbn.
      rewrite bind_nil_r; constructor.
    +
      intros *; cbn.
      eapply Permutation_sym.
      eapply Permutation_trans.
      eapply bind_app_fun.
      rewrite bind_scale.
      eapply Permutation_app_head.
      eapply Permutation_sym.
      eapply ihd.
  Qed.

  (* An injective self-map of a duplicate-free full list permutes
     its uniform distribution. *)
  Lemma uniform_perm_bij {A : Type} :
    ∀ (l : list A) (Hl : l <> List.nil) (σ τ : A -> A),
    List.NoDup l -> (∀ x, List.In x l) -> (∀ x, τ (σ x) = x) ->
    Permutation
      (List.map (fun '(a, p) => (σ a, p))
        (uniform_with_replacement l Hl))
      (uniform_with_replacement l Hl).
  Proof.
    intros * ha hb hc.
    unfold uniform_with_replacement.
    rewrite List.map_map.
    rewrite <-List.map_map with (f := σ)
      (g := fun x => (x, mk_prob 1 (Pos.of_nat (List.length l)))).
    eapply Permutation_map.
    eapply NoDup_Permutation_bis.
    +
      eapply Injective_map_NoDup.
      intros x y hd.
      rewrite <-(hc x), <-(hc y), hd; reflexivity.
      exact ha.
    +
      rewrite List.length_map; constructor.
    +
      intros x hd; eapply hb.
  Qed.

  (* ---- Continuations ---- *)

  Lemma bind_ext {A B : Type} :
    ∀ (d : dist A) (f g : A -> dist B),
    (∀ a, f a = g a) -> Bind d f = Bind d g.
  Proof.
    induction d as [|(a, p) d ihd].
    +
      intros * ha; reflexivity.
    +
      intros * ha; cbn.
      rewrite (ha a), (ihd f g ha); reflexivity.
  Qed.

  (* If two deterministic experiments have the same output
     distribution, they still do after any common continuation. *)
  Lemma bind_cont_perm {A A' B C : Type} :
    ∀ (d : dist A) (d' : dist A') (f : A -> B) (f' : A' -> B)
      (k : B -> dist C),
    Permutation (Bind d (fun a => Ret (f a)))
      (Bind d' (fun a => Ret (f' a))) ->
    Permutation (Bind d (fun a => k (f a)))
      (Bind d' (fun a => k (f' a))).
  Proof.
    intros * ha.
    assert (hb : ∀ (X : Type) (e : dist X) (h : X -> B),
      Bind e (fun a => k (h a)) =
      Bind (Bind e (fun a => Ret (h a))) k).
    {
      intros *.
      rewrite bind_assoc.
      eapply bind_ext.
      intro a.
      rewrite bind_ret_left; reflexivity.
    }
    rewrite (hb A d f), (hb A' d' f').
    eapply bind_perm_l; exact ha.
  Qed.

  (* Continuing after a product draw. *)
  Lemma bind_prod {A B C : Type} :
    ∀ (da : dist A) (db : dist B) (k : A * B -> dist C),
    Bind (Bind da (fun a => Bind db (fun b => Ret (a, b)))) k =
    Bind da (fun a => Bind db (fun b => k (a, b))).
  Proof.
    intros *.
    rewrite bind_assoc.
    eapply bind_ext; intro a.
    rewrite bind_assoc.
    eapply bind_ext; intro b.
    rewrite bind_ret_left; reflexivity.
  Qed.

  Lemma bind_prod3 {A B C D : Type} :
    ∀ (da : dist A) (db : dist B) (dc : dist C)
      (k : A * B * C -> dist D),
    Bind (Bind da (fun a => Bind db (fun b => Bind dc (fun c =>
      Ret (a, b, c))))) k =
    Bind da (fun a => Bind db (fun b => Bind dc (fun c =>
      k (a, b, c)))).
  Proof.
    intros *.
    rewrite bind_assoc.
    eapply bind_ext; intro a.
    rewrite bind_assoc.
    eapply bind_ext; intro b.
    rewrite bind_assoc.
    eapply bind_ext; intro c.
    rewrite bind_ret_left; reflexivity.
  Qed.

  (* non-emptiness: a distribution with an outcome *)
  Lemma ret_ne {A : Type} : ∀ a : A, Ret a <> [].
  Proof.
    intros a; unfold Ret; discriminate.
  Qed.

  Lemma bind_ne {A B : Type} :
    ∀ (d : dist A) (f : A -> dist B),
    d <> [] -> (∀ a, f a <> []) -> Bind d f <> [].
  Proof.
    intros d f ha hb.
    destruct d as [|(a, p) d]; [congruence |].
    cbn; intro hc.
    eapply app_eq_nil in hc; destruct hc as (hc & _).
    eapply map_eq_nil in hc.
    eapply (hb a hc).
  Qed.

  Lemma uniform_ne {A : Type} :
    ∀ (l : list A) (h : l <> []), uniform_with_replacement l h <> [].
  Proof.
    intros l h; unfold uniform_with_replacement.
    intro ha; eapply map_eq_nil in ha; eapply h, ha.
  Qed.

End DistrPerm.
