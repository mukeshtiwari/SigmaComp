From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar Sha256.
From Crypto Require Import Sigma.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Package CompTyped Linear RuleLinear.
From Examples Require Import Prime CompilerIns CheckerNecessity.
Import Vspace Schnorr Zpfield.

(*
  The split is necessary: no contraction without a commitment.

  CheckerNecessity.unsound_stmt is

      C = G^x  ∧  (H1 = G^x  ∨  H2 = G^x),

  with x on both sides of the AND.

  Proved:
  - unsound_ill_typed (T4.3): the statement has no typing derivation
    (Linear.wt) in any context.
  - unsound_not_realised (T4.9): the package of its compiled
    relation does *not* realise its denotation, in any context and
    for any enumeration of the field: the relation has a witness
    (CheckerNecessity.cheat_holds) and the statement has no
    satisfying environment (CheckerNecessity.no_witness).  So
    RuleLinear.realises_and fails without its disjointness
    hypothesis, and DslTyped.wt_realises fails without wt.

  Nothing else.  The repaired statement is covered, in general, by
  DslTyped.repair_realises.
*)
Section LinearNecessity.

  (* T4.3 *)
  Theorem unsound_ill_typed :
    ¬ ∃ Δ : list string, wt Δ unsound_stmt.
  Proof.
    eapply not_wt; reflexivity.
  Qed.

  (* T4.9 *)
  Theorem unsound_not_realised :
    ∀ (Fdec : ∀ x y : F, {x = y} + {x <> y})
      (lf : list F) (Hlfn : lf <> nil) (Hnd : NoDup lf)
      (Hall : ∀ y : F, In y lf) (Δ : list string),
    ¬ @realises string F F Δ
        (@interp F fzero fone fadd fmul fsub (@Zpfield.zp_div q) fopp
          (@Zpfield.zp_inv q) Fdec G gone ginv_g gmul gpow gdec HvecN
          lf Hlfn Hnd Hall unsound_rel)
        (fun e => @stmt_denote F fadd fmul fopp G gone gmul gpow
          genvN penvN e unsound_stmt)
        False.
  Proof.
    intros * [_ _ ha].
    destruct (ha (ex_intro _ cheat_witness cheat_holds)) as [hb | []].
    eapply no_witness; exact hb.
  Qed.

End LinearNecessity.
