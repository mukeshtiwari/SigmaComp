From Stdlib Require Import Utf8 ZArith
  Vector String List.
From Utility Require Import Zpstar.
From Compiler Require Import
  LinearRelation Composition Dsl.
From Typed Require Import
  Session Package Syntax Calculus ZpEnum.
From Examples Require Import primeP primeQ CompilerHelios TypedHelios.
Import Vspace Schnorr Zpfield.

(*
  The Helios disjunction as a term of the calculus.

  Proved:
  - helios_term: PSig (of_stmt or_stmtI) is derivable, in the
    context stmt_vars or_stmtI, with the field enumerated by
    ZpEnum.zp_enum.
  - helios_adequate: Calculus.adequacy at that term — complete,
    sound at [2], knowledge error (q − kerr [2])/q and extractor
    cost Kprod [2], unreduced.
  - helios_zk: the term is zero-knowledge on every valid witness
    (Calculus.zk_sig).

  Both are instances; their statements are inferred.  They inherit
  the primitive-integer axioms of the primality certificates, as
  TypedHelios.v does.
*)

Definition helios_term :=
  pty_sig_of_stmt (Fdec := @zp_dec q) (Gdec := gdec) (Hvec := HvecH)
    (@zp_enum q prime_q) (@zp_enum_nonempty q prime_q)
    (@zp_enum_nodup q prime_q) (@zp_enum_full q prime_q)
    privsI genvI penvI or_stmtI or_wf or_disj.

Definition helios_adequate :=
  adequacy (Fdec := @zp_dec q) (Gdec := gdec) (Hvec := HvecH)
    (@zp_enum q prime_q) (@zp_enum_nonempty q prime_q)
    (@zp_enum_nodup q prime_q) (@zp_enum_full q prime_q)
    privsI genvI penvI or_nodup _ _ _ _ _ helios_term.

Definition helios_zk :=
  zk_sig (Fdec := @zp_dec q) (Gdec := gdec) (Hvec := HvecH)
    (@zp_enum q prime_q) (@zp_enum_nonempty q prime_q)
    (@zp_enum_nodup q prime_q) (@zp_enum_full q prime_q)
    privsI genvI penvI (of_stmt or_stmtI).
