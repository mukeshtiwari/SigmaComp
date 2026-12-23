# Theorem map: a typed calculus for Σ-protocols

What the paper may claim, where it is proved, and what is not proved.
Everything listed is `Qed`/`Defined` with no `Admitted`, `Axiom` or
`Parameter`. `Print Assumptions` reports "Closed under the global
context" for every theorem below except the Helios instances, which
inherit the standard library's primitive 63-bit integer axioms
(`Uint63Axioms`, `PrimInt63`) from the primality certificates.

All paths are under `src/`. "q" is the number of field elements
(`length lf`); `lf` is a list that enumerates the field without
repetition, assumed non-empty.

## 1. Standing assumptions

| Assumption | Where it enters |
|---|---|
| `lf` enumerates the field, `NoDup lf` | every zero-knowledge and knowledge-error statement |
| decidable equality on field and group | packages, verifiers |
| a vector space of the group over the field (`Hvec`) | everything algebraic |
| private variable names are distinct (`nodupb privs`) | adequacy |
| the prover is deterministic and unbounded | all knowledge-error bounds |
| coins of one protocol share one type and one sample list | all knowledge-error bounds |

There is no computational model. "Up to a discrete-log relation" means
the conclusion is a disjunction with a proposition such as
`∃ d, A = B ^ d`; no reduction is formalised.

## 2. The calculus

### 2.1 Syntax and judgement

| Claim | Theorem | File |
|---|---|---|
| Σ-expressions: leaf, ⊗, ⊕, shared ⊗, threshold | `sexp`, `sty` | `Typed/Syntax.v` |
| Protocol terms: Σ-stage, sequencing, primitive, final message, coin, reduction stage | `prot`, `pty` | `Typed/Calculus.v` |
| Terms are indexed by directions and by an arity list | `prot s ks` | `Typed/Calculus.v` |
| A derivable judgement has one positive arity per coin | `pty_arity` | `Typed/Calculus.v` |

### 2.2 Adequacy (the main theorem)

`adequacy : pty s ks Δ π R -> …` in `Typed/Calculus.v` gives four things.

| Part | Statement | Proved by |
|---|---|---|
| Completeness | every transcript in the support of the honest run, for a valid witness, is accepted by the shape | `preal_accepts_shape` |
| Soundness | the shape is `ks`-special-sound for `R`: every well-formed accepting `ks`-tree of runs yields `R` | `pty_sound` |
| Knowledge error | if `R` is false and every arity is ≤ q, any prover is accepted on at most `q^n − ∏(q − kᵢ + 1)` of the `q^n` coin vectors | `pty_knowledge_error` |
| Extractor cost | a well-formed tree has `∏ kᵢ` leaves | `pty_cost` |

Completeness and non-vacuity: `honest_run_accepted` shows that for a
valid witness with `plive` (every stage that draws randomness has
some) an honest transcript exists and is accepted. Σ-stages always
satisfy this (`Syntax.spkg_rdist_ne`).

Closed forms when all arities are 2: `kerr_two` (`(q−1)^m`),
`Kprod_two` (`2^m`).

### 2.3 Σ-expressions

| Claim | Theorem | File |
|---|---|---|
| A well-typed expression's package realises its statement over its context, up to a discrete-log relation between one of its base pairs | `sty_adequate` | `Typed/Syntax.v` |
| Completeness, SHVZK, knowledge error `1/q` for expressions | `sty_complete`, `spkg_shvzk`, `sty_knowledge_error` | `Typed/Syntax.v` |
| DSL statements embed with the same denotation and are typable exactly when the compiler's checker accepts them | `of_stmt_den`, `of_stmt_sty`, `sty_of_stmt` | `Typed/Syntax.v` |
| The calculus's package for a DSL statement is the compiler's, component by component | `spkg_compile_agree`, `spkg_compile_verify` | `Typed/Agree.v` |
| The classic unsound pattern is untypable, and typable once a commitment is shared | `unsound_untypable`, `share_example_sty` | `Typed/Syntax.v`, `Typed/SyntaxExamples.v` |

### 2.4 Zero-knowledge as a separate judgement

`zk π V` (`Typed/Calculus.v`): one simulator, given the coins only,
reproduces the honest transcript distribution of every witness in `V`.
It carries the simulator (it is `Type`-valued).

| Rule | Theorem |
|---|---|
| Σ-stage | `zk_sig` |
| sequencing; later witness may depend on earlier randomness | `zk_seq` |
| primitive | `zk_prim` |
| coin | `zk_coin` |
| restricting the witness class | `zk_sub` |
| **mask rule**: a reduction stage is zero-knowledge, whatever follows, when the value it hands on is distributed independently of the witness and determines the message and the rest of the run | `zk_hide` |
| terms built from Σ-stages and primitives only are zero-knowledge on every valid witness | `prot_shvzk` |

Zero-knowledge is not a consequence of typing: `PFin` and fold rounds
are proofs of knowledge.

## 3. The rules, on packages

| Claim | Theorem | File |
|---|---|---|
| Transcript-level SHVZK for compiled statements | `comp_shvzk_transcript` | `Compiler/TranscriptZK.v` |
| Compiled statements are packages (all four laws) | `interp` | `Typed/CompTyped.v` |
| AND rule, for arbitrary packages | `pkg_and` | `Typed/RuleAnd.v` |
| OR rule, for arbitrary packages | `pkg_or` | `Typed/RuleOr.v` |
| OR is branch-hiding (witness indistinguishable) | `pkg_or_branch_hiding` | `Typed/RuleOr.v` |
| Threshold rule with a zero-knowledge wire format | `pkg_thresh`, `thr_shvzk` | `Typed/PkgThresh.v` |
| The AND/OR rules are the compiler's | `interp_and_agree`, `interp_or_agree` | `Typed/CompRules.v` |
| Sequential composition preserves SHVZK | `seq_shvzk` | `Typed/RuleSeq.v` |
| Sequential composition: soundness at `ks ++ ks'` | `pseq_sound`, `seq_proto_sound` | `Typed/RuleRewind.v` |
| A package's shape is sound at `[2]` | `pkg_proto_sound` | `Typed/Tree.v` |
| Knowledge error from a shape and its arities | `proto_knowledge_error` | `Typed/Knowledge.v` |
| Extractor success `≥ max(ε − κ, 0)^K` | `proto_extractor_success` | `Typed/Knowledge.v` |

## 4. Linear witness contexts

| Claim | Theorem | File |
|---|---|---|
| The compiler's check `disj_inv` is type checking | `wt_iff_disj_inv`, `wt_principal`, `not_wt` | `Typed/Linear.v` |
| ⊗ splits the context, ⊕ shares it (on packages) | `realises_and`, `realises_or` | `Typed/RuleLinear.v` |
| Contraction is licensed by a commitment, up to `A = B ^ d` | `realises_contract` | `Typed/RuleLinear.v` |
| A well-typed DSL statement's package realises its denotation, with no escape | `wt_realises` | `Typed/DslTyped.v` |
| The Pedersen repair realises the original ill-typed statement | `repair_realises`, `repaired_knowledge_error` | `Typed/DslTyped.v` |
| The split is necessary: the unsound pattern is ill typed and not realised | `unsound_ill_typed`, `unsound_not_realised` | `Examples/LinearNecessity.v` |
| Threshold splits the context | `realises_thresh`, `sty_thr` | `Typed/RuleLinearThresh.v`, `Typed/Syntax.v` |

## 5. Case studies

### 5.1 The compressed pivot (Attema–Cramer), two ways

Derived by the typing rules, stage by stage (`Typed/PivotDerived.v`):

| Claim | Theorem |
|---|---|
| Fold rounds: `fold_term m s` has type `copen s` at `repeat 3 m` | `pty_fold` |
| The pivot is typed at `2 :: 2 :: repeat 3 μ` for `no_relation (gs ++ [k]) -> ∃ z, r1_holds gs P ls y z` | `pty_pivot'` |
| Soundness, knowledge error, cost `4·3^μ` | `pivot_adequate'` |
| The honest witness is valid; honest runs are accepted; one exists | `hon_valid`, `pivot_complete'`, `pivot_run_accepted` |
| Zero-knowledge on the honest witness, by the mask rule | `zk_pivot'` |

Stage premises used: `cbase_sound`, `cstep_sound`, `mask_extract`
(`GeneralisedSigma/CompressedProtocol.v`), `pivot_sound`
(`GeneralisedSigma/CompressedPivot.v`). Not used:
`fold_tree_sound_inv`, `pi1_special_sound_any_dim`,
`pivot_proto_sound`.

As a primitive (`Typed/PivotTyped.v`, `Typed/PivotTerm.v`):

| Claim | Theorem |
|---|---|
| The shape is sound at `2 :: 2 :: repeat 3 μ` | `pivot_proto_sound` |
| Accepted on at most `q^(μ+2) − (q−1)²(q−2)^μ` coin vectors (needs `3 ≤ q`) | `pivot_knowledge_error` |
| Distribution-level zero-knowledge | `pivot_shvzk` |
| The pivot as a `PPrim` term; a Σ-stage followed by it | `pty_pivot`, `pty_then_pivot` |

### 5.2 Others

| Claim | Theorem | File |
|---|---|---|
| Not-equals realises `L(x) ≠ 0 ∧ C = A^L(x)·B^r`, up to `A = B ^ d` | `neq_realises`, `neq_knowledge_error` | `Typed/NeqTyped.v` |
| Helios disjunction: typed, realised, branch-hiding | `helios_wt`, `helios_realises`, `helios_branch_hiding` | `Examples/TypedHelios.v` |
| Helios as a term; adequacy; zero-knowledge | `helios_term`, `helios_adequate`, `helios_zk` | `Examples/TypedCalculus.v` |
| Threshold term, 2-of-3 | `thr_example_sty`, `thr_example_adequate` | `Typed/SyntaxExamples.v` |

## 6. Not proved

The paper must not claim any of the following.

**The calculus**

- No operational semantics, no subject reduction, no progress. The
  calculus is a typed syntax with a denotation.
- The premises of `pty_coin`, `pty_red` and `pty_sub` are proofs
  supplied to the rule. No syntactic class of reductions is defined
  and nothing decides them.
- `PSeq` and `PSig` are primitive; they are not derived from `PRed`.
- `PPrim` is a leaf: nothing is sequenced after a primitive.
- The side condition `opens` of the shared-⊗ rule is semantic, not
  decidable. `echeck` records nothing for threshold nodes.
- Type checking is decidable only for the DSL fragment (through
  `disj_inv`); there is no checker for `sty` or `pty` in general.

**Zero-knowledge**

- Perfect, special, honest-verifier, for fixed coins. Nothing about
  malicious verifiers, computational or statistical variants.
- For the derived pivot, only for the honest witness. A different
  valid opening at a fold round is not covered.
- That the commitment in the Pedersen repair hides the shared
  variable.

**Soundness and knowledge error**

- No hardness assumption and no reduction. `no_relation` and
  `A = B ^ d` are propositions about the generators.
- The prover is deterministic and unbounded. No expected-time
  extractor, no randomised prover through the calculus.
- One coin type and one sample list per protocol; per-round coin sets
  are not connected to the calculus.
- `helios_knowledge_error` is vacuous on the Helios statement (the
  group is cyclic, so its hypothesis cannot hold).

**Linear contexts**

- The repair is proved for one shared variable and pure branches.
- Fresh names generated by the repair are assumed distinct.
- Disjointness of contexts is shown necessary for ⊗ only, not for
  threshold.
- Threshold interpolation points are fixed (the nonzero field
  elements in the order of `lf`), so a typed node has at most `q − 1`
  children; the package's relation asks for exactly `thr` witnesses.

**Agreement results**

- `pkg_ext` compares packages across type equalities, not by `=`,
  and is not shown symmetric.
- The derived pivot's shape and `PivotTyped.pivot_proto` are not
  shown equal (they agree up to pointwise equality of continuations).
- No relation between `pkg_thresh` and the DSL's monotone threshold
  expansion, nor with `Threshold.thresh_verify` (the wire formats
  differ).

**Outside the calculus**

- Fiat–Shamir and the NIZK layer (`Nizk.v`, `cfs_*`).
- Extracted code and benchmarks.
- The Helios theorems are not closed under the global context; see
  the top of this file.
