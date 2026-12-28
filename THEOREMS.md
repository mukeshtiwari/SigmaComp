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

## 1a. What the words mean

The tables use four defined notions. Each is weaker than its informal
name suggests, so the paper should state them.

- **`ks`-special-sound for `R`** (`Tree.proto_sound p ks R`): every
  well-formed accepting `ks`-tree of runs of the shape `p` yields the
  proposition `R`. `R` is a `Prop`; no extractor function is built.
- **realises** (`RuleLinear.realises Δ P S Brk`): `S` depends only on
  the variables in `Δ`; if some environment satisfies `S` the
  package's relation has a witness; and if the package's relation has
  a witness then some environment satisfies `S`, or `Brk` holds. It
  is a statement about existence of witnesses, both ways.
- **zero-knowledge** (`pk_shvzk`, `Calculus.zk`): for fixed coins, the
  honest and simulated transcript distributions are permutations of
  each other as weighted lists (`dist_equiv`).
- **knowledge error**: a count. For every deterministic prover
  strategy, the number of coin vectors on which it is accepted,
  under the uniform distribution on `lf^n`. Every such theorem also
  takes the hypothesis that the set of coin vectors is non-empty.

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
| Knowledge error | if `R` is false and every arity is ≤ q, any prover is accepted with probability at most `(q^n − kerr lf ks) / q^n`, where `kerr lf ks = ∏(q − kᵢ + 1)` | `pty_knowledge_error` |
| Extractor cost | a well-formed tree has `∏ kᵢ` leaves | `pty_cost` |

Completeness and non-vacuity: `honest_run_accepted` shows that for a
valid witness with `plive` (every stage that draws randomness has
some) an honest transcript exists and is accepted. Σ-stages always
satisfy this (`Syntax.spkg_rdist_ne`).

Closed forms when all arities are 2: `kerr_two` (`(q−1)^m`, needs
`2 ≤ q`), `Kprod_two` (`2^m`). The four parts are stated in the
unreduced form (`kerr lf ks`, `Kprod ks`).

### 2.3 Σ-expressions

| Claim | Theorem | File |
|---|---|---|
| A well-typed expression's package realises its statement over its context, with escape `brk_holds (sbrk e)`: one of the expression's base pairs `(A, B)` satisfies `A = B ^ d` | `sty_adequate` | `Typed/Syntax.v` |
| A satisfied well-typed expression has a witness whose honest transcripts verify, for every randomness and challenge | `sty_complete` | `Typed/Syntax.v` |
| SHVZK for every expression, typed or not, on a valid package witness | `spkg_shvzk` | `Typed/Syntax.v` |
| Knowledge error `1/q`, when `2 ≤ q`, no environment satisfies the statement and the escape is false | `sty_knowledge_error` | `Typed/Syntax.v` |
| DSL statements embed with the same denotation (no hypothesis) | `of_stmt_den` | `Typed/Syntax.v` |
| A DSL statement that is well formed (`wf_stmt`) and passes the checker (`disj_inv`) is typable, in the context of its variables | `of_stmt_sty` | `Typed/Syntax.v` |
| Conversely, if its embedding is typable in any context, the checker accepts it; a rejected statement is untypable | `sty_of_stmt`, `unsound_untypable` | `Typed/Syntax.v` |
| The calculus's package for a DSL statement agrees with the compiler's on every component, across equalities of the carrier types (no hypothesis on the statement) | `spkg_compile_agree`, `spkg_compile_verify` | `Typed/Agree.v` |
| The classic unsound pattern, with a shared commitment, is typable | `share_example_sty` | `Typed/SyntaxExamples.v` |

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
| OR is branch-hiding: given a valid left witness and a valid right witness, the two honest transcript distributions are equal | `pkg_or_branch_hiding` | `Typed/RuleOr.v` |
| Threshold rule with a zero-knowledge wire format | `pkg_thresh`, `thr_shvzk` | `Typed/PkgThresh.v` |
| The AND/OR rules are the compiler's: all ten components equal (types by `=`, functions pointwise) | `interp_and_agree`, `interp_or_agree` | `Typed/CompRules.v` |
| Sequential composition preserves SHVZK; the second witness may depend on the first run's randomness and must be valid for every randomness | `seq_shvzk` | `Typed/RuleSeq.v` |
| Sequential composition: soundness at `ks ++ ks'`, for `R ∧ ∃ r accepted, R' r` (some accepting first transcript, not a chosen one); needs one arity per coin of the first part and all arities ≥ 1 | `pseq_sound`, `seq_proto_sound` | `Typed/RuleRewind.v` |
| A package's shape is sound at `[2]` | `pkg_proto_sound` | `Typed/Tree.v` |
| Knowledge error from a shape and its arities; needs `NoDup` of the sample list, one arity per coin, `1 ≤ kᵢ ≤ q` | `proto_knowledge_error` | `Typed/Knowledge.v` |
| The tree-finding extractor succeeds with probability at least `max(ε − κ, 0)^K` (`ε` the prover's acceptance rate, `κ` the knowledge error, `K = ∏ kᵢ`); same side conditions | `proto_extractor_success` | `Typed/Knowledge.v` |

## 4. Linear witness contexts

| Claim | Theorem | File |
|---|---|---|
| The compiler's check `disj_inv` is type checking: a statement has a derivation in some context iff the check accepts it; then its own variables are a context | `wt_iff_disj_inv`, `wt_principal`, `not_wt` | `Typed/Linear.v` |
| ⊗ splits the context: needs the two contexts disjoint | `realises_and` | `Typed/RuleLinear.v` |
| ⊕ needs no side condition (contexts are appended) | `realises_or` | `Typed/RuleLinear.v` |
| Contraction: if both conjuncts force one commitment to open to `x₁` and to `x₂`, the same package realises the statement with `x₁ = x₂` added, with escape `A = B ^ d` added | `realises_contract` | `Typed/RuleLinear.v` |
| A well-formed, well-typed DSL statement's package realises its denotation, with escape `False` | `wt_realises` | `Typed/DslTyped.v` |
| The package of the Pedersen-repaired statement realises the original statement together with "the published commitment opens to `x`", with escape `A = B ^ d`; one shared variable, pure branches, fresh names assumed distinct | `repair_realises`, `repaired_knowledge_error` | `Typed/DslTyped.v` |
| The repair's commitment `A^x · B^r` hides `x`: if `A = B ^ d` for some `d`, its distribution for uniform `r` is the same for every `x`, also after any continuation that sees only the commitment. The hypothesis is the escape of `repair_realises` | `pedersen_hiding`, `pedersen_hiding_cont` | `Typed/PedersenHiding.v` |
| A run of the repaired protocol hides `x`: if `A = B ^ d`, then for a fixed challenge the commitment `A^x · B^r` (uniform `r`) together with the honest announcement and response is distributed as a commitment to any `x'` together with the simulator's output. Stated for any family of packages indexed by the commitment (`run_hiding`), and for the repaired statement, where a valid witness family also exists (`repair_run_hiding`). Needs: the original statement with its commitment is satisfiable at every value of `r` (`Hsat`, a hypothesis) | `run_hiding`, `repair_run_hiding`, `fin_choice` | `Typed/RepairHiding.v` |
| The split is necessary: the unsound pattern has no derivation, and its compiled package does not realise its denotation (over the concrete small group of `CheckerNecessity.v`) | `unsound_ill_typed`, `unsound_not_realised` | `Examples/LinearNecessity.v` |
| Threshold: children realised over pairwise-disjoint contexts inside `Δ` give "at least `thr` of the statements hold in one environment" | `realises_thresh`, `sty_thr` | `Typed/RuleLinearThresh.v`, `Typed/Syntax.v` |

## 5. Case studies

### 5.1 The compressed pivot (Attema–Cramer), two ways

Derived by the typing rules, stage by stage (`Typed/PivotDerived.v`):

| Claim | Theorem |
|---|---|
| Fold rounds: `fold_term m s` has type `copen s` at `repeat 3 m` | `pty_fold` |
| The pivot is typed at `2 :: 2 :: repeat 3 μ` for `no_relation (gs ++ [k]) -> ∃ z, r1_holds gs P ls y z`; needs `length ls = length gs` | `pty_pivot'` |
| Soundness, knowledge error and cost by `adequacy`, in the unreduced form `kerr lf ks`, `Kprod ks` | `pivot_adequate'` |
| The honest witness is valid; honest runs are accepted; one exists | `hon_valid`, `pivot_complete'`, `pivot_run_accepted` |
| Zero-knowledge on the honest witness, by the mask rule | `zk_pivot'` |
| In closed form: acceptance probability at most `(q^(μ+2) − (q−1)²(q−2)^μ) / q^(μ+2)` (needs `3 ≤ q`, `no_relation (gs ++ [k])`, no `z` with `r1_holds`); a well-formed tree has `4·3^μ` leaves | `pivot_knowledge_error'`, `pivot_cost'` |
| After erasure, the derived term's shape and the primitive `pivot_proto` are the same protocol up to pointwise-equal continuations (`peq`); not Leibniz equality | `pivot_shape` |

Stage premises used: `cbase_sound`, `cstep_sound`, `mask_extract`
(`GeneralisedSigma/CompressedProtocol.v`), `pivot_sound`
(`GeneralisedSigma/CompressedPivot.v`). Not used:
`fold_tree_sound_inv`, `pi1_special_sound_any_dim`,
`pivot_proto_sound`.

As a primitive (`Typed/PivotTyped.v`, `Typed/PivotTerm.v`):

| Claim | Theorem |
|---|---|
| The shape is sound at `2 :: 2 :: repeat 3 μ` | `pivot_proto_sound` |
| Accepted with probability at most `(q^(μ+2) − (q−1)²(q−2)^μ) / q^(μ+2)`; needs `3 ≤ q`, `no_relation (gs ++ [k])` and no `z` with `r1_holds` | `pivot_knowledge_error` |
| A well-formed tree has `4·3^μ` leaves | `pivot_extractor_cost` |
| Distribution-level zero-knowledge | `pivot_shvzk` |
| The pivot as a `PPrim` term; a Σ-stage followed by it | `pty_pivot`, `pty_then_pivot` |

### 5.2 Others

| Claim | Theorem | File |
|---|---|---|
| Not-equals realises `L(x) ≠ 0 ∧ C = A^L(x)·B^r` over `[x; r]`, with escape `A = B ^ d`; knowledge error `1/q` when neither holds | `neq_realises`, `neq_knowledge_error` | `Typed/NeqTyped.v` |
| Helios disjunction: typed; realises `H1 = G^x ∨ H2 = G^y` with escape `False`; branch-hiding for the rule's package (an instance, stated as a `Definition`) | `helios_wt`, `helios_realises`, `helios_branch_hiding` | `Examples/TypedHelios.v` |
| Helios as a term; adequacy; zero-knowledge | `helios_term`, `helios_adequate`, `helios_zk` | `Examples/TypedCalculus.v` |
| Threshold term, 2-of-3; typed when the field has at least three nonzero elements | `thr_example_sty`, `thr_example_adequate` | `Typed/SyntaxExamples.v` |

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
- For the repair's hiding (`repair_run_hiding`): the hypothesis
  `Hsat` (satisfiability at every value of the commitment's
  randomness) is not derived from satisfiability in one environment;
  the bases `A`, `B` of the theorem are not tied to `genv An`,
  `genv Bn` except through `Hsat`; the challenge is fixed before the
  commitment is sampled; and `A = B ^ d` is assumed.

**Soundness and knowledge error**

- Soundness conclusions are propositions (`∃ w, …`). No extractor is
  defined as a function; `realises` relates existence of witnesses.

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
- No relation between `pkg_thresh` and the DSL's monotone threshold
  expansion, nor with `Threshold.thresh_verify` (the wire formats
  differ).

**Outside the calculus**

- Fiat–Shamir and the NIZK layer (`Nizk.v`, `cfs_*`).
- Extracted code and benchmarks.
- The Helios theorems are not closed under the global context; see
  the top of this file.
