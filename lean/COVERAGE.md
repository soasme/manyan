# How far manyan-sem is from a trusted oracle

A trusted oracle is one whose every answer is a theorem against a small
trusted definition of TLA⁺. This file tracks how far `manyan-sem` is from
that, for other model checkers to judge how much to rely on it. It reads
the code at release 0.35.0. Where the code did not settle a claim, the
claim says "unknown".

Terms used below:

- **Spec** is the trusted definition: TLAPS's object logic and `den`, in
  `lean/Manyanlib/Ref/Spec` (see "The trusted base").
- **The fragment** is the part of TLA⁺ the theorems cover: `Core`, `SetE`,
  `InvE`, `AtomE` and `PropAtom` in `Spec/Correct.lean` and
  `Spec/Complete.lean`. Checkers in `Spec/Decide.lean` decide whether a
  module is in it, and each checker is proved sound.
- `manyan-sem proof M.tla M.cfg` prints, for each verdict of
  `manyan-sem model`, whether a theorem covers it: `proved`, `proved as
  written`, `proved where it holds` or `not proved`. Each `proved` line is
  built from its theorem (`Spec/Report.lean`), so a line with no theorem
  behind it does not compile.

## Answers, one row each

Status is one of these:

- **proved**: a theorem against Spec covers the answer wherever the module is
  in the fragment, and `manyan-sem proof` says so per verdict.
- **partly proved**: a theorem covers some cases, and the row names the rest.
- **computed only**: the code computes the answer, and no theorem against
  Spec covers it.
- **refused**: `manyan-sem` answers `unknown`.

Outside the fragment, every answer is computed only. There, some theorems
still relate it to `manyan-sem`'s own evaluator, for example
`Model.check_invariant` and `Model.check_holds_tsat` in `Ref/Graph.lean`
and `Ref/Temporal.lean`.

| Answer | Status | Theorems (all listed in `Ref/Audit.lean`) | What is missing |
|---|---|---|---|
| Invariant violated | proved | `model_invariant_violated`, `written_invariant_violated` (`Spec/Decide.lean`, `Spec/Written.lean`) | Modules outside the fragment (#184) |
| Invariant holds | proved | `model_invariant_holds`, `written_invariant_holds`, `invariant_holds` (`Spec/Complete.lean`) | Modules outside the fragment (#184) |
| Deadlock found or none | proved | `model_deadlock_reached`, `model_deadlock_free`, `written_deadlock_*` | Modules outside the fragment (#184) |
| Assumption true or false | proved | `model_assume_holds`, `written_assume_holds` | Assumptions outside `Core` (#184) |
| Value of an expression, `same` | proved | `model_value`, `model_same`, `sem_sound` (`Spec/Correct.lean`) | Expressions outside `Core` and `SetE` (#184) |
| Trace is a behavior, first wrong state, invariant on a trace, lasso, fairness on a lasso | proved | `model_trace_behaves`, `model_trace_wrong`, `model_trace_invariant`, `model_trace_lasso`, `model_trace_sat` | Atoms outside `PropAtom`, and states whose function arguments are not apart (#184) |
| Trace validation (`manyan-sem validate`, `next`) | proved | `model_validate_follows`, `model_validate_none`, `model_next_follows`, `model_next_all` | Modules outside the fragment (#184) |
| Liveness holds (`WF`, `SF`, `~>`, `[]<>`) | proved | `model_property_holds_model`, `written_property_holds_model`; `wf_sat`, `sf_sat`, `leadsTo_sat` | Atoms TLA⁺ leaves open; with a `CONSTRAINT`, only "proved where it holds" (#185) |
| Liveness violated | partly proved | `model_property_violated_model` | A counterexample lasso through a state outside a `CONSTRAINT`; atoms TLA⁺ leaves open (#185) |
| Action property `[][A]_v` | partly proved | Holds: as liveness. Violated: `model_property_violated_model` covers every property reported violated, a violation found at a single step too: its counterexample is a lasso of the specification that satisfies the fairness and the negated property in every model | As liveness violated: a `CONSTRAINT`, and atoms TLA⁺ leaves open (#185) |
| Refinement (`Spec => I!Abs`) | partly proved | As liveness, with `den_lets` and `substLets` for `I!$v` (`tests/ref/RefineMap`) | `ENABLED` of an instance that substitutes a variable (#170); refinement mappings with auxiliary variables (#155) |
| `F -+-> G` | partly proved | `While.check_sound`, `While.not_whilePlus` against `WhilePlus` (`Ref/Open.lean`) | `WhilePlus` reads atoms through `TSat`, not Den (#175); only conjunctions of state predicates, `[]P` and `[][A]_v` without a `CONSTRAINT`, other forms `unknown` (#271) |
| `\EE` | refused | `Hidden` (`Ref/Open.lean`) is defined, but no command checks it | A decision procedure (#150) |
| `ENABLED` | partly proved | `enabled_iff`; `enabledAt_marked` for an instance's `ENABLED` | `ENABLED` over a universe and an instance's `ENABLED` in an invariant (#185); `Expr.instEnabled` is checked against the book's examples, not proved to be §17.8's expansion (#170) |
| `INSTANCE` and `EXTENDS` as written | partly proved | `modSem_plain`, `flatten_extends`, `flatten_instances`, `instance_step_params`, `nestOk?_sound`, `modSem_once`, `modSem_inline`, `modSem_splice` | Diamond `EXTENDS`, duplicate names, operator constants (#176); an instance with parameters of a module that itself instantiates; an instance of a module with `LOCAL` definitions; a module that extends one with an instance of its own; `Seq <- LimitedSeq` (#184) |
| `RECURSIVE` operators and functions | partly proved | `opOf_fixed`, `solution_fixed`, `staged_call`, `finSet_pinned`, `recfcn_rep`, `natRec_fix` | Where no finite expansion fixes the value (`tests/ref/RecursiveUnfixed`, #186); recursive functions that apply each other; mutual recursion as written through `EXTENDS` or `INSTANCE` (#272) |
| `CHOOSE` | partly proved | `choose_eq`, `choose_twins`, `law_choose`, `law_choose_ext`, `law_choose_none` | `CHOOSE` among several values answers `unknown`; unbounded `CHOOSE` (#160) |
| Standard modules | partly proved | `len_def`, `head_def`, `cardinality_def` and the rest of `Ref/Modules.lean` (against the modules' own definitions); `card_enum`, `peano`, `div_ofInt`, `tuple_eq` against Spec | TLC's and the community modules' operators (`RandomElement`, `ToString`) are outside the fragment (#184); Reals (#159) |
| `undefined` | computed only | none | No theorem says that two models give the expression different values (#187) |
| `unknown` | computed only | none | No claim by design: it says only that `manyan-sem` did not decide |
| State counts and depth | computed only | `Model.states_exact`, against `manyan-sem`'s own values | Two states distinct as values can be one state in every model (`x = ""` and `x = <<>>`, #270) |

Headline at 0.35.0, over the 21 rows: 8 proved, 9 partly proved, 3 computed
only and 1 refused. The proved rows hold only for modules in the fragment.
For any one model, `manyan-sem proof` gives the per-verdict answer.

## The trusted base

A reader must trust these files. Everything else is proved against them.
The line counts are at 0.35.0.

| File | Lines | What it says | What it assumes |
|---|---|---|---|
| `Manyanlib/Semantics.lean` | 24 | The index of the trusted definitions | Nothing of its own |
| `Ref/Spec/Logic.lean` | 227 | `Model` and `Axioms`: TLAPS's object logic | That it is a faithful port of Isabelle/TLA+ (`tlapm`'s `isabelle/*.thy`), read side by side |
| `Ref/Spec/Den.lean` | 484 | `den` and `sem`: what an expression means in a model; `RECURSIVE` by finite expansion (`fixedAt`, `opOf`, `knot`); the standard modules' definitions (`preludeSrc`) | That `preludeSrc` is the standard modules' text. A `#guard` checks that `prelude` is what the parser reads from it |
| `Ref/Spec/Instance.lean` | 165 | `modSem`: a module as written, `EXTENDS` and `INSTANCE` as *Specifying Systems* chapter 17 defines them | That it follows the book. §17.8 `ENABLED` does not follow it yet (#170) |
| `Ref/Temporal.lean`, `TSat` and `Atom` | about 40 of 603 | What a temporal formula means of a behavior | `Atom` reads an atom through `manyan-sem`'s own evaluator (`holds`, `Ref/Check.lean`), not Den. `TSat` tests "temporal?" with fuel 64 and makes every formula deeper than 1000 False (#175) |
| `Ref/Open.lean` | 81 | `WhilePlus` (`-+->`) and `Hidden` (`\EE`), as approved | That they follow *Specifying Systems* §16.2.4 and Lamport's TLA paper, formula (49) |
| `Ref/Syntax.lean`, the type `Expr` | 536 in all | The syntax the definitions read | That the parser (`Ref/Parse.lean`) gives the `Expr` SANY means. This is tested, not proved |

Lean's kernel checks the proofs. `#assert_axioms` in `Ref/Audit.lean` fails
the build if a headline theorem rests on any axiom except Lean's three:

- `propext`: propositions that imply each other are equal;
- `Classical.choice`: a nonempty type has an element, which makes `CHOOSE`
  and the classical logic of TLAPS possible;
- `Quot.sound`: elements related by a quotient's relation are equal.

So no headline theorem uses `sorry`, `native_decide` or `implemented_by`.
The axioms of TLAPS are hypotheses (`M.Axioms`), not Lean axioms. They are
consistent because `Spec/Models.lean` builds a model of them
(`Spec.consistent`). Each theorem also assumes that the configuration's
model values are `Fresh`, and `fresh_exists` shows that a model has such
values. Only one kernel checks the proofs today. #174 adds lean4checker,
then nanoda.

## Known gaps

| Gap | Issue |
|---|---|
| `TSat` reads atoms through the evaluator, and has fuel 64 and a depth cut at 1000 | #175 |
| `ENABLED` inside an `INSTANCE` does not follow *Specifying Systems* §17.8 | #170 |
| Temporal logic beyond TLC, `\EE` among it | #150 |
| `-+->` of other forms, and with a `CONSTRAINT` | #271 |
| Reals and RealTime | #159 |
| Unbounded `CHOOSE` and infinite quantification | #160 |
| Only one kernel checks the proofs | #174 |
| Diamond `EXTENDS`, duplicate names from `INSTANCE`, operator constants | #176 |
| `Expr.expand` and `apart` in `Ref/Syntax.lean` stop at fuel 64 and 10000 | #189 |
| Not yet in the fragment: functions over a domain left unevaluated, operators given operators that take arguments, `UNION` of other sets, a set operator used as a value, `=` of two sets left unevaluated, `Seq <- LimitedSeq` | #184 |
| Liveness counterexamples through a `CONSTRAINT`, atoms TLA⁺ leaves open, `ENABLED` over a universe, an instance's `ENABLED` in an invariant | #185 |
| `RECURSIVE` where no finite expansion fixes the value | #186 |
| `undefined` is not a theorem | #187 |
| State counts and depth are not theorems | #270 |
| `RECURSIVE` functions that apply each other, mutual recursion through `EXTENDS` or `INSTANCE` | #272 |
| The front end is not proved: the parser, finding module files, reading configurations and traces, printing values | #188 |

The parser follows SANY, not tlapm, where the two differ. TLAPS-Bench has
four modules that tlapm reads and SANY rejects: `ccfraft.tla` (`SUBSET(Servers) \ {{}}`)
and `AllocatorImplementation.tla` (`holding[c] \cup UNION A(c) \cup …`), each
loaded twice. `manyan-sem` refuses them as SANY does, and that is by choice.

## Limits on scale

Measured on racknerd, a 3 GB Linux host, at the gated commit 22d4952a:

- `tests/ref_model_spec.py` gives each model of `tests/spec` 10 seconds and
  1000 MB. Of the models with a verdict, 724 agree with TLC. 12 run over
  the time limit, and 162 are `unknown`.
- `tests/ref_spec.py` reads the 633 traces TLC prints in `tests/spec`. One
  runs over its time limit.
- `make fuzz-model` checks 1000 random small models in about 2 minutes.
- The largest model `manyan-sem` checks within those limits: not measured.
- A `LET` is evaluated again at each use. So 32 nested `LET`s, each using
  the last twice, take 2^32 evaluations
  (`tests/spec/liveness/counterexample_nested_let`).
- `manyan-sem model` searches each state explicitly. It is a reference for
  small configurations, not a checker for large ones.

## How it is checked today

At the gated commit 22d4952a:

- `make fuzz-model`: of 1000 random models, 920 have TLA⁺'s verdict by
  `manyan-sem`, and 0 have a different one. 18 are `unknown`, and 130 are
  refused by `manyan`.
- `make fuzz-sem`: 706 of 1000 random expressions have Manyan's value by
  `manyan-sem`, and 0 another. The variants written as left unevaluated,
  as recursive and with fewer parentheses also have 0 others. 3186 of
  3705 are written back and read back as themselves, and 0 are not.
- `tests/fuzz_minimize.py`: 0 failures.
- `make test-sem` runs these:
  - `tests/ref_sany.py`: 14262 of 14457 of SANY's own parser cases agree.
    `tests/ref/sany_differs` lists the 195 that differ, each by intent
    with its reason, for example `A * -B`, which the book allows and SANY
    rejects.
  - `tests/ref_spec.py`: 587 of TLC's 633 traces are behaviors, 36 are
    `unknown`, 5 are `undefined` and 4 are not behaviors, each with a
    reason.
  - `tests/ref_model_spec.py`: 724 agree, and 2 differ, each listed with
    its reason.
  - `tests/ref_values_spec.py`: 154 values are the same, 66 are `unknown`,
    2 are `undefined` and 1 is an error.
- `make mutants-sem` plants a plausible bug in each part of `manyan-sem`
  and checks that a case catches each one.
- `make mutants-spec` plants a bug in each part of the trusted definitions
  and lists the theorems that no longer build. Each bug must break one.
