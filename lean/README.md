# A reference semantics of TLA⁺

TLC is the de facto interpreter of TLA⁺, and Manyan prints what TLC
prints. But TLC can be wrong. This is a definition of what expressions,
actions and temporal formulas mean that does not depend on TLC, in Lean 4, for any tool
to be tested against. It follows *Specifying Systems* (chapter 16) and
the definitions of the standard modules.

```sh
lake build                       # Manyanlib, and .lake/build/bin/manyan-sem
lake test                        # ManyanlibTest, a client of the library
echo '{x \in 1..5 : x % 2 = 1}' | .lake/build/bin/manyan-sem
{1, 3, 5}
printf '<<>>[1]\n' | .lake/build/bin/manyan-sem
undefined: a function applied outside its domain
```

## Manyanlib: the semantics as a Lean library

[docs/manyanlib.md](../docs/manyanlib.md) is a guide to using it from a
Lean project; this section is its summary.

The same code is a library, `Manyanlib`, for Lean projects that read,
evaluate or check TLA⁺, or prove things of what it means. The package
is the repository's root (`lakefile.toml`, its sources in `lean/`); a
project requires it at a release's tag, on the toolchain that release
names in `lean-toolchain`:

```toml
[[require]]
name = "manyanlib"
git = "https://github.com/soasme/manyan"
rev = "v0.36.1"
```

Each release carries Manyanlib's build for Linux x86-64 and macOS arm64
(`manyanlib-<target>.tar.gz`), which `lake` downloads in place of
checking the proofs again; elsewhere `lake build` builds them.

```lean
import Manyanlib
open Manyanlib

#eval match evalString "{x \\in 1..5 : x % 2 = 1}" with
  | .ok (.value v) => v.show      -- "{1, 3, 5}"
  | _ => ""

example {e : Expr} {v : Val} (hc : inFragment e = true) (h : eval e = .value v) :=
  eval_sound hc h                 -- v is e's value in every model of TLAPS's axioms
```

| Module | Gives |
|---|---|
| `Manyanlib.Syntax` | `parseExpr`, `parseModules`, `parseConfig`; `Expr`, `Module`, `Config`, `Val`; `Val.show`, a value as TLC prints it |
| `Manyanlib.Eval` | `eval`, `equal`, `evalString`; an `Outcome`: a `value`, `undefined` (TLA⁺ leaves it open) or `unknown` (not computed) |
| `Manyanlib.Load` | `load`: a module from its file, and the modules it uses, as SANY finds them |
| `Manyanlib.Check` | `check`: a model's verdict as TLC's (`Result`, `Verdict`); `proofReport`: which verdicts are theorems |
| `Manyanlib.Semantics` | the trusted specification: `Model`, its `Axioms`, `den`, `sem`, `modSem`; `consistent` |
| `Manyanlib.Theorems` | `eval_sound`, `equal_sound`, `inFragment`; `written_*`, of a module's verdicts as written |
| `Manyanlib.Types` | `Ty`, the set each type is; `hasTy_sound`: a well-typed expression's value is in its type; `typedRows`, the standard's rows proved |

`import Manyanlib` takes all of them; `Manyanlib.Eval` alone builds no
proofs. The names in `Manyanlib` are the API, kept from release to
release; `Manyanlib.Ref.*` is the implementation, which changes. `manyan-sem`
(`Main.lean`) is a client of it; `ManyanlibTest.lean` is one that uses
nothing else, built by `make proofs-sem`.

`Manyanlib/Ref/Audit.lean` lists the headline theorems, the statements to read in
full, and fails if one rests on an axiom beyond Lean's three
(`propext`, `Classical.choice`, `Quot.sound`): a `sorry`,
`native_decide` or `implemented_by` beneath it would add one. It checks axioms,
not statements, and not what a theorem's premises are decided by; [What a green build proves](#what-a-green-build-proves) says what a green build does establish.

## What a green build proves

A green build is `lake build Manyanlib Manyanlib.Ref.Audit` and `make check-kernel` finishing with no error. This section says what that establishes, what it takes on trust, and what the proofs cover, by construct and by subsystem. The figures were read on lean-fast at `3242f09f8`, and on #2156 (`sem-batch2-0102`, head `b32521875`) where it is named. What to build next is in section 5 of [docs/roadmap.md](../docs/roadmap.md).

A green build establishes four things:

- Lean's kernel accepted all 14,852 theorems of the 26,098 declarations in `lean/Manyanlib`. Every one rests on `propext`, `Classical.choice` and `Quot.sound`, and none on `sorryAx` (the sweep in `lean/tools/Facts.lean`; #2156: 15,232 theorems, the same three axioms).
- The 802 names listed in the 258 `#assert_axioms` commands of `lean/Manyanlib/Ref/Audit.lean` exist and rest on those axioms.
- `leanchecker` replays the declarations of `Manyanlib` and `Manyanlib.Ref.Audit` in a second process (`Makefile:449`). One run of a second, independent kernel over the same declarations is recorded in [Rechecking with other kernels](#rechecking-with-other-kernels).
- The trusted definitions have models. `Spec.consistent` (`Ref/Spec/Models.lean:257`) builds one from sets written in Lean, and `Spec.fresh_exists` (`Ref/Spec/Fresh.lean:117`) one where model values are distinct from every other value. So no theorem about "every model" is empty for lack of a model.

It does not establish that an answer of `manyan-sem` is right. A line of `manyan-sem proof` that says `proved` means something narrower, and a count such as "42 of 49 constructs" or "853 of 879 lines" measures how many lines have a theorem, not how strong each theorem is.

### What a `proved` line says

Take `invariant Inv proved as written`. Its theorem is `Spec.Model.written_invariant_holds` (`Ref/Spec/Written.lean:164`). Read in full, it says: for every model `M` of TLAPS's object logic (`M.Axioms`) whose model values are fresh (`M.Fresh ι`), and every behavior `b` that satisfies `modelInit` and `modelStep` of the record `md` that `mkModel` built from the module and configuration, `Inv` holds at every state of `b`, read by `writtenSem`. The premises are the results of the checkers `modOk?`, `specOk?`, `invOk?`, `flatOk?`, of `mkWorld`, `mkModel` and of the search `md.check`, each decided by the compiled binary.

Other kinds of line have the same shape. A value line (`eval_sound`, `Theorems.lean:33`) says the printed value is the expression's value in every model. A `(tsem)` property line says the property holds of every behavior of the model, read by `tden`. The guarantee is about the syntax tree of the module, not its text.

### Assumptions a theorem carries

| Assumption | Where it is | How it is checked today |
|---|---|---|
| The kernel, and the three axioms, are sound. | Lean | Lean's kernel, `leanchecker`, one run of a second kernel. |
| The ported axioms and definitions are TLAPS's. | `Spec/Logic.lean:18-227` | Read against nine theories of `tlaplus/tlapm/isabelle`. No script compares them (#2199). |
| `den`, `tden` and `modSem` are the TLA⁺ of Specifying Systems. | `Spec/Den.lean`, `Spec/Temporal.lean`, `Spec/Instance.lean` | Read. `Spec/Laws.lean` proves the laws the book states. `tests/ref_spec_mutants.py` plants 95 bugs, in no CI job (#2196). |
| The standard modules' operators are the modules'. | `preludeSrc`, `Spec/Den.lean:233` | Read, and compared by hand. No script (#2199). |
| The model values are fresh, as TLC has them. | `M.Fresh ι` | `Spec.fresh_exists`. |
| The syntax tree is the text's. | `Ref/Parse.lean`, 26 `partial` functions | Tested against SANY (`tests/ref_sany.py`), and `manyan-sem print` reads its writing back. No theorem. |
| The configuration's reading is right. | `mkWorld`, `mkModel` (`Ref/Check.lean:989`, `:2324`), `Ref/Trace.lean` | Tested. A SPECIFICATION is split as TLC splits it, and no theorem relates the parts to the formula (#2192). |
| The premises of the theorem hold. | `Report.lean:34` | Decided by compiled code over seven `partial` functions (#2197). |
| "As written" is the module's own meaning. | `writtenSem`, `Spec/Written.lean:25` | Defined through `Ref.flattenParts` (#2198). |
| CONSTRAINT, stutter and deadlock are TLC's. | `modelInit`, `modelStep`, `Model.check` | Definitions. They are TLC's conventions, proved to be the verdicts, not to be Lamport's. |
| The binary is the source. | Lean's compiler and runtime | Trusted. `tie_fast` proves the fast evaluator equal to `tie`. |
| Printed text is the value. | `Val.show` | Read back by tests. No theorem. |

### Left unverified

- Parsing and printing. No theorem relates source text to a tree, or a tree to printed text.
- Agreement with TLC, SANY and TLAPS. It is measured by `make sem-spec`, `sem-sany`, `fuzz-sem` and `fuzz-model` and is empirical.
- Termination. The evaluator and the search run under depth and budget. Past the budget the answer is `unknown`, and no theorem bounds when that happens.
- Completeness of the evaluator. A theorem says a value printed is right, and none says a value the models determine is printed.
- A universe of states, and `ENABLED` with a universe. `manyan-sem proof` says `not proved` ([Checked, not proved](#checked-not-proved)). `SYMMETRY` and `VIEW` are read and dropped (`Ref/Parse.lean:1449-1495`), so the search is of the unreduced graph, its counts are not TLC's under them, and `proof` says `proved as written` (#2202).
- `undefined`. One form, `<<>>[n]`, has the two-model proof (`Spec.apply_open`, `Ref/Spec/Undefined.lean:60`). In `tests/ref/exprs.out`, 2 of 17 `undefined` answers are `proved open`.
- `unknown`. It is no claim.
- Everything the C engine and `-jit` do.

### Guarantees by kind of answer

| Answer | Theorem | What it says | What it leaves out |
|---|---|---|---|
| A value of an expression | `eval_sound`, `equal_sound` (`Theorems.lean:33`, `:40`) | Value and equality hold in every model. | Expressions outside `inFragment`. Printing. |
| `undefined` | `Spec.apply_open` for `<<>>[n]` | Two models give different values. | The other 15 `undefined` answers of `exprs.out`. |
| `unknown` | none | none | All. |
| Invariant holds | `model_invariant_holds`, `written_invariant_holds` | Every behavior of `md` keeps it. | Behaviors of the named SPECIFICATION (#2192). Universe, symmetry, view. |
| Invariant violated | `model_invariant_violated` | A run of `md` reaches a state where it is false, in every model. | That the run extends to a behavior of the SPECIFICATION (#2192). |
| Deadlock | `model_deadlock_free`, `model_deadlock_reached` | As invariants. | As invariants. |
| Property holds, `(tsem)` | `model_property_holds_tsem`, `model_property_holds_spec` | Every behavior of `md`, with the specification as `tsem` reads it, satisfies it as `tden` reads it. | A behavior of the specification outside `md`. |
| Property holds, no `(tsem)` | `model_property_holds_model` | No fair behavior satisfies `toLtl`'s negation under `Ltl.Sat`. | `tden` (#2193). |
| Assumption | `model_assume_holds`, `written_assume_holds` | True in every model. | Assumptions outside `Core`. |
| Trace, validate, next | `model_trace_*`, `model_validate_*`, `model_next_*` | Stated of the states read. | The reading of the trace text. |
| Counterexample | `Model.validate_sound` | A reported violation is shown by a fair behavior. | The printed trace. |
| State count | `Model.states_exact`, `Spec.Model.states_distinct` | Each reachable state is counted once. | Depth as a theorem (#270). |
| `manyan-sem prove` | `inv_rule`, `wf1_rule`, `refine_rule` | A goal the kernel accepts. | A step left `sorry`. |

### Trusted base

The files below define what a reader trusts of a theorem's statement: the model and its axioms, the meaning of an expression, a temporal formula and a module, and the syntax tree. `lean/verification.claims.json` lists them, and `tests/ref_matrix.py` writes their lines and sha256 into `lean/verification.json`.

<!-- trusted:begin -->
| File | Lines | What it is |
|---|--:|---|
| `Manyanlib/Ref/Spec/Logic.lean` | 227 | TLAPS's object logic: model, axioms, derived operators |
| `Manyanlib/Ref/Spec/Den.lean` | 486 | meaning of an expression; the standard modules' operators (preludeSrc) |
| `Manyanlib/Ref/Spec/Temporal.lean` | 434 | meaning of a temporal formula (tden) |
| `Manyanlib/Ref/Spec/Instance.lean` | 331 | meaning of a module, EXTENDS and INSTANCE (modSem) |
| `Manyanlib/Ref/Syntax.lean` | 614 | the syntax tree (Expr) |
| `Manyanlib/Ref/Open.lean` | 74 | Hidden and WhilePlus, read by tden |
| `Manyanlib/Ref/Temporal.lean` | 318 | lemmas about toLtl's formulas and the conjuncts of a specification |
| `Manyanlib/Syntax.lean` | 46 | the library's names for the syntax |
| `Manyanlib/Semantics.lean` | 24 | the library's names for the meaning |
| Total | 2554 | |
<!-- trusted:end -->

The files are 2,554 lines. They are not the whole base. A statement reaches the definitions of the code under test when it names `mkWorld`, `mkModel`, `Model.check` or `writtenSem`, and `lean/tools/Facts.lean` lists the modules each statement reaches (`statementModules` in `verification.json`). For `Spec.Model.den`, `sem`, `tden` and `tsem` the reached modules are `Spec/Logic`, `Spec/Den`, `Spec/Temporal` and `Ref/Syntax` only. `modSem` adds `Spec/Instance` and the declarations of `Module` and `Config`, which are in `Ref/Parse.lean` with the parser (the parser's functions are not reached). For `writtenSem` they are 16 modules, among them `Ref/Check` and `Ref/Sem` (#2198).

### Checked and found sound

- Whole library on this tree: no axiom beyond the three, no `sorryAx`, no `native_decide`, no `unsafe` and no `@[extern]` under `lean/Manyanlib`. The one `implemented_by` in the sources is in a comment (`Audit.lean:94`). `decide +kernel` appears 103 times and is kernel evaluation, not the compiler.
- The ported logic. `Spec/Logic.lean` was compared with `PredicateLogic.thy`, `SetTheory.thy`, `Functions.thy`, `Integers.thy`, `IntegerArithmetic.thy`, `IntegerDivision.thy`, `Tuples.thy`, `Strings.thy` and `CaseExpressions.thy` of tlapm: `eq_reflection`, `eqTrueI`, `condI`, `eqBoolean`, `chooseI`, `choose_det`, the set axioms (`extension`, `UNION`, `SUBSET`, `setOfAll`, `subsetOf`, `infinity`, `foundation`), `DOMAIN`, `fapply`, `fcnIsAFcn`, `fcnEqual`, `FuncSet`, `ExtendedPeano`, `Succ`, `zero`, `intCplt`, the integer definitions of `addint`, `multint`, `leq`, `div`, `mod`, `less`, `Seq`, `Len`, `Append`, `emptySeq`, `Nibble`, `Char`, `String`, `Case` and `CaseOther` match. Three differences are deliberate. The constants `refl`, `eq_reflection`, `falseE`, `condI`, `eqBoolean` and `chooseI` are fields of `Model`, not of `Model.Axioms`. `falseE` is `FALSE ≠ TRUE`. `chooseI` is at the one sort of values, where Isabelle has it at every type.
- The standard modules' operators in `preludeSrc` match `Sequences.tla`, `FiniteSets.tla` and `TLC.tla` of the TLA⁺ tools, including `Tail` with its `CASE s # << >> ->`. `^` is from the book and was not compared.
- `make mutants-spec` catches what it was run on. Two of its 95 mutants were run on lean-fast: `<=> one way` broke `Facts.holds_iff`, and `CHOOSE of equivalent conditions may differ` broke `Arith.bChoose_congr` and `Models.axiomsAt`. Two mutants took 364 s with the closing rebuild.
- #2156 changes no trusted file. Its 35 new `#assert_axioms` names exist, and 21 of them state `Spec.Model.den`. The other 14 are soundness statements of checkers (`*Ok?_sound`, `markedBelow_*`) and the two that say what the evaluator does not answer for an open `CHOOSE` (`ev_open`, `connective_or_open`). Its CI is skipped while it is a draft.

### Verification matrix

`lean/verification.json` has, for each of the 49 constructs and 13 subsystems, its theorems with their file, line, axioms, partial functions, `statementHash` and what the statement is stated against, its assumptions, fragment and known limits. `lean/verification.claims.json` is the part written by hand: which theorems back which construct, and the level of each. Both, and the tables below, are rebuilt by `python3 tests/ref_matrix.py`, which fails if a claimed theorem is not in the library.

The levels are separate, and there is no percentage across them. `yes` means a theorem or a suite covers the listed fragment, `part` that it covers some of it, or covers it as a suite and not per construct, `-` that nothing does. Differential testing is `part` for every row because the suites (`make sem-spec`, `sem-model-spec`, `fuzz-sem`, `fuzz-model`) compare `manyan-sem` with TLC and Manyan by spec and by random model, not by construct. Rows 41 and 42 (`\EE`, `\AA`) and row 52 are not in the 49: the laws `law_tEE*` and `law_tAA*` exist and no verdict theorem uses them.

<!-- matrix:begin -->
| Row | Construct | Headline theorem | Theorems | Against Spec.Model | S | I | T | D | P | C | Tm | E |
|---|---|---|--:|--:|---|---|---|---|---|---|---|---|
| 1 | connectives | `Spec.Model.ev_sound` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 2 | BOOLEAN, TRUE, FALSE | `Spec.Model.ev_sound` | 1 | 1 | yes | yes | yes | part | yes | - | - | - |
| 3 | bounded \A, \E | `Spec.Model.ev_sound` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 4 | unbounded \A, \E | `Spec.Model.holds_den_all` | 4 | 4 | yes | part | yes | part | part | - | - | - |
| 5 | bounded CHOOSE | `Spec.Model.law_choose` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 6 | unbounded CHOOSE | `Spec.Model.den_onePoint` | 2 | 2 | yes | part | yes | part | part | - | - | - |
| 7 | = and # | `Spec.Model.eq_sound` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 8 | {a, b} | `Spec.Model.holds_mem_enum` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 9 | \in, \notin, \subseteq | `Spec.Model.mem_sound` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 10 | \cup, \cap, set difference | `Spec.Model.cup_setRep` | 6 | 6 | yes | yes | yes | part | yes | - | - | - |
| 11 | {x \in S : p} | `Spec.Model.memRep_filter` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 12 | {e : x \in S} | `Spec.Model.ev_set_sound` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 13 | SUBSET | `Spec.Model.subset_setRep` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 14 | UNION | `Spec.Model.union_setE_rep` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 15 | f[x], DOMAIN | `Spec.Model.law_app` | 4 | 4 | yes | yes | yes | part | part | - | - | - |
| 16 | [x \in S \|-> e] | `Spec.Model.fcn_lazyRep` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 17 | [S -> T] | `Spec.Model.law_funcs` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 18 | EXCEPT | `Spec.Model.law_except_at` | 6 | 6 | yes | yes | yes | part | yes | - | - | - |
| 19 | recursive function | `Spec.Model.recfcn_rep` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 20 | records | `Spec.Model.record_apply` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 21 | record sets | `Spec.Model.recordSet_setRep` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 22 | tuples | `Spec.Model.law_tuple` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 23 | \X | `Spec.Model.product_setRep` | 2 | 2 | yes | yes | yes | part | part | - | - | - |
| 24 | strings | `Spec.Model.str_inj` | 1 | 1 | yes | yes | yes | part | yes | - | - | - |
| 25 | integers | `Spec.Model.peano` | 9 | 9 | yes | yes | yes | part | yes | - | - | - |
| 26 | IF | `Spec.Model.law_if` | 1 | 1 | yes | yes | yes | part | yes | - | - | - |
| 27 | CASE | `Spec.Model.law_tCase_agree` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 28 | LET | `Spec.Model.law_let_op` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 29 | prime | `Spec.Model.law_prime` | 3 | 3 | yes | yes | yes | part | yes | - | - | - |
| 30 | [A]_v | `Spec.Model.law_box` | 1 | 1 | yes | yes | yes | part | yes | - | - | - |
| 31 | <<A>>_v | `Spec.Model.law_angle` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 32 | UNCHANGED | `Spec.Model.law_unchanged` | 1 | 1 | yes | yes | yes | part | yes | - | - | - |
| 33 | ENABLED | `Spec.Model.law_enabled` | 4 | 4 | yes | yes | yes | part | part | - | - | - |
| 34 | \cdot | `Spec.Model.law_cdot` | 3 | 3 | yes | yes | yes | part | part | - | - | - |
| 35 | [] | `Spec.Model.law_tbox` | 4 | 4 | yes | yes | yes | part | part | - | - | - |
| 36 | <> | `Spec.Model.law_tdiamond` | 2 | 2 | yes | yes | yes | part | part | - | - | - |
| 37 | ~> | `Spec.Model.law_tleadsto` | 2 | 2 | yes | yes | yes | part | part | - | - | - |
| 38 | WF | `Spec.Model.law_twf` | 4 | 3 | yes | yes | yes | part | part | - | - | - |
| 39 | SF | `Spec.Model.law_tsf` | 4 | 3 | yes | yes | yes | part | part | - | - | - |
| 40 | -+-> | `Spec.Model.law_tWhile` | 3 | 3 | yes | yes | yes | part | part | - | - | - |
| 43 | operator definition | `Spec.Model.module_sound` | 4 | 4 | yes | yes | yes | part | yes | - | - | - |
| 44 | higher-order operator, LAMBDA | `Spec.Model.argsKind?_get` | 3 | 1 | yes | yes | yes | part | yes | - | - | - |
| 45 | RECURSIVE | `Spec.Model.opOf_fixed` | 5 | 4 | yes | yes | yes | part | yes | - | - | - |
| 46 | CONSTANT, VARIABLE and configuration | `Spec.Model.mkWorld_substs` | 5 | 2 | yes | yes | yes | part | part | - | - | - |
| 47 | ASSUME | `Spec.Model.model_assume_holds` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 48 | EXTENDS | `Spec.Model.flatten_extends` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 49 | INSTANCE | `Spec.Model.flatten_instances` | 4 | 4 | yes | yes | yes | part | part | - | - | - |
| 50 | parameterized INSTANCE | `Spec.Model.instance_step_params` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |
| 51 | LOCAL | `Spec.Model.FlatAt.ofPlainL` | 2 | 2 | yes | yes | yes | part | yes | - | - | - |

| Subsystem | Theorems | Against Spec.Model | Against tden | S | I | T | D | P | C | Tm | E |
|---|--:|--:|--:|---|---|---|---|---|---|---|---|
| The trusted logic and its models | 5 | 5 | 0 | yes | yes | part | - | yes | - | - | - |
| Parser, from source text to the syntax tree | 0 | 0 | 0 | part | yes | yes | yes | - | - | - | - |
| Value printing, as TLC prints | 0 | 0 | 0 | - | yes | yes | yes | - | - | - | - |
| Configuration, trace and ITF reading | 2 | 0 | 0 | part | yes | yes | yes | part | - | - | - |
| Initial and successor state enumeration | 8 | 3 | 0 | yes | yes | yes | yes | yes | yes | - | - |
| Reachable states and their depths | 7 | 2 | 0 | yes | yes | yes | yes | yes | yes | - | - |
| Invariant verdicts | 6 | 4 | 0 | yes | yes | yes | yes | part | - | - | - |
| Deadlock verdicts | 6 | 4 | 0 | yes | yes | yes | yes | part | - | - | - |
| Temporal properties through the tableau | 9 | 5 | 4 | yes | yes | yes | yes | part | - | - | - |
| Counterexample and trace checking | 9 | 7 | 0 | yes | yes | yes | yes | yes | - | - | - |
| SYMMETRY, VIEW, CONSTRAINT | 0 | 0 | 0 | part | yes | yes | yes | - | - | - | - |
| What manyan-sem prints | 0 | 0 | 0 | part | yes | yes | yes | - | - | - | - |
| manyan-sem prove, Lean files that state a module's theorems | 4 | 3 | 0 | yes | yes | yes | part | yes | - | - | - |

| Level, of the constructs | yes | part | none |
|---|--:|--:|--:|
| S, Specified | 49 | 0 | 0 |
| I, Implemented | 47 | 2 | 0 |
| T, Tested | 49 | 0 | 0 |
| D, Differentially tested | 0 | 49 | 0 |
| P, Soundness proved | 35 | 14 | 0 |
| C, Completeness proved under explicit assumptions | 0 | 0 | 49 |
| Tm, Termination proved | 0 | 0 | 49 |
| E, End-to-end verified | 0 | 0 | 49 |

| Level, of the subsystems | yes | part | none |
|---|--:|--:|--:|
| S, Specified | 8 | 4 | 1 |
| I, Implemented | 13 | 0 | 0 |
| T, Tested | 12 | 1 | 0 |
| D, Differentially tested | 11 | 1 | 1 |
| P, Soundness proved | 5 | 4 | 4 |
| C, Completeness proved under explicit assumptions | 2 | 0 | 11 |
| Tm, Termination proved | 0 | 0 | 13 |
| E, End-to-end verified | 0 | 0 | 13 |
<!-- matrix:end -->

To rebuild the matrix after a change to the library:

```sh
lake build Manyanlib Manyanlib.Ref.Audit
python3 tests/ref_matrix.py           # writes lean/verification.json and the tables above
python3 tests/ref_matrix.py --check   # exits 1 unless both are what writing would give
```

`make test-sem` runs `--check` as `sem-matrix` after the library is built, in about 13 seconds, so a change to a trusted file, to a headline theorem's statement, to the axioms it rests on or to `tests/ref/proofs.out` fails it until the matrix is rebuilt and committed. `lean/tools/Facts.lean` is run by the script with `lean --run`. It is not part of the library and `lake build` does not build it.

## Rechecking with other kernels

Lean's kernel accepts each proof as `lake build` makes it. Two more
checkers read the result:

- `make check-kernel` runs `leanchecker` (lean4checker, shipped with the
  toolchain) over the `.olean` files of `Manyanlib` and `Manyanlib.Ref.Audit`:
  each declaration is replayed through the kernel in a separate process,
  which also catches an `.olean` changed after the build. `make test-sem`, which CI runs, includes it.
  Lean 4.34.0, Linux x86-64, 4 cores: 106 modules replayed, none
  rejected, 44 s and 4.7 GB.
- nanoda 0.4.33, an independent kernel in Rust, checked the same
  declarations once (not in CI): `lean4export` v4.34.0 writes
  `Manyanlib` and what it imports (1.1 GB), and `nanoda_bin` with the
  Nat and String extensions, 4 threads, and the three axioms of Lean
  plus `Lean.trustCompiler` permitted, checked 188414 declarations
  with no error in 60 s and 1.5 GB. Its export declares `sorryAx`, which core has, so it is
  skipped, and nanoda would have failed on a declaration that used it.

So a `proved` verdict rests on three kernels that agree: Lean's, `leanchecker`'s and
nanoda's. The first two check each change; nanoda has checked this tree once.

A line `EXPR<TAB>VALUE` asks whether `EXPR` equals `VALUE`: `same`, or
`differs: ` and its value. `make fuzz-sem` sends it random expressions
with the values Manyan prints for them.

Of an expression of the fragment, with no module, the value `manyan-sem`
gives is its meaning in every model of TLAPS's axioms (`model_value`),
and `same` or `differs` whether every model has the two equal
(`model_same`). `manyan-sem proof -values` says, line by line, which answers a
theorem covers (`tests/ref/exprs.proofs.out`), each `proved` made of the
theorem and the values it found (`proofLine`). Where it says `undefined`, `<<>>[n]` is
`proved open`: two models of the axioms, which differ in the value they give a function
outside its domain, give it different values (`apply_open`,
`Manyanlib/Ref/Spec/Undefined.lean`). Other `undefined` answers are `not proved`.

`manyan-sem print` writes an expression back as TLA⁺, with only the parentheses
the precedence table needs (`Manyanlib/Ref/Print.lean`), and checks that the
parser reads the writing back as the same expression. The parser is
`partial`, which Lean does not reason about, so that round trip is
checked, not proved: `make test-sem` reads back the 14219 definitions of
the specs in `tests/`, `tests/fuzz.py sem` writes back each random
expression (2000 runs, none read back otherwise), and `tests/ref/prints`
pins the precedence cases neither reaches. `make mutants-sem` plants a
bug in each rule of the printer, and `prints` or the specs catch each.

A part of a definition is named as TLA⁺ 2 names it: `D!1` its first
operand (`!<<`, `!>>` the first and second), `D!lab(a)` its label `lab`
with the label's names given `a`, `D!(a)` and `D!@` a binder's body,
`D!:` the expression itself, `D!d` a LET's definition `d`, each step's
parameters given in turn, `D(p)!lab(a)!:!d(b)`, through instances too
(`I!D!1`). The parser keeps each definition as written beside what it
evaluates (`lower`); each such name a module uses becomes a definition
of `D`'s module (`select`, `withParts`), and of a LET where `D` is one of
its definitions. `tests/ref/Parts.tla`, whose assumptions TLC finds true,
names a part of each kind, and a mutant of each rule of `select` makes
one of them false.

## Models

```sh
.lake/build/bin/manyan-sem model [-DTLA-Library=DIRS] M.tla M.cfg [U] [TRACE]
```

checks the model `M.tla` with `M.cfg` as TLA⁺ means it. With no `U` (or
`-`), the states are enumerated as TLC enumerates them (`Manyanlib/Ref/Gen.lean`):
an initial predicate's and an action's `x = e` and `x \in S` (primed, for
an action) give a variable its value through `/\`, `\/`, `\E`, `IF`,
`CASE`, `LET` and definitions, anything else is a condition, and each
state found is checked against what the predicate means. A condition
that needs a variable not given yet keeps every state it might, for that
check to decide; a value that needs one is `unknown`, so no state the
predicate allows is left out. Otherwise `U` is an
expression of `M`, as a name or `[x : 0..2]`, for the universe, a set of records of the variables
that every behavior stays in (`Manyanlib/Ref/Check.lean`). Its initial states are
those of `U` that the initial predicate holds of. A step is a pair of
them that the specification's `[][N]_v` allows, so `ENABLED`, `x' \in S`
and a subscript that leaves a variable out mean what they mean in TLA⁺.
It prints the distinct reachable states, the depth, the least depth of
each violated invariant and of a deadlock, and whether each temporal
property holds. A property is decided as a formula of linear-time
temporal logic over the state graph: its negation's tableau and the
graph have a product with a fair cycle, or not. An action as a property,
which TLC refuses, holds of a behavior whose first step it holds of, as
in TLA⁺ (a first step may stutter). A quantifier over all values that TLC refuses,
`\E x : x = e /\ P`, `\A x : x = e => P`, `\E x : x = e`, `CHOOSE x : x = e`,
`\E x : x \in S /\ P` and `\A x : x \in S => P`, is read as the bounded form or the value it
is (`\E x \in {e} : P`, `TRUE`, `e`, `\E x \in S : P`; `Expr.onePoint`, with `e` not mentioning
`x`, `P` reading `x` as a constant: `x'` is `x`), so the proofs of the bounded forms apply;
`den_onePoint` says it means the same in every model (Specifying Systems §16.1).
`CHOOSE x : x \in S /\ P`, which has several values, and any other quantifier over all
values stay `unknown`. A module's definitions and assumptions are read so (`Module.rewriteForms`,
in `checked`), and its lines are `proved`, not `proved as written`: nothing yet says the module
read so means what the module as written does, so they are of the module with the forms
written as their bounded forms, as `Module.uniq`'s are (`tests/ref/OnePointForms`). An
expression on standard input is `proved` of the expression as written
(`model_value_forms`, `model_same_forms`). It has no `-timeout` or `-memory`, as
Manyan has: a run is bounded from outside. With `TRACE`, a
behavior Manyan prints, it also says whether that is a behavior of the
specification that shows the error. Modules beside `M.tla` that it
extends or instantiates are read too (not those of a project's
`tlasm_modules/`, which Manyan finds itself, docs/tlasm.md: name the
directory in `-DTLA-Library`), and then, as TLC finds
CommunityModules on its class path, those of a directory of
`-DTLA-Library=d1:d2...` that are not SANY's own (a directory only: a
`.jar` or `.zip` there, which Manyan reads, is not read here); one not found is an
error, as SANY has it, and so is a module that uses a definition or
instance before it writes it, or one in itself that `RECURSIVE` does not
declare, or that defines or declares a name twice, again after what it
extends gives it, or (a definition) after an instance without a name
gives it, or declares one such an instance gives (`RedefStd`,
`RedefInst`, `DeclInst`), or binds (a parameter, a quantifier's, a
`LET`'s) a name in scope where it does (`BindVar`, `PropShadow`). An instance without a name, or a second module
extended, that gives a name the module has already gives nothing: SANY
warns, and keeps the earlier, and so does `modSem` (`InstEarlier`,
`InstTwice`, `ExtTwice`). Where the
instance's own definitions use the one it gives again, they mean its
own (TLC), which flattening cannot keep apart: `unknown` unless the two
are written alike (`InstOwn`).

A `LET` of an expression read from standard input that redefines a symbol
the prelude defines (`+`, `\supseteq`, `-.`, ...) means the user's definition,
which `Parse` writes under `sym ++ "$user"` (`Print` writes the source name
back). That is for expressions on standard input only: on a module, SANY
rejects a `LET` that redefines a symbol its `EXTENDS` already defines
(multiply-defined), so the renaming never applies there.

What *Specifying Systems* calls illegal is an error too, as SANY has
it. Two operators whose precedence ranges overlap (Table 6) are not
written next to each other without parentheses: `a + b % c`, `a = b =
c`, `ENABLED A \cup B`, `[] A = B`, `ENABLED A'` (`SsPrecConflict`,
`tests/ref/prints`); a string has only the escapes `\" \\ \t \n \f
\r`; `EXTENDS` is a module's first statement, nothing but a definition
or an instance is `LOCAL`, a module ends with `====` and has no two
submodules of one name; `@` is bound nowhere. An instance substitutes
only what `N` declares, each once, has the rest in scope, its
parameters new; where `N` is not constant, a constant's substitution is
of constant level and a variable's of level 0 or 1 (§17.5.5, `SsInst*`).
`tests/ref_sany.py` reads each of SANY's own parser cases in
`tests/lint/sany` and checks ref fails the same ones, but those
`tests/ref/sany_differs` lists, with why: TLA⁺'s Unicode symbols, the
proof language, `USE` and `HIDE`, labels, an operator as a parameter
written `_^+` or `-._`, a tab in an aligned `/\` list, which ref does
not read; and `A * -B`, which ref reads, as the book has the order of
its operators determined, and SANY fails ([tlaplus#893](https://github.com/tlaplus/tlaplus/issues/893)).
Each definition is level-correct (§17.2): `'` and `UNCHANGED` apply to
a state function, `ENABLED` to an action, `[]`, `<>` and `~>` to no
action but in `[][A]_v` and `<><<A>>_v`, a subscript is a state
function, and no operator takes an action and a temporal formula
together, as an action is not a temporal formula (`SsBoxAction`,
`SsActAndTemporal`, `SsDoublePrime`, `SsWfPrimed`). A call has its
body's level with each parameter its argument's, so `LET F(A, B) == A /\
[]B IN F(x = 1, x' = y + 1)` is refused, which SANY misses (`SsLetBox`);
and `<>(1 * x' = 2)` is, which TLC checks, as its `Naturals` writes `*`
with a body that uses neither operand.
No parameter of an operator `RECURSIVE` declares is primed, as SANY
checks (its level checking assumes none is): in `a'` or `UNCHANGED a`,
as a subscript, or passed to an operator, a `LET`'s or an instance's,
that primes it (`recprimed/`). A name a `LET RECURSIVE` operator
captures is not its parameter (`RecCaptured`). The operators an
instantiated module declares are not checked.

`I!D` is `D` with the
substitutions of `I == INSTANCE N WITH v <- e`, and `I(p)!D` those of
`I(k) == INSTANCE N WITH v <- e` with `p` for `k`. A standard
module's operator `N` uses is still that operator where the root module
defines or declares one of that name (`InstStd`, `InstStdConst`,
`InstStdExt`): the root's is read as `$user!x`, as `userOps` reads a definition of one,
and the configuration's `x <- D` as `$user!x <- D`. It is `unknown` where an instanced
module has such a name itself, or the configuration names it `[M] x`, or an earlier
instance defines it. But an `ENABLED`,
`WF_v` or `SF_v` of `N` is as Specifying Systems (§17.5.3, §17.8) has
`I!(ENABLED A)`: `N`'s definitions expanded, each *primed* occurrence of
`v` in `A` (under `'`, `UNCHANGED`, or `[A]_v`'s `v`) is a next value
apart from those of the instancing module's variables, and each other
occurrence is `e`. An argument written in `N` is expanded into the
`ENABLED`; a prime an operator passed in from outside adds is not `N`'s, so
`I!Try(F)`, `Try(A(_)) == ENABLED A(v)`, is `ENABLED F(e)`
(`Expr.instEnabled`, `enabledAt`; `BookInstance`, `InstEnabled`). TLC
takes `v` by name instead: it finds §17.8's `I!C` FALSE. A recursive
operator or LET the expansion reaches is `unknown`. Over a universe,
whose states give no such values, it is `unknown`, as is an `ENABLED`
around such a one. Where the instance keeps `v`, `INSTANCE N` renames it
as `v <- v`: `Try(q' = 2)` of `Try(A) == ENABLED (q' = 1 /\ A)` is TRUE.
(Unnamed and keeping `v`, only where a definition with parameters reaches
an `ENABLED`: elsewhere no prime from outside can get in.) `modSem`, which
`manyan-sem prove` proves theorems of, does so for the `ENABLED`s of
`N`'s own definitions: `prove` refuses an instance of a module with one
only in a module it `EXTENDS`. The `ENABLED` inside a `WF_v` or `SF_v`
of `N` is not renamed there, and `prove` accepts it. The configuration's
`D <- E` and `D = e`, where `D` is a definition the specification has
from a module it extends (or instantiates without a name, that module
having no constant or variable), reach every use of that definition, those
in the definitions an instance copies too: after `J == INSTANCE B`,
`J!Reads`, `B`'s `Reads == D`, reads `E`, while `J!D` is a definition of its own, and
stays, as TLC does it (`CfgInst`). Where `E` is itself a definition that
uses a constant the instance substitutes, TLC reads it with the instance's
constant, which `manyan-sem` does not. Where the specification has `D` by
a `LOCAL INSTANCE`, or by an instance without a name of a module with
constants, TLC gives it a copy of its own and replaces that alone, which
`manyan-sem` does not: it replaces `D` in the instantiated module's
definitions too. `D <- [N] E` and `D = [N] e` replace the definition `D` of `N` alone, as
TLC does, though TLC leaves `D` as it is where an instance in a `LET`
names it (`LET M == INSTANCE N IN M!D`, not `M!E` of an `E` that uses
`D`). Where the specification extends `X` and instantiates `Y`, which
extends `X` too, TLC gives the instance `X`'s constant definitions with
the specification's constants, not the instance's; `manyan-sem` substitutes
them. `CONSTRAINT` is TLC's, not TLA⁺'s:
a state outside it is checked against the invariants, the step to it
against the action properties, and it is not explored. Where there are
constraints, each conjunct of a property that is a state predicate, `[]P`
or `[][A]_v` is checked, as TLC checks it, on each initial state, state or
step found, in them or not: a behavior of the constrained graph need not
be fair (`ConstrainedFair`, `ConstrainedParts`). Any other property,
`<>P`, `~<>P` or a `[](F /\ G)` where `F` is itself a `[]P`, is checked
of the graph's fair behaviors alone, as TLC checks it, and holds where
there are none.

With no universe the levels may never end. `manyan-sem model` then searches 16
levels, then 256, 4096 and 65536, until the search ends or its levels
show an invariant violated or a deadlock at a depth they cover; then it
prints `cut N`, the levels searched, and the errors of those levels, no
states, depth or properties. An error deeper than `N` may be missing,
none shallower is. A search that ends within its levels is the whole
search, and the verdict is read off its levels, not searched again
(`Model.check_of_exploreTo`). `Model.answer` is that search, `Main.lean`
only prints it: a verdict it gives is `Model.check`'s
(`Model.answer_whole`), the errors of a cut search those `manyan-sem model`
reports (`Model.answer_cut`).

`Manyanlib/Ref/Behavior.lean` says what these verdicts mean, over behaviors. A
behavior is an infinite sequence of states, and a behavior of a system
is one whose first state is initial and whose every step is a step of
the system or a stutter, as in `Init /\ [][N]_v` (`Sys.Behaves`). The
search is `explore`, a breadth-first search over levels. Its level `k`
holds exactly the states reachable in `k` steps and in no fewer
(`explore_sound`, `explore_least`, `explore_complete`), with each state
known by its key, where keys tell states apart no more finely than steps
do (`Sys.Cong`). So the least depth the checker reports for an invariant
or a deadlock (`firstBad`) is the least position where some behavior
violates it, and where nothing is reported, no behavior violates it
(`firstBad_some`, `firstBad_none`). A search cut short, `exploreTo`, has
the first levels of `explore`: each state reachable in fewer steps than
it has levels is found, at its least depth (`exploreTo_sound`,
`exploreTo_complete`, `exploreTo_least`), and the errors `cut N` prints
are of states reachable there (`Model.cut_invariant`, `Model.cut_deadlock`). If `TRACE` is accepted, it starts a
behavior (`accepts_behaves`), and a lasso draws one
(`lasso_behaves`). `Ltl.Sat` says when a formula holds of a behavior,
and `WF` and `SF` as the checker writes them mean what *Specifying
Systems* says they mean (`wf_iff`, `sf_iff`). On a lasso a formula is
decided position by position (`holdsOnLasso`), which answers exactly as
`Ltl.Sat` does wherever it answers (`holdsOnLasso_iff`). These theorems
are about the steps the evaluator computes: `[][N]_v` evaluated by `sem`.
The keys are as fine as the steps: `stateKey` tells apart states of the
variables with nothing kept unevaluated (`plain_inj`, by `enc_inj`), and
every state the search of `manyan-sem model` is given is such, of the universe
or enumerated, else `unknown` (`Model.candidates`); so the search is
`explore`, with no assumption on its keys left (`Model.explore_eq`), and
the states it counts are the reachable states, each once
(`Model.states_exact`, by `explore_nodup`). It reads no `SYMMETRY`: where TLC
counts one state of each class of states a permutation of model values
maps to each other, `manyan-sem` counts them all. States ref tells apart can be one in every
model (`x = ""` and `x = <<>>`): where `=` finds each two of the states it counts apart
(`statesApart`, whose `untold` lists the pairs it does not), each model has the same number of
distinct states (`states_distinct`, `Manyanlib/Ref/Spec/Count.lean`).

A property's verdict comes from the tableau (`Manyanlib/Ref/Tableau.lean`).
`number` numbers a formula by its subformulas, each operand before the
formula it is of (`number_spec`), and a behavior that satisfies a
formula meets, at each step, one of the ways `expand` lists for it,
putting off a `<>` only where it is not met then (`tableau_first`,
`tableau_next`, by `expand_complete`). The search lists only the ways
the step's atoms allow (`expandAt`): none through an atom the step does
not meet, and none putting off a `<>` that its atoms show met
(`expandAt_complete`). The search and its check read one table of each
atom on each step, `ENABLED A` evaluated once from each state where the
specification does not define `ENABLED`: of a model, `ENABLED` reads no
next state (`tie_stateOnly`), so the table is each atom on each step
(`stepRows_eq`, `satisfiable_none`). Where the search of the product
with the state graph finds no fair cycle, `checkNone` checks what it
built: the edges from every node, ranks no edge rises along, and for
each rank a `<>` that its edges all put off. Then no path of the graph
from an initial state satisfies the formula (`tableau_none`): one that
did would keep to one rank from some step on, and put that `<>` off for
ever. Tarjan's algorithm is checked, not proved. Each run of the system
the search explores is a path of that graph, through the same states
(`graph_path`), so where `manyan-sem model` says a property holds, no run
satisfies the fairness and violates it (`Model.check_holds`, by
`Model.violatedIn_false`).
The formula is the one `toLtl` writes of the property, in negation
normal form, its definitions expanded and its parts of constant level
folded. It holds of a behavior of a model just where the property
means it does as `tden` reads it (`Spec/Temporal.lean`: `[]` as
*Specifying Systems* defines it, and `<>F == ~[]~F`, `F ~> G ==
[](F => <>G)`, `WF_v(A) == []([]ENABLED <<A>>_v => <><<A>>_v)` and
`SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v`; `WF` written
`[]<>(~ENABLED <<A>>_v \/ <<A>>_v)`, one `<>` for the tableau to carry,
`wf_logic`), its atoms read as `atomIn` reads them, where `tsemOk?`
covers it (`toLtl_tden`, `toLtl_tsem`, `Spec/TemporalRun.lean`). A part folded is the same in every
state: an expression of constant level, of no variable, prime, `ENABLED`
or `UNCHANGED`, nor name undefined but `Nat`, `Int`, `STRING` and
`BOOLEAN` (`UnboundKept`), evaluates alike in every state (`tie_const`). An `IF`
on such a guard is the branch it takes, and a `CASE` on such guards the
arm of the one guard TRUE, or `OTHER` where none is (`caseArm`); a
`LET` or an operator's argument of such is its value, as `\A` and `\E`
bind one (`foldDef`); a `CASE` of constant guards that leave its value open (several TRUE
with arms that differ, or none TRUE and no `OTHER`) is unknown. A `CASE` whose guards change
is read only where at every step the search reaches they leave it no value open
(`Graph.settledAt`; `CalmIn` in the theorems), and is unknown otherwise. An operator the module defines applied to arguments that are not
constants (`Lt(F, G) == F ~> G`, `Wf(a) == WF_v(a)`, `Sf(a) == SF_v(a)`: `Lt(x = 0, <>(x = 1))`,
`Wf(Next)`) and a `LET` of an operator of a quiet expression (`LET F(a) == a = 1 IN []<>F(x)`) are read
as well, where the arguments are expressions each in the scope it was written in (`ClEnv`, `toLtl_tden_cl`,
`Spec/TemporalRun.lean`): `toLtl` writes an atom with the closures it names wrapped around it as `LET`s
(`wrapEnv`, `leafAtom`), which mean what the environment binds (`wrapEnv_den`); an argument that is itself
a name bound to a temporal argument (`Lt(F, G) == F ~> G` applied to `Lt2(A, B) == Lt(A, B)`), a `LAMBDA`,
or a value a call folds is left to what the theorems said before (`tests/ref/LiveOps`). An operator applied to an argument that calls an operator on it (`N(a) == M(a)`, `N(Y)`), and a `CASE` in either whose guards include a constant or an `ENABLED`, are read the same way (`tests/ref/OpNestCl`, `OpGuard`, `OpGuard2`); an operator applied to a bare variable rather than a definition of it is proved as written, not against `tsem`. So where `manyan-sem model` says a property holds, it
holds, so defined, of every fair behavior of the specification in every
model (`model_property_holds_tsem`): it evaluates each atom on each step
of the graph, and where one has no value, neither has the property
(`satisfiable_none`). An action is in a formula only as `[][A]_v`
and `<><<A>>_v` (17.2), and those nest under any Boolean operator, `[]`,
`<>` and `~>`: `manyan-sem` decides them all, where TLC takes only
`[]<><<A>>_v` and `<>[][A]_v` of the liveness forms and rejects the rest
with error 2214 (`tests/ref/ActionTemporal`, `ActionStutter`).
`F -+-> G` (§16.2.4, `WhilePlus`) is decided for `F` and `G`
conjunctions of state predicates, `[]P` and `[][A]_v`, without a
`CONSTRAINT` (`While.check`; `model_whilePlus_holds`,
`model_whilePlus_violated`, of the specification's behaviors in every
model, `F` and `G` read by `tden`, where `whileOk?` covers them;
`tests/ref/OpenArrow`, `OpenUnfair`, `OpenCycle`). Where that gives no
answer (another form, a `CONSTRAINT`, an `F` no state satisfies), an
unquantified `F -+-> G` holds if `G` alone does (`While.solve`,
`model_whilePlus_of_property`; a `CASE` of temporal formulas in `G`, its guards found to leave no value
open at each step the search reaches, `tests/ref/ArrowCase`), and is unknown otherwise.
`[]b ~> (Head(<<>>) = x)` with `b` never
TRUE is unknown, though it holds whatever `Head(<<>>)` is; and the fairness
of a specification is of the conjuncts of the parts TLC splits it into at `/\`
(`mkModel_fairness`), so of
every behavior that satisfies the specification, so defined, where
`tsemOk?` covers the specification too (`model_property_holds_spec`).
And where the model's initial atoms and actions have no `ENABLED` at
their top (`initPlain?`), the counterexample is a behavior of the
specification, so defined, that does not satisfy the property
(`model_property_violated_spec`).
Where it finds a fair cycle, the tableau gives its counterexample as a
lasso, and `manyan-sem model` reports the violation only if the lasso passes
`Model.validate`, the check `manyan-sem trace` makes. A lasso that passes is a
behavior of the specification, it satisfies the fairness and it
violates the property, as `Ltl.Sat` defines them
(`Model.validate_sound`). A lasso that does not pass, or a search
`checkNone` rejects, is `unknown`. So each violation `manyan-sem model` reports
is such a lasso, or a state or step TLC checks as it finds it at which
the property's `[]P` or `[][A]_v` is false (`Model.check_violated`). A
property manyan-sem cannot decide is reported on its own, `property P unknown:
why`, and the verdicts on the invariants, a deadlock and the other
properties stand. A verdict that rests on a value TLA⁺ leaves open is
`unknown`, not `undefined`: one open value need not leave the verdict
open, as `x' = 1 \/ x' = <<>>[1]` reaches 1 whatever the other is.

Temporal quantification is not decided: `\EE h : F`, which `manyan -strict`
checks for a safety `F` ([manual](../docs/manual.md#hidden-variables-ee)), is
`unknown` here, so those answers have no reference yet: their tests in
`tests/spec` carry hand derivations.

The states `manyan-sem model` checks outside the constraints are exactly the
initial states they rule out, and the steps they rule out from each
reachable state (`Model.outside_exact`); as TLC, it checks the
invariants on them and the action properties on the steps to them, and
explores none of them. An invariant `Model.check` reports violated at
depth `d` is false at a state reachable in `d - 1` steps, or at one of
those found outside the constraints at `d`
(`Model.check_invariant_witness`). A deadlock it reports at depth `d` is
a state of level `d - 1` from which `Model.moves` finds no step
(`Model.check_deadlock`).

Enumeration (`Manyanlib/Ref/Gen.lean`) leaves out no state a predicate or an action
allows (`genStates_complete`): from a current state with nothing kept
unevaluated, or for an initial predicate from none, each state of the
variables, in their order, with nothing kept unevaluated and each value
in the evaluator's order (`Val.canon`),
that the action allows (`sem` says `TRUE`) is one `genStates` lists,
wherever it answers. Each state it lists, `sem` checks, so none is
wrong. A step is checked first along the part of the action that gave
it (`Manyanlib/Ref/Guide.lean`), the disjunct and the `\E` member it came from, at
a depth below `sem`'s: `TRUE` there is `TRUE` at every depth above
(`sem_mono`), and decides `\/` and `\E` whatever the rest is; where it
is not found `TRUE` so, `sem` checks the whole action
(`Model.steps_guided`). The proof follows enumeration form by form (`states_complete`),
with `sem_ext`: an answer known at a next state not complete yet is the
answer at each state completing it, as `sem` makes a variable not given
`unknown`, and what needs the state whole (a set or function kept
unevaluated, which keeps the state it is made at, and `(ENABLED A)'`,
`Ctx.whole`). A recursive function over an enumerated set, not under a
prime, is forced at once at the current state alone, so a next state
not complete yet does not stop it; where its body reads a primed
variable, `manyan-sem` answers `unknown`. A condition enumeration cannot decide yet keeps the states
it might. `x' = e`, `x' \in S`, `x' \subseteq S` and `UNCHANGED` give a
variable the value `sem` computes, or each value, with nothing kept
unevaluated (else `unknown`), in the order of the variables (`Gen.put`).
Enumeration looks a name up before it takes it for a built-in, as `sem`
does, and rewrites no form into names a module may define. Each state it
gives is in order, and so is each value (`states_canon`). So the
successors the search takes from a state are, where `Model.steps`
answers, exactly the states a step of the specification may go to, each
variable given a value with nothing kept unevaluated, in order
(`Model.steps_iff`), and the initial states exactly those the initial
predicate allows (`Model.initStates_iff`). A state is a deadlock, where
`Model.moves` answers, exactly when the next-state action allows no step
from it (`Model.moves_iff`). An initial predicate is
evaluated of a state as enumeration evaluates it, as the next state from
none
(`Ltl.holdsInit`): a state predicate means the same there as of the
state current.

## Traces from any checker

```sh
.lake/build/bin/manyan-sem trace M.tla M.cfg TRACE [U]
```

checks a counterexample a model checker prints against what TLA⁺ means,
without the checker: TLC, Apalache, Quint or Manyan (`Manyanlib/Ref/Trace.lean`).
The trace is what TLC prints, its output as it is (the first trace in
it, `Back to state K` or `Stuttering` ending a lasso), or ITF, as
Apalache, Quint and Manyan's `-run-dir` write it:
`#bigint`, `#set`, `#tup` and `#map` are what they encode, an array a
sequence, an object a record, a string the model value of that name if
the configuration has one, and a variant `{"tag": T, "value": v}` the
record `[T |-> v]` where `#meta.varTypes` gives its type. It prints:

    states N          the trace's states
    behavior          its states start a behavior of the specification
    not a behavior K  or not: state K (from 1) is not initial, or no step leads to it
    invariant I K     I is violated, first by state K
    loop J            the last state goes back to state J
    not a lasso J     or there is no state J, or no step leads back to it
    fair yes          the lasso satisfies the specification's fairness, or `no`
    property P holds  P holds of the lasso, or `violated`

A trace with `behavior` starts a behavior of `Init /\ [][N]_v`
(`accepts_behaves`). With `loop` it draws one (`lasso_behaves`), and
`fair` and `property` decide formulas on it (`holdsOnLasso_iff`). So a
liveness counterexample is right where it says `fair yes` and `property
P violated`, and a safety one where it says `behavior` and `invariant I`
at its last state. It needs no universe: steps are evaluated, not
searched for. `ENABLED`, which fairness uses, ranges over the states of
the universe `U` if one is given, else over the states the action
enumerates (`Manyanlib/Ref/Gen.lean`), a variable it leaves open as in the
current state; `FALSE` only where each of those gives each variable
(`OpenEnabled`), `unknown` where it cannot. Each line is
answered on its own: one that cannot be says `undefined` or `unknown`,
with why and at which state, and the others are still answered. A state
TLA⁺ leaves open does not hide a later one that decides: where the step
to state 2 is open and the one to state 3 not allowed, the trace is not
a behavior, but which step is first is open, so it says `unknown`.

`make test-sem` runs `manyan-sem trace` and `manyan-sem model` on `tests/ref`, each
case a module with what a checker may get wrong about it: weak against
strong fairness (`Weak`, `Strong`), fairness for each of a set
(`FairEach`), a violation only a fair behavior
shows (`Flip`), each form TLC enumerates (`Gen`), a condition TLC cannot
enumerate, which manyan-sem decides once the state is whole (`Ungen`,
`Guarded`, and `Undecided` for `IF` and `CASE`), an initial predicate that reads a variable before giving it
(`Order`), `(ENABLED A)'` (`PrimedEnabled`, `PrimedEnabledRec`), state and action
constraints (`Constrained`, `ConstrainedProps`, `ConstrainedFair`), stuttering forever (`Stutter`), a function
applied outside its domain (`Partial`), an operator of a module not
extended (`NoExt`), and traces with a wrong initial state, step, loop or
`-difftrace` state. `make mutants-sem` builds `manyan-sem` with a plausible bug
in each of its parts and checks that some case catches each one.

`\EE` is read as Lamport's *The Temporal Logic of Actions* defines it,
formula (49): first add stuttering, then change the hidden variable, as
his *Hiding, Refinement, and Auxiliary Variables* (2019, corrected 2020),
section 2, also says: `b` satisfies `\EE v : F` iff some behavior got from
`b` by adding and removing stuttering steps can be given values of `v`
that make `F` true
(`Hidden`, `Manyanlib/Ref/Open.lean`, which no command checks yet). The formula
`σ ∼x τ` of *Specifying Systems* p. 316 is read as a slip: it drops only
the steps that repeat the whole state, `x` included, so the hidden
variable could never step alone. It differs even for safety: of a
behavior of `x = 0 /\ [][x' = (x+1)%3]_x`,
`\EE h : h = 0 /\ [][(h = 0 /\ h' = 1 /\ UNCHANGED x) \/
(h = 1 /\ h' = 0 /\ x' = (x+1)%3)]_<<h, x>>` is true by (49), with a step
of `h` alone before each of `x`, and false by that formula.

No test runs the definition the proofs are of (`Spec/Logic.lean`,
`Spec/Den.lean`, `Spec/Instance.lean`, `tden` of `Spec/Temporal.lean`,
and `Open.lean`'s `-+->` and `\EE`, which only the theorems of
`While.check` read). `Spec/Laws.lean` proves of it 51 laws *Specifying Systems* states, and
`make mutants-spec` plants a plausible bug in each of its parts and prints
the theorems that no longer build: each bug must break one.

`make test-sem` also runs `manyan-sem trace` on the 508 traces TLC prints in
`tests/spec`: 469 are behaviors. The rest are `unknown` where TLC
prints an `ALIAS` or `VIEW` in place of states or uses what `manyan-sem` does
not compute (`TLCGet`, `Trace`), or `undefined` where TLC itself
reports an error at that state. Four
are not behaviors, each for a reason `tests/ref_spec.py` gives: TLC's
`-dump` and `-view` print other things than traces, and under a `VIEW`
TLC rebuilds a trace from fingerprints that no step allows.

It runs `manyan-sem model` on the models `tests/spec` checks, too, whose options
leave the verdict alone: the distinct states and depth a test expects,
or the invariant, deadlock or property it finds violated, at the length
of its trace, or an assumption false, or, where the configuration names
no behavior, that the assumptions hold (`tests/ref_model_spec.py`). 529
agree, and five differ, each for a reason the script gives: TLC drops
an initial predicate `TRUE` and finds no state where TLA⁺ has the empty
one, counts a level of initial states its constraint drops, and runs out
of memory printing a behavior. The rest are
answers `manyan-sem` cannot give, or tests without a verdict. And it asks `manyan-sem`
for the values `tests/spec` prints with `ASSUME PrintT(e)`
(`tests/ref_values_spec.py`), alone or, where it needs the module's
definitions, in the module: 133 are the value `manyan-sem` computes. That found
`(A \X B) \X C` read as `A \X B \X C`, and that TLC's `BagIn(2, 2 :> -1)`
is `FALSE`, where `Bags` defines it `TRUE` for that function, not a bag.

## Trace validation

```sh
.lake/build/bin/manyan-sem validate M.tla M.cfg TRACE
```

checks a trace in ITF whose states name some of the variables, as
Manyan's `-validateTrace` does: whether some behavior's states are as the
trace's have them, each after the first a step of the next-state action
`A` of `[A]_v`, not a stutter where `A` does not allow one, as in TLC's
trace validation, where each event is an action (`Manyanlib/Ref/Validate.lean`).
It prints `states N`, then `behavior`, or `not a behavior K` where some
behavior has the trace's first K − 1 states and none its first K.
A state is as the trace has it where each variable the trace names has
its value by `=` (`Model.fits`), which TLA⁺ may leave open: a trace's
`<<>>` for a state's `""` is equal in every model, `{}` for `<<>>` left
open, so `manyan-sem` says neither fits (`tests/ref/validates`).

Against TLAPS: of a module of the fragment whose next-state action is of
`Core` too (`actOk?`), and a trace whose states name only variables,
their values whole and apart (`eventsOk?`), in every model of TLAPS's
axioms: the first states `manyan-sem validate` finds some behavior's are a
run's from an initial state, each step one the specification allows and
one of the action, each state as the trace has it by the model's `=`
(`model_validate_follows`, by `follows_model`); and no such run, in the
constraints, has one state more (`not a behavior K`: `model_validate_none`,
by `follows_complete`, as `reached` takes each step of the model to one
manyan-sem finds). Likewise each state `manyan-sem next` gives comes next after the
trace's in some such run, and every run's next state is one it gives
(`model_next_follows`, `model_next_all`). `manyan-sem proof -validate` or
`-next M.tla M.cfg TRACE` says which (`onTraceProofReport`;
`tests/ref/validate-proofs.out`).

The search is `explore` (`Manyanlib/Ref/Behavior.lean`) of the states paired with
their place in the trace, its steps the model's from a state that the
trace's next state has. It finds as many of the trace's states, from the
first, as some behavior has (`Model.followed_iff`): its first k + 1 are
a behavior's just where `Model.Follows` holds of some state at k. Its
steps are the model's (`traceNext_out`), and each such step from a state
it visits is one of them (`traceNext_in`), so each state that follows the
trace is found at its level (`follows_found`).

`tests/fuzz.py validate` checks `-validateTrace` against it on behaviors
Manyan's simulator walks, some changed (a value, two states swapped, a
state repeated, cut short), and some naming only some variables.

`manyan-sem next M.tla M.cfg TRACE` prints, in ITF, the states that follow a
trace of whole states one step further, or the initial states, of a
trace of none: the same search, of the trace and a state after it that
names no variable (`Model.reachedNext_iff`). `tests/fuzz.py mbt` checks
the initial states and successors Python's `manyan.mbt` gives, walking
random models, against it.

## One definition, two oracles

`sem O n ρ e` (`Manyanlib/Ref/Sem.lean`) is the value of `e`. Some questions
have answers no program computes, like whether `\A x \in Nat : P` holds,
or which value `CHOOSE` picks. The oracle `O` answers them:

- `Oracle.classical χ` answers each one as TLA⁺ does, with `χ` the
  choice function, in one model TLA⁺ allows: a value that is not a set
  is a set of values no expression denotes, a different one for each.
  So values of different kinds differ (`1 = "a"` is `FALSE`) and nothing
  is a member of a number (`1 \in 2` is `FALSE`). A question about a
  set it answers where membership in the set is never `unknown`, a
  value whose membership is `undef` counting as outside, and it says
  `unknown`, not `undef`, while anything the answer depends on is
  `unknown`. `sem (Oracle.classical χ)` is the definition, and it is
  not computable.
- `Oracle.exec` answers what it can compute and says `unknown` to the
  rest. `sem Oracle.exec` is the reference that runs, specialized to
  finite values the way TLC is.

Both are the same `sem`, so the two cannot drift apart, and
`Manyanlib/Ref/Sound.lean` proves that they agree: where `sem Oracle.exec` has a
value, `sem (Oracle.classical χ)` has no other, for every `χ`
(`sem_agree`). The proof follows the evaluator one level at a time, as
`exec` answers only where every choice function answers alike: `CHOOSE`
among the elements of an enumerated set when exactly one satisfies it.
`Manyanlib/Ref/Mono.lean` proves that depth does not change an answer: where
`sem O w n` has a value, so does `sem O w m` for every `m ≥ n`, the same
one, and where it is `undef`, so is the deeper one (`sem_mono`,
`sem_classical_mono`), for both oracles. So the definition is one: the
answer of any depth that answers. `Manyanlib/Ref/Ext.lean` proves that a next
state enumeration has not finished giving values answers as every state
completing it, where it answers (`sem_ext`). The three proofs are one
walk over the evaluator, `Manyanlib/Ref/Walk.lean`: contexts whose answers are
related give related answers, at states related, for any relation that
holds of a result and itself and is kept by `>>=` and `anyOf` (`Rel`),
`Agree` and `Refines` two, and any relation between states the
evaluator keeps (`SRel`), the same state or one completing another.

`CHOOSE` in an enumerated set is χ's choice of a value equal to one of
the elements that satisfy it. `Manyanlib/Ref/Choice.lean` proves that this depends
on those elements as a set, not on how the enumeration lists them:
`Val.feq` (the same elements, the same graph) is an equivalence, the
evaluator's `=` is `Val.feq` wherever it answers, at every depth and
with either oracle (`eqSound_tie`), and sets it has equal give equal
choices (`choose_eq`). A value kept unevaluated is `Val.feq` to none, so
among several such values the choice was the enumeration's first:
`{f1, f2} = {f2, f1}` for recursive functions `f1` and `f2`, yet `CHOOSE`
took `f1` from one and `f2` from the other. There it now answers only
for one value (`choose_one`), and from sets the evaluator has equal it
takes values the evaluator has equal (`choose_eq_lazy`).

That `P` answers alike on equal values follows from how the evaluator
keeps them. Every value it computes has its sets and functions sorted by
a code, each element once (`Val.canon`), so a value with nothing kept
unevaluated is written one way. `Manyanlib/Ref/Canon.lean` proves it: two such
values the evaluator computes are the same if they are equal
(`computed_eq`, `computed_eq_eval`), so nothing it computes from them
can differ, and sorting does not change what a value is (`canon_feq`). The
compiled `manyan-sem` runs `tieFast` (`Manyanlib/Ref/Fast.lean`) in place of `tie`: it
stops at the side or member that decides a connective, quantifier or
`ENABLED`, leaves a value already in order unsorted, compares two values
in place, not by their codes, reads the world's definitions from a table
built once and finds a built-in operator in a set, and reads `v \in S`
of atoms of one kind with `==`, stopping at the first equal. Eight or
more values of one shape (`Sh`: each atom's kind, a set's elements', a
function's keys' and its values' key by key, so a record's fields may
differ in kind), in order, it compares by `Val.cmp`, as `=` compares
them kind with kind and never asks what TLA⁺ leaves open
(`equal_shape`): it reads `v \in S` of them so (`memberS`), first
looking for `v` among the elements, which needs no other's shape
(`hitS`), and makes a
set of them as `distinct` does, a list that sorting keeps whole kept as
it is (`distinctF`). `X \in SUBSET S` of such sets, `S` of up to 16
elements, it reads as `X` a sublist of `S`, both in order, without the
subsets of `S` (`subsetIn`, `member_subsets`).
`tie_fast`, a `@[csimp]` theorem, proves it equal to `tie`, so the
proofs about `tie` are about what runs; and it sorts a value comparing
elements in place too (`canonV`, `canon_fast`). `ENABLED A`, with no universe
(`enabledBy`), lists its states once and stops at the first that allows
`A`.
A model's context evaluates once its definitions of constant level, and
the sets of records and products of constant level they build where no
name is bound, but those of fewer than eight elements (`[a : S, b : T]`,
`S \X T`, `keptSets`), each the same in every state
(`tie_constE`) and at every depth above (`sem_mono`), so a `TypeOK`'s
are built once, not in each state (`constsTie_eq`, by `cached_ev`). A
name of such a definition gives its value as it is, not looked over for
order again (`evalC`): a value of `tie` is in order (`tie_ev_canon`).
A value kept unevaluated, as `{x \in Nat : x < 2}`, is not written one
way: it equals `{0, 1}` (`lt2_eq_pair` in `Manyanlib/Ref/Lazy.lean`). For sets,
`Manyanlib/Ref/Lazy.lean` proves that the definition's answers depend only on
their members: sets it has equal have the same members
(`sameMembers_of_eq`), and then `v \in S`, `T \subseteq S` and `S = A`
answer alike for them, and so do `\A`, `\E`, `S \subseteq T`, `S = C`,
`CHOOSE`, `IsFiniteSet` and `Cardinality` when both are kept unevaluated
(`mem_agree` … `cardinality_agree`). Between a set enumerated and one
kept unevaluated, the same holds where the elements are atoms (Booleans,
numbers, strings, model values), to which nothing else is equal: `\A`,
`\E`, `CHOOSE` (χ a choice function), `IsFiniteSet` and `Cardinality`
answer alike (`all_atoms` … `choose_atoms`), so `\A x \in {0, 1} : P`
and `\A x \in {x \in Nat : x < 2} : P` do (`all_pair_lt2`).

Where the elements are sets or functions, a set kept unevaluated also
has their twins as members: `\A` needs `P` to answer alike on them, and
`CHOOSE` may take different values, χ choosing among every way of
writing the members of one and only among those with nothing kept
unevaluated of the other. A proof that any expression answers alike
when a part is replaced by a twin must follow every step of the
evaluator with a relation between values written differently. That is
not the walk of `Manyanlib/Ref/Walk.lean`, which runs the same code over two
contexts: a twin takes another branch (a set enumerated, or kept
unevaluated), so each operator needs its own lemma. One level of
nesting is proved: `v = A` and `v = B`, for `A` a set of atoms and `B`
the same set kept unevaluated, answer alike for `v` an atom, a set of
atoms, a set kept unevaluated (`equal_twin`), or a set with a set as a
member, as membership in that is `unknown` at every depth: a set kept
unevaluated may be nested deeper than any depth, as `{} \cup {}` nested
`k` times (`not_decided`). So does `v \in {A1, ..., Ak}` with each `Ai`
so written (`mem_twins`). Over such a family, `\A` and `\E` answer alike
where `P` answers alike on each twin (`all_twins`), and `CHOOSE` takes
`Ai` where the other takes `Bi` (`choose_twins`): with one `Bi` that
satisfies `P`, else it has no value, so χ need not agree on twins. A
function enumerated with atoms as keys and `[x \in D |-> e]` kept
unevaluated, with the same domain and mapping each key alike, are
applied alike (`apply_twin`), and `h = f` answers alike for either, `h`
enumerated with distinct atoms as keys (`equal_fcn_twin`).

`Manyanlib/Ref/Twin.lean` gathers these into one relation. `Lift E` relates two
results as `E` relates values, where both are values (`Agree` is `Lift
Eq`), and its `bind` takes related values to related continuations: the
walk's `bind` for two values. `Twin` relates values written differently,
recursive over nesting: a value and itself, a set of atoms and a set
kept unevaluated with the same members, a function from atoms and one
kept unevaluated with the same domain and values, and enumerated sets
whose members are twins one by one. Proved by cases on it: `v = A` and
`v = B` for twins one level deep and `v` an atom, a set of atoms, a set
kept unevaluated, a set of sets or a function from distinct atoms
(`equal_lift`), and with the twins on the left (`equal_lift_left`);
`S = T` for sets of atoms however each is written, so with twins on
both sides (`equal_atomSets`); `v \in` a family of such twins
(`mem_lift`), and a twin `\in` an enumerated set (`mem_lift_left`);
`S \subseteq T`, `IsFiniteSet` and `Cardinality` of sets of atoms
however written (`subseteq_atomSets`, `isFiniteSet_atomSet`,
`cardinality_atomSet`), and `A \cup B`, a set of their atoms one level
deeper (`cup_atomSet`). With membership decided as well (`DAtomSet`:
a value not among the atoms is not a member), which holds at every
deeper depth once at one (`DAtomSet.succ`, by `sem_mono`), so do
`A \cup B`, `A \ B` and `A \cap B` (`cup_dAtomSet`, `diff_dAtomSet`,
`cap_dAtomSet`), and `A \subset B` is one value (`subset_dAtomSet`); `\A`,
`\E` and `CHOOSE` over a family at any nesting where `P` answers alike
on its members (`all_lift`, `choose_twins`); `f[a]` and `DOMAIN`.

Not yet proved, so not yet a theorem that any expression answers alike
with twins in its context:
- `=` with `v` other than the above (a function kept unevaluated, a
  set of functions), and between twins that are both functions; `\in`
  with a twin on the left of a set not enumerated; families nested two
  levels or more, whose comparisons run at depths where `SameMembers`
  is not assumed.
- Every other operator on twins: `\cup`, `\cap`, `\`, `\subset`,
  `\subseteq`, `Cardinality` and `IsFiniteSet` beyond sets of atoms;
  `SUBSET`, `UNION`, `\X`, `->`, `Seq`, `Len`, `Head`, `Tail`, `Append`,
  `\o`, `SubSeq`, `:>`, `@@`, `Permutations`, record and function
  constructors, `EXCEPT`, and the binders building sets and functions
  (`{x \in S : P}`, `{e : x \in S}`, `[x \in S |-> e]`). Each must take twins to
  twins, and for those that build a value kept unevaluated, `Twin` must
  hold of the results.
- The evaluator itself: `eval` and `op` by induction, an environment of
  twins giving twin results, which needs each case above. It is proved
  for one fragment, below.

`Manyanlib/Ref/Fragment.lean` proves the evaluator's answers by induction over
the expressions of a fragment (`Frag ρ δ κ e`, by kind `κ`, `δ` giving
the names `ρ` binds their denotations):
- of any kind: `LET x == d IN e`, and names defined as `x == d`, in a
  module or a `LET`, where `d` is in the fragment; and operators with
  arguments, as `f(x) == d`, applied, where `d` is in the fragment with
  each parameter bound as the evaluator binds it (`argDef`: an operator
  for a `LAMBDA` or an operator's name, else the expression), so a
  parameter applied, `F(x)`, is a call too (`exApply_three`:
  `Apply(LAMBDA y : y + 1, 2)` is `unknown` or `3`); `IF p THEN a ELSE b`,
  where the branch taken is in the fragment; `CASE p1 -> e1 [] ... []
  OTHER -> e`, its guards in the fragment and the arms whose guards hold
  (`OTHER`'s where none does, else some must), their values equal, as
  TLA⁺ makes `CASE` a `CHOOSE` among them (`denArms`); names `ρ` binds to values of the kind; `f[a]` for `a` in
  `DOMAIN f`; `Head(s)` of a sequence (a function on `1..n`) not empty; and `CHOOSE x \in S : p`, some member of `S` satisfying
  `p`, each member a value's (`Den.Rep`: trivial for atoms, an
  enumeration for a set), for χ a choice function: the reference takes
  χ's choice among the values of the members that satisfy `p` (as
  `den`, through `δ.choose`), whether `S` is enumerated or kept
  unevaluated, not the enumeration's first (TLC takes the least in its
  order: that is one choice function);
- atoms: literals; `Len(s)` of a sequence; `Cardinality(S)` of a set of any kind with a
  number of members (`Den.Count`: as FiniteSets counts them, `=` telling
  them apart); and `+`, `-`, `*`, `\div`, `%`, `^` and the minus of
  integers where they have a value (not `\div` or `%` by a number not
  positive, nor a negative power or `0^0`);
- sets of any kind (sets of sets, of functions, at any depth): set
  literals, `\cup`, `\cap` and `\`, `{x \in S : p}` and
  `{e : x \in S}`, `UNION S` (its members' members, kept unevaluated
  too where they are sets of atoms); and of atoms, kept unevaluated too, `a..b` and
  `DOMAIN f`;
- functions from atoms to values of any kind: `[x \in S |-> e]`,
  records and tuples (`r.f` is `r["f"]`, so in the fragment where `"f"`
  is a field), and `[f EXCEPT !p = e, ...]`, each path `p` of atoms down
  functions, its `e` of the kind there for each `@` (unknown for a
  function down the path kept unevaluated); and recursive functions
  `f[x \in S] == e` to a plain kind (atoms, Booleans, sets of a plain
  kind), or to functions to a plain kind that `e` builds enumerated
  (`Table`: a tuple, a record, or an `EXCEPT` down paths of a key at
  least, through `IF` and `LET`), where some function solves `e` for `f`
  (its denotation is one, `D.fix`), and `e` is in the fragment with `f`
  bound to a function as claimed at each level and depth below; and of
  sequences, `Append(s, e)`, `Tail(s)` of one not empty, and `s \o t`
  (each as Sequences defines it: `Den.append`, `Den.tail`, `Den.concat`);
- Booleans: `=`, `#`, `\in`, `\notin` and `\subseteq` of any kind,
  `A \in SUBSET S`, `f \in [S -> T]`, `r \in [f1 : S1, ...]`,
  `t \in S1 \X ... \X Sn` and `s \in Seq(S)` (each set enumerated, or
  kept unevaluated, for sets of any kind: `SubsetVal`, `FunVal`, `RecVal`,
  `ProdVal`, `SeqVal`),
  `/\`, `\/`, `~`, `=>`, `<=>`, `\A x \in S : p`, `\E x \in S : p` over a set of
  any kind, and `<`, `<=`, `>`, `>=` of integers.

A kind (`Kind`) is atoms, Booleans, functions from atoms to a kind, or
sets of a kind, and a denotation is of its kind (`Den`): an atom, a
proposition, a function (its domain and values), or a set (a predicate,
its members those equal to one it holds of: `Den.eqv`, `Den.mem`). `den`
gives each expression its denotation; `δ` gives its names', its
operators' as functions of their arguments', and the kinds of its
literals and binders (`δ.kind`, so `{}` has one). A binder's body is in
the fragment for each member of its set and each value as the member,
at each level and depth below (a function's body also where `$self` is
bound, as the evaluator applies it). `Frag.good`: at any depth, such an
expression is `unknown` or has a value as `den` says; it is never
`undef`. `Fits` says, by recursion on the kind, when a value is as a
denotation says. An atom is its denotation. A Boolean is the truth of
its denotation. A set of atoms is `Atoms`: enumerated, its elements are
the denotation's; kept unevaluated, membership in it is `unknown` or
answers by the denotation. A set of another kind is enumerated, each
element as a member, each member as an element (`Elems`). A function is
`Fcn`: enumerated, its pairs are the denotation's; kept unevaluated, its
body is `unknown` or a value as the denotation's; `force` keeps it, and
`f[a]` outside `DOMAIN f` is left out, since it is `undef`. `=` answers
by the denotations (`Fits.eq_good`, by induction on the kind), and so do
`\in`, the set operators and the binders, once for all kinds. These are
claims about answers only, made at a level `j` and a depth `k`
(`Fits j k`): a set answers membership at each level up to `j`; a
function kept unevaluated has its body as claimed at `(j, k)` below the
depth `k`, and as claimed at `(j - 1, j - 1)` below `j - 1`. The
fragment is claimed so too (`Frag j k`: its names' values claimed at
`(j, k)`), and a binder that binds a value claimed (a member of a set,
`EXCEPT`'s `@`, a recursive function's `$self`) has its body at each
`(j', k')` below (`Below`: the same level no deeper, or a lower level no
deeper than it), so the fragment holds at each lower level and depth
(`Frag.mono`). `Frag.sound` proves the claims at each depth up to `k`,
for `k ≤ j`, by induction on the level, then the depth, then the
expression: a set or function kept unevaluated, made from names claimed
at `(j, k)`, answers at level `j` by the theorem one level down.
`Frag.good` holds at every depth for the fragment at every level
(`Frag N N`, claims `Fits N N`). A recursive function's body applies the
function one level down, so it is as claimed (`recfcn_fits`): at each
lower level by induction, and at its own below the depth `k`, its body
at a lesser depth with the function as claimed there, values whose
claims do not depend on the depth (`Settled`: of a plain kind,
`Kind.plain`, or an enumerated function to one, which a `Table` is where
it has a value, `Table.fcn`) being as claimed at any depth
(`Fits.settled`). No claim by depth alone would do: `f[a]` at depth `n + 1`
returns the body's value from depth `n - 1`. For example, for
`f[x \in {0, 1}] == IF x = 0 THEN 7 ELSE f[x - 1]` (`exF`), a function
solves the body (`exF_solved`), so `exF` is in the fragment
(`exF_frag`), and `f[1]` is `unknown` or `7` at any depth (`exF_one`);
for `f[x \in {0, 1}] == IF x = 0 THEN {} ELSE f[x - 1] \cup {x}`
(`exG`), `f[1]` is `unknown` or a set whose only member is `1`,
membership in it answering so at every depth (`exG_one`); and for
`f[x \in {0, 1}] == IF x = 0 THEN <<0>> ELSE <<f[x - 1][1] + 1>>`
(`exH`), a function to functions, `f[1][1]` is `unknown` or `1`
(`exH_one`). `Frag.twins`:
over two environments whose names denote alike (one `δ` for both: the
same atoms, sets with the same members, functions with the same
values), however their values are written, a Boolean of the fragment
answers alike where both answer.

Not in the fragment:
- recursive functions to functions kept unevaluated, or to functions
  of functions: a function the body returns captures `f`, and its own
  body, at any depth up to `k`, applies `f` deeper than the depth the
  body was claimed at, so `recfcn_fits`'s induction on the depth does
  not reach it. An enumerated function to a plain kind has no body left
  to apply, which is why `Table`'s are in. Claiming a function a body
  returns at depth `i` only for applications up to `c(i)` does not
  help: `g[z \in {0}] == f[1]` returns at depth `i` what `f`'s body
  returned at `i - 1`, so `c(i - 1) >= c(i)`, while `g[0][y]` at depth
  `i + 1` needs `c(i) >= i + 1`. What does decrease is the depth of the
  last body in a chain of applications (`f[a]`'s body at `i`, then the
  function it returned at `m`): a function returned by `f` and applied
  at `m` calls `f` at `m - 1` or below. A claim on `$self` that follows
  that order is not one depth per value, so `Frag.sound` would need
  claims of that shape. Nor does any claim made of a value by what its
  body answers: the body's value claimed at `(j, i)` is a function whose
  own body takes `f` from its environment, claimed at `(j, i)` too, so
  claiming it at `(j, k)` needs `f` at `(j, k)`, the claim being proved.
  The induction that ends is on the depth at which a body is evaluated,
  over every function kept unevaluated at once, which needs those
  functions told apart from what they answer: by the expression and
  environment that made them, a fragment over the kinds of names rather
  than their values;
- sets of other kinds than atoms kept unevaluated (`SUBSET S`);
- the `=` and `\in` of values of different kinds;
- a denotation for operators themselves: `den` of a call is the
  operator's in `δ`, which the call's premise relates to its body's, so
  an operator taking operators is as `δ` says, not built from them.

Sets it has equal are equal as `=` should be: `=` is transitive among
sets kept unevaluated and not marked infinite (`eq_trans_lazy`), and
`Nat \ {"a"}`, marked infinite, has the numbers as members, equal to
`{x \in Nat \ {"a"} : TRUE}`, neither `{}` nor finite (`natNoA_eq_twin`
… `isFiniteSet_twin`). Were `k = "a"` `undef`, read as outside one
number at a time, the set would have no members: equal to its twin,
which is equal to `{}`, while it is not. Each such reading is one TLA⁺
allows, but not all at once.

TLA⁺ reads every expression as having a value, one it may leave open,
as `<<>>[1]`, `1 \div 0` or `~1`: so `e = e` is `TRUE` for every `e`
(Specifying Systems, on silly expressions). Both oracles have it so, for an expression
written alike on both sides (`Expr.same`, `op_same`): the definition has
`{x \in Nat : <<>>[x] = <<>>[x]}` equal to `Nat` (`mem_emptyAt`). Written
otherwise, as `<<>>[1] = <<>>[2 - 1]`, it is still `undef`, though TLA⁺
has it `TRUE`, and so is `f = f` for a value `f` whose equality it is,
as a function on `Nat` whose values are: `Seq({f})`, marked infinite,
then has only `<<>>` as a member. Both need a value for what TLA⁺ leaves
open, the same wherever the expression is.

And it answers a question about a set only where one depth decides
membership for every value. That is never so for `SUBSET Nat`, nor in a
limit over all depths: a set of numbers may be kept as an expression
whose membership no depth decides, as `{y \in Nat : f[y]}` for
`f[n \in Nat] == f[n + 1]`, so `\A x \in SUBSET Nat : P` has no value.
It would need a recursion without end to be `undef`, a value TLA⁺ leaves
open, which a depth cannot tell from one that ends deeper, or quantifiers
over sets rather than over the expressions that denote them. `make fuzz-sem` tests what is not proved
instead: each random expression has twins, its sets kept unevaluated
(`S \cup {u \in Nat : FALSE}`) or its functions recursive, and where
the reference gives both a value, it is the same.

## The standard modules' definitions

`Manyanlib/Ref/Sem.lean` computes an operator of a standard module directly, as
`Append(s, e)`, the tuple of `s`'s elements and `e`. That it is the
module's operator rests on proofs that it meets the module's
definition, of the evaluator at any depth past the second and for any
oracle (`Manyanlib/Ref/Seqs.lean`):

- a tuple of `n` elements maps each `i` in `1..n` to its `i`-th and is
  `undef` elsewhere (`app_tuple`), and is the sequence of its elements
  (`seq?_tuple`);
- `Len`, `DOMAIN s = 1..Len(s)`, `Head`, `Tail`, `Append`, `\o` and
  `SubSeq` are as Sequences.tla defines them, by their domain and what
  each `i` maps to (`len_tuple`, `domain_tuple`, `head_tuple`,
  `tail_tuple`, `append_tuple`, `concat_tuple`, `subseq_tuple`).

Those proofs restate each definition by hand. `Manyanlib/Ref/Modules.lean` takes
the definitions as Sequences.tla writes them, the text manyan-sem's parser
reads (`#guard`) and `tests/ref_modules.py` finds in the TLC jar's
module, and proves the fragment's denotations of the built-ins are the
denotations of their definitions, under any environment with `Nat` the
naturals and a `CHOOSE` that chooses: `Len(s) == CHOOSE n \in Nat :
DOMAIN s = 1..n`, `Head(s) == s[1]`, `Tail`, `Append(s, e) == s \o
<<e>>` and `\o`, the last three with the same domain and the same value
at each element of it, and `Seq(S) == UNION {[1..n -> S] : n \in Nat}`
with the same members (`len_def`, `head_def`, `tail_def`, `append_def`,
`concat_def`, `seq_def`). `Tail(<< >>)` is a `CASE` with no arm to take, which TLA⁺
leaves unspecified, and `tail_def` is of sequences not empty. The jar's
Naturals is a stub, TLC building arithmetic in, so `..`, `\div` and `%`
are proved against *Specifying Systems*' own module
(`tests/SpecifyingSystems/Naturals.tla`, from tlaplus/Examples), with
`R!Int` the integers: `a \div b == CHOOSE n \in R!Int : \E r \in 0 ..
(b-1) : a = b * n + r`, which makes it floor division, and `a % b == a -
b * (a \div b)`, of `b > 0` (`range_def`, `div_def`, `mod_def`); `\geq`, `<` and `>` from
`\leq` (`order_defs`), and Integers' `-. a == 0 - a` (`neg_def`).
FiniteSets' `Cardinality(S)` recurs, `CS[T \in SUBSET S]`, on sets of
sets, which the fragment's recursive functions do not reach; of a finite
`S`, every `CS` that recurs as the definition says, whatever `CHOOSE`
chooses, is `Den.card` at `S` (`cardinality_def`), and `Den.card` so
recurs (`card_recurs`). `IsFiniteSet(S) == \E seq \in Seq(S) : \A s \in
S : \E n \in 1..Len(seq) : seq[n] = s` holds just where `S` has a number
of members, `Den.Count` (`isFiniteSet_def`).

And of sets, in any context whose `=` is `Val.feq` where it answers, as
each depth's is (`eqSound_tie`), and of sets with nothing kept
unevaluated (`Manyanlib/Ref/Sets.lean`):

- an enumerated set the evaluator builds lists each member once
  (`mkSet_sound`); `Cardinality` counts an enumeration's distinct
  values, as `=` tells them apart, so it is of the set, not of how it is
  written (`card_mkSet`), and is as FiniteSets defines it:
  `Cardinality({}) = 0`, and `Cardinality(S \cup {x})` is one more than
  `Cardinality(S)` for `x \notin S` (`card_cup_single`), where they answer;
- `v \in A \cup B`, `v \in A \cap B` and `v \in A \ B` are
  `v \in A \/ v \in B`, `v \in A /\ v \in B` and
  `v \in A /\ v \notin B`, where each answers (`cup_mem`, `cap_mem`,
  `diff_mem`); `A \subseteq B` is each member of `A` a member of `B`
  (`subseteq_iff`), `X \in SUBSET S` is `X \subseteq S`, of the subsets
  it enumerates (`subset_mem`), and `v \in UNION S` is `v` a member of a
  member of `S` (`union_mem`).
- a function the evaluator builds maps no value twice (`mkFcn_sound`),
  and `[x \in S |-> e][a]` is `e` with `x` the element of `S` equal to
  `a` (`fcn_app`), so `[x \in S |-> e][u] = e[u/x]` for each element `u`
  of `S` (`fcn_app_elem`); `[f EXCEPT ![k] = e]` has `f`'s domain
  (`except_domain`), and maps `k` to `e` with `@` the value `f` maps it
  to, and every other value as `f` does (`except_app`);
- `ENABLED A` is `TRUE` where some state of the universe is a next state
  `A` allows; where none is, what `A` allows of any state, as the search
  with no universe finds it (*Specifying Systems* §16.2.3: a state outside
  the universe may allow it), or `unknown` (`enabled_sem`).
- `a \div b` and `a % b`, for `b > 0`, are the only `q` and `r` with
  `a = b * q + r` and `0 <= r < b`, and `undef` for `b <= 0` (`divmod`);
  `+`, `-`, `*`, `^` and the comparisons are Lean's `Int`'s
  (`arith_int`); `^` to a power not positive is as ProtoReals defines
  it: `1 ^ -3` is 1, `0 ^ 0` undefined, `2 ^ -1`, a real, unknown
  (`pow_int`); and `a..b` lists the integers from `a` to `b`, each once
  (`range_mem`).

## Proved against TLAPS

`Manyanlib/Ref/Spec` is a second definition of TLA⁺, for `manyan-sem` to be proved
against rather than tested: the object logic of TLAPS, ported from
`tlapm`'s `isabelle/*.thy` into Lean (`Model`, its axioms `Axioms`, of
which `Manyanlib/Ref/Spec/Models.lean` builds a model), and `den`, what an expression
means in such a model (`Manyanlib/Ref/Spec/Den.lean`). TLAPS proves less than the
reference that runs assumes: it cannot prove `1 # "a"`, so a model may
make them equal, and every claim below is made in every model of the
axioms where the module's constants are as `manyan-sem` has them and the
configuration's model values are `Fresh` (`Manyanlib/Ref/Spec/Rep.lean`): each is
itself only, equal to no other value of
`manyan-sem`'s, as TLC has them. So a model value `=` a number, string, set or
function is `FALSE`, and one `\in Nat` or `Int` too; TLAPS cannot prove
it, as it cannot `1 # "a"`, but the premise is not empty: the model of
sets has such model values (`fresh_exists`, `Manyanlib/Ref/Spec/Fresh.lean`).
Every model has each value these read (`Wf`: no function in it maps
an element of the model twice): each the constants take, and each a
quantifier binds in a property, whose functions' arguments `manyan-sem proof`
finds apart by `=` (`ModOk.wf`, `ValsApart`, `wf_of_apart`), and each
`manyan-sem` gives a variable (`genStates_ok`, `run_ok`, `Manyanlib/Ref/Spec/Complete.lean`).
No model tells apart every two values `manyan-sem` does: `""` is `<<>>` in
every model, which `manyan-sem` leaves open (`not_all_wf`, `Manyanlib/Ref/Spec/Apart.lean`),
so a theorem that took that would say nothing.

`model_invariant_violated` (`Manyanlib/Ref/Spec/Decide.lean`): where `manyan-sem model`
reports an invariant violated, by its whole search or one cut short, a run of the specification, its initial
predicate and each step its actions allow, ends at a state the
invariant is false of, in every such model. Its premises are checkers
that run (`modOk?`, `specOk?`, `invOk?`): the module's definitions, its initial
predicate and actions are of the fragment `Core` and its set
expressions `SetE` (`Manyanlib/Ref/Spec/Correct.lean`, among them an operator
whose body is one, applied where a set may be: `SetE.call`; `UNION` of
`{e : x \in S}` and of `{S1, ..., Sn}` of set expressions, as in
`LimitedSeq(S) == UNION {[1..n -> S] : n \in 0..3}`: `SetE.unionMap`,
`SetE.unionEnum`; a set expression primed: `SetE.prime`; `LET` of a set
expression: `SetE.letIn`, `SetE.letSet`, `SetE.letOp`; `=` and `#` of set
expressions, as `CC(G) = {}`: `Core.eqSet`; a subscript `[A]_v` and
`<<A>>_v`, `WF_v` and `SF_v` too may be `Nat`, `Int` or `STRING`, which
no step changes), and the invariant is of
it, or `ENABLED` of an action of it, or `~`, `<=>`, `/\`, `\/` and `=>` of such,
`\A` and `\E` of such over a set, `[A]_v` and `<<A>>_v` of such, or
names a definition that is
(`InvE`), and so is each constraint and action constraint
(`constraints_den`); the configuration gives
constants values, and `C = [N] e` a definition of a module `N`
(`Config.allConsts`: the value of `$cfg!N!C`, the name flattening gives
`N`'s `C`), and substitutes definitions `C <- D`, and `C <- [N] D` in a
module `N` (`Config.allSubsts`). The definitions
are taken in an order the checker is given in which each mentions only
those before it, as `manyan-sem`'s flattening may put an instance's definitions
first, and names apart a parameter named as a definition (`Ign(P(_))`
beside `P == ...` takes `P#`, `Module.paramsApart`: a bound name means
the same by any name, `meaningOf_apart`, `Manyanlib/Ref/Spec/Params.lean`). A
definition uses the names its body mentions but its own parameters
(`Uses`, `Manyanlib/Ref/Spec/Den.lean`), so Graphs' `Path(G)` does not use a
later `G == ...`; an operator applied to fewer arguments than it takes,
which SANY rejects, means `default` at the parameters left
(`bindParams`); an instance's constant or variable declared without
arguments means its substitution's value, as SANY requires it to be one,
and one declared with `k` (`CONSTANT Op(_, _)`) an operator of `k`
arguments, those missing `default` and those past `k` dropped, as SANY
applies it to `k` (`substMeaning`, `fitArgs`, `Manyanlib/Ref/Spec/Instance.lean`); a configuration's constant may override a definition; and a
definition the fragment does not read, as a specification's temporal
formula or an operator nothing applies, is opaque. An operator may apply itself (`RECURSIVE`): TLAPS
has no recursive operators, and `Manyanlib/Ref/Spec/Den.lean` reads one as
TLA⁺ 2 defines it: of arguments at a moment where expanding the
definition a finite number of times computes a value, that value (`fixedAt`, `opOf`; Lamport, *TLA⁺
Version 2: A Preliminary Guide*, §2), which every operator that
satisfies the definition has too, and the definition holds there
(`opOf_fixed`, `solution_fixed`, `Manyanlib/Ref/Spec/Recursive.lean`); elsewhere
it is unspecified. So each call manyan-sem evaluates is one that finite
expansion fixes, and the theorems need no more of it: of each operator
that agrees with what fewer expansions fix, the body has the value manyan-sem
found, so one more expansion fixes it (`staged_call`, through scopes
`DefsRep` gives to each depth, `Built`). A recursive operator is a set
only where its body is `Core`, `SUBSET` of `Core`, `IF` of two such, or
a call of one (`FinSet`): the value manyan-sem finds, enumerated or `SUBSET` of
one kept unevaluated, pins the set in every scope, so each expansion
means the same (`finSet_pinned`, `staged_pinned`). It is no operator's
argument (`Kinds.recs`), and manyan-sem does not take one for a constant
(`constLevel`). The states manyan-sem enumerates through one are
all the model's: where none is, the action is FALSE, so FALSE at each
expansion and fixed so (`states_none`). Open: of
`R(n) == {x \in Nat : x = n \/ x \in R(n + 1)}`, no finite expansion
fixes `R(0)`, yet TLC and `manyan-sem model` find `3 \in R(0)`, and the guide
leaves its precise definition unpublished. A fixed point exists there (the
least one: `Mono.exists`), so `R` means one in every model, and `manyan-sem`
keeps TLC's answer (`tests/ref/RecursiveUnfixed`). The fixed point is not unique
(`Nat` and `{x \in Nat : x >= n}` both solve it), and an answer is proved of every one
where a finite expansion of the claim finds it: `7 \in R(0)` holds in each, so
`ASSUME 7 \notin R(0)` is FALSE in every model, as `manyan-sem model` answers
(`model_assume_fails_unfold`, a lower bound `Pos.mono` gives, not the least fixed point;
`tests/ref/RecursiveUnfixedKeptBad`, `KeptNeg`). Of a recursive operator
that uses itself, or one that comes back to it, in a set or function formed
from the elements of `Nat` or another set it may keep unevaluated, and is not
such a set `{y \in S : p}` that only grows by itself (`unf?`), no fixed point
is shown: of `R(n) == {x \in Nat : x = n \/ ~(x \in R(n + 1))}`, a non-number
`v` with `v + 1 = v` leaves `R(v)` without a solution, and no answer holds in
every model. `flatten` answers `unknown: RECURSIVE R, whose fixed point is not
shown to exist` (`unfixed?`, `Manyanlib/Ref/Unfixed.lean`;
`tests/ref/RecursiveUnfixedNot`, `NotVia`, `Guarded`, `Mutual`, `Fcn`). Definitions may apply each other
(`RECURSIVE` declaring more than one): `Den.lean` cuts a module's
definitions and instances into runs, each as short as it can be with no
unit mentioning a definition of a later run (`runsBy`); a run none of
whose units mentions its own definitions means what they do in turn,
one that does what they give together (`knot`, one operator its run of
one, `opOf`). `sem` and `modSem` both read modules so. The theorems of a
module's own definitions take runs as `sem` does: each from a definition
to one at or after it that it mentions is of operators each applying
itself through the others (`spanOk?`, `cyclic?`; `built_scopeRec`), a
run's operators the one function `knot` fixes (`tests/ref/MutualRecursive`,
`LetRecursive`), or a pair of functions, `f1[n \\in Nat] == f2[n]` before
`f2[y \\in Nat] == IF y = 0 THEN a ELSE b` (or `IF y < c`), `a` and `b` of integers,
`y`, `+`, `-`, `*` and `f1[y - j]`, `1 <= j <= c` (`FixRun`, `fixPair?`): the run
has a fixed point, the function strong recursion on `y` makes, as `f1` is applied only below
`y` (`fixRun_exists`, `FixRun.lean`), and `Built.fix` binds both to it
(`tests/ref/MutualFcn`, `MutualFib`; `MutualFcnBad` and `MutualFcnFar`, which
no expansion computes, stay `unknown`). Such an operator manyan-sem does not take for a
constant (`constLevel`), nor a call of one whose body names such an
operator: what it means is fixed where expanding it ends, which reading
it alone does not show. Read as written, through `EXTENDS`
and `INSTANCE`, the theorems are of modules whose runs are each one unit
(`scopeRec_flat`, `defined_seq`; `laterOk?`, `unitsLater?`), and recursive
functions that apply each other, but that pair, are not of the fragment (`tlc/test202`,
`tlc/test203`); a module with that pair is proved, not proved as written, and
the bridge of temporal formulas leaves it out (`adjFix?` in `worldOk?`). An operator may take operators: a `LAMBDA` or the name
of one with no operator parameter, recursive or not, where the operator's
parameter is one (`OpArg`, `OpArgRecursive`).

`model_invariant_holds`: where `manyan-sem model` reports an invariant not
violated, of such a module and configuration, the invariant holds at
every state of every behavior of the specification in its constraints
and action constraints, as TLC's model is, in every model whose
constants are as `manyan-sem` has them, whatever values its states take
(`Manyanlib/Ref/Spec/Complete.lean`). Each state a model allows,
`manyan-sem` enumerates: a condition `manyan-sem` finds FALSE of a state it has given
some variables is FALSE of every state that agrees on those, `x' = e`
gives `x` the value the model gives `e`, and `x' \in S` one of `S`'s
values, one of which the model's is. So a behavior in any model is one
of `manyan-sem`'s states, each reached.

`model_deadlock_reached` and `model_deadlock_free`: a deadlock `manyan-sem
model` reports is a state a run reaches from which no model allows the
next-state action a step, to any state; where it reports none, each
model allows a step from each state of each behavior, its states those
`manyan-sem` enumerates.

`enabled_iff`: `ENABLED A`, where `manyan-sem` answers it without a universe,
`A` of the fragment, is TLAPS's: some next state, of any values, `A`
allows, in every model.

`Core.enabled`: `ENABLED A` of an action of the fragment, as a conjunct of the next-state action or
anywhere an expression of the fragment is, `(ENABLED A)'` too (`PrimedEnabled`, `Primed`), where the
module has no recursive operator (`Kinds.enab`, `enabOf`; recursive functions may be there, and in their bodies). `ref` answers it from a search in
another world, `w₀`, with no answer of its own, at a depth of its own (`enabledAt`), which `eval_rep`'s
induction on depth does not reach: `eval_rep` asks the world for it (`EnabledOk`, the answer is what `den`
has `ENABLED A` mean), and `enabledOk_blind` (a world with no universe and no answer: vacuous) and
`enabledOk_oracle` (`w.enabled = enabledAt (tie Oracle.exec w₀ k)`, `w₀.Blind w`: `enabled_rep` of `w₀`,
whose `EnvRep` is raised to the search's depth, `EnvRep.raiseFcn`: a recursive function in it is raised by `FcnRep.raise`,
from the data `EnvRep.fcn` keeps, with `ev_sound` in `w₀`) give it. Each theorem about a world
the search runs in has it (`BoxOk.enabledOk`, `mkModel_enabledOk`).

`Core.cdot`: `A \cdot B` of actions of the fragment, where the module has no recursive function or operator (`Kinds.flat`,
`flatOf`): a step from `s` to `u` through some state `t` that `A` allows from `s` and `B` allows to `u`
(*Specifying Systems* §16.2.3, `law_cdot`). `ref` answers it from the world's search (`cdotBy`): it enumerates the states
`A` allows from `s` (`Gen.cdotStates`, `genStates`, every variable given a value, else `unknown`) and keeps
those `B` allows to `u`. `cdot_rep` says that is what `den` has it mean, in every model, `cdotOk_oracle` carries
it to the world's depth as `enabledOk_oracle` does `ENABLED`'s, and `cdotOk_world` and `allows_cdot` give
`states_complete` the states `A` allows from `s` and `B` from each of them (`CdotOk`), so enumeration lists each
state `A \cdot B` allows. `tests/ref/ActCdot`, `ActCdotOrder` pin it, `ActCdotBad` (a recursive operator makes the module not
flat) what stays `not proved`.

`enabledAt_marked`: `ENABLED A` where an instance `I == INSTANCE N WITH
x <- e` marks `A`, its twin `T` of the fragment, is *Specifying Systems*'
`I!(ENABLED A)` (§17.8): some next state, of any values, `T` allows from
the current state with each `x^j` valued `e` there. That `T` is §17.8's
expansion is `Expr.instEnabled`'s construction, checked against the
book's examples (`BookInstance`), not proved (`atomIn`, which reads
an atom so and otherwise as `semIn`). `WF_v(A)` of a marked `A` has its
mark only under `ENABLED`: its `<<A>>_v` is `A`'s own (`Expr.unmark`).
`tden` reads a marked `ENABLED` so only where it is a whole atom: inside
a larger one (`ENABLED I!A /\ P`, `~ENABLED I!A`) `den` gives it a value
TLAPS's axioms leave open, sound but not complete, and the bridges
exclude it (#289).

Each behavior of the specification in a model, every step one it
allows, is a run of `manyan-sem`'s search, of `manyan-sem`'s values
(`behavior_run`). `model_property_holds_model`: where the atoms of the formula `manyan-sem model`
searched for, the fairness and the property's negation as `toLtl` writes
them, are of the fragment, `ENABLED` of one, or `~`, `<=>`, `/\`, `\/` and `=>`
of such (`AtomE`, `atomOk?`; `atomE_den`: where `manyan-sem` finds one `TRUE`
or `FALSE`, so is it in the model), or an instance's `ENABLED` of one
(`PropAtom`, `propAtomOk?`, `propAtom_holds`), each with the
values a quantifier binds in it, as `\A i \in S : WF_v(A(i))` binds `i`
(`valsOk?`, `semIn`; `FairEach`), no behavior of
the specification satisfies that formula, its atoms meaning what
`atomIn` has them mean in the model. `WF_v(A)` and `SF_v(A)` are so read as TLAPS reads them
(`enabled_iff`).

Where an instance's marked `ENABLED` is inside an atom, under `~`, `<=>`, `/\`, `\/` or `=>`, under a bounded `\A` or `\E`
over an enumerated set, or named by a definition
(`I!E`, `E == I!E`: `nameMark` follows a chain of names to it), `atomM` reads each part as `atomIn` does and
the marked one through the twin of its action (`markedAtom`): `PropAtomM`, `propAtomM_den` and `model_property_holds_modelM`,
`model_property_violated_modelM` say that of a property, and `InvM`, `invariantM_den` and `model_invariant_holdsM`,
`model_invariant_violatedM` of an invariant (`InstEnabled`, `InstEnabledAtom`, `InstEnabledAtomBad`, `InstEnabledQuant`).
Under a quantifier `atomM` has each member of the set read as the value `ofVal` names it, bound in the body
(`quantM_rep`); an invariant that is the name of a definition whose body is such a quantifier is read as that body
(`atomN`, `quantBody`). Where the set is not enumerated, the instance has a parameter or the atom is under an
operator's argument it is not proved (`InstEnabledQuantOpen`, `InstEnabledQuantParam`). `tsemOk?` and
the proof as written do not cover it, so such a line is "proved", not "(tsem)" or "as written".

`model_property_violated_model`: where `manyan-sem model` reports a property
violated, of such a module with no constraints, its counterexample is a
lasso of states that, in every such model, is a behavior of the
specification, its first state initial and each step one its actions
allow, that satisfies that formula: fair, and violating the property,
each atom meaning what it means in the model (`property_violated_model`;
`Ltl.sat_mono`: the formula, with no negation, is satisfied under any
reading of its atoms that agrees with `manyan-sem` wherever `manyan-sem` answers).

Not proved there yet:

- An atom of a temporal formula TLA⁺ leaves open is not yet read as each
  value it may have; nor is a counterexample of a specification with a
  constraint (a lasso through a state outside it), nor `ENABLED` over a
  universe, nor an instance's `ENABLED` under a quantifier or in an operator's argument.
- `ENABLED` in the next-state action of a module with a recursive operator (`recprimed/RecActionArg`): `Core.enabled`
  needs `Kinds.enab`, which `enabOf` sets only of a module with no recursive operator. A recursive operator's meaning
  (`OpMeans`'s recursive branch) is fixed at the depth of evaluation, which `EnvRep.raiseFcn` cannot move to the search's
  depth (`EnvRep.raise_unread` would, for one the action does not read).
- `[x \in S |-> e]` over a set kept unevaluated, which keeps its
  environment, but applied where it is written or under `DOMAIN`
  (`Core.appMap`, `SetE.domMap`, `e` mentioning no `$self`) (over `S1 \X ... \X Sn` of the fragment it is: `Core.fcnX`,
  `manyan-sem` answering `unknown` for a product too large to enumerate); an operator passed to an operator
  that itself takes one (its kinds `θ`, which `kindsOf` guesses from the
  bodies, must be first-order: a `LAMBDA` or a name with no operator
  parameter, `OpArgOk`); `UNION` of a set other than `{e : x \in S}` or
  `{S1, ..., Sn}`; a set operator applied where
  a value is but `\in`, `\subseteq`, `=` and `#` (`<<Nbrs(n)>>`), or passed
  as an operator; `=` of two sets kept unevaluated, which `manyan-sem` leaves
  open, as a value kept unevaluated stands for a set only as `\in` answers
  of it.

The open part of the semantics scoreboard's rows 15 (`f[x]`, `DOMAIN`), 16
(`[x \in S |-> e]`), 28 (`LET`) and 44 (higher-order operators), each a function
or set ref keeps unevaluated (`tests/ref`):

- A function whose body is a set or a function, named or applied in place
  (`Sub == [i \in Nat |-> SUBSET {i}]`, `[i \in Nat |-> [j \in Nat |-> i + j]]`).
  `Spec/LazyRep.lean` gives such a value a rep, `LRep M ι w K d v u` (a value written out,
  a set kept unevaluated, or a function kept unevaluated whose values are an `LRep` of depth
  `d - 1`), and its closure under `f[x]`, `DOMAIN`, `EXCEPT` (nested keys, a literal value)
  and `=`. `Spec/LazyWalk.lean`'s `lazyE?` reads an assumption of such values over `Nat` and `Int` (a function
  literal whose body is a literal function of the fragment's, a name `DefsLRep` has, `f[a]`,
  `EXCEPT`, `/\`, `\/`, `=>`, `=` and `#` of what is written out, and `=`/`#` of a function literal and
  itself, which ref answers whatever the literal is), a recursive function over `Nat` (`fact[n \in Nat] == IF n = 0 ...`, or by strong recursion,
  `fib[n \in Nat] == IF n < 2 THEN n ELSE fib[n - 1] + fib[n - 2]`: `f` applied only at `n - j`, `1 <= j <= c`, below
  `IF n < c`; `natRec_lrep`: the function `CHOOSE` picks is one over `Nat`, as `natRec_rep` has its values, `natRecK_fix`), and
  `model_assume_lazy` is `model_assume_holds` for it (`assumeReport`'s second branch, a plain `proved`, not `as
  written`: the module as written is not read). `model_invariant_lazy` is `model_invariant_holds` for an invariant
  `invL?` accepts (`lazyE?` of it, or of the body of a name for it), the same conclusion, differing only in that premise;
  `proofReport` falls back to it where `invOk?` fails, and prints `proved` through it only where `ref model` does not
  report the invariant violated (the theorem is the holds half: there is no `model_invariant_violated` twin of this one).
  Proved by it: `ExceptLazy` 4, 5 and 6, `FcnLazyOps` 6, `FragPartLazy` OutsideBody, `FragPartFcn` OutsideMember.
- A function whose body is a set expression (`Sub == [i \in Nat |-> SUBSET {i}]`), and a definition of a set expression:
  `Spec/LazyFcn.lean`. `defsLRep_of_checkF` gives such a definition an `LRep`: a function of sets at depth `2` (its value at each
  argument a set written out or kept unevaluated, `LRep.of_setRep`, from `ev_both`'s `SetRep` of a `SetE` body), a set at
  depth `1`; `setFcn_shape` says the function is one kept unevaluated. `LRep.eq_any` is `=` of any two values of ref's, each
  written out, a set kept unevaluated or a function kept unevaluated (`eq_setRep`, `LRep.eq_lazy_ground`, `equal_lazyFcn`, and
  that ref leaves a set and a function kept unevaluated open, `equal_lazySet_lazyFcn`). `topF?` is what the second walk reads
  where a verdict is asked: `a = b` and `a # b` of operands `lazyE?` reads at depth `1` or set expressions, or of a name of a
  function of sets and a function `[x \in S |-> e]` of set expressions (`PartValRep.eq`); `a \in DOMAIN f` and `a \notin DOMAIN f`
  of an expression `a` of the fragment and a function `lazyE?` reads (`domain_setRep`, `inTop_rep`). `lazyE?`'s `EXCEPT` takes as a value too a `plain` expression
  that does not name `@` (names, literals and `plainOps` of them, as `{n, n + 1}`, and `{x \in {1, 2} : x > 1}`, a filter of a set written out by a plain test: `isSetLit`, `setlit_ev`): ref evaluates it the same whatever `@` is bound to
  (`plain_ev`, `den_plain`), a set kept unevaluated or not, so `@` needs no `Rep` (`ExceptSet`). So does `[f EXCEPT ![k] = e]` of a tuple, a record or a function of set expressions (`PartE.except`, `update_partRep`), read at a key as `SetE.exceptApp` (`ExceptPart`). A value that is `@` itself (`[f EXCEPT ![k] = @]`) is the old component again: `update_partRep` and `LRep.update` carry what stands for it to what stands for the new one, so it needs no `Rep` either (`PartE.exceptAt`, `SetE.exceptAtApp`, `isAt`; `AtOld` of `ExceptPart` and `ExceptSet`). `model_assume_lazyF` and `model_invariant_lazyF` are the twins of `model_assume_lazy` and
  `model_invariant_lazy` for it (`assumeReport` and `proofReport`'s invariant branch fall back to them after `lazyE?` and
  `invL?`); `model_invariant_violated_lazyF` is the violated half, so an invariant `topF?` reads that `ref model` reports violated
  prints `proved` with both theorems, as `invOk?` ones do. Proved now: `FragFcnLazy` OutsideApp, OutsideDom, OutsideExcept and
  OutsideCompared.
  `<<e1, ..., en>>[a]` and `[a1 |-> e1, ..., an |-> en].a` of elements that are functions kept unevaluated (`tupleAt?`,
  `recordAt?`, `lazyE_tuple_rep`, `lazyE_record_rep`, `tuple_krep`, `record_krep`; `FragTupleApp` and `FragRecApp` Outside) are read, and so
  is `LET x == b IN body` of a `b` at depth `1` or `2` (`lazyE_rep` is stated over any environment; `EnvRep.hide` binds `x`,
  a name of `R`, without a claim of its value; `FragLetFcn` Nested). Open: a definition of the module of depth `2` (`F[n][1]`
  with `F == [i \in Nat |-> [j \in Nat |-> i + j]]`), and a `LET` operator with parameters; an `EXCEPT` value that mentions `@` in more than the value `@` itself, over a function kept unevaluated (the `@` is bound
  to a value that is no `Rep`); a function over a set other than `Nat` and `Int`; `\in` of a set kept unevaluated that is a
  definition's or `f[a]`'s (only `\in DOMAIN f`). `=` of a function kept unevaluated and a value written out, as a tuple
  (`FragPartLazy` OutsideApart), is read since `operand?` takes depth `2` too (`LRep.eq_any` does not care of the depth). The
  same-expression `=` is read of a function literal, a tuple, a record or a name (`selfEq`: ref answers `e = e` of any expression written
  alike, so `FragPart` OutsideMember, `<<[i \in Nat |-> i]>> = <<[i \in Nat |-> i]>>`, is proved; `Same(f) == f = f` called on `Id`, `FcnLazyCall`); `[x \in S |-> e][a]` of an `S` and
  an `a` of the fragment and an `e` that `lazyB?` reads at depth `d` (`fcnAt?`, `lazyE_fcnat_rep`: ref writes the function out over
  the set `S`, each value a function kept unevaluated or not; `FragMapApp` Outside, `[k \in 1 .. 3 |-> [i \in Nat |-> i]][n][2] = 2`); `=` and `#` of two
  expressions `lazyE?` reads at depth `1` or `2`, as in the body of `Same(f, g) == f = g`, and `~` of one it reads written out (`FcnLazyEq`), are read too; `FragPart` OutsideMember
  (`<<[i \in Nat |-> i]>> = <<[i \in Nat |-> i]>>`) is read as two tuples (`KRep.eq`). A record or a tuple the module defines of such
  elements (`R == [f |-> Id, g |-> Sq]`, `T == <<Id, Sq>>`; `lazyDefsK`, which `lazyE?` finds at `1000 + k` in `Ls` for elements of
  depth `k`, `defsKRep_of_check`, `KRep`) is applied (`R.f[3]`, `T[2]`, `DOMAIN R.f`, `lazyE_keyed_rep`) and compared with a record
  or a tuple (`kOp?`, `KRep.eq`), `FcnLazyRcd`; and `[R EXCEPT !.f = e]` of one, for a key and a value `e` of the fragment, which does not
  mention `@` (`keyedF?`, `KRep.update`): ref binds `@` to the old element, a function kept unevaluated, which is no `Rep`, so `EnvRep.hideVal`
  binds it, a name of `R`, without a claim of its value (`FcnLazyRcd` assumption 4).
  A set literal `{e1, ..., en}` of at least one element, whatever the elements are, and `UNION` of a set literal of such sets and `{}`, with one such set at least
  (`hasE?`), is read against `{}` by `=` and `#`: ref writes the value out with an element, and every model has a member of what it
  means (`hasE_rep`: `{e1, ...}` holds `den e1`, and `UNION` of such sets and `{}` holds a member of one of the sets), and ref finds a set with an
  element and `{}` apart (`eq_set_empty`) as every model does. That proves `FragUnion` Outside, `UNION {{[i \in Nat |-> i]}} # {}`, and
  `{} # UNION {{[i \in Nat |-> i]}}`, `(UNION {{[i \in Nat |-> i]}} = {}) = FALSE`, `UNION {{Nat, {n}}} # {}` and `UNION {{}, {[i \in Nat |-> i]}} # {}`. No `LRep` stands for
  such a set, so `=` of it and a set other than `{}` is not read (ref leaves `{F, G}` of two functions kept unevaluated `unknown` as it is).
  Open: a record that holds a record. The violated half
  of an invariant `invL?` (not `topF?`) reads has no twin: such a violation still prints `not proved: its violation ... is not covered`.
- An operator passed to an operator that takes one, `LET F(Op(_)) == Op({{1},{2}}) IN F(SUBSET)`
  (E:59): `Kinds` is by name, so `Op` is a set for `F` and not for another caller.
- One guess of kinds `θ` for the module (`kindsAt`): `kindsOf` of the definitions its claims (assumptions,
  `INIT`, `NEXT`, `SPECIFICATION`, `INVARIANT`, `PROPERTY`, constraints) reach, through definitions, `LET`
  operators and parameters, and the mangled names of `LOCAL`, `INSTANCE` and recursive operators. A `LET`
  of an unreached definition no longer decides the kinds of a reached one (`KindsScopeOrder`). Two claims
  that reach `LET`s of one name needing different kinds still share one guess, the first's, but a
  module configured by `INIT` and `NEXT` is also tried with each `LET` its own name (`Module.uniq`,
  `Expr.uniq` in `Manyanlib/Ref/Spec/Uniq.lean`: `den_uniq` says that keeps what an expression means): where
  that module is of the fragment, `ref model` is run on it, and `model_invariant_holds_uniq` and
  `model_invariant_violated_uniq` (`Manyanlib/Ref/Spec/UniqModule.lean`) say of the module as written what
  `model_invariant_holds` and `_violated` say of the renamed one, by `den_uniq` and `sem_uniq`; `KindsScopeSame`,
  `KindsScopeReach` and `KindsScopeClaims B` are `proved`, not `proved as written`. Not carried back: nothing
  says `ev` on the renamed module is `ev` on the module as written, so the verdict the theorems are about is the
  renamed module's, and so are the constants' values (`w'`); neither is checked against the module as written. It
  is for an invariant, not yet an assumption, deadlock or property, nor a `SPECIFICATION` (whose formulas
  `toLtl` reads off the bodies); both modules must have no definition mention one after it (`laterOk?`).

`manyan-sem proof M.tla M.cfg` says which of `manyan-sem model`'s verdicts (with no
universe) these theorems cover, one line for each assumption, which it
checks first (`model_assume_holds`, `assumeReport`), for each invariant,
for deadlock and for each property: `proved`, `not proved`, or `proved
where it holds` (a property of a specification with constraints); `proved
as written` is of the module as written, `modSem`'s (below), not only of
its flattening. Where the module is not of the fragment and `manyan-sem model` answers `unknown`
or `undefined`, the proof prints that answer alone: a theorem says a verdict is right, and there is none. A property's line ends `(tsem)` where the theorems say it
of the property as `tden` reads it, the fairness as the model's formulas
(`model_property_holds_tsem`, `_violated_tsem`), and `(tsem, spec)` where
they say it of the specification as `tden` reads it too
(`model_property_holds_spec`, `_violated_spec`). Each line that says `proved` is made by `claim` of its
theorem, applied to the premises the report has checked
(`Manyanlib/Ref/Spec/Report.lean`): a line no theorem backs does not
compile. With
a trace, `manyan-sem proof M.tla M.cfg TRACE` says which lines of `manyan-sem trace`
they cover (`traceProofReport`): that it is a behavior, or the first
state that is not, its first state not initial or the step to it one
no model allows (`model_trace_behaves`, `model_trace_wrong`), and the
first state each invariant is false of, true at each before it
(`model_trace_invariant`), and of a lasso, whether its last state steps
back (`loop`, `not a lasso`: then each of its steps is one the
specification allows, `model_trace_lasso`) and whether its fairness and
each property hold of it (`model_trace_sat`, by `holdsOnLasso_sat`), its
atoms of `PropAtom`; where each state is of the module's variables, its
functions' arguments apart (`stateOk_of_check`), and `manyan-sem trace` decides
the line. It reads the trace as `manyan-sem trace` does (`traceOf`). It runs the
checkers on the order, sets and opaque definitions it guesses
(`fragmentOf?`, `fragmentOf?_sound`), on the module as TLC reads it: a
configuration's override of a built-in, `Nat <- NatOverride` or `Seq <-
LimitedSeq`, is the definition written in its place (`overrides`). Where
the module is not of the fragment, it names the first part that is not
(`fragmentWhy`): in the initial predicate or the next-state action, the
least expression the checkers refuse, followed into the definitions it
calls (`coreWhy`); of an invariant not proved, the same (`atomWhy`). `make test-sem` pins its answer for each model of
`tests/ref` (`proofs.out`) and each trace (`trace-proofs.out`).

`manyan-sem` evaluates the initial predicate as enumeration does, the state as
the next from none (`Ltl.holdsInit`); the claims above read it, as TLA⁺
does, of the state alone, as the invariants are (`stRep_init`: primed,
`manyan-sem` reads nothing primed, so its state stands for the moment either
way).

## A module's own theorems (`manyan-sem prove`)

Experimental: what it reads, the Lean it writes and the names in it may
change in any release.

`manyan-sem prove M.tla` reads `M`'s `THEOREM`s and their proofs
(`<n>x.` steps, `BY`, `DEF`, `OBVIOUS`, `OMITTED`, `USE`, `HIDE`, `QED`;
`ASSUME`/`PROVE`, `SUFFICES`, `CASE`, `PICK`, `TAKE`, `HAVE`, `WITNESS`,
`DEFINE`, of several definitions and of functions (`f[x \in S] == e`) too;
a step that does not parse is left open)
and writes a Lean file with one goal for each step, in every model of
TLAPS's axioms and for any values of the constants its `ASSUME`s hold
of. A `USE` or `HIDE` of the module's gives or takes back facts and
definitions of the theorems after it. A `BY` fact of a positional name
(`<1>1!2`, `A!:`) cites the whole step or name; one that is an expression
is not cited. A `BY` or `USE` of an earlier theorem of the module by its
name cites it, if that theorem is assembled of its steps; so does one of a
theorem of a module it extends, which the file then proves again, as its own
(where its proof is written: `OMITTED` leaves nothing to prove;
`tests/prove/EuclidEx`, of `GCD`'s `GCD1`-`GCD3`). Such a fact, and
that of a step of no label (`<1>`), is tried after the step as it is (a step proved without it
rests on neither): first as it stands, no operator unfolded in it, and last, within Lean's default
heartbeats (`tla_capped`), where one that needs a cited theorem's also unfolds what
that proof unfolds, `DEF` or not. A step's goal is of the module's definitions in order (`Valid`, of
`S`); the theorem is then proved of `modSem`, the module as written
(`<Thm>_holds`, by `sem_eq`). A temporal claim is stated only in the
forms below (INV1, leads-to, refinement); other temporal steps are left open,
said so in a comment.
The file also proves the theorem from its steps (`<Thm>_steps`, then
`<Thm>_holds`). A temporal `<Thm>_holds` is of `Ltl.Sat`, as the checker's
verdicts in a model read a temporal formula (`property_holds_model`):
the formula is as `toLtl` writes it (`ltlBox`, `ltlLeadsTo`, `ltlWF`,
`ltlSF`), each atom what `modSem` gives its expression of the step
(`stepI`). The prover's own `WF`, `SF` and `LeadsTo` are those formulas
(`wf_sat`, `sf_sat`, `leadsTo_sat`). That `toLtl` writes them is
proved (`Spec/ToLtl.lean`): of `[]x`, `p ~> q`, `WF_v(a)` and
`SF_v(a)`, `p`, `q` and `x` not temporal, what it writes holds of the
behaviors the prover's formula holds of, and of its negation where it
does not (`Writes`; `writes_box`, `writes_leadsTo`, `writes_wf`,
`writes_sf`, composed by `writes_and`, `writes_imp` and `writes_name`,
so that a theorem proved of every behavior is one `toLtl`'s formula
holds of, `sat_of_writes`). That is of any checker context whose
folding of each atom of constant level agrees with the reading
(`Reads`; an atom not folded need only be read as its expression is,
as `den` and, unmarked, `atomIn` read it: `writes_wf_den`,
`atomIn_reads`; `WF`'s and `SF`'s atoms are never folded,
`constBool_action`).

The generated file applies it to a leads-to theorem of a plain module
with no constants, `S => (P ~> Q)`, `S` an `Init`, `[][N]_v` and `WF`s
and `SF`s: `<Thm>_spec` says `toLtl`, of the theorem, in the checker's
context of the module's definitions (`toLtlWorld`: its constants given any
values, evaluating any depth, whatever states and `ENABLED` it has found),
writes a formula, and every behavior satisfies it, its atoms read as the
checker's `atomIn` has them, the constants of the same values as the
context's (`constScope`, as `specSys` reads them). The world's facts are proved there, none assumed (but `h_v_s`, below, of a
`<Thm>_spec` over a set): which
definitions are temporal (`temporals`, `temporal_calm`, `temporal_hot`,
since the kernel cannot compute `temporal`), that no atom is folded (none
is of constant level, `constBool_none`), and each name's definition. Where one of these would not
hold (a `Q` that is `TRUE`, say), no `<Thm>_spec` is written. Of `\A x \in s : P ~> Q`, and of `\A x \in s : WF_v(a)` or `SF_v(a)` in
`S`, `s` a constant: `toLtl` writes a conjunction of the values `vs` it
computes for `s`, so `<Thm>_spec` is of any `vs` with `s`'s value
`.set vs`, under the premise `h_v_s` that ref's `ev` of `s` gives `.set vs`
(for a constant, `vs` in canonical order, at any depth above 0; for a range
of at most 100000 numbers, at a depth of 3 or more; a longer one is
`unknown`, so the premise holds at none), and the
model's `s` is the set of their images. A name `s == a..b`, `a` and `b`
numbers or constants, is read too: of any integers, `vs` the numbers from
`a` to `b`. So is any other set the module defines by name (a `\cup`, a
`\X`, a `SUBSET`, a comprehension): `vs` any values, under `h_v_s` and,
of the module without its temporal definitions, which ref's checks do not
read, `h_ok` (`modOk?` finds it of the fragment) and `h_ev_s` (ref's `ev`
of `s` there, at the primed state of nothing, gives `.set vs`); and under
`hι`, that the model tells model values apart (`M.Fresh`), as every
verdict theorem of ref assumes (`den_set_of_ev`, `Spec/ToLtlSet.lean`).
A set written in place (`\A x \in S \cup T`, `\A x \in 1..N`) is read the
same way, its premises named after the theorem (`h_v_LiveAt1`) with one
more, `h_set_LiveAt1`: ref's `setE?` finds it a set expression of the
fragment. Only these theorems assume `h_ok`, `h_ev_s` and `hι`; `h_ok` also checks
that each constant's value is canonical and apart. Their premises hold at
a greater depth than a constant's (3 to 6 for those of `FairSet`). Such a
theorem is written only where the generator finds values that meet the
premises (each constant tried as `{1, 2}` and as `2`): none of a set ref
never gives as a finite set (`Nat`, one of the state: `NoWitness`), and
none where only other values would. A refinement
`S => AInit /\ [][AN]_w`, written out or by `INSTANCE`, gets the same
`<Thm>_spec`: the formula has the flattened module's definitions, whose
atoms are proved to read as the substituted expressions the steps prove. And, for
an INV1 theorem, `<Thm>_toLtl`, the same of its `toLtl` formula, and, of
the specification's behaviors (`<Thm>_spec`): `P`
holds at each state of each behavior of `specSys`, the system the
checker's verdicts are proved of, where the model has `Init` as an atom
of the first state and `[Next]_v` as an action of each step.
Each step is tried at once. A step whose `BY` cites the three premises
of INV1 (`Init => I`, `I /\ [Next]_v => I'`, `I => P`; the third not
needed where `P` is `I`) is proved by `inv1`, also where `I` applies operators that take parameters,
none applying itself (`tests/prove/InvOp`; where `I` is not known to be a state predicate it is left open
and no `<Thm>_spec` is written). A subscript may be another name of the same one (`vars == x`, a step's `[Next]_vars`
for the property's `[Next]_x`; `tests/prove/InvVars`). A `QED` that cites an earlier `Spec => []J` is proved too: of
`J /\ I /\ [Next]_v => I'` for `[]I`, of `J /\ [Next]_v => [A]_w` for `[][A]_w` (`tests/prove/InvCite`).
A step `BY PTL` that reads `[]P` of a hypothesis as `P` stays open where its claim names the temporal formula
(`Spec => Inv`): that is read of one moment, where `[]` is `default`, which the axioms do not fix
(`tests/prove/PtlBox`). Any other step is tried with `tla`, which unfolds the definitions,
turns the model's sets and functions into Lean's propositions
(`Spec/Tla.lean`) and calls `grind` on each conjunct of the goal, with a budget of 2000000
thousand heartbeats (ten times Lean's default); a step that runs out stays open.
`set_option tla.wallSecs N` also caps a step at N seconds (default 0: no cap), for a `grind` that loops without counting
heartbeats; a capped step fails like any alternative, so the cap can lose a proof, never gain one. With it on, which steps
close depends on the machine's speed: make no golden and no `tests/prove` result with it on. Of sequences, `grind` has what `Seq(S)`, `Len`, `Head`, `Tail`,
`Append` and `\o` give (`Spec/TlaSeq.lean`; `tests/prove/SeqFacts`). Where `grind` fails,
integers of `Int`, `Nat` and `a..b` are taken as Lean's, with `+`, `-`,
`*`, `\div` and `%` (by a literal divisor), the orders and `IF`, and
closed by `omega` (`Spec/TlaArith.lean`; `tests/prove/Range`, `Parity`). Last, each `IF a = b` is Lean's
`if`, so a `CASE` on the condition picks a branch (`tests/prove/IfStep`). A step it cannot prove is left
`sorry`, so Lean names it ("declaration uses `sorry`"), and the theorem
rests on `sorryAx`. So is any theorem of the file whose proof fails, by an
error, its heartbeats or its recursion depth (`Spec/OpenOnError.lean`): the
file builds (`tests/prove/OpenOnError`). As in TLAPS, a step unfolds only the definitions
its `DEF` names, or a `USE DEF` before it does and no `HIDE DEF` since
(an operator by its symbol, `DEF **`; `tests/prove/OpSym`; but see a cited theorem, above);
the others are opaque, and INV1's `QED` needs `DEF` of the names its
claim unfolds (`Spec`). An opaque operator that reads its arguments only where it is applied (its body
no `'`, `ENABLED`, `UNCHANGED`, `[A]_v` or temporal operator, applying only such operators:
`pw?`, `Spec/Pointwise.lean`, run in the file by `kdecide`) means the same of arguments that mean the same
at a moment (`plainMeaning_pointwise`, the file's `agree_X`). So `tla` takes `X(x, y)`, `x` and `y`
variables, as `X` of their values there (`norm_X`), and, where the body reads no variable
(`GCD` of `Divides`), a function of those values at any moment (`val_X`): `GCD(x, y) = GCD(M, N)`
of `x = M` and `y = N`, and a cited `GCD3` of `GCD(m, n)`, meet (`tests/prove/EuclidEx`;
`EuclidExBad`, whose false step stays open). A conditional holds where its branch does
(`holds_cond`), and where the rest fails the integers and the operators' values are tried together
(`tla_arith_grind`). `tests/prove/check.sh` (in `make test-sem`)
checks that each module there is proved as its `\* open:` line says:
`Mutex` and `TwoPhase` (two-phase commit, its messages records), all of
it, for any number of processes; `MutexWrong`, a false step, and
`MutexType`, a `Next` that breaks `TypeOK`, each with that step open;
`MutexHide`, the steps a hidden or missing `DEF` leaves open.
A leads-to theorem `Spec => (P ~> Q)`, `Spec` being
`Init /\ [][N]_v /\ WF_v(A)`, is stated of the behaviors of `[N]_v`'s
steps where `WF_v(A)` holds (§8.4's `[]<>~ENABLED <<A>>_v \/
[]<><<A>>_v`), and proved by WF1 (`Spec/Liveness.lean`, `wf1_rule`) of
the cited steps that are its three premises. `tla` proves an
`ENABLED <<A>>_v` step by the state `A`'s equations `x' = e` give
(`tla_witness`). `Grant` is proved so; `GrantUnfair`, `Release` the fair
action, leaves `<1>3` and the `QED` open (TLC finds `Live` violated).
A liveness claim is `S => (P ~> Q)`, `S` an `Init` or none, `[][N]_v` and
any `WF_v(A)` and `SF_v(A)` (`SF` as §8.4 has it: `[]<>ENABLED <<A>>_v`
gives `[]<><<A>>_v`). Its step is proved of the cited ones by:
- implication, of `P => Q`;
- WF1 of a weakly fair `A`, or SF1 of a strongly fair one
  (`progress_rule`); SF1's third premise is `P => ENABLED <<A>>_v` or
  `S => (P ~> ENABLED <<A>>_v)` (`fair_sf`), or a step
  `[]P /\ [][N]_v /\ F => <>ENABLED <<A>>_v` (`fair_sf_from`), `[][N]_v`
  and the fairness conditions `F`, each one the goal's, optional. Such a
  step, `S => <>Q` with no `Init` in `S`, is proved of a cited `P => Q`, or
  of a cited `S' => (P ~> R)` that assumes no more, with `R = Q`, `R => Q`
  or `P /\ R => Q`. `SfEv` is proved so; `SfEvBad`, whose `Spec` lacks the
  fairness `<1>3` assumes, leaves its `QED` open (TLC finds it violated);
- transitivity, of `S => (P ~> R)` and `S => (R ~> Q)`;
- disjunction, of `S => (P1 ~> Q)` and `S => (P2 ~> Q)` for
  `P1 \/ P2`.

A cited leads-to step may assume less than the goal: each of its
`Init`, `[][N]_v` and fairness conditions one of the goal's. `Chain` (a
cycle, `A0` weakly and `A1` strongly fair) uses each rule. `ChainWeak`,
with no fairness on `A1`, leaves only the SF1 step open (TLC finds the
property violated). `ChainSplit` proves its steps under the fairness each
uses; `ChainSplitBad`, whose `Spec` has none on `A1`, cannot cite the
steps that assume it (TLC: violated).
A claim `S => \A x \in s : P ~> Q` (or `S => (P ~> Q)` under
`ASSUME NEW x \in s`), and a fairness condition `\A x \in s : WF_v(A)`
or `SF_v(A)`, are stated of each value `u` in `s`: `P`, `Q`, `A` and `v`
read with `x` bound to `u` before the module's definitions (`S M c`), as
`toLtl` reads them for each element of `s`. Such a step is proved by WF1
or SF1 of a fairness condition of the same `x \in s`, its premises steps
`ASSUME NEW x \in s PROVE ...` (`wf1_all`, `sf1_all`), or by
transitivity of such steps. `FairAll` is proved so; `FairAllBad`, its
fairness of a `Noop`, leaves its `QED` open (TLC finds it violated).
A fairness condition `\A y \in s : WF_v(A)` (or `SF_v(A)`) is also that
of one `t` in `s`, `A` with `t` written for `y` (`den_elem`): `t` the
claim's own `\A t \in s`, by another name, or a constant a cited step
`t \in s` puts in `s`. `t` is a name, neither bound nor free in `A`; a
state variable is none of those. `t` may also be a literal (`A(1)`), where
`A` is `o(..)`, an operator applied, each argument `y` or without it
(`den_lit`). `FairOne` is proved so; `FairOneBad`, whose fairness is of
another set or action, leaves each `QED` open.
A refinement `Spec => ASpec`, `Spec` being `Init /\ [][N]_v` and `ASpec`
`AInit /\ [][AN]_w` (the abstract specification written in definitions of
the concrete variables), is proved by `refine_rule` of the cited
`Init => AInit`, `Init => Inv`, `Inv /\ [N]_v => Inv'` and
`Inv /\ [N]_v => [AN]_w`: `MutexLock` refines a lock so, and
`MutexLockBad` leaves the step simulation open (TLC finds `LSpec`
violated). The constants and assumptions of a module are those of the
modules it extends too.

A module two others extend, as `TLAPS` often is, has its definitions once
in a plain module's file, as SANY loads it once; `sem_eq` is then by
`modSem_once` (`Spec/Diamond.lean`; `tests/prove/Diamond`). Its side condition
(`once?`) is proved a module and a definition at a time, each in a theorem
of its own, with one theorem checked at a time: one `decide +kernel` over
every definition took 7 to 12 GB on the largest modules.

A module with instances is read as `ref` flattens it, without the static
checks, which reject a module and change no definition
(`flattenParts_unchecked`), so that the kernel computes it; `sem_eq`
gives the module as written that meaning by `flatOk?` (`modSem_flatOk`),
of each expression that names none of the names the flattening makes.
Where the instantiated module's twin (`twinOf`) is not the module, the
instance is read as written only where the twin defines each name as the
module does but for writing `WF_v(A)` as `[](...)`, which `den` reads as `default`,
as it does `WF_` (`twinReads?`, `FlatOf.plainTw`): `tests/ref/InstEn`.
`DEF I!D` unfolds an instance's definition, as in TLAPS, and what it
substitutes for a constant or variable is always unfolded: it is no
definition. `MutexLockI` refines `Lock` through
`L == INSTANCE Lock WITH locked <- (owner # 0)`, `Spec => L!Spec`, and
`MutexLockIBad` (`locked <- (owner = 0)`) leaves `Init => L!Init` open
(TLC: `Init` violated).
`ASSUME h1, ..., hn PROVE g` is the claim it makes: `NEW x \in S` is
`\A x \in S :`, `NEW x` (or `NEW CONSTANT x`) `\A x :`, each other
assumption an implication (`closeE`, `Assume`). The steps of its proof
are of that context, as are those after a `SUFFICES ASSUME ... PROVE e`
(or `SUFFICES e`), which claims `e => G` of the goal `G`: its steps and
QED prove `e`, and `G` is of the two by modus ponens. `CASE p` claims the
goal, `p` assumed. `PICK x \in S : p` claims `\E x \in S : p`, the
steps after it of such an `x`; the goal, which does not mention `x`, is
of the two (`closeE_pick`); so of several, `PICK x \in S, y \in T : p`
and `PICK x, y : p`, though not of a tuple. `TAKE x \in S`, of a goal `\A x \in S : g`, makes `g` the goal of the
steps after it, of such an `x`; `HAVE e`, of `e' => g`, claims `e` of
`e'`, and makes `g` the goal of the steps after it, of `e'`. `WITNESS d`, of a
goal `\E x \in S : p` (or `\E x : p`; `WITNESS d \in S` too, `S` the
goal's), claims `d \in S`; the steps after it prove `p` of each
`x \in {d}`, and the goal follows (`closeE_witness`). `ASSUME NEW
VARIABLE x` assumes nothing: a claim is of every state, so of any values
of a name the module does not define. `NEW STATE`, `ACTION` and
`TEMPORAL` are not read. A state function read as a variable would be
wrong under `ENABLED`, which gives a variable any next value
(`ENABLED (P' # P)`). `STATE` and `ACTION` could be read soundly, as an
arbitrary meaning of one or two states put in the scope, but every goal
and lemma generated is stated in the module's own scope, and no spec or
proof we have needs them. `TEMPORAL`, a formula of behaviors, a meaning in
a scope cannot be. A step's definition (`DEFINE x(ps) == d`, or
without `DEFINE`) is written out in the steps after it. A step that cites `e => claim` and `e` of one context
is proved by `mp` (`closeE_mp`), `e => e` by `self_imp`
(`closeE_imp_self`): `Suffices`. One with a `NEW` of another kind is not
read (a step left open, a theorem skipped).
An operator constant `CONSTANT F(_)` is any operator of values: the
goals are of each (`Consts`, `constsScope_state`), `OpConst`.
Not yet: operator constants of a module with instances (refused), and a
theorem of the specification of a module with them, `NEW STATE`,
`ACTION` and `TEMPORAL`, the fairness of an element that is neither a name
nor a literal (`A(<<1, 2>>)`), and `<Thm>_spec` of a leads-to under `\A x \in s`, or with fairness under it,
for `s` a set ref's soundness does not read, or of a module with operator
constants. A theorem with a `\A` over a temporal formula, of a set that
reaches a variable, is not read at all: TLA⁺ takes the set in the first
state.

Where flattening a module with instances would list a definition twice (one
two modules extend, as `TLAPS`), the file reads it, and each module it
instantiates, with what it extends written in place of its `EXTENDS`
(`inline`, `Spec/Inline.lean`; `modSem_inline` gives that this means the same
where `inlines?` holds: what is extended is plain, no definition of it names
one of a module it does not extend, and nothing is `LOCAL`;
`tests/prove/Inline`). `sem` stays of the module as written.

A module whose first `EXTENDS` has instances (`X_proof` over `X`) is read
with `X` written in its place (`splice`, `Spec/Splice.lean`; `modSem_splice`,
where `splices?` holds: what `X` extends and instantiates is plain, neither
module has anything `LOCAL`, `X`'s instances are named, and `X` mentions no
name the module's other `EXTENDS` export; `tests/prove/Splice`). When the
spliced module then reaches a plain module twice, `inline` is applied to it
as well (`tests/prove/SpliceInline`). Not yet: an `X` with instances that is
extended after another module.

A module of theorems, as `SequenceTheorems`, may `LOCAL INSTANCE` one for
their proofs, which no definition or statement of its own uses. Where that
alone keeps the module from being plain, the file reads it without the
instance (`prune`, `Spec/Prune.lean`; `modSem_prune` gives that this means
the same where `prunes?` holds; `tests/prove/Pruned`), after the static
checks of it as written (`tests/prove/PrunedClash`).

Not yet, so of TLAPS-Bench's twelve modules that would list a definition twice
`Consensus/Voting`, `Quicksort`, `SchedulingAllocator_proof`, `bcastByz`,
`SumSequence`, `OpenAddressing_proof` and `tcp_proof` are read without one:
one where `X` also lists a definition twice (`PaxosCommit_proof`); one with
instances of its own beside (`BlockingQueueFair_proofs`); and an instance of a
module with `ENABLED` whose variables it substitutes (`EWD998_proof`,
`BlockingQueueFair`). Their files do not build (`D_nodup` or `flat_ok` is
false); those of the last kind are not measured since such a module is
twinned first.

A `<Thm>_spec` over a constant set assumes (`h_v_s`) that ref gives it back
in the order of `vs`, as it does where `vs` is canonical: not yet proved of
every value `mkWorld` makes (nor that each is apart, which `h_ok` asks), so
each user of the theorem checks it.

## Checked, not proved

What the proofs rest on but do not cover, each checked another way:

- The configuration's rewrites of the module (`checked`,
  `Manyanlib/Check.lean`): an override of a built-in written in its place
  (`Spec.Model.overrides`), an operator given by rows made a definition
  (`Spec.Model.rowsAsDefs`; the rows of an operator the configuration also
  substitutes, `F <- G`, are dropped, as in TLC, and `G` is its meaning), and a
  substitution of a constant or of an operator of the language made a
  definition or a constant's value (`Manyanlib.substsAsDefs`). Every theorem is of the rewritten module, and
  `manyan-sem model` and `proof` both read it, so an error in a rewrite would
  change both alike. `tests/ref` and `tests/spec` pin them against TLC.
- The parser (`Manyanlib/Ref/Parse.lean`) is `partial`: each expression it reads
  is written back and read again (`manyan-sem print`, above).
- Tarjan's algorithm, a loop, is not proved to find each fair cycle;
  where it finds none, `checkNone` checks a certificate of that.
- A set kept unevaluated is decided only where one depth decides it:
  `make fuzz-sem` compares each random expression with its twins.
- That each behavior of a specification is a run `manyan-sem model` searches,
  beyond the fragment (`behavior_run` proves it within).
  Enumeration is proved complete (`Model.initStates_iff`,
  `Model.steps_iff`), but outside the fragment `Model.check_holds_spec`
  takes the run to be one the search found. `tests/ref_model_spec.py`
  compares the distinct states and the depth with TLC's.
- The counts `manyan-sem model` prints, `states`, `init` and `depth`, are
  TLC's: states distinct as values (`Model.states_exact`), not proved of
  TLAPS's models, and `manyan-sem proof` says nothing of them. Two states
  distinct as values can be one in every model: `x = ""` and
  `x = <<>>`, as `"" = <<>>` there. `tests/ref_model_spec.py` compares
  them with TLC's.
- Reading modules: finding each module's file (`uses`, `Main.lean`) is
  `partial`. The theorems are of the module flattened into one
  (`flattenParts`, `Manyanlib/Ref/Check.lean`). What a module means as written,
  its `EXTENDS` and `INSTANCE`s too, and each name of a part of a
  definition, `D!1` or `D!lab` (Specifying Systems §17.3), as the
  definition of that part (`withParts`, `select`, `Manyanlib/Ref/Check.lean`,
  `Manyanlib/Ref/Parse.lean`: read as the parser is, not proved), is `modSem`
  (`Manyanlib/Ref/Spec/Instance.lean`: an instance substitutes meanings, so primes
  in it, and an `ENABLED` in an instantiated module's own definitions, are
  as Specifying Systems §17.8 has them (`twinOf`: each primed variable
  under it renamed apart), a `WF_v` or `SF_v` read as its definition so
  that its `ENABLED` is renamed so too. Not yet: an `ENABLED` in a module the
  instantiated one `EXTENDS` (`prove` refuses it), one reached through a
  nested instance's arguments (#898).
  `prove` replaces each instantiated module with its twin first
  (`modSem_twin`), and proves of the result where flattening then renames
  nothing. `manyan-sem model` marks `ENABLED` instead; `modSem` is proved
  to mean what its flattening means with each mark read as unmarked
  (`modSem_eq_unmarked`, `join_try` on `Try(q' = 2)`), and what `atomIn`
  reads of a marked `ENABLED` is that unmarked one, its parameters given
  values (`atomIn_eq_twin`). That the evaluator reads a mark so elsewhere,
  and any verdict theorem over a mark, are not proved (#916).
  Flattening is proved to keep that meaning for a module that, with
  each it extends, has no `LOCAL` definition and no `INSTANCE` but of
  a standard module (`LOCAL INSTANCE Naturals`, as Bags and
  SequencesExt have), whose operators are the prelude's
  (`flatten_extends`, `Manyanlib/Ref/Spec/Flatten.lean`), and the order the
  checker takes definitions in to keep it (`sem_reorder`,
  `Manyanlib/Ref/Spec/Order.lean`), with the parameters it names apart named back
  (`scopeOf_unapart`, `Manyanlib/Ref/Spec/Params.lean`); renaming, the step an instance takes, keeps
  an expression's meaning (`den_rename`, `Manyanlib/Ref/Spec/Rename.lean`). So
  is flattening a module that extends only such modules, or ones with
  `LOCAL` definitions, which flattening renames `N$x`: renamed apart,
  each other name means what it did (`hide_lookup`, `ext_lookupL`,
  `Manyanlib/Ref/Spec/Hide.lean`; `tests/ref/ExtLocal`), with instances among its definitions,
  `I == INSTANCE N WITH c <- e` or `INSTANCE N WITH c <- e`
  (`flatten_instances`,
  `Manyanlib/Ref/Spec/Instances.lean`), where each `N`, with each module it
  extends, is such a module, flattening marks no `ENABLED`, `WF_` or
  `SF_` of `N` (`N` has none, keeps each of its variables as `WF_v(A)`
  of `INSTANCE N` does, `tests/ref/InstEn`, or is a twin already,
  `modSem_twin`), no recursive definition, each
  `e` for a constant that takes arguments, `Op(_)`, is a `LAMBDA` of
  as many parameters, a name bound there or an operator of the prelude
  (`Cardinality`; flattening defines `I!$Op(#p0, ..)`, its arguments read as values,
  as `Op` reads them: `lambdaEntry_meaning`, `nameEntry_meaning`,
  `Manyanlib/Ref/Spec/OpConst.lean`; `tests/ref/OpSteps`), and a variable an instance without
  a name keeps (`v <- v`, written or not) is applied nowhere (a name
  nothing binds means its free reading, `den_agreeF`,
  `Manyanlib/Ref/Spec/Free.lean`), and a name the module defines before an
  instance without a name that gives it again, which flattening keeps
  in the instance's place, is used by none of the instance's own
  definitions or is written alike there, of names that mean the same
  at both (`scopeOf_drop`, `alike?_sound`; `tests/ref/InstEarlier`,
  `InstAlike`); in any order of the flattened definitions
  that defines each before it is used. `flatOk?`
  (`Manyanlib/Ref/Spec/FlatCheck.lean`) decides these premises at the scope a
  model gives, the configuration's constants and the prelude
  (`flatOk?_sound`). A substitution of the configuration, `N <- D`,
  is read as the constant `N` of `D`'s value where manyan-sem finds that
  value, of the fragment, the same in a state and a primed one
  (`substConsts?`, `worldVal?_sound`, `scopeOf_substConsts`,
  `Manyanlib/Ref/Spec/Consts.lean`; `tests/ref/SubstVal`), and so is an override
  of an operator of the language, `Nat <- NatOverride`, which manyan-sem reads
  as `NatOverride` written in `Nat`'s place: the module as written
  with the constant `Nat` of that value (`overConsts?`,
  `scopeOf_overConsts`, `Manyanlib/Ref/Spec/Override.lean`; `tests/ref/NatOver`).
  One where manyan-sem finds no value, `F <- G` of an operator or of a
  definition of a state, is the operator constant `F` that means `G`'s
  definition read in the module as written (`opSubsts?`, `scopeOf_ops`,
  `written_ops_in`, `Manyanlib/Ref/Spec/OpSubst.lean`; `tests/ref/SubstOpen`),
  where the module has no instances and neither `G` nor what it uses
  mentions such a constant. Where `N` is a definition of the module,
  `N <- D` or `N = e`, the module as written is read without that
  definition, its name such a constant (`asWritten`,
  `tests/ref/DefReplaced`, `tests/ref/DefValueInst`). A definition of an operator of the language or
  of a standard module, `-. a == a + 100`, `IsFiniteSet(S) == ...`, is checked as the operator
  `$user!-.` and each use of it that (`userOps`, `tests/ref/OpConst`). An override of an operator of the language
  with arguments, `Seq <- LimitedSeq`, is not yet. `manyan-sem proof` runs it, with or without a trace, on
  each assumption, invariant and next-state action and each expression
  of the model, and of each atom of a property and its
  fairness (`flatOk?_in`, with the values a quantifier binds above):
  where it holds, the line says `proved as written`, and its theorem
  is of the module as written (`writtenSem`; `written_invariant_holds`,
  `written_property_holds_model` and the others of
  `Manyanlib/Ref/Spec/Written.lean`); elsewhere its theorems are of the
  flattened module. An expression that names the definition flattening
  makes of an instance's substitution, `I!$v` (as `Q!Spec` of `Q ==
  INSTANCE N WITH v <- e` unfolds to), is read with `LET I!$v == e`
  around it, `e` the substitution's expression (`substLets`, `wrapLets`,
  `den_lets`; `tests/ref/RefineMap`), where `e` names no other such
  definition and the values a quantifier binds above bind none of what
  `e` mentions (`writtenAtomOk?`). An instance with parameters, `I(p) == INSTANCE N`,
  is proved as `N`'s definitions with `p` bound first: `ref` defines
  `I!D(#I0, .., q)`, each name of `N` applied to `#I0, ..` first
  (`curryRen`, `den_curry`, `Manyanlib/Ref/Spec/Curry.lean`), and `I!D(a, b)`
  means `D(b)` in `N` with `p` bound to `a` (`instance_step_params`,
  `InstOkP`, `Manyanlib/Ref/Spec/InstParams.lean`); an operator constant it
  substitutes by a `LAMBDA`, a definition's name or one of `p` is
  defined as without parameters, `p` first (`subOkP?`,
  `tests/ref/OpParams`, `tests/spec/tlc/test206`); an operator of `N`
  passed alone, `Apply(Twice, v)`, is `LAMBDA #q0 : I!Twice(#I0, .., #q0)`,
  which reads no argument past its own (`BareIn`, `QFresh`,
  `Manyanlib/Ref/Spec/Fit.lean`; `tests/ref/OpBare`). An instance of a module that
  itself instantiates is proved as that module is, for every value of
  its constants: where `nestOk?` holds of it, what it exports means
  what its flattening defines (`nestOk?_sound`, `FlatAt`,
  `Manyanlib/Ref/Spec/InstanceFlat.lean`), and the names its flattening adds,
  its own instances' substitutions, are named apart from what the
  outer module mentions (`hiddenOf`, `instNames`); flattening places
  each instance's definitions where it is written (`interleave`), so a
  substitution may name a definition before it (`tests/ref/OpNest`).
  Flattening other instances (an instance with parameters of a module
  that itself instantiates, of a module with `LOCAL` definitions,
  a substituted variable's `ENABLED` in a module the instantiated one
  extends) and a module that extends one
  with an instance of a module of its own are not yet proved to keep it:
  `tests/ref` and the specs of `tests/spec` check it, and mutants of it
  are caught.
- Reading the configuration and traces, TLC's text and ITF
  (`Manyanlib/Ref/Trace.lean`), is `partial`. `manyan-sem trace`'s theorems are of the
  states it read. `tests/ref/cases` checks it.
- Printing: what `manyan-sem` prints of a value (`Val.show`, `Val.itf`) is not
  proved to be that value. It is read back (`manyan-sem print`, `make
  fuzz-sem`).
- `undefined` and `unknown` are not theorems: no proof says that models
  of TLAPS's axioms give `<<>>[1]` different values, or that `manyan-sem`
  could not have decided an `unknown`.
- Outside the fragment, `manyan-sem proof` says `not proved`: functions over
  a domain left unevaluated (`[i \in Nat |-> i]`, a definition's set as
  a domain), operators given operators that take arguments,
  `SYMMETRY`, a counterexample lasso through a state outside a
  `CONSTRAINT`, `ENABLED` with a universe, an instance's `ENABLED` in
  an invariant, TLC's and the community modules' operators
  (`RandomElement`, `ToString`), and assumptions outside `Core`.
- Lean itself: its kernel checks the proofs, and its compiler makes
  the binary that runs. The theorems are of the definitions, not of the
  machine code.

## What it decides

- `undefined`: TLA⁺ does not say what the value is, so any value is
  right. This covers `<<>>[1]`, `Tail(<<>>)`, `CHOOSE x \in {} : TRUE`,
  `0 ^ 0`, `1 \div 0`, a set or function TLA⁺ leaves unspecified, and
  `1 = "a"`, though not a model value `= "a"`, which is `FALSE`, as TLC
  has it (`Fresh`). TLA⁺ does not say that values of different kinds differ: a
  string might be a set, so the reference that runs leaves it open,
  though the definition takes them apart, one answer TLA⁺ allows. So
  `"a" \in Nat` and `1 \in SUBSET {1}` are undefined too. A string is
  the sequence of its characters, which TLA⁺ leaves open: `DOMAIN "abc"`
  is `{1, 2, 3}`, `"ab" = <<1>>` is `FALSE`, `"abc"[1]` and
  `"ab" = <<1, 2>>` are undefined, and `Tail("abc")`, a string the
  reference does not take apart, is unknown. What
  TLA⁺ leaves open about members does not leave open sets of different
  sizes: `{1} = SUBSET {1, 2}` is `FALSE`, as the members of each set,
  with nothing kept unevaluated, differ from each other, and the sets
  have as many members as elements, a different number (`pigeon`,
  `Fits.functional`). `{1} = {{}}` is still undefined. Logic follows
  TLAPS, not the older text of *Specifying Systems*: `/\`, `\/`, `~`,
  `=>`, `<=>` and the quantifiers are Booleans whatever their operands
  are, and so are `=`, `#`, `\in`, `\notin` and `\subseteq`. A side
  that decides `/\`, `\/` or `=>` decides it, so `FALSE /\ <<>>[1]` is
  FALSE and `(c # -1) => SA[c]` TRUE where `c = -1`; and a member of a
  set enumerated that decides `\A` or `\E` decides it, whatever the
  body is at the others: `\E x \in {0, 1} : 1 \div x = 1` is TRUE, and
  so is `\E x \in {1, 2} : IF x = 1 THEN TRUE ELSE 1 \div 0`. Where the
  operands leave it open, as `TRUE /\ 42` or `<<>>[1] \in {1}`, it is a
  Boolean TLA⁺ leaves open, undefined.
- No answer in any useful time: a `LET` is evaluated again at each use, so
  32 nested ones, each using the last twice, take 2^32 evaluations
  (`tests/spec/liveness/counterexample_nested_let`, which `make test-sem`
  gives up on after 20 seconds).
- `unknown`: TLA⁺ says what the value is, but the reference cannot
  compute it. That covers a quantifier over `Nat`, or `CHOOSE` among
  several values, whose value only the choice function knows, and a set
  whose elements TLA⁺ leaves open whether they are equal: `{1, "a"}` is
  a set, of one element or two, so `{1, 2} \in {{1, 2}, 3}` is TRUE but
  the reference cannot list `{{1, 2}, 3}`. So is a value with a part TLA⁺
  leaves open, an element, a component or a function's value:
  `<<1 \div 0>>` is a sequence of length 1, and `[a |-> 1 \div 0, b |-> 2].b`
  is 2, but the reference cannot write the part; and a set some of whose
  members TLA⁺ leaves open, `{x \in {1, 2} : IF x = 1 THEN TRUE ELSE 1 \div 0}`,
  which has 1. So is what is made of a Boolean TLA⁺ leaves open, as
  `(TRUE /\ 42) \in BOOLEAN` and `(<<>>[1] \in {1}) \in BOOLEAN`, which
  may be known whichever Boolean it is, and `IF` or `CASE` on a condition
  TLA⁺ leaves open, whose value is one of the arms': `IF <<>>[1] THEN 1
  ELSE 2` is 1 or 2. In TLA⁺ every value is a set, if one whose
  elements it leaves open, so what a set operator makes of `3` is
  unknown: `1 \in (3 \cup {1})` is TRUE. So are states TLA⁺ leaves open: from
  `x = 0`, `x' = 1 \/ x' = <<>>[1]` goes to 1 and to a state TLA⁺ leaves
  open, and `x # 1` fails at the first whatever the second is. A trace
  state the reference cannot read is unknown too. So is a recursive
  function over an enumerated set some of whose values the reference
  cannot compute: `f[x \in S] == e` is `CHOOSE f : f = [x \in S |-> e]`,
  with values only where some function satisfies it, and the reference
  knows one does where it computes every value. So
  `LET f[x \in {1, 2}] == IF x = 1 THEN 7 ELSE 1 + f[2] IN f[1]` is
  unknown, where TLC says 7.
- `A \cdot B`, the composition of actions (§16.2.3): `manyan-sem` answers it, and TLC does not: TLC refuses it, and
  its `-Dtlc2.tool.impl.Tool.cdot=true` is incomplete. So there is no TLC check of it: `tests/ref/ActCdot`,
  `ActCdotOrder` and `law_cdot` are its reference. Where `A` leaves a variable with no value, or a state of its
  has a value kept unevaluated, it is `unknown`, as `ENABLED` is.
- Where the semantics is exact and TLC is stricter, the reference gives
  the semantics. `[f EXCEPT ![k] = e]` with `k` outside the domain is
  `f`, as `[x \in DOMAIN f |-> IF x = k ...]` is. `LET y == <<>>[1] IN 3`
  is 3, and `[{} -> Int]` is `{<<>>}`.
- TLC refuses an unbounded `\E`, `\A` and `CHOOSE`; `manyan-sem` answers
  the forms whose body opens with `x \in S` (`\E x : x \in S /\ p`,
  `\A x : x \in S => p`, `CHOOSE x : x \in S /\ p`: the quantifier over `S`) or
  with `x = e` or `e = x`, `x` not in `e` (`\E x : x = e /\ p` and
  `\A x : x = e => p` are `p` of `e`, `\E x : x = e` is `TRUE` and
  `CHOOSE x : x = e` is `e`: the one-point rules, §16.1), and proves them
  (`den_unbind`, `tests/ref/QuantPoint`). `CHOOSE x : x \in S /\ p` has a
  value where one member of `S` satisfies `p`; among several it is `unknown`,
  as `CHOOSE x \in S : p` is. Every other body stays `unknown`: `x \in S` as
  the only conjunct, a conjunction of more than two, `x \notin S`, and
  `\E x : x = x + 1 /\ p` (`tests/ref/QuantNear`).

A value Manyan prints that the reference says `differs` is a bug in
Manyan, even where TLC prints the same thing. On a verdict, the
semantics wins. Presentation, meaning how a value or error is printed,
stays TLC's.
