# Manyanlib roadmap

The goal is a machine-checked meaning of TLA⁺, and on top of it a model checker whose every verdict is a theorem. This page says what a green build establishes today, what it takes on trust, what the review of the proofs found, and what to build next, in order. The reviewed tree is lean-fast at `3242f09f8`, and #2156 (`sem-batch2-0102`, head `b32521875`) where it is named. Tables marked as generated come from `tests/ref_matrix.py`, which reads the built library.

## When the build is green

`lake build Manyanlib Manyanlib.Ref.Audit` and `make check-kernel` finish with no error. That establishes four things, each checked on this tree:

- Lean's kernel accepted all 14,852 theorems of the 26,098 declarations in `lean/Manyanlib`. Every one rests on `propext`, `Classical.choice` and `Quot.sound`, and none on `sorryAx` (the sweep in `lean/tools/Facts.lean`; #2156: 15,232 theorems, the same three axioms).
- The 802 names listed in the 258 `#assert_axioms` commands of `lean/Manyanlib/Ref/Audit.lean` exist and rest on those axioms.
- `leanchecker` replays the declarations of `Manyanlib` and `Manyanlib.Ref.Audit` in a second process (`Makefile:449`). `lean/README.md` records one run of a second, independent kernel over the same declarations.
- The trusted definitions have models. `Spec.consistent` (`Ref/Spec/Models.lean:257`) builds one from sets written in Lean, and `Spec.fresh_exists` (`Ref/Spec/Fresh.lean:117`) one where model values are distinct from every other value. So no theorem about "every model" is empty for lack of a model.

It does not establish that an answer of `manyan-sem` is right. A line of `manyan-sem proof` that says `proved` means something narrower, and a count such as "42 of 49 constructs" or "853 of 879 lines" measures how many lines have a theorem, not how strong each theorem is.

### What a `proved` line says

Take `invariant Inv proved as written`. Its theorem is `Spec.Model.written_invariant_holds` (`Ref/Spec/Written.lean:164`). Read in full, it says: for every model `M` of TLAPS's object logic (`M.Axioms`) whose model values are fresh (`M.Fresh ι`), and every behavior `b` that satisfies `modelInit` and `modelStep` of the record `md` that `mkModel` built from the module and configuration, `Inv` holds at every state of `b`, read by `writtenSem`. The premises are the results of the checkers `modOk?`, `specOk?`, `invOk?`, `flatOk?`, of `mkWorld`, `mkModel` and of the search `md.check`, each decided by the compiled binary.

Other kinds of line have the same shape. A value line (`eval_sound`, `Theorems.lean:33`) says the printed value is the expression's value in every model. A `(tsem)` property line says the property holds of every behavior of the model, read by `tden`. The guarantee is about the syntax tree of the module, not its text.

### Assumptions a theorem carries

| Assumption | Where it is | How it is checked today |
|---|---|---|
| The kernel, and the three axioms, are sound. | Lean | Lean's kernel, `leanchecker`, one run of a second kernel. |
| The ported axioms and definitions are TLAPS's. | `Spec/Logic.lean:18-227` | Read against nine theories of `tlaplus/tlapm/isabelle`. No script compares them (F8). |
| `den`, `tden` and `modSem` are the TLA⁺ of Specifying Systems. | `Spec/Den.lean`, `Spec/Temporal.lean`, `Spec/Instance.lean` | Read. `Spec/Laws.lean` proves the laws the book states. `tests/ref_spec_mutants.py` plants 95 bugs, in no CI job (#2196). |
| The standard modules' operators are the modules'. | `preludeSrc`, `Spec/Den.lean:233` | Read, and compared by hand for this review. No script (#2199). |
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
- A universe of states, and `ENABLED` with a universe. `manyan-sem proof` says `not proved` (`lean/README.md:1888-1894`). `SYMMETRY` and `VIEW` are read and dropped (`Ref/Parse.lean:1449-1495`), so the search is of the unreduced graph, its counts are not TLC's under them, and `proof` says `proved as written` (#2202).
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

## Trust boundary

```mermaid
flowchart TB
  subgraph checked["Checked by Lean's kernel, leanchecker and one second kernel"]
    AX["TLAPS object logic<br/>Spec/Logic.lean, Spec/Den.lean<br/>Spec/Temporal.lean, Spec/Instance.lean"]
    TH["Soundness theorems<br/>ev_sound, model_invariant_holds,<br/>model_property_holds_tsem, written_*"]
    CON["Spec.consistent, Spec.fresh_exists<br/>a model exists"]
    AX --- TH
    AX --- CON
  end
  subgraph read["Trusted and read, not compared by a script"]
    THY["Isabelle/TLA+ theories of tlapm<br/>and the standard modules"]
    DOC["Specifying Systems<br/>TLC's conventions"]
    THY -. "ported by hand" .-> AX
    DOC -. "read" .-> AX
  end
  subgraph subject["Code under proof, proved sound for its fragment"]
    EV["Evaluator tie and tieFast<br/>search, tableau, enumeration"]
    CK["Fragment checkers<br/>modOk?, specOk?, invOk?"]
  end
  subgraph untrusted["No theorem, tested against SANY and TLC"]
    SRC["TLA+ source, cfg, trace text"]
    PAR["Parser, Trace reader<br/>partial functions"]
    CFG["mkWorld, mkModel<br/>SPECIFICATION split"]
    PRT["Val.show, printer, CLI"]
  end
  subgraph runtime["Trusted machine"]
    CC["Lean compiler, runtime,<br/>C compiler, OS"]
  end
  SRC --> PAR --> CFG --> EV
  CFG --> CK
  EV --> PRT
  CK -->|"premises decided at run time"| TH
  TH -->|"claim builds the proved line"| PRT
  EV -. "soundness proved" .-> TH
  CC --- EV
  CC --- PRT
  PRT --> OUT["proved, not proved, value, verdict"]
  PROD["C engine, -jit<br/>no link to Lean"]:::gap
  PROD -. "not verified, cross-checked by tests" .-> OUT
  classDef gap stroke-dasharray: 4 4
```

The boxes in the third group are the code the theorems are about. A proof that the evaluator is sound does not make it a reference: the meaning it is sound against is the first box, and the premises of the theorems are run by the trusted machine.

## Trusted base

The files below define what a reader trusts of a theorem's statement: the model and its axioms, the meaning of an expression, a temporal formula and a module, and the syntax tree. The list is also in `lean/verification.claims.json`; the lines and sha256 are generated into `lean/verification.json`.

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

## Findings of the review

Each finding was read in the source and reproduced with `lean/tools/Facts.lean`, the proofs file or the workflow text.

| # | Finding | Issue |
|---|---|---|
| F1 | Invariant, deadlock and `holds_model` theorems quantify over behaviors of `mkModel`'s `init` and `box`, not over the SPECIFICATION's. 74 of 458 proved invariant and deadlock lines are of such configurations. | #2192, high |
| F2 | 21 property lines (41 on #2156) are proved of `toLtl`'s formula under `Ref.Ltl.Sat`, not of `tden`, and count as proved. | #2193 |
| F3 | 219 of 853 proved lines (293 of 973 on #2156) are of a rewritten or flattened module. The coverage percent adds them to the `as written` lines. | #2194 |
| F4 | The 49-row table, its rows and its counting rule are not in the tree, and `unknown` and `undefined` count as covered. | #2195 |
| F5 | `#assert_axioms` pins axioms, not statements. `make mutants-spec` runs in no workflow. `make mutants-sem` is weekly, not a gate. | #2196 |
| F6 | Premises of every proved line are run by compiled code over seven `partial` functions. | #2197 |
| F7 | `writtenSem` reaches the evaluator's flattener, so "as written" is not independent of the code under test. | #2198 |
| F8 | `preludeSrc` is compared with the standard modules by no script. | #2199, low |
| F9 | 19 headline theorems of `Audit.lean` are stated against `Ref/Fragment.lean`'s own `den`. | #2200, low |
| F10 | `SYMMETRY` and `VIEW` are dropped, and `proof` says `proved as written` where the README says `not proved`. | #2202, low |

Follow-up work: #2201 runs `tests/ref_matrix.py --check` in `lean.yml`.

No row is counted on an older definition alone. Every one of the 49 has a theorem stated against `Spec.Model.den`, and F9 lists the older ones that are cited beside them. The F2 lines are in the modules for ENABLED, INSTANCE, CASE and operators inside temporal formulas.

### Checked and found sound

- Whole library on this tree: no axiom beyond the three, no `sorryAx`, no `native_decide`, no `unsafe` and no `@[extern]` under `lean/Manyanlib`. The one `implemented_by` in the sources is in a comment (`Audit.lean:94`). `decide +kernel` appears 103 times and is kernel evaluation, not the compiler.
- The ported logic. The review compared `Spec/Logic.lean` with `PredicateLogic.thy`, `SetTheory.thy`, `Functions.thy`, `Integers.thy`, `IntegerArithmetic.thy`, `IntegerDivision.thy`, `Tuples.thy`, `Strings.thy` and `CaseExpressions.thy` of tlapm: `eq_reflection`, `eqTrueI`, `condI`, `eqBoolean`, `chooseI`, `choose_det`, the set axioms (`extension`, `UNION`, `SUBSET`, `setOfAll`, `subsetOf`, `infinity`, `foundation`), `DOMAIN`, `fapply`, `fcnIsAFcn`, `fcnEqual`, `FuncSet`, `ExtendedPeano`, `Succ`, `zero`, `intCplt`, the integer definitions of `addint`, `multint`, `leq`, `div`, `mod`, `less`, `Seq`, `Len`, `Append`, `emptySeq`, `Nibble`, `Char`, `String`, `Case` and `CaseOther` match. Three differences are deliberate. The constants `refl`, `eq_reflection`, `falseE`, `condI`, `eqBoolean` and `chooseI` are fields of `Model`, not of `Model.Axioms`. `falseE` is `FALSE ≠ TRUE`. `chooseI` is at the one sort of values, where Isabelle has it at every type.
- The standard modules' operators in `preludeSrc` match `Sequences.tla`, `FiniteSets.tla` and `TLC.tla` of the TLA⁺ tools, including `Tail` with its `CASE s # << >> ->`. `^` is from the book and the review did not compare it.
- `make mutants-spec` catches what it was run on. The review ran two of its 95 mutants on lean-fast: `<=> one way` broke `Facts.holds_iff`, and `CHOOSE of equivalent conditions may differ` broke `Arith.bChoose_congr` and `Models.axiomsAt`. Two mutants took 364 s with the closing rebuild.
- #2156 changes no trusted file. Its 35 new `#assert_axioms` names exist, and 21 of them state `Spec.Model.den`. The other 14 are soundness statements of checkers (`*Ok?_sound`, `markedBelow_*`) and the two that say what the evaluator does not answer for an open `CHOOSE` (`ev_open`, `connective_or_open`). Its CI is skipped while it is a draft.

## Verification matrix

`lean/verification.json` has, for each of the 49 constructs and 13 subsystems, its theorems with their file, line, axioms, partial functions, `statementHash` and what the statement is stated against, its assumptions, fragment and known limits. `lean/verification.claims.json` is the part written by hand: which theorems back which construct, and the level of each. `python3 tests/ref_matrix.py` rebuilds both and the tables below, and fails if a claimed theorem is not in the library.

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
| 7 | = and # | `Spec.Model.eq_sound` | 3 | 2 | yes | yes | yes | part | yes | - | - | - |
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

## Milestones

Each item is engineering (E) or an open research problem (R). An item with both says which part is which. A milestone is done when all its criteria hold and `tests/ref_matrix.py --check` passes.

### Order of work

```mermaid
flowchart LR
  P01["P0.1 pin statements"] --> P02["P0.2 verdicts of the specification"]
  P01 --> P03["P0.3 total functions"]
  P01 --> P06["P0.6 coverage ledger"]
  P03 --> P04["P0.4 as written, independent"]
  P03 --> P05["P0.5 port fidelity, witnesses"]
  P02 --> M6["M6 pass implies property"]
  P03 --> M6
  P04 --> P07["P0.7 smaller trusted base"]
  P05 --> P07
  P06 --> S4["S4 coverage gaps"]
  P02 --> S1["S1 answer triple"]
  S1 --> S2["S2 completeness, termination"]
  S2 --> M7["M7 termination of search"]
  P07 --> S6["S6 parser"]
  S6 --> M9["M9 end to end"]
  M6 --> M9
  M1["M1 enumeration"] --> M6
  M4["M4 liveness, lasso"] --> M6
  M6 --> C1["C1 certificates"]
  M9 --> C1
  C1 --> C2["C2 engines emit evidence"]
  C2 --> C3["C3 translation validation"]
  C2 --> C5["C5 costs"]
```

Recommended order: P0.1, then P0.6 and P0.3 in parallel, then P0.2, P0.4, P0.5, P0.7. P1 semantic work (S1 to S4) can start once P0.2 lands. M1 to M4 share their premises with P0.2 and follow it. M6 is the model checker's main theorem, and C1 is its first use. Whatever reduces the code and mathematics trusted without a machine-checked justification comes first: P0.1 to P0.5 remove or pin trusted items, and P0.7 shrinks the list.

### P0. Trust in the existing proofs

Goal: every claim in the tree says what its theorem says, and a change to a trusted statement cannot pass CI unseen. Nothing here adds a construct.

**P0.1 Pin trusted statements and files (E).** Issues #2196, #2201.
- `lean/verification.json` holds the sha256 of each trusted file and the `statementHash` of each headline theorem. Done by `tests/ref_matrix.py`.
- A job in `lean.yml` runs `python3 tests/ref_matrix.py --check` and the whole-library sweep (`library.axioms` is the three axioms, no `sorryAx`), and fails otherwise.
- A pull request that touches a trusted file runs `make mutants-spec` (shard it as `mutants.yml` does). The goal is 95 of 95 caught, and the run time is recorded in the job.
- `AGENTS.md` says what gates a push and what does not.

**P0.2 Verdicts of the named specification (E).** Issue #2192.
- `model_invariant_holds`, `model_deadlock_free` and the violated forms, and their `written_*` twins, are restated over behaviors `b` with `tsem` of the SPECIFICATION and the constraints, with no `modelInit` or `modelStep` premise. `statementModules` of each then contains `Manyanlib.Ref.Spec.Temporal`.
- The lemma they share is proved: a behavior of `tsem ... (.name s)` that meets the constraints satisfies `modelInit` and `modelStep`, from `tlcParts_conv` (`Ref/Graph.lean:1045`).
- A definition of the formula `Init /\ [][Next]_<<vars>>` for `INIT` and `NEXT` configurations, and the same statements against it.
- The 74 proved lines of SPECIFICATION configurations keep their `proved` label.

**P0.3 Total functions in statements (E).** Issue #2197.
- `Expr.names`, `Expr.binds`, `Expr.rebinds`, `levelOf`, `setsBuilt` and `Spec.Model.subs` are structural or well-founded definitions, as `den` is (`termination_by structural`). `Expr.predOnly` (`Ref/Sem.lean:473`) is too, or the evaluator no longer reaches it in a premise.
- `partialFunctions` in `verification.json` is empty for every theorem of the verdict groups.
- One kernel-checked instance: the module `DieHard` of `tests/ref`, with `mkWorld`, `mkModel` and `md.check` decided by `decide +kernel`, and the theorem `model_invariant_holds` applied to it, as a `ManyanlibTest` example. Its time and memory are in the PR. It is the first witness that the premises of a verdict theorem are satisfiable in Lean.

**P0.4 "As written" independent of the flattener (E).** Issue #2198. Depends on P0.3.
- The substitution of an `INSTANCE ... WITH` is read from the syntax tree of the declaration, as Specifying Systems section 17 reads it. `substLets` is proved equal to it.
- The statement of `writtenSem` reaches only trusted modules. `hfl : flattenParts ... = .ok fm` leaves the premises of the `written_*` theorems.

**P0.5 Fidelity of the port, and witnesses (E).** Issue #2199. Depends on P0.3 for the witnesses.
- A script reads the nine theories of tlapm at a pinned commit and lists their `axiomatization` and `definition` names. A table in the tree maps each to a declaration of `Spec/Logic.lean`. The script fails on a name in the table that the theory no longer has, and on a declaration of `Logic.lean` that cites a theory and is not in the table. The three deliberate differences above are in the table as such.
- `preludeSrc` is compared with the jar's standard modules by `tests/ref_modules.py`, and `^` with the book's `ProtoReals`.
- Each of the 49 rows has a golden in `tests/ref` with a `proved` line, named in the matrix. Today rows 4, 6 and 34 have lines for only some of their forms.
- The existence of models covers every structure constraint the theorems use (`Spec.consistent` exists; add the `CardAxM` constraint used for Sets.tla's `Cardinality`).

**P0.6 Coverage ledger (E).** Issues #2193, #2194, #2195.
- The 49-row table is in the tree: row number, name, theorem names, the probe inputs (from `origin/probe/sem-recount-5`) and the expected class of answer.
- `verification.json` records the counts of `proofs.out` by label (`proofsOut`): `proved as written`, `proved` of a transformed module, `not proved`, `undefined`, `unknown` and `error`, and of the proved lines the properties against `tden` (`(tsem)`) and those against `toLtl`. A drop in `proved as written` or in the `(tsem)` lines fails the job.
- The 21 non-`tsem` property lines are either moved into `(tsem)` or labelled apart, and no sentence gives one percentage across labels.

**P0.7 A smaller trusted base (E, and R for the second item).** Depends on P0.4, P0.5.
- Every trusted file names, for each definition, its source: a theory and a name, or a section of Specifying Systems.
- `Ref/Temporal.lean` (318 lines of lemmas) leaves the trusted list, or the lemma it exists for, `mkModel_fairness`, moves into a file that is checked and not trusted. `Ref/Syntax.lean` (614 lines) is split so that the trusted part is the declarations of `Expr`, `Module` and `Config`.
- R: a proof that the prelude's definitions of `Head`, `Tail`, `Cardinality` and the others are what the standard modules define needs a mechanical reading of TLA⁺ text. Until there is one, the text comparison of P0.5 is the check.
- The 19 theorems of #2200 are re-stated against `Spec.Model.den` or removed, and `Ref/Fragment.lean`'s `den` is in no statement.
- The total of the trusted list does not grow. Today it is 2,554 lines.

**P0.8 Documents say what the code says (E).**
- `lean/SPEC.md` is rewritten to the current state. Done here.
- `lean/README.md` lines 164 to 167, 71 and 1895, `docs/roadmap.md:89` (`lean/COVERAGE.md` does not exist) and `AGENTS.md:58` agree with `verification.json`.

### P1. Stronger semantic guarantees

Goal: the evaluator's three answers each have an exact theorem, and the fragments are named with their limits.

**S1 Exact answers (E, with R).** Depends on P0.2.
- A theorem of `eval` with three clauses: `value v` means `v` in every model; `undefined` means two models differ; `unknown` carries a reason.
- E: `Outcome` gets three reasons for `unknown`, apart: TLA⁺ leaves it open, the evaluator has a limit (fuel, fragment, budget), or the run raised an error as TLC does. `manyan-sem` prints the class.
- E: each of the 17 `undefined` answers of `tests/ref/exprs.out` has a two-model theorem in the style of `Spec.apply_open` (2 have it), or is reclassified as an evaluator limit.
- R: a general criterion for "two models differ" for an expression of the fragment. The fragment for which a criterion is proved is stated, and no claim is made for the rest.

**S2 Completeness and termination for defined fragments (E).** Depends on S1.
- A fragment F0 of closed expressions over finite enumerated sets, bounded quantifiers, integers and the constructs of rows 1 to 28 that need no `Nat` enumeration.
- Theorems: for `e` in F0 whose value every model agrees on, `eval e` answers that value, at a fuel given as a function of the size of `e`. `eval e` is never `unknown` for `e` in F0.
- The acceptance check is the lines of `exprs` that are in F0: all answer a value, and the fuel bound is a theorem and not a constant.
- No completeness is claimed outside F0. TLA⁺ equality of arbitrary sets is undecidable.

**S3 Compositional correctness (E).**
- `Core` is closed under substitution of a fragment expression for a name (`core_subst`), and the soundness of an expression follows from that of its parts in one theorem that is not a case per construct.
- Every pair of the 49 constructs is nested in a `proved` golden or listed in `verification.json` as open with its reason.

**S4 Coverage gaps (E).** Depends on P0.6.
- Rows 15, 23, 33, 34 and 49 have no `not proved` line whose model answer is definite. Today `BookInstance` has 10 (`tests/ref/proofs.out`). #2156 closes some of them.
- Rows 41 and 42 re-enter the table with a verdict theorem for `\EE` with a finite hidden domain (`law_tEE_hidden` exists).
- INSTANCE substitution, recursive definitions (`RecLocal`, `RecLocalInst`), LET shadowing (#2169 on #2156), `\cdot` beside recursive operators, fairness of an instance (`InstFair*` in `tests/prove`) each have a row in the matrix with a golden.
- Issues #184, #185.

**S5 Finite-domain enumeration (E).**
- For each `SetE` the list `eval` enumerates has, in every model, exactly the members of the set (`ev_set_sound` for the fragment; the rest of the enumerators get theorems).
- Where a budget cuts enumeration, the answer is `unknown` by a theorem, not by the code.
- Done when each enumerator of a `SetE` has a theorem listed in the matrix row of its construct.

**S6 Parser and the link to the source text (E, with R).** Depends on P0.7.
- E: `Ref/Parse.lean` has no `partial` function on the path of `parseModules` (26 today). Each is a structural or well-founded function, or a fuel-bounded one with a theorem that the fuel is enough.
- E: a relation `Parses : String → Module → Prop` written as an inductive definition of TLA⁺'s concrete syntax (the operator table, the layout rule for `/\` and `\/` columns, `LET`, `CASE`), and `parse_sound : parse s = .ok m → Parses s m`.
- R: the layout rules of junction lists and the context-dependent operator table are not specified in a form a relation can hold. SANY's parser is the reference, and each rule needs a reading and a test set.
- The round trip of `make sem-print` (14,219 definitions of the specs in `tests/`) and the comparison of `make sem-sany` keep passing.

**S7 Machine-checked apart from empirical (E).**
- Every public statement about `manyan-sem`'s coverage cites `verification.json` levels. A sentence that says "tested against TLC" says `D` and not `P`.
- The matrix has no row whose `P` level rests on a suite.

### P1. Verified model checking

Goal: the search in Lean has one theorem whose premises say exactly when a pass means the property holds.

**M1 Enumeration of initial states and successors (E).**
- `Gen` is sound and complete against `den` for the fragment, in every model, under the budget. `genStates_M` and `states_M` exist for the fragment; the theorem is stated for the whole `Model`, including the constraints. Done when `verification.json` lists it with a statement that reaches `Spec.Model.den`, the `C` level of the enumeration row is `yes`, and the budget and fragment are in its assumptions.

**M2 Reachability and invariants (E).** Depends on P0.2.
- A pass on an invariant means every behavior of the SPECIFICATION keeps it, in the statement's own terms. The violated direction gives a finite prefix of a behavior of the SPECIFICATION. Done when the 241 invariant lines of `proved as written` in `proofs.out` use the P0.2 theorems and the `P` level of the invariant row is `yes`.

**M3 Deadlock (E).**
- A definition of deadlock in `Spec` (a reachable state with no successor that is not a stuttering step), as TLC defines it, and both directions stated against it. Done when the 130 proved deadlock lines of `proofs.out` use them.

**M4 Temporal properties, fairness and lasso counterexamples (E).**
- `tableau_none` and `satisfiable_none` (`Ref/Tableau.lean`) give a soundness theorem for a pass. The statement is stated of `tden` for every property the check accepts, not only those of `tsemOk?` (F2).
- A lasso counterexample satisfies the specification's fairness as `tden` reads it, and not the property. `validate_sound` is the Ref-level form.
- Done when `proofsOut` in `verification.json` counts 0 property lines against `toLtl`, or those lines carry their own label and no claim of verification.
- The liveness verdict may be cross-checked by Lasso's verified checker (#278). Lasso is not a dependency today. The bridge has to encode stuttering and `ENABLED`, and the toolchains differ (4.36 and 4.34).

**M5 Counterexamples valid against the semantics (E).**
- A reported counterexample is a behavior of the SPECIFICATION by `tsem`, for invariant, deadlock and property violations. The trace text the user sees is `Val.show` of its states. Done when `Model.validate_sound` and the trace theorems are restated against `tsem`, and `tests/ref_spec.py` still passes.

**M6 Exact conditions under which a pass implies the property (E).** Depends on P0.2, P0.3, M1, M4.
- One theorem `check_sound`: if `check` reports the result `pass`, then for every model `M` with `Axioms` and `Fresh`, every behavior with `tsem` of the SPECIFICATION and the constraints satisfies every property and invariant. Its premises are the list of what the result depends on: the fragment, no universe, no `SYMMETRY`, no `VIEW`, the budget not hit, the constants as the configuration gives them. `manyan-sem model` prints `verified` only when they hold.
- The same for `fail`: the trace is a behavior that violates it.

**M7 Termination under a finite-state assumption (E).** Depends on S2.
- If the set of reachable states is finite and each enumeration terminates, then `explore` terminates within the number of reachable states plus one levels, and the result is `pass` or `fail`, not `unknown`. The theorem names the assumptions.
- Assumptions about finiteness of the model are premises of the theorem, not checked at run time.

**M8 Reductions (R).** Depends on M6.
- Symmetry: a group action on states that preserves `Init` and `Next` and the property, and a theorem that the quotient search has the same verdict. A proof for safety is engineering. For liveness with `VIEW`, TLC itself is in question (#167), so the statement has to be chosen first.
- `CONSTRAINT` is in `modelInit` and `modelStep` today. `SYMMETRY` and `VIEW` are dropped by the reader (#2202), so until this item lands the tool says so when they are in the configuration.

**M9 End to end (E).** Depends on M6, S6.
- `manyan-sem`'s `Main.lean` calls only functions that have theorems, through one function `run : Args → IO`, and the text it prints of a verdict is `render v` with `parseVerdict (render v) = v`.
- The printed trace is `Val.show`, and a theorem says `Val.show` is injective on the values the search produces.
- The matrix shows `E` as `yes` for rows whose whole path from `Parses` to `render` has a theorem.

### P2. Carrying the guarantees to Manyan

Goal: the C engine and `-jit` search, and a verified checker in Lean validates what they find. The engines stay outside the trusted base.

**C1 Certificates (E).** Depends on M6, M9. Issue #164.
- Pass certificate: the set of reachable states and what shows it contains `Init`, is closed under `Next` and implies the property. Fail certificate: a trace.
- A Lean checker `certify` with the theorem that an accepted certificate implies the property of `tsem` of the SPECIFICATION, for an invariant first, then a property with fairness (a ranking argument or a lasso with a fairness witness).
- Hashes of states are not certificate content: a certificate holds the states, so a fingerprint collision cannot make a checker accept a false pass.

**C2 Engines emit evidence (E).** Depends on C1.
- The C engine and `-jit` write certificates for a pass and for a fail. `manyan -certify` runs the Lean checker on them, and a run that the checker rejects exits with an error.
- Done when: on the specs of `tests/spec` that both the engine and `manyan-sem` handle, each verdict has an accepted certificate.

**C3 Translation validation (E, R for machine code).** Depends on C2.
- Manyan's IR and each optimization pass: a semantics for the IR in Lean, and a per-run check that the optimized IR simulates the reference. The check is in the verified checker, not in the engine.
- R: `-jit` emits machine code. Validating it against the IR needs a machine model, and no claim is made until there is one. The certificate route above avoids it, because it checks the result and not the code.

**C4 The remaining trust boundary (E).**
- A diagram and a list of what production still trusts: the Lean checker's compiled binary, its reader of certificates (verified as part of the checker or listed), the kernel and the compiler. The engine's code is not in it.

**C5 Size, generation and checking cost (E).**
- For each model of `bench/` and the corpus of `full-bench`: certificate size, generation time over engine time, checking time over engine time, and memory, in a table produced by a script.
- Target for the first release of C2: checking at most 20 times the engine's time on at least 80% of the models that the engine finishes in a minute. The target is written down and the table reports what is met.
- R: certificates of reachable sets grow with the state space. An inductive invariant as the certificate is much smaller, and finding one is the research question (#163).

**C6 Scalability (R).**
- A certificate of 10⁹ states does not fit in memory. Symbolic and inductive certificates, and checking in a streaming order, are the open problems. No claim of verified results for large models is made until C5's table says it.

## What must hold before saying it

Each statement has its own conditions. None of them follows from a green build, from the axiom audit or from 49 of 49 coverage.

### 1. "TLA⁺'s semantics is machine-checked"

- The trusted files are listed, pinned and checked by CI (P0.1), and the list does not contain code that is under test (P0.4, P0.7).
- The ported logic is compared with the Isabelle theories by a script, and the differences are listed (P0.5).
- `make mutants-spec` runs in CI and catches all 95 mutants (P0.1).
- The claim names what it covers: TLAPS's object logic for constant expressions, the laws of Specifying Systems in `Spec/Laws.lean`, `tden` for temporal formulas, `modSem` for modules. It says the syntax tree is the input, and that the parser is tested, not proved, until S6.
- Today: the models exist and the laws are proved. The pins, the script and the CI run are missing.

### 2. "A verified TLA⁺ reference evaluator"

- Everything in 1.
- The answer triple of S1 is a theorem, with the reasons for `unknown`.
- Completeness and termination hold for a named fragment (S2), and the claim says outside it the answer may be `unknown`.
- The premises of the soundness theorems are kernel-checkable (P0.3) and one instance is checked.
- The link from source text to the tree is a theorem (S6), or the claim is restricted to "for an expression given as a syntax tree".
- Printing is a theorem (M9), or the claim says the printed text is tested.

### 3. "A formally verified TLA⁺ model checker"

- Everything in 2.
- `check_sound` (M6) is a theorem over the SPECIFICATION's behaviors, with premises the tool prints.
- Enumeration, reachability, deadlock and temporal verdicts are sound and, under finite-state assumptions, complete and terminating (M1 to M4, M7).
- A counterexample is a behavior of the SPECIFICATION by `tsem` (M5).
- The claim does not cover `SYMMETRY`, `VIEW` or a universe until M8, and says which premises the run met.
- The claim does not say "complete" of the checker where the problem is undecidable.

### 4. "A production model checker with independently verified results"

- Everything in 3 for the Lean checker.
- Every verdict of the production engine that is called verified has a certificate accepted by that checker (C1, C2), and a verdict without one says it is not verified.
- The trust boundary of C4 is published, and the engine is not in it.
- Certificate size and checking cost are published (C5). The claim states the largest model class for which they are met.

## Evidence already in the tree

This table is evidence for the statements above, not a record of releases.

| Item | Evidence |
|---|---|
| The port of the object logic, with the model existence theorem | `Ref/Spec/Logic.lean`, `Den.lean`, `ZF.lean`, `Models.lean` (`1e5296956`); `Spec.consistent`, `Spec.fresh_exists` |
| `tden`, the meaning of a temporal formula | `Ref/Spec/Temporal.lean`, `TemporalRun.lean` (`7642c0cfe`) |
| The laws of Specifying Systems, true of `den` | `Ref/Spec/Laws.lean` (`4f01424a1`) |
| Mutants of the trusted definitions | `tests/ref_spec_mutants.py` (`4ae077503`), 95 mutants |
| A `proved` line is made by `claim` of its theorem | `Ref/Spec/Report.lean:34` (`6c0f50d08`) |
| `<<>>[n]` is open: two models differ | `Spec.apply_open`, `Ref/Spec/Undefined.lean:60` (`36c165965`) |
| `leanchecker` in `make test-sem`, and one run of a second kernel | `Makefile:449`, `lean/README.md` (`21415c526`, #174) |
| The verdict theorems of modules and configurations | `Ref/Spec/Decide.lean`, `Written.lean`, `Complete.lean`; #2125 (`3242f09f8`) added `den_unbind`, `den_onePoint`, `model_value_forms` |
| Coverage of proved lines, measured | `bench/proofcov.py` (`ff7354f9f`), `tests/ref/proofs.out` |
| Mutants of the evaluator | `tests/ref_mutants.py`, 219 mutants, `mutants.yml` weekly |

## Regenerating this page's tables

```sh
lake build Manyanlib Manyanlib.Ref.Audit
python3 tests/ref_matrix.py           # writes lean/verification.json and the tables above
python3 tests/ref_matrix.py --check   # exits 1 when either is out of date
```

`lean/tools/Facts.lean` is run by the script with `lean --run`. It is not part of the library and `lake build` does not build it.
