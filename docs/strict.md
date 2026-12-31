# `-strict`: TLA⁺'s meaning where TLC's differs

This page is the record of what `-strict`
changes: the table below has one row for each difference, and the details
follow it. A new difference adds its row here, and its details.

## What it is

By default Manyan answers as TLC does, error messages and exit codes
included. That holds even where TLC departs from what TLA⁺ means: TLC
refuses some formulas the logic defines, reads some expressions another way
than the book does, and stops at errors where the book gives a value.

`-strict` gives TLA⁺'s meaning instead, as *Specifying Systems* (the book)
and `manyan-sem` define it. `manyan-sem` is the Lean 4 reference semantics
in `lean/` ([Manyanlib](manyanlib.md)). Where neither the book nor
`manyan-sem` gives an answer, `-strict` keeps TLC's. It never guesses.

## How it works

`-strict` is one flag, `manyan -strict ...`. The Rust API has it as
`Options::strict`. It changes six places.

- **Parser.** It reads a few forms as TLA⁺'s grammar does, where SANY does
  not: `{a, e \in S}`, `f[x \in S]` with a Boolean `x \in S`, and `<=` as
  `\leq` in a substitution.
- **Modules.** `LOCAL` hides a `RECURSIVE` operator, and a module the user
  supplies under a standard module's name means what it defines.
- **Evaluator.** Operators follow the book where TLC's differ: `/\`, `\/`
  and `=>` decide on a later operand, the bounds of a quantifier stop at an
  empty set, a string is a sequence, and integers go past 64 bits.
- **Checks.** Temporal formulas that TLC's tableau cannot take are checked:
  actions anywhere in them, `-+->`, `<=>`, and `\EE` over a safety formula.
  A safety property of a specification with fairness is checked on the fair
  behaviors.
- **Counterexamples.** A lasso is printed as the behavior it is, where TLC
  stutters in the last state of a cycle that returns to its start.
- **Exit codes.** Most errors keep TLC's codes. A configuration `-strict`
  cannot check is a configuration error, exit 151.

Each difference is pinned by two tests in `tests/spec`. `NAME.tla` has the
lines `\* options: -strict` and `\* semantics: WHY`, and its golden output
is Manyan's under `-strict`. Its twin `NAME_tlc.tla` runs without the flag,
and its golden must match TLC's. The oracle runs on both, with `-strict`
stripped from the first. It must differ from the first's golden, and the
runner fails the test if TLC agrees with it, so a difference that TLC later
closes shows up as a stale test. (`spec_runner.py --strict` in the Makefile is a
different flag: it makes the runner exit nonzero on a failure.)

`manyan-sem` is the referee. `tests/ref_model_spec.py` runs it on every
model in `tests/spec`, `-strict` ones included, and compares its verdict
with the golden's. `make fuzz-grid` compares each standard operator on each
kind of value, with `-strict` against `manyan-sem`. Where the two disagree,
neither wins by default: the one that is wrong against TLA⁺ gets fixed, and
a test pins it ([AGENTS.md](../AGENTS.md)). `\EE` is the exception:
`manyan-sem` does not decide it yet, so its tests are derived by hand.

## Examples

Each runs on the 0.35.0 source built with `cc`, under a 2 GB cap that
stops the run past 2 GB resident (none came near 4 MB). The output is
trimmed to its verdict, and exit codes are given. The files are tiny, so
all of them finish at once.

### A bound after an empty one

```tla
---- MODULE Empty ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == (\A a \in {}, b \in {1 \div 0} : a = b) /\ x = 0
====
```

With `INIT Init`, `NEXT Next` and `INVARIANT Inv`:

```
$ manyan -config Empty.cfg Empty
Error: The second argument of \div is 0.                      (exit 75)

$ manyan -strict -config Empty.cfg Empty
Model checking completed. No error has been found.            (exit 0)
```

`\A` over an empty set is `TRUE` whatever the next bound is. TLC computes
every bound's set first and reports the error. `-strict` stops at the
empty set.

### An action in a temporal formula (#151)

```tla
---- MODULE Act ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Good == [](x = 0 => <><<x' = 1>>_x)
Bad == [](x = 0 => <><<x' = 5>>_x)
====
```

Checking `Spec` with `PROPERTY Good`:

```
$ manyan -config Act.cfg Act
Error: Temporal formulas containing actions must be of forms <>[]A or []<>A.   (exit 255)

$ manyan -strict -config Act.cfg Act
Model checking completed. No error has been found.                              (exit 0)
```

With `PROPERTY Bad`, `-strict` answers with a lasso, exit 13:

```
$ manyan -strict -config Act2.cfg Act
Error: Temporal property Bad was violated.
State 1: <Initial predicate>      x = 0
State 2: <Next ...>               x = 1
State 3: <Next ...>               x = 2
Back to state 1: <Next ...>
```

### Assumption/guarantee, `-+->` (#152)

```tla
---- MODULE Aguar ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = (x + 1) % 3]_x
F == [](x \in 0..1)
Holds == F -+-> [](x \in 0..2)
Fails == F -+-> [](x # 1)
====
```

`F -+-> G` holds when `G` holds of each prefix one state longer than `F`
does (§10.7). `Holds` passes under `-strict`. `Fails` is violated by the
finite behavior `x = 0, x = 1`, exit 12. Without `-strict`, both give
`TLC cannot handle the temporal formula ...` (exit 255).

### `ENABLED` inside an instance (§17.8)

```tla
---- MODULE Inst ----
VARIABLE x
I == INSTANCE N WITH v <- x
F(y) == x' = 0 /\ y' = 1
Init == x = 0
Next == x' = x
Inv == ~I!Try(F)
====
---- MODULE N ----
VARIABLE v
Try(A(_)) == ENABLED A(v)
====
```

TLC binds `N`'s `v` by name wherever it is primed, so `I!Try(F)` is `TRUE`
and `Inv` fails in the initial state (exit 12). With `-strict`, `F` is
passed in from outside, so the prime in `y'` is `x'`'s own: `I!Try(F)` is
`ENABLED (x' = 0 /\ x' = 1)`, `FALSE`, and `Inv` holds (exit 0). The
`-strict` rule is §17.8's. It is checked here for this case and the one in
the manual. [#170](https://github.com/soasme/manyan/issues/170), which
makes `manyan-sem` follow §17.8 too, is open, and `manyan-sem` does not
yet decide every `ENABLED` in an instance.

### Hidden variables, `\EE` (#154)

```tla
---- MODULE Hid ----
EXTENDS Naturals
VARIABLE x
Spec == x = 0 /\ [][x' = 1 - x]_x
Good == \EE h : h = 0 /\ [][h' = 1 - h /\ x' = 1 - h]_<<x, h>>
Bad == \EE h : h = 0 /\ [][h' = h /\ x' = h]_<<x, h>>
====
```

TLC cannot check either (`TLC cannot handle the temporal formula`, exit
255). With `-strict`, `Good` passes and `Bad` fails, exit 13:

```
Error: Temporal properties were violated: Bad. No values of what its \EE
hides satisfy it on this behavior.
State 1: <Initial predicate>   x = 0
State 2: <Action ...>          x = 1
```

### A variable left out of `v`, and a fairness that adds safety

```tla
---- MODULE Mc ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_x /\ WF_x(x' = 5)
====
```

`manyan -config Mc.cfg Mc` finds no error, as TLC does, though `[][Next]_x`
lets `y` change in a step that leaves `x` alone. `manyan -strict` stops with
exit 151 and "make v a tuple of all the variables". Separately,
`manyan -strict -lint Mc` warns that the `WF_x(x' = 5)` action is not a
subaction of `Next`, so `Spec` may not be machine closed (#153); `-lint`
alone gives no warning.

### Integers, strings and no variables

```tla
Init == x = 2147483647 + 2      \* default: Overflow when computing 2147483647+2 (exit 75)
                                \* -strict: 2147483649, no error
ASSUME "a" # <<>>               \* default: "Attempted to check equality of string "a" with non-string" (exit 10)
                                \* -strict: TRUE, as a string is a sequence (§16.1.10)
```

A specification of no variables with `Init == TRUE` and
`Spec == Init /\ [][Next]_<<>>` has 0 initial states by default and 1 under
`-strict`; both report no error.

### A refinement that fails (#155)

When a property that is an `INSTANCE`'s specification, as `Refines == A!Spec`,
is violated by an initial state or by a step, `-strict` adds under the behavior
what the instance's mapping gives each variable of the instantiated module
there:

```
Manyan: the variables of module Abs, as the INSTANCE's mapping gives them before and after the step that fails:
  x = 0, then 2
  q = <<>>, then <<0, 1>>
```

The verdict and the rest of the output are TLC's. A liveness violation and a
run with `-continue` have no such note.

## Every difference

The columns are the construct, what TLC does, what Manyan does by default,
what `-strict` does, and why. "As TLC" means the default copies TLC,
messages and exit codes. The *TLC* column rests on the manual and on each
row's `_tlc` twin test, which the oracle compares with TLC 1.8.0 (commit
`7c00e6c`). TLC was not rerun for this page, as no Java was at hand. A
† marks a row whose two `manyan` columns were run for this page. A row
the manual cites is cited here. Where it cites nothing, the reason is
TLA⁺'s definition of the construct, and no citation is made up.

| # | Construct | TLC | Default | `-strict` | Why |
|---|---|---|---|---|---|
| 1 | `\EE h : F`, `F` safety † | cannot check | as TLC | checked, over a small finite domain of `h` | Lamport, *The Temporal Logic of Actions* (49); #154 |
| 2 | A function not yet computed, compared with itself | computes it, fails where its body does | as TLC | a value equals itself | equality is reflexive |
| 3 | An error in a bound's set after an empty one † | reports the error | as TLC | stops at the empty set: `\A` is `TRUE`, `\E` `FALSE` | definitions of `\A`, `\E` and set maps |
| 4 | `@'` in `[f EXCEPT ![d] = e]` | `@` | as TLC | `(f[d])'` | tlaplus#1521 |
| 5 | `ENABLED` in an instance † | binds the instance's variable by name; an argument or `LET` that reads it primed keeps its first value | as TLC | §17.8's expansion | §17.8; #170 |
| 6 | A typed model value, `p_1` | type by its letter; error on other types | as TLC | unequal to every other value | every model value is |
| 7 | A user module named as a standard one | TLC's Java operators | as TLC | the module's own definitions | the module is what it says |
| 8 | `[][Next]_v` with a variable missing from `v` † | warns, explores `Next` alone | as TLC | exit 151 | exploring `Next` alone can miss a violation |
| 9 | A simulation's counterexample to a temporal property | the first states, stuttering at the end | as TLC | the lasso | a behavior with the cycle |
| 11 | Constant parts of a temporal formula | evaluates each, fails if one fails | as TLC | as `/\` and `IF` define them | `<>(FALSE /\ Head(<<>>) = 1)` is violated, not an error |
| 12 | Actions in a temporal formula, or in a conjunct of the specification † | "must be of forms `<>[]A` or `[]<>A`" | as TLC | `<><<A>>_v` and `[][A]_v` anywhere | #151 |
| 13 | `F -+-> G` † | cannot handle | as TLC | checked, `F` and `G` safety in canonical form | §10.7; #152 |
| 14 | `CASE`, `RECURSIVE` and labels in a temporal formula | "cannot handle" | as TLC | decided where the guards are constants | tlaplus#1389; #131 |
| 15 | `{y \in S /\ P}`, no colon | `{y \in (S /\ P)}` | as TLC | `{(y \in S) /\ P}` | TLA⁺'s precedence |
| 16 | `{<<..>>_v ..}` with `\in` after a later `>>` | SANY rejects | as TLC | accepted | TLA⁺'s grammar |
| 17 | `f[x \in S]`, `f` applied to a Boolean | SANY rejects | as TLC | `f` is applied | TLA⁺'s grammar |
| 18 | `UNCHANGED e` in `ENABLED`, `e` not a variable | fails | as TLC | `ENABLED UNCHANGED (x + 1)` is `TRUE` | the rest of the action is taken first |
| 19 | `<<a, b>> \in S` binding | binds a tuple of as many parts, else fails | as TLC | ranges over the pairs of `S` | Specifying Systems 16.1 |
| 20 | `<=>` between temporal formulas | cannot handle | as TLC | checked | §14.2.4 |
| 21 | `BagOfAll`, `SortSeq` given `LAMBDA x : 0` | "should be an operator" | as TLC | the operator | the body is the operator's value |
| 22 | A label inside `EXCEPT` | SANY rejects | as TLC | accepted | #131 |
| 23 | `{e : x \in S}` with a membership `e` | SANY rejects | as TLC | the set of all `e` | TLA⁺'s grammar |
| 24 | `{a, e \in S}`, `{<<1, 2>> \in S}` | SANY reads a binder, rejects | as TLC | set enumerations | TLA⁺'s grammar |
| 25 | A `LET` in a function definition's bound | SANY rejects | as TLC | defines `f` | TLA⁺'s grammar |
| 26 | `INSTANCE M WITH <= <- G` for `\leq` | "not a legal target" | as TLC | `<=` and `\leq` are one operator | the operators are the same |
| 27 | `RECURSIVE F(_)` then `LOCAL F(x) == ...` | exports `F` | as TLC | `LOCAL` hides it | `LOCAL` says so |
| 28 | No variables, `Init == TRUE`, or a constant `INIT` or `NEXT` † | no initial state; refuses a constant `INIT` or `NEXT` | as TLC | the one state of no variables; a constant is a predicate | `TRUE` holds of that state |
| 29 | An instance's constant as a conjunct of `SPECIFICATION` or `PROPERTY` | stops, "cannot be used as a spec" | as TLC | the conjunct is the substitute | substitution replaces the constant |
| 30 | `DOMAIN "ab"`, `Seq({})` | fails | as TLC | `1..2`, `{<<>>}` | §16.1.10 |
| 33 | A string compared with a function or record † | fails | as TLC | `FALSE` | a string is a sequence, §16.1.10 |
| 34 | A non-Boolean operand of `/\`, `\/`, `=>` | fails | as TLC | a later `FALSE` or `TRUE` decides | TLAPS defines `A /\ B` by `IF` |
| 35 | A finite set compared with an infinite one | fails | as TLC | unequal | they have different members |
| 36 | An integer past 2^31 - 1 † | overflow | as TLC | goes on, to 480 bits | the integers are unbounded |
| 37 | A safety property of a specification with fairness | checked without the fairness | as TLC | on the fair graph | §14.1 |
| 38 | A fairness condition that adds safety (`-lint`) | no warning | as TLC | `-strict -lint` warns | §8.9; #153 |
| 39 | `ENABLED <<A>>_<<x, y>>`, `A` leaving `y'` unassigned | makes `<<x, y>>'` whole, fails at `y'` | as TLC | `y'` is free: enabled where `A` changes `x` | §16.1.4; #253 |
| 40 | An invariant, POSTCONDITION or property with `TLCSet` or `SubBag` and no variable † | not a constant: no worker to set a register for, and the names `SubBag` binds are taken for variables | as TLC | a constant | it has no variable; #310 |
| 41 | `PrintT` of a function with `SUBSET Int` as a key † | cannot count `Int` to print the key | as TLC | prints `(SUBSET Int :> 1)` | printing is no part of a value's meaning; #519 |
| 42 | A finite counterexample, where a property fails to evaluate in a state found before it is reported † | the evaluation error | as TLC | the violation | no later state changes it; #248 |
| 43 | A property no behavior can violate: a valid one, `\A` over `{}`, or a `Spec` with a `FALSE` conjunct † | "Temporal formula is a tautology", exit 77 | as TLC | holds | every behavior satisfies it; #375 |
| 44 | A Boolean operator of constants, with an action or `[]` in a branch an `IF` leaves, as `~(IF FALSE THEN []FALSE ELSE FALSE)` † | "Temporal formulas containing actions..." | as TLC | checked: its value | it has no action; #222 |
| 45 | `SYMMETRY` with a temporal property | judges fairness and the property on one state of each orbit | as TLC | checks every state, `SYMMETRY` left out | a permutation changes what `WF_v(A(p))` says of `p` |
| 46 | A fair step back to a state, under a `VIEW`, after another such step | missed: the property holds | as TLC | violated | the fair behavior exists |
| 47 | An invariant or property that reads a variable only through an operator argument, as `Once(LAMBDA h : h \/ x = 0, TRUE)` † | as a constant: warns, or reports it `FALSE` | as TLC | state-level, as it reads | it names a variable; #216 |
| 48 | A product or record set with `Any` and an empty factor, compared | refuses: `Shouldn't call isEmpty() on value ANY` | as TLC | empty, as any set with an empty factor | definitions of `\X` and record sets; #555 |
| 49 | `Cardinality` of a record set or product with a field TLC cannot enumerate, before an empty one | refuses: `Attempted to enumerate S \ T` | as TLC | `0` | a set with an empty factor is empty; #556 |
| 53 | Equality of an interval of 2^31 or more elements † | `Size of interval value exceeds...` where it is on the left, as in `H = H` | as TLC | compares the bounds | intervals are equal where their elements are; #854 |
| 50 | `TLCEval` of a constant set of values that do not compare, as `{1, "a"}`, or of an infinite function or set | refuses: `Attempted to compare string "a" with non-string` | as TLC | the set | TLC.tla defines `TLCEval(v) == v`; #557 |
| 51 | An operator whose body is a numeral or a string, given to a CommunityModules override such as `FoldLeft` † | `Cannot cast ... to tlc2.value.impl.OpValue` | as TLC | applied | it is an operator; #824 |
| 52 | `TLCGet("level")` in a `VIEW` under `SYMMETRY` † | 1 for a state a permutation changes | as TLC | the state's level | it is the state's level, whichever state stands for its orbit; #840 |
| 54 | A variable an `INSTANCE` keeps, under the instance's `ENABLED`, primed by an argument † | the module's own `v'` | as TLC | a variable of its own: renamed as with `v <- v` | §17.8; #899 |
| 55 | A definition reading `TLCGet("level")` through an operator argument, as `Ap(TLCGet)` or a `LAMBDA` † | a constant, computed once at level 1: a violated invariant passes | as TLC | evaluated in each state | the level is the state's, however it is read; #1086 |
| 56 | A temporal property in a simulation, under a `VIEW` or `SYMMETRY` † | merges the behavior's states that either makes one: a behavior that satisfies it may be reported | as TLC | checks every state, neither merging any | a counterexample is a behavior; #1207 |
| 57 | A refusal of TLA+: an unbounded quantifier or `CHOOSE`, one over `Nat`, a real, `\EE`, `\AA`, `-+->` † | its error | as TLC | TLC's error and a line saying what the construct is and what to do | the construct is TLA⁺; #165 |
| 58 | A violation whose next states, past `-maxSetSize`, are too many to rebuild the trace among † | the trace without its last state, then `Too many possible next states` | as TLC | the whole trace | the behavior has that state; #962 |
| 59 | `IsInjective` of a set of records with set fields † | refuses: not a function | as TLC | whether its fields' sets differ | it is a set, not a function; #827 |
| 60 | `\A` as a condition of an action, a later member raising an error † | reports the error: it takes the first member, then the others from the last | as TLC | no step, where a member it takes first is `FALSE` | a conjunction with a `FALSE` conjunct is `FALSE`; #1126 |
| 61 | A register only a successor's invariant sets, with `-workers` 2 or more † | set in the worker that checks the state; a postcondition reads worker 0's | as TLC | all set in worker 0: the same every run | a flag or a count then does not depend on the scheduling; #1488 |
| 62 | Strings alike in the low byte of each UTF-16 unit, as `"é"` and `"ǩ"`, in a state † | not equal, but one fingerprint: states that differ only by them are one, so an invariant false in one of them can pass | as TLC | two states | they are two strings; #1416 |
| 63 | `TLCEval` of a constant where TLC's context binds no parameter, bound name or `LET` definition, as `C == TLCEval(TLCGet("level")) < 3` † | computed once and kept: `C` passes in the state of level 3 | as TLC | evaluated each time | `TLC.tla` defines `TLCEval(v) == v`; #1293 |
| 64 | `-validateTrace` under `SYMMETRY` † | keeps one state of each orbit, so a line that names a permuted value may miss its behavior: a behavior of the specification is rejected | as a trace specification in TLC (it has no `-validateTrace`) | checks every state, `SYMMETRY` left out | the behavior exists; #1908 |
| 65 | A constant-level invariant that is `FALSE`, as `T` with `CONSTANT T <- F` † | "The invariant of T is equal to FALSE", exit 151, no states | as TLC | violated by the initial state | it is false in every state; #1248 |

Rows 1 to 37 are the list that was in the manual, split where one item
covers two constructs. Row 38 is `-strict -lint`, described in the manual's
[Machine closure](manual.md#machine-closure--strict--lint). The rule is that
each difference has a test pair (the tree has 90 `_tlc` twins). I did not
check that every row has one, so that is unconfirmed.
Row 39 came with 0.35.1, row 48 with #555, row 49 with #556, row 50 with #557, row 51 with #824, row 52 with #840, row 54 with #962. Row 10, a cycle back into its first state, went
Row 39 came with 0.35.1, row 48 with #555, row 49 with #556, row 50 with #557, row 51 with #824, row 52 with #840, row 55 with #827. Row 10, a cycle back into its first state, went
with TLC 8650790 (tlaplus#1559), which prints it as `-strict` did.
Row 1's tests are derived by hand, as `manyan-sem` does not decide `\EE`.
Row 38's TLC column, that TLC does not warn, is unconfirmed too.

Where `-strict` does not yet give `manyan-sem`'s value, it gives TLC's
error. An integer past 480 bits, or one past 64 bits given to an operator
that is not arithmetic or a comparison, is such a case.

### Details of each difference

The list below is the manual's, moved here as it was. It is not in the
table's order. Where it says "Manyan" alone, it means the default.

- `\EE`: TLC cannot check it; `-strict` does ([Hidden variables](manual.md#hidden-variables-ee)),
  by hand-derived expectations, as `manyan-sem` does not decide it yet.
- a function not yet computed, compared with itself: TLC computes it to
  compare it, so `LET S == {{F}} IN (IF S = S THEN <<TRUE>> ELSE
  <<FALSE>>)[1]` fails where `F`'s body does, and so does Manyan; with
  `-strict` a value equals itself.
- an error in a bound's set after an empty one: `\A a \in {}, b \in S : P`
  is `TRUE`, `\E` `FALSE` and `{e : a \in {}, b \in S}` empty whatever `S`
  is, as their definitions say. TLC evaluates `S` first and reports its
  error, and so does Manyan; with `-strict` it stops at the empty set.
- `\A` as a condition of an action: TLC takes it as the conjunction of its
  members, the first, then the others from the last, and so does Manyan.
  With `-strict` the condition is a formula: where a member before the
  failing one is `FALSE`, there is no step and no error.
- `@'` in `[f EXCEPT ![d] = e]`: `@` is `f[d]`, so `@'` is `(f[d])'`. TLC
  takes it as `@`, `f[d]` in the current state
  ([tlaplus#1521](https://github.com/tlaplus/tlaplus/issues/1521)), and
  so does Manyan but with `-strict`.
- `ENABLED` in an instance `I == INSTANCE N WITH v <- e`: TLC binds `N`'s
  variable `v` by name wherever it is primed, and so does Manyan. With
  `-strict` it follows *Specifying Systems* §17.8: with `N`'s definitions
  expanded, only a prime written in `N` makes `v'` the `ENABLED`'s own;
  one an operator passed in from outside adds primes `e`. With
  `Try(A(_)) == ENABLED A(v)` and `F(y) == x' = 0 /\ y' = 1`, `I!Try(F)`
  is `ENABLED (x' = 0 /\ x' = 1)`, FALSE (TLC: TRUE), and the book's own
  `I!C`, `C == B(A)` with `B(d) == ENABLED d`, is TRUE (TLC: FALSE).
  A variable the instance keeps is `v <- v`, renamed the same way, of an
  instance with or without a name (#899).
- `ENABLED <<A>>_<<x, y>>` where `A` leaves `y'` unassigned, as a
  fairness condition makes it: `y'` is free, so with `A` changing `x` the
  step changes the subscript. TLC makes the tuple `<<x, y>>'` whole and
  stops at `y'`'s error, and so does Manyan; with `-strict` it is enabled.
- a typed model value: TLC types a model value named with a letter, `_`
  and more by its letter, `p_1` of type `p`, and stops at an error
  comparing it with a model value of another type or with a value that
  is not a model value, as `p_1 = 1` or `p_1 \in {l_1}`; so does Manyan.
  With `-strict` it is unequal to any other value, as every model value.
  Where TLC holds a set unsorted, its error may name another pair, or
  say "check equality" where Manyan says "compare".
- a module the user supplies with a standard module's name, as their
  own `FiniteSets.tla`: TLC loads its Java operators by the name, so
  `Cardinality` is TLC's whatever the module defines, and so it is in
  Manyan. With `-strict` the module's own definitions are its meaning.
  A module of CommunityModules is not one of these names (but `Json`,
  which is built in), and its Java
  operators stand under `-strict`, as ways to evaluate what its
  definitions say, except where one gives another value than its
  definition, which `-strict` then takes: `BagsExt!FoldBag` (the
  definition applies `op` to `base` once more), `Bitwise!shiftR` (TLC
  shifts Java's 32-bit ints), `CSV!CSVRead` and `Statistics!ChiSquare`
  (`TRUE`), `SVG!SVGElemToString`, `SVG!NodeOfRingNetwork` and
  `SVG!PointOnLine` (Java's quotient rounds toward zero).
- a `[][Next]_v` whose `v` leaves out a variable: with `-strict` Manyan
  stops (exit 151), as exploring `Next` alone may miss a violation
  ([What is checked](manual.md#what-is-checked)).
- a simulation's counterexample to a temporal property: TLC prints the
  behavior's first states, as many as the lasso its search finds has,
  stuttering at the last if the lasso's cycle starts in its state, else
  back to the cycle's position by the behavior's next step; it names the
  properties those states violate, or none ("Temporal properties were
  violated."). So does Manyan; with `-strict` it prints the lasso. Where
  that lasso is longer than the behavior TLC crashes, and Manyan prints it,
  naming each step past the behavior's end by an action that takes it.
- constant parts of a temporal formula: TLC evaluates each, under `/\`,
  `\/`, `~`, `=>`, `<=>` and an `IF` whose guard needs a state, as it
  builds its tableau, and fails if one does, as Manyan does: `<>(FALSE /\
  Head(<<>>) = 1)` fails. With `-strict` they are evaluated as TLA⁺
  defines `/\` and `IF`: that property is violated, and `<>(IF x > 5 THEN
  Head(<<>>) = 1 ELSE x = 3)` holds where `x` reaches 3.
- a property TLC rejects because its tableau cannot take an action
  ("Temporal formulas containing actions must be of forms <>[]A or
  []<>A"): with `-strict` it is checked, `<><<A>>_v` and `[][A]_v` anywhere
  in the formula, under `/\`, `\/`, `~`, `=>`, `[]`, `<>` and `~>`, as
  `P => [][x' > x]_x` or `[](x = 0 => <><<x' = 2>>_x)`. A counterexample is
  a lasso as any other's. Under a `VIEW`, and where the
  formula's disjunctive normal form, with the fairness, has more than 2^20
  disjuncts, the check keeps TLC's error.
- `F -+-> G`, the assumption/guarantee formula: TLC cannot handle it, as
  Manyan; with `-strict` a property checks it where `F` and `G` are safety
  formulas in canonical form, conjunctions of state predicates, `[]P` and
  `[][A]_v` (through definitions). It holds where `F => G` does and `G`
  holds of each prefix one state longer than `F` does (*Specifying
  Systems* §10.7); a violation is a finite behavior, or with fairness a
  lasso. The empty prefix satisfies `F` where some behavior does: where
  `G` fails in an initial state, a state found that satisfies `F`'s state
  predicates shows it, and with none the check stops, as whether `F` is
  satisfiable is not known. TLC's error stays where `-+->` is negated (under
  a `~`, or an assumption of `=>`) or under a temporal operator, as `[](F
  -+-> G)`, with `-symbolic`, and under a `VIEW`.
- a `CASE` in a temporal formula ("TLC cannot handle the temporal
  formula"): with `-strict` it is checked when deciding its `IF`s and
  `CASE`s whose guards are constants, expanding its `RECURSIVE` calls,
  seeing through its labels and splitting `[](A /\ B)` into `[]A /\ []B`
  leaves parts it can check: `IF FALSE THEN []TRUE ELSE [][x']_v` is the
  action property `[][x']_v`, as are `R(FALSE)` with `R(d) == IF d THEN
  [][x']_v ELSE R(~d)` and `l :: [][x']_v`, and `[](WF_v(A) /\ WF_v(B))`
  is the two fairness properties
  ([tlaplus#1389](https://github.com/tlaplus/tlaplus/issues/1389),
  [#131](https://github.com/soasme/manyan/issues/131)). A `CASE` is
  decided only where one guard is true, or none and it has an `OTHER`: of
  two true guards TLA⁺ chooses an arm no one knows. A `RECURSIVE` call in
  a temporal formula has its arguments' level, an operator argument its
  body's, where TLC takes it to be constant and fails on its variables.
- `{y \in E}`, with no colon: SANY reads all of `E` as the right side of
  `\in`, unchecked for precedence, so `{y \in S /\ P}` is `{y \in (S /\
  P)}` and `{y \in S = T}` parses, and so does Manyan. With `-strict` it
  follows TLA⁺'s precedence: the first is `{(y \in S) /\ P}`, the second
  a conflict.
- `{<< ... >> ...}` and `[<< ... >> ...]` whose tuple holds `<<A>>_v`
  when `\in` follows a later `>>`: SANY's lookahead for a bound tuple
  does not count `>>_` as a closer, and it rejects it, as Manyan does;
  with `-strict` Manyan accepts it.
- `f[x \in S]` and `f[<<x>> \in S]`, `f` applied to a Boolean: SANY takes
  `x \in S` after `[` for a function constructor's bound and rejects
  them, as Manyan does; with `-strict` Manyan applies `f`.
- `UNCHANGED e` in `ENABLED`, `e` neither a variable nor a tuple of them,
  as `x + 1`: TLC reads a variable not yet primed and fails, with the
  message of a `WF_v(A)` whose `A` does not prime `v`, and so does
  Manyan. With `-strict` it takes the rest of the action first, then
  keeps what is still unassigned: `ENABLED UNCHANGED (x + 1)` is TRUE,
  and so is `ENABLED (UNCHANGED (x % 2) /\ x' = x + 2)`. Neither chooses
  a value for a variable no conjunct assigns, as `ENABLED <<x <= 1>>_y`
  needs: Manyan's message there is that `y` is undefined, TLC's own for
  `ENABLED (x <= 1 /\ y' # y)`.
- a tuple of names, `<<a, b>> \in S`: TLC binds only a tuple of as many
  parts and fails on any other element ("Argument mismatch in operator
  application"), but a filter it computes at once binds a longer tuple's
  first parts, and `CHOOSE` and a function's argument take a function on
  `1..n` for the tuple it equals; so does Manyan. With `-strict`, `\A`, `\E`, `CHOOSE`
  and a filter range over the pairs of `S` (Specifying Systems 16.1): a
  function on `1..n` binds its values, as the tuple it equals; a tuple of
  another length or a record of other than two fields is left out. In
  `{e : <<a, b>> \in S}` and `[<<a, b>> \in S |-> e]` such an element
  leaves `a` and `b` unspecified, and an `e` that names neither has its
  value. An element that is no function (a number, a string, a set), or
  a record of two fields, stays TLC's error, as TLA⁺ does not say whether
  it is a pair (whether a string is a number).
- `<=>` between temporal formulas: TLC cannot handle it, as Manyan;
  with `-strict` it is checked, as §14.2.4 lists `≡` among the Boolean
  operators of a temporal formula.
- an operator whose body is a number or a string, as `LAMBDA x : 0`,
  passed to `BagOfAll` or `SortSeq`: TLC's Java gets that value and
  rejects it ("should be an operator"), as Manyan does; with `-strict`
  it is the operator.
- a label inside an `EXCEPT`: SANY rejects it ("Labels inside EXCEPT
  clauses are not yet implemented"), as Manyan does; with `-strict`
  Manyan takes it, as TLA⁺ does
  ([#131](https://github.com/soasme/manyan/issues/131)).
- `{e : x \in S}` whose `e` is a membership, as `{1 \in T : x \in S}`:
  the set of all `e`, `{TRUE}` there. SANY does not allow the form ("Form
  {a \in b : c \in d }") unless `e` is parenthesized, and nor does Manyan
  but with `-strict`.
- `{a, e \in S}` and `{<<1, 2>> \in S}`, with no colon: SANY takes them
  for binders and rejects them, as Manyan does; with `-strict` they are
  set enumerations whose last element is a membership, as is `{<<a, e>>
  \in S}` of names already defined.
- a `LET` in a function definition's bound, `f[x \in LET y == 1 IN {y}] ==
  e`: SANY takes the `LET`'s `==` for the definition's and rejects it, as
  Manyan does; with `-strict` it defines `f`.
- `INSTANCE M WITH <= <- G` for `CONSTANT _ <= _`: SANY looks the target
  up as it is spelled, misses `\leq`, and rejects it ("not a legal target
  of a substitution"), as Manyan does; with `-strict` `<=` and `\leq` are
  one operator.
- `RECURSIVE F(_)` then `LOCAL F(x) == ...`: SANY exports `F` to a
  module that extends or instantiates this one, the `LOCAL` ignored, and
  so does Manyan (CommunityModules' Bitwise defines `And` so). With
  `-strict` `LOCAL` hides it, as for any other definition. SANY rejects
  `LOCAL RECURSIVE F(_)`, as TLA⁺'s grammar does, with or without
  `-strict`.
- a specification of no variables whose initial predicate is `TRUE`,
  as `Init == TRUE` in `Spec == Init /\ [][Next]_<<>>`, or which has
  none: TLC drops the `TRUE` and finds no initial state, and so does
  Manyan; with `-strict` there is one, the state of no variables, which
  `TRUE` holds of, and `Next` and the invariants are checked from it.
- an instance's constant named as a conjunct of the specification or a
  property, as `I!D` with `D == c` in `I == INSTANCE M WITH c <-
  WF_x(Next)`: TLC looks `c` up without its substitute and stops ("The
  operator c ... cannot be used as a spec", or "as a property"), and so
  does Manyan where the substitute is more than a constant. With
  `-strict` the conjunct is the substitute: a fairness condition, a
  property, or a state predicate checked in the initial states.
- values *Specifying Systems* defines and TLC does not: a string is a
  sequence of characters (§16.1.10), so `DOMAIN "ab"` is `1..2`, and
  `Seq({})` is `{<<>>}`, so `Seq({}) = {<<>>}`; TLC fails on both, as
  Manyan does but with `-strict`.
- a string and a function: TLC fails on any comparison of the two, as
  Manyan does. A string is a sequence (§16.1.10), so with `-strict` it
  differs from a function whose domain is not `1..Len`, a record too:
  `"a" = <<>>`, `"" = <<1, 2>>` and `"a" = [a |-> 1, b |-> 2]` are
  `FALSE`, and `{"a", <<>>}` is a set of two, the string first. Whether `"a"` equals `<<"a">>`, or `""` equals `<<>>`,
  TLA⁺ leaves open, and that stays TLC's error.
- a non-Boolean operand of `/\`, `\/` or `=>`: TLC fails, as Manyan does.
  TLAPS defines `A /\ B` as `IF A THEN (IF B THEN TRUE ELSE FALSE) ELSE
  FALSE`, so with `-strict` a later `FALSE` decides `/\` whatever comes
  before it, a value of another kind or an error, and a later `TRUE`
  decides `\/` and `=>`: `0 /\ FALSE`, `(0 /\ 1) /\ FALSE` and
  `(1 \div 0 = 1) /\ FALSE` are `FALSE`, `0 \/ TRUE` and `0 => TRUE` are
  `TRUE`. `TRUE /\ 0` and `0 <=> TRUE` TLA⁺ leaves open, and stay TLC's
  error, as does an error nothing later decides.
- a finite set and an infinite one: TLC fails comparing them, as Manyan
  does. With `-strict` they are unequal, the finite one first: `{} = Nat`
  is `FALSE` and `{{}, Nat}` a set of two. The infinite ones it knows are
  `Nat`, `Int`, `STRING` and `Seq(S)` of `S` not empty.
- integers past 2^31 - 1: TLC reports an overflow, as Manyan does; with
  `-strict` they go on as TLA⁺'s do, so `2147483647 + 2` is `2147483649`
  and `2^64 - 1` is `18446744073709551615`, written so too. Past 64 bits
  `+`, `-`, `*`, `\div`, `%`, `^`, the comparisons, `Nat`, `Int` and the
  sets, functions and states that hold them take them, and so does a
  trace's `#bigint`; another operator, as `..` or `Len`, stops there. Past
  480 bits (`2^480 - 1` is the largest) `-strict` gives TLC's overflow
  error, never a wrong value. `-strict -integers 32` keeps TLC's 32.

- a property's safety parts, `[]P`, `[][A]_v` and a state predicate, of
  a specification with fairness: TLC checks them of `Init /\
  [][Next]_v`, the fairness left out, and so does Manyan, which reports
  a violation even where the fairness leaves no behavior to violate it,
  as of a specification that is not machine closed (*Specifying Systems*
  §14.1). With `-strict` they are checked on the state graph with the
  fairness, as the property's other parts are: `Spec == x = 0 /\
  [][x' = 1 - x]_x /\ WF_x(x' = 5)` has no behavior, so it satisfies
  `[](x = 0)`, and a violation is printed as a temporal property's, its
  cycle one the fairness allows. With a constraint, or `-simulate`, which
  cut the graph and may leave no fair behavior in it, `-strict` checks
  them as TLC does: on each state and step found, the fairness left out.
- a temporal property with `SYMMETRY`: TLC keeps one state of each orbit,
  and judges fairness and the property's parts there, so what names a
  permuted value moves from one value to another along a cycle. With `\A p
  \in P : WF_f(Up(p))` it reports a lasso that is not fair, which raises and
  lowers one `p` for ever while another could be raised; with other specs it
  misses a violation. TLC warns that this is dangerous. With `-strict` such
  a model is checked without the symmetry, on every state, which takes as
  much more time and memory as the orbits are large. A warning says so, in
  place of TLC's.
  Invariants and action properties alone keep the symmetry, unless the
  specification has fairness: its safety properties are then checked as
  liveness properties are (row 37).
- under a `VIEW`, several steps lead from a state back to itself: the
  stuttering one and those that change only what the view hides. Where the
  property has a temporal formula to track, TLC keeps one edge for them,
  and reads the fairness actions from the first such successor. A later one
  that is the fair step goes unseen (under a few of its fingerprint
  polynomials, `-fp`, TLC does see it), so `<>(x = 1)` holds of `x' = x /\ y'
  \in {0, 1}` with `WF` and `VIEW x`, though the behavior that flips `y`
  forever is fair and leaves `x` at 0. With `-strict` each of the steps
  counts, and the property is violated.
- a product or a record set with `Any` in it and an empty factor, as
  `Any \X {}` or `[n1 : Any, n2 : {}]`: TLC asks the factors in order
  whether each is empty, and refuses at `Any` ("Shouldn't call isEmpty() on
  value ANY"), as Manyan does. A set with an empty factor is empty whatever
  `Any` is, so with `-strict` `({"ref"} \X {}) = (Any \X {})` is `TRUE`.
  Whether `Any` itself is empty, which `[Any -> {}]` and `Any \X {1}` depend
  on, TLA⁺ leaves open (`Any` is `CHOOSE x : TRUE`), and that stays TLC's
  error.
- `Cardinality` of a record set or a product with an empty field after one
  TLC cannot enumerate, as `[n1 : Nat \ {0}, n2 : {}]`: TLC asks the fields
  in order whether each is empty, and fails at `Nat \ {0}`, as Manyan does.
  With `-strict` the set is empty, whatever its other fields are, and its
  cardinality is `0`. `ToString` of such a set, and of a set of functions
  with a domain TLC cannot count, fails in both modes: TLA⁺ has no
  `ToString`.
- `TLCEval` of a constant set of values that do not compare, as `{1, "a"}`:
  TLC normalizes the value of a constant argument outside any binding, to
  keep it, and refuses ("Attempted to compare string "a" with non-string"),
  as Manyan does. `TLC.tla` defines `TLCEval(v) == v`, so with `-strict`
  `1 \in TLCEval({1, "a"})` is `TRUE`. In an operator's parameter, a `LET`
  definition or a bound name TLC does not normalize, and neither does Manyan.
- a refusal of TLA⁺: TLC names what it cannot do, not what the user can.
  With `-strict` the error has a second line, `Manyan: this is ...`, under
  an unbounded quantifier or `CHOOSE`, one over a set that cannot be
  enumerated, a real number, and an `\EE`, `\AA` or `-+->` that is not
  checked. The exit status is TLC's.

### A simulated behavior under `VIEW` or `SYMMETRY` (#1207)

`-simulate` and `-generate` check temporal properties on each behavior. TLC
builds a graph of the behavior by fingerprint, so states that a `VIEW` or
`SYMMETRY` makes one are one node, with the values of the first of them, and
one step between two nodes, the first taken. The graph can then lack a step
the behavior took, or keep a node's state for a later one.

```tla
VARIABLE x
Start == x = 0
Step == x' = x + 1 \/ x' = x + 10
Hide == 0
Later == (x = 1) ~> (x = 1000)
```

With `VIEW Hide` and `PROPERTY Later`, `-simulate num=3 -seed 5 -depth 6`,
TLC's counterexample is `x = 0` and then stuttering, where `x = 1` never
holds. Manyan reports the same by default. With `-strict` it checks the
behavior's own states, and its counterexample reaches 1 and never 1000.

### An open difference that is not in `-strict`

[#222](https://github.com/soasme/manyan/issues/222), open, reports a
property that TLC refuses ("Temporal formulas containing actions must be of
forms...") where Manyan gives a verdict, with or without `-strict`: a
formula with an action that the constants remove, such as
`~(IF FALSE THEN []FALSE ELSE FALSE)` beside a property that otherwise
passes. Whether Manyan refuses as TLC does, or the case joins the list
above, is not decided. It is not counted in the table.

## When to use it

Use `-strict` when the question is what the specification means: a
property TLC refuses, a refinement through `\EE`, an error you suspect is
TLC's and not yours, or a specification you also hand to the prover or to
`manyan-sem`, where the two should agree. Use the default when the question
is what TLC would say: you compare a run with TLC's, or a team's CI is
TLC's.

A specification that TLC accepts and means the same by is unaffected. Most
of the rows are cases where TLC fails or refuses, so a specification that
runs on TLC mostly gives the same result under `-strict`. The exceptions
are the rows where TLC answers and TLA⁺ answers otherwise, such as rows
4, 5, 10, 15, 28, 31, 32, 37 and 62, and `-strict -lint` adds warnings.

## What it costs

On a model with no construct above, nothing measurable. A counter of 1
million states, 3 variables, took 0.44 s by default and 0.42 s under
`-strict` on one machine, one run each. That is not a benchmark.

Where it costs:

- Integers keep going past 64 bits, so arithmetic that overflows takes the
  big-integer path. A specification that stays within 64 bits does not. It
  is off with `-strict -integers 32`.
- `\EE` searches pairs of a state and the set of values `h` may have. It is
  an error past 1024 values of `h` after a behavior and past 2^24 pairs
  ([cost](ee-design.md#cost)).
- A safety property of a specification with fairness is checked on the
  state graph with the fairness, as a liveness property is, where TLC
  checks it state by state. I did not measure what that costs.
- A temporal formula with actions is checked in a tableau. Past 4096
  disjuncts in its normal form, or under a `VIEW`, the check
  keeps TLC's error.
- `-strict` does not check `\EE` under `SYMMETRY`, a `VIEW`, `-simulate`,
  `-dfid` or `-symbolic`.

`-workers` and `-strict` combine: the junction example in
`tests/spec/values/book_junction` gives the same output with `-workers 4`.
That is the one run made for this page. Whether every row holds under
every option is unconfirmed.
