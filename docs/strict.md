# `-strict`: TLA⁺'s meaning where TLC's differs

This page describes Manyan 0.35.0. The full list of differences is in the
manual's [TLA⁺ or TLC: -strict](manual.md#tla-or-tlc--strict); the table
below summarizes it, one row for each.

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
| 5 | `ENABLED` in an instance † | binds the instance's variable by name | as TLC | §17.8's expansion | §17.8; #170 |
| 6 | A typed model value, `p_1` | type by its letter; error on other types | as TLC | unequal to every other value | every model value is |
| 7 | A user module named as a standard one | TLC's Java operators | as TLC | the module's own definitions | the module is what it says |
| 8 | `[][Next]_v` with a variable missing from `v` † | warns, explores `Next` alone | as TLC | exit 151 | exploring `Next` alone can miss a violation |
| 9 | A simulation's counterexample to a temporal property | the first states, stuttering at the end | as TLC | the lasso | a behavior with the cycle |
| 10 | A cycle that returns to its first state | prints it stuttering there | as TLC | goes back to that state | stuttering there may break fairness |
| 11 | Constant parts of a temporal formula | evaluates each, fails if one fails | as TLC | as `/\` and `IF` define them | `<>(FALSE /\ Head(<<>>) = 1)` is violated, not an error |
| 12 | Actions in a temporal formula † | "must be of forms `<>[]A` or `[]<>A`" | as TLC | `<><<A>>_v` and `[][A]_v` anywhere | #151 |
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
| 31 | `a \div b`, `b <= 0` | floors | as TLC | stops, as at `b = 0` | Integers defines it by `CHOOSE`; the value is unknown |
| 32 | `BagIn(e, B)` where `B` is no bag | count above 0 | as TLC | `e \in DOMAIN B` | Bags defines it so |
| 33 | A string compared with a function or record † | fails | as TLC | `FALSE` | a string is a sequence, §16.1.10 |
| 34 | A non-Boolean operand of `/\`, `\/`, `=>` | fails | as TLC | a later `FALSE` or `TRUE` decides | TLAPS defines `A /\ B` by `IF` |
| 35 | A finite set compared with an infinite one | fails | as TLC | unequal | they have different members |
| 36 | An integer past 2^31 - 1 † | overflow | as TLC | goes on, to 480 bits | the integers are unbounded |
| 37 | A safety property of a specification with fairness | checked without the fairness | as TLC | on the fair graph | §14.1 |
| 38 | A fairness condition that adds safety (`-lint`) | no warning | as TLC | `-strict -lint` warns | §8.9; #153 |

Rows 1 to 37 are the manual's list, split where one item covers two
constructs. Row 38 is `-strict -lint`, which the manual describes under
[Machine closure](manual.md#machine-closure--strict--lint). The manual's
rule is that each difference has a test pair (the tree has 90 `_tlc`
twins). I did not check that every row has one, so that is unconfirmed.
Row 1's tests are derived by hand, as `manyan-sem` does not decide `\EE`.
Row 38's TLC column, that TLC does not warn, is unconfirmed too.

Where `-strict` does not yet give `manyan-sem`'s value, it gives TLC's
error. An integer past 480 bits, or one past 64 bits given to an operator
that is not arithmetic or a comparison, is such a case.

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
4, 5, 10, 15, 28, 31, 32 and 37, and `-strict -lint` adds warnings.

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
  disjuncts in its normal form, or under `SYMMETRY` or a `VIEW`, the check
  keeps TLC's error.
- `-strict` does not check `\EE` under `SYMMETRY`, a `VIEW`, `-simulate`,
  `-dfid` or `-symbolic`.

`-workers` and `-strict` combine: the junction example in
`tests/spec/values/book_junction` gives the same output with `-workers 4`.
That is the one run made for this page. Whether every row holds under
every option is unconfirmed.
