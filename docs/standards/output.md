# The Manyan Output Specification

Version 0.1, for Manyan 0.24.0. What Manyan prints.

## Contents

- [1 Scope](#1-scope)
- [2 Conformance](#2-conformance)
- [3 Streams](#3-streams)
- [4 Exit status](#4-exit-status)
- [5 Model checking](#5-model-checking)
- [6 Simulation](#6-simulation)
- [7 Symbolic checking](#7-symbolic-checking)
- [8 Type checking](#8-type-checking)
- [9 Linting](#9-linting)
- [10 Formatting](#10-formatting)
- [11 Tool output](#11-tool-output)
- [12 Differences](#12-differences)
- [13 Versions](#13-versions)
- [14 Exclusions](#14-exclusions)

## 1 Scope

This Specification defines what Manyan prints for each outcome of each
mode (model checking, simulation, `-symbolic`, `-typecheck`, `-lint`,
`-fmt`): each message and its wording, where it comes, the form of a
state, a trace and a lasso, the counts, and the exit status.

What a specification means, and so which verdict, which states and which
counterexample, is not decided here: it is the [Standard](tla2.md)'s, and
`manyan-sem`'s ([reference.md](../reference.md)). This Specification says how
they are written. "Standard §N" below is a section of the Standard.

Version 0.1 is what TLC 1.8.0 (tla2tools, commit ee917f6) prints for
model checking and simulation, what its SANY prints for `-lint`, and what
Apalache 0.63.0 prints for `-typecheck`, with the differences of §12.
From here it changes by a new version of itself (§13), not by a new
version of TLC or Apalache.

## 2 Conformance

Manyan conforms when, for every test, it prints the normalized output
(§3.2) this Specification gives and exits with the status it gives. The
tests' expected outputs (`tests/spec`, `tests/lint`, `tests/symbolic`,
`tests/typecheck`, `tests/fmt`) are instances of it.

The expected outputs are written from Manyan (`make bless`), so a change
to one is a change to this Specification (§13). TLC, SANY and Apalache run
the same tests as cross-checks. Where one of them prints otherwise, the
difference is a decision §12 lists, or a bug: in Manyan, in this
Specification, or in the tool.

## 3 Streams

### 3.1 What is printed

Everything is printed on standard output, in the order it happens. The
first line is `manyan version V`, but for `-fmt` (§10). Standard error
has only a command line Manyan cannot run, as `manyan: unknown option
-x`, with exit status 255; as a check starts, a warning where `-workers`
asks for more processes than it can take (`manyan: warning: with -dump,
one process checks the model, ...`), or `-coordinator` cannot share the
check (`manyan: warning: with -dump, the coordinator checks the model
alone`); as workers that joined leave, a line for each; and, past a
minute of a search, one line if the workers gave back most of the
states. The output on standard output is the same with any workers,
forked or joined.

TLC's banner and its lines of the run's stages, times and progress
(`Running ...`, `Parsing file`, `Semantic processing`, `Starting...`,
`Computing initial states...`, `Progress(...)`, `Checking temporal
properties for ...`, `Finished checking temporal properties`, the average
outdegree, `Finished in`) are not
printed, but with `-tool` (§11), and for `Progress(...)`, which a search
prints each minute after its first. Nor are SANY's (`Parsing file`,
`Semantic processing of module`, `Linting of module`).

A search that finds no error ends, as TLC's, with its estimates that two
distinct states had one fingerprint:

```
  Estimates of the probability that TLC did not check all reachable states
  because two distinct states had the same fingerprint:
  calculated (optimistic):  val = 1.1E-10
  based on the actual fingerprints:  val = 1.2E-10
```

The first is n × (g − n) / 2⁶⁴, of n distinct states and g generated, and
is TLC's to its digits where the counts are. The second is 1 over the
least distance between two of the fingerprints found: the line is TLC's,
but the value is of Manyan's fingerprints. As TLC, it is left out where
the first is below 1E-10, except with `-dfid`.

### 3.2 Normalized output

Normalized output is the standard output with these lines removed: the
version and start-up banner, `Parsing file`, `Semantic processing`,
`Starting...`, `Computing initial states...`, `Computed N initial
states...`, `Progress(...)`, `Checking temporal properties for`,
`Finished checking temporal properties`, `Implied-temporal checking`,
`Finished in`, a simulation's `Progress: N states checked.`, `The number
of states generated:` and `Simulation using seed`, the average
outdegree and the fingerprint-collision report. (A test of `tests/spec`
with a line `\* estimates` keeps the report, without the second value.) The block that begins
`Error: The error occurred when TLC was evaluating the nested
expressions` is kept, but for the tests `tests/spec_runner.py` lists in
`NESTED_KNOWN`, whose positions Manyan does not yet print as TLC, and a
fuzzer's models. Timestamps are removed from `Finished
computing initial states`, and runs of blank lines are one blank line.
When parsing or semantic analysis fails, the normalized output is the
single line `Error: Parsing or semantic analysis failed.`: the
diagnostics before it are §9's, and `-lint`'s tests compare them. The
exit status follows as a final line
`exit N`.

## 4 Exit status

| Status | Meaning |
|---:|---|
| 0 | no error; for `-lint`, `-fmt` and `-typecheck`, a correct module |
| 1 | as TLC: a state it cannot find again by its fingerprint, or a warning made an error (`-messagesAsErrors`) that ends a liveness check |
| 10 | an assumption or a postcondition (Standard §10.9) is false or fails |
| 11 | deadlock |
| 12 | an invariant is violated |
| 13 | a temporal or action property is violated |
| 14 | an `Assert` failed |
| 75 | an evaluation error |
| 76 | an invariant is not a state predicate, or cannot be evaluated in a state the search reached |
| 77 | a temporal property is a tautology |
| 120 | `-typecheck`, `-symbolic`: a type error |
| 124 | the check ran out of the time `-timeout` gave it: no verdict |
| 125 | the check ran out of the memory `-memory` gave it: no verdict |
| 150 | the module does not parse or fails semantic checks |
| 151 | the configuration names what the spec does not have, or a constant invariant that is not `TRUE` |
| 255 | another error: a command line Manyan cannot run, a configuration that does not parse, a typing input error, an error TLC reports as unexpected |

Which error has which status is §5.2's table. 124 and 125 are Manyan's,
of neither TLC nor Apalache. Their report is one line and the counts so
far, or a simulation's (§5): `Error: The check ran out of time: -timeout
gave it S seconds.` or `Error: The check ran out of memory: -memory gave
it N MB.`, S and N as C's `%g`, N in MiB. Neither follows `No error has
been found`.

## 5 Model checking

### 5.1 Results

Output printed by `Print` and `PrintT` while assumptions are checked comes
first. Then

```
Finished computing initial states: N distinct states generated.
```

or, when the initial predicate produced some state more than once,
`Finished computing initial states: G states generated, with N of them
distinct.`

and, for a correct model,

```
Model checking completed. No error has been found.
N states generated, M distinct states found, 0 states left on queue.
The depth of the complete state graph search is D.
```

A violation prints its error (§5.2), then, if there is a trace,
`Error: The behavior up to this point is:` and the trace, then the counts.
Each state of a trace is `State i: <Action line l1, col c1 to line l2, col
c2 of module M>` (`<Initial predicate>` for the first) followed by the
state as a junction list `/\ v = value` of its variables in TLC's order
(below), a single variable without the bullet, and a blank line. The action
is named by the definition the step's disjunct belongs to, with the
values of its constant arguments, `<Inc(1,2) ...>`, and located by that
disjunct. A definition seen through an instance that substitutes, as SANY
substitutes each declared name it does not, is one action, `I!A`, located
at the `INSTANCE` statement; a step of a specification's `[][N]_v` that
is no definition is `Action`, there too through such an instance. In a
simulation the initial predicate is named and located likewise.

With an `ALIAS`, each state of a trace, a counterexample, a simulated
behavior, or an initial state that violates an invariant or property is
printed as the alias's value on the step from it to the state after it,
the last state's to itself and a cycle's last to the state it goes back
to, with `TLCGet("level")` the state's number: a record is printed as the
state, its fields as variables in the order its constructor gives them,
any other value leaves the state as it is. TLC resolves the alias as it
prints a state, so an undefined name, a constant, or one with parameters
is, like an error evaluating it, printed as a variable `_ALIASEvalError`,
a string of the error's message, after the state's variables.

A record's field `_format`, a string, is the Java format each other field
is printed with, as `String.format(_format, name, value)` with the value
as TLC prints it: `%s` and `%S`, with the flag `-`, a width, a precision
and an argument index `n$`, `%b`, `%h`, `%n` and `%%`. Any other
conversion, or a third argument, is Java's exception, which ends the
trace before the state's number as an error building it does (below).

TLC builds a trace by evaluating Init, and Next from each state, until it
finds the state, so what they print is printed again as the trace is
printed. After a deadlock, a violated invariant or action property, or a
successor not completely specified, it builds the trace once more, for the
postconditions (Standard §10.9), before the counts; so too after an error in Next on a state
with no successor generated before it, when deadlock is checked. An error
building a state ends the trace there, reported as `Error: TLC threw an
unexpected exception.` with `tlc2.tool.EvalException` and its message.

TLC's order of the variables is the reverse of the order in which SANY's
context of the root module, a `java.util.Hashtable`, enumerates them. The
table holds the names of SANY's 72 built-in operators, put in reverse
order of their definition, then the module's symbols in the order SANY
meets them: those of each extended module that are not LOCAL, in that
module's order; then, in the module's text, each declared or defined name,
the name of a RECURSIVE operator where it is declared, the name of a named
theorem or assumption, and the name of a nested module. An instance puts
the definitions of the instantiated module, then its named theorems and
assumptions, as that module's own table enumerates them; a named instance
`I` puts each as `I!Op`, its module instances too, then `I`. A name's hash
is Java's `String.hashCode`; the table starts with 11 buckets, puts a new
entry at the head of its bucket, and when it holds three quarters of its
capacity it grows to twice plus one, moving entries from the last bucket
to the first, each to the head of its new bucket. It enumerates the
buckets from the last to the first, each from its head.

A liveness counterexample is introduced by `Error: Temporal property P was
violated.` and `Error: The following behavior constitutes a
counter-example:`; it ends with `Back to state i: <Action ...>` when it
loops back to state `i`, or `State n: Stuttering` when it stutters forever.

### 5.2 Errors

| Situation | First line | Exit |
|---|---|---|
| assumption false | `Error: Assumption line l, col c to line l2, col c2 of module M is false.` | 10 |
| assumption fails to evaluate | `Error: Evaluating assumption line ... of module M failed.` | 10 |
| postcondition false, after the search | `Error: Postcondition P at line ... of module M is false.` | 10 |
| postcondition fails to evaluate, after the search | `Error: Evaluating postcondition P at line ... of module M failed.` | 10 |
| deadlock | `Error: Deadlock reached.` | 11 |
| invariant fails in an initial state | `Error: Invariant Inv is violated by the initial state:` | 12 |
| invariant fails | `Error: Invariant Inv is violated.` | 12 |
| action property | `Error: Action property P is violated.` | 13 |
| temporal property | `Error: Temporal property P was violated.`, P each PROPERTY the counterexample violates (`Temporal properties P and Q were violated.`) | 13 |
| `Assert` | `Error: The first argument of Assert evaluated to FALSE; the second argument was:` | 14 |
| successor not specified | `Error: Successor state is not completely specified by the next-state action. The following variable is not defined: v.`; with several actions, `by action A of the next-state relation` | 75 |
| invariant not Boolean | `Error: TLC expected a boolean value, but did not find one. ...` | 75 |
| constraint defined as a number or string | TLC's `ClassCastException`: `Error: class tla2sany.semantic.OpDefNode cannot be cast to class tlc2.value.impl.Value (...)`, then `While working on the initial state:` and the state | 75 |
| error evaluating an invariant in an initial state | the evaluation message, then `While working on the initial state:` and the state | 75 |
| error computing a function constructor in full (Standard §6.6) | the evaluation message (and the trace, in an action), then `Error: TLC was unable to fingerprint.`, a blank line, `Fingerprint Stack Trace:`, TLC's call stack as it evaluates Init or Next again, outermost first, as `0. Line l1, column c1 to line l2, column c2 in M` (through an instance that substitutes, the `INSTANCE` statement after the call, the call left out for a part of the `SPECIFICATION`; `UNION {S}` with its set `{S}`), then the constructors entered within its innermost expression (without a call stack, the constructors being computed, innermost first, numbered down to `0) line l1, col c1 to line l2, col c2 of module M`), a blank line, `Reason:` and the message again | 75 |
| fingerprinting an initial state that holds a function over an infinite domain | `Attempted to compute the number of elements in the overridden value Nat.` (TLC's error counting the domain), then `While working on the initial state:` and the state | 75 |
| error evaluating a constraint or action constraint on a successor | `Error: TLC threw an unexpected exception.`, the evaluation message, and the trace to the successor | 75 |
| error fingerprinting a successor | `Error: TLC threw an unexpected exception.`, the message, the trace to the state, then, seeking the successor again by equality, the exception again for a value TLC has no fingerprint for (`Nat`), or TLC's `NullPointerException` for a set it cannot compare | 75 |
| error evaluating an invariant in a new state | `Error: Evaluating invariant Inv failed.`, the evaluation message, and the trace to the new state | 76 |
| other error evaluating an action | the evaluation message (below), with the trace to the state | 255 |
| no next-state action, and no invariant or property | `Finished computing initial states: ...`, then `Error: No next state actions defined to generate successor states from.` | 75 |
| a property part that is an action not under `[]` | `Error: The formula P at L is an action-level formula (i.e., it contains no temporal operators). ...`, the part named as properties are (Standard §10.5), advising `[]` for `[A]_v`, `[]<>` for `<<A>>_v`, `[][A]_v` otherwise | 151 |
| the fairness and the negated properties' disjunction with more than 2^31 - 1 disjuncts in TLC's disjunctive normal form, which does not reach under temporal operators, an `SF` two and a `WF` one | `Error: TLC cannot handle the temporal formula because it exceeds the maximum supported size in disjunctive normal form.`, before checking | 255 |
| every temporal property's negation FALSE by its constants alone (`<>P \/ (1 = 1)`), `FALSE` folded through `/\`, `\/` and `<>` but not `[]`, in model checking | `Error: Temporal formula is a tautology (its negation is unsatisfiable).`, before checking | 77 |
| constant not assigned | `Error: The constant parameter K is not assigned a value by the configuration file.` | 151 |
| an invariant with primes or temporal operators, checked before the configuration's other names | `Error: The invariant Inv is not a state predicate (one with no primes or temporal operators).`, then `To check a temporal formula, use PROPERTY Inv instead.` | 76 |
| a constant invariant, property, constraint or action constraint, other than a literal, that is not `TRUE` (one that is is dropped); constant as TLC bounds levels, every argument of a call counting, used or not | `Error: The invariant of Inv is equal to v`, `property`, `constraint` or `action constraint` for the others | 151 |
| a temporal formula evaluated as a predicate or action | `Error: TLC encountered a temporal formula ([]A) when evaluating a predicate or action.`, the operator as `[]A`, `<>A`, `a ~> b`, `a -+-> formula`, `WF`, `SF`, `\EE` or `\AA` | 75 |
| action composition `A \cdot B` | `The current version of TLC does not support action composition.` | 75 |
| configuration names an undefined operator | `Error: The initial predicate Op specified in the configuration file` | 151 |
| parse or semantic error | `Error: Parsing or semantic analysis failed.` | 150 |
| a decimal in the spec (Standard §3.5) | `Error: TLC can't handle real numbers.` and the decimal as written | 151 |
| a numeral above 2^31 - 1 (Standard §3.5) | `Error: TLC can't handle a number this big.` and the numeral | 255 |
| a property TLC cannot check, such as `\EE x : F` or `\AA x : F` | `Error: TLC cannot handle the temporal formula` and its location, before checking | 255 |

The evaluation messages, as the line after `Error: Evaluating assumption`
or as the first line of an action error:

| Situation | Message |
|---|---|
| `a \div 0`, `a % 0` | `The second argument of \div is 0.` |
| `a \div b` with `b < 0` | `The second argument of \div should be a positive number, but instead it is:` / `b` |
| `0 ^ 0` | `0^0 is undefined.` |
| result outside 32 bits | `Overflow when computing a+b` (the operator and operands) |
| `f[a]` outside `DOMAIN f` | `Attempted to apply function:` / `f` / `to argument a, which is not in the domain of the function.` |
| `t[i]` for a tuple `t` | `Attempted to apply tuple` / `t` / `to integer i which is out of domain.` |
| `r["f"]` for a record `r` | `Attempted to apply the record` / `r` / `to nonexistent record field f.` |
| `r.f` for a record `r` | `Attempted to select nonexistent field "f" from the record` / `r` / location |
| `f[a]` for a lazy `f` (Standard §6.6) | `In applying the function` / `f,` / `the first argument is:` / `a` / `which is not in its domain.`; with several bounds, `the argument number k is:`, or `the argument list is:` and `which does not match its formal parameter.` when `a` is not a tuple. Where `f[a]` is part of an action or the initial predicate (Standard §10.2), TLC binds `a` itself and reports a RuntimeException: `which` follows `a` on its line, but on the next for a tuple pattern among several bounds, the location of `f` follows, and an `a` that is no tuple for several bounds is `Attempted to apply a function to an argument not in its domain.` |
| `CHOOSE` with no witness | `Attempted to compute the value of an expression of form` / `CHOOSE x \in S: P, but no element of S satisfied P.` |
| `CASE` with no true guard | `Attempted to evaluate a CASE with no conditions true.` |
| `1 = "a"` | `Attempted to check equality of integer 1 with non-integer:` / `"a"` |
| `<<>> = {}` | `Attempted to check equality of the function << >> with the value:` / `{}` |
| a non-Boolean `/\` operand | `Attempted to evaluate an expression of form P /\ Q when P was` / `an integer.` |
| quantifier over `Nat` | `TLC encountered a non-enumerable quantifier bound` / `Nat.` |
| `+`, `-`, `*`, `\div`, `%`, `^`, `..` of a non-integer | `Cannot cast tlc2.value.impl.BoolValue to tlc2.value.impl.IntValue`, naming the class TLC keeps the value in |
| `x \in v` for a value `v` that is not a set | `Attempted to check if the value:` / `x` / `is an element of the integer 2` (or `the string`, `the boolean`, `the function`); for a tuple, `Attempted to check set membership in a tuple value.`; for a record, `Attempted to check if element:` / `x` / `is in the record:` / `v` |
| a value of the wrong kind in `Seq(S)`, `SUBSET S`, `[S -> T]`, `[a : S]`, `S \X T` | TLC's message for that set, such as `Attempted to check if non-record` / `x` / `is in the set of records:` / `S` |
| comparing `Nat`, `Int`, `STRING` or `Seq(S)` with another set | `Attempted to compare overridden value Nat with non-overridden value:` / `S` |
| enumerating or counting a set with an infinite part | TLC's message for the part, such as `Attempted to compute the number of elements in the overridden value Nat.` |

An error inside an operator of Standard §8, which TLC implements in Java, such as
in the test of `SelectSeq`, follows a preamble for each such operator it is
inside, outermost first: `Attempted to apply the operator overridden by the
Java method` / its signature, as in `public static tlc2.value.impl.Value
tlc2.module.Sequences.SelectSeq(tlc2.value.impl.Value,tlc2.value.impl.Value),`
/ `but it produced the following error:`. The location of the inner error,
if any, ends the message. Errors that TLC raises as `EvalException`s, which
are those the operators of Standard §8 raise about their own arguments, have no
preamble.

A message that names an expression is followed by its location, `line l,
col c to line l2, col c2 of module M`.

### 5.3 Trace specs

At an error with a behavior, model checking and simulation write a trace
spec beside the specification, as TLC does, and print, after the counts,

```
Trace exploration spec path: ./M_TTrace_N.tla
```

N being the seconds since 1970 when the check started. The line is not
compared (§3.2).

## 6 Simulation

A simulation (Standard §10.8) prints `Computed N initial states...` and
`Finished computing initial states: ...` (§5.1), then, if a behavior
violates something, the error and the behavior as model checking prints
them (§5.2), each state labeled with the action that took it, the first
with the initial predicate's name and location. It ends with three lines:

```
Progress: N states checked, T traces generated (trace length: mean=M, var(x)=V, sd=D)
The number of states generated: N
Simulation using seed S and aril A
```

`Progress` comes first when no error was found, last after one. The
counts and the seed are not compared (§3.2). After an error the trace spec
line follows (§5.3).

## 7 Symbolic checking

`-symbolic` prints as model checking does (§5): an error and its
behavior, or a lasso ending `Back to state i: ...` for a temporal
property, but no `Finished computing initial states` line and no counts.
When nothing is violated it prints

```
Model checking completed. No error has been found in behaviors of up to N steps.
```

and exits with 0. A violation exits with model checking's status (§4):
11, 12 or 13. With `-max-error N`, each violation is printed in turn. A
behavior whose replay fails to evaluate `Init`, a step, the invariant or
the property is reported as model checking reports that error, with the
behavior up to it (all of it, for a property), and its status: 75, 76
for an invariant past the initial state, or 255 for an error inside a
standard module's operator, as TLC's in Java.

A specification it refuses ([manual](../manual.md#symbolic-checking-experimental))
prints one error, as model checking prints errors, with TLC's status for
it, or the type checker's report (§8).

## 8 Type checking

`-typecheck M` prints `Type checking M.tla`, then Apalache's verdict:

```
 > Your types are purrfect!
Type checker [OK]
```

with exit status 0, or each error as `[M.tla:l1:c1-l2:c2]: message`, the
definitions whose type could not be computed as `[M.tla:...]: Error when
computing the type of D`, then

```
 > Snowcat asks you to fix the types. Meow.
Type checker [FAILED]
```

with exit status 120. A missing or unreadable annotation is `Typing input
error: message`, exit status 255. `-symbolic` type checks first and prints
the same, without the `Type checking` line. Which modules have which
outcome is the [Type Annotation Standard](types.md)'s.

## 9 Linting

`-lint` prints what SANY prints, without its banner and progress (§3.1),
and nothing more when the module is correct (exit status 0).

A syntax error is

```
***Parse Error***
Encountered "====": unexpected token at line 3, column 1 in P.tla
```

and semantic errors a block per module processed, its count of all the
errors so far, each error its location and message, separated by blank
lines:

```
Semantic errors:

*** Errors: 2

line 2, col 6 to line 2, col 6 of module Bad

Unknown operator: `Y'.
```

Warnings come as SANY's `*** Warnings: N` block, and a PlusCal
translation out of date as `Warnings (N) during syntax parsing of M.tla:`.
Any error ends the output with `Error: Parsing or semantic analysis
failed.` and exit status 150. Model checking prints the same before it
stops (§5.2), and its normalized output keeps only that last line (§3.2).

## 10 Formatting

`-fmt M.tla` prints the module and nothing else: no version line. The
layout is Manyan's own, one for every module, and keeps the module's
comments and proofs and its meaning; formatting the output again prints
it unchanged. A module that does not parse prints its error as `-lint`
does (§9), exit status 150.

## 11 Tool output

With `-tool`, each message is framed as TLC frames it for the Toolbox:

```
@!@!@STARTMSG 2190:0 @!@!@
Finished computing initial states: 1 distinct state generated at 2026-12-10 01:25:57.
@!@!@ENDMSG 2190 @!@!@
```

The first number is TLC's code for the message (its class `EC`), the
second its class: 0 information, 1 error, 2 TLC bug, 3 warning, 4 a state
of a trace. A state of a trace is numbered `i: ` instead of `State i: `.
The lines §3.1 leaves out are printed, as messages, and a time is the
local time. Output a specification prints, as with `Print`, is not
framed. The two messages of a limit (§4) have the codes 124 and 125, the
exit statuses, which TLC gives no message, and class 1.

## 12 Differences

Where Manyan's output differs from TLC's, SANY's or Apalache's by
decision:

- TLC's banner, stage, timing and progress lines are not printed but with
  `-tool`, or a search's progress past its first minute (§3.1); the first line is `manyan version V`.
- `-symbolic` prints counterexamples in TLC's form, not Apalache's, and
  exits with TLC's statuses (§7); Apalache's `.tla` and `.json`
  counterexamples are not written.
- The trace spec's behavior in Java's serialization (`M_TTrace_N.bin`) is
  not written (§5.3).
- Where TLC's or Apalache's verdict is wrong by TLA⁺'s semantics, the
  test says why in a line `\* semantics: WHY`, and the runners require
  the tool to differ there (the manual lists these).

Where it differs by a gap, not yet closed, is in the manual's known gaps
([manual](../manual.md)).

## 13 Versions

- 0.1 (Manyan 0.24.0): TLC 1.8.0's, SANY's and Apalache 0.63.0's output,
  with §12's differences.

A change to what Manyan prints is a new version of this Specification,
listed here with what changed, and the tests' expected outputs change
with it.

## 14 Exclusions

Not covered: the files Manyan writes (`-dump`, `-dumpTrace`, the trace
spec's contents, `-simulate file=`, ITF), which are TLC's and Apalache's
formats; `-coverage`'s statistics; `-h`'s usage text; the library's
results (`manyan.h`), Python's and JavaScript's; and MCP's.
