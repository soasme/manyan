# Checking a model checker against TLA⁺

`manyan-sem`, from [lean/](../lean/README.md), is a reference semantics of TLA⁺
written in Lean 4 that runs. It follows *Specifying Systems* rather than
any checker's code, so it can check what a checker prints, whether that
checker is TLC, Apalache, Quint, Manyan or your own. Lean proves the
parts of `manyan-sem` that make up a verdict. The rest is listed under
[What is trusted](#what-is-trusted).

## Getting it

Each [release](https://github.com/soasme/manyan/releases) since 0.22.0
has `manyan-sem` for Linux (x86-64) and macOS (arm64), named `ref` up to
0.29.3. To build it yourself,
with [elan](https://github.com/leanprover/elan):

```sh
cd lean && lake build                # .lake/build/bin/manyan-sem
lake build Ref.Sound Ref.Choice Ref.Canon Ref.Lazy Ref.Mono Ref.Twin Ref.Fragment Ref.Behavior   # the proofs
```

## A counterexample

```sh
manyan-sem trace M.tla M.cfg TRACE [U]
```

`TRACE` is TLC's output as it is (the first trace in it), or a trace in
ITF, the JSON format Apalache, Quint and Manyan's `-run-dir` write. In
ITF, a variant is read as `Variant` of Apalache's `Variants` module
where `#meta.varTypes` gives its type.

```sh
java -cp tla2tools.jar tlc2.TLC M.tla > out.txt
manyan-sem trace M.tla M.cfg out.txt
```

It prints:

    states 7
    behavior                 the states start a behavior of the specification
    invariant NotSolved 7    NotSolved is false, first in state 7

A safety counterexample is right if it says `behavior`, and the invariant
the checker named is false at its last state. A liveness counterexample
is a lasso. It is right if it says `behavior`, `fair yes` and `property P
violated`. If it says `not a behavior K`, state K is not initial, or no
step of the specification leads to it: the checker is wrong. So it is if
it says `not a lasso J`: the lasso's last state cannot go back to state J.
A line `manyan-sem` cannot answer says `undefined` (TLA⁺ gives it no meaning,
such as a function applied outside its domain, or `+` in a module that
does not extend `Naturals`) or `unknown` (`manyan-sem` cannot compute it), with
why and at which state.

`ENABLED`, which fairness uses, ranges over the states the action
enumerates, as TLC enumerates them, or over `U` if given: a set of
records of the variables, such as `[x : 0..2]`, or the name of one in
`M`. Where an action cannot be enumerated, the lines that need it say
`unknown`.

## A verdict

```sh
manyan-sem model M.tla M.cfg [U]
```

searches the states of the specification and prints the number of
distinct reachable states, the search depth, the least depth at which
each invariant is violated or a deadlock is reached, and whether each
property holds, as `-continue` would find them. A checker should print
the same counts and depths. The states are enumerated from `x = e` and
`x \in S`, as TLC enumerates them, each one checked against what the
action means. Where an action cannot be enumerated, the answer is
`unknown`, never a missing state. With `U`, a set of records of the
variables, `manyan-sem` searches only the states of `U` instead, evaluating each
step against every one of them. `manyan-sem` is naive and slow, so it is meant
for small models. It checks the assumptions first, as TLC does, and prints
`assume FALSE` if one is false; where the configuration names no
behavior, they are all there is to check, and it prints
`assumptions hold`.

## Values

```sh
echo '{x \in 1..5 : x % 2 = 1}' | manyan-sem                      # {1, 3, 5}
printf '[f EXCEPT ![2] = 0]\t[f EXCEPT ![2] = 0]\n' | manyan-sem  # same, or differs: and the value
```

Lines on standard input are evaluated one at a time. `undefined` means
TLA⁺ allows any value there, as with `<<>>[1]`, so a checker may print
anything. `unknown` means TLA⁺ fixes the value but `manyan-sem` cannot compute
it. Manyan's `make fuzz-sem` sends `manyan-sem` random expressions together with
the values Manyan prints for them. A checker can be tested the same way.

## What is proved

- **Values.** The evaluator `manyan-sem` runs agrees with the definition of TLA⁺
  wherever it answers (`sem_agree`). Its `=` is equality of sets and
  functions, and `CHOOSE` depends on the set, not on how it is written
  (`eqSound_tie`, `choose_eq`).
- **Traces.** If a trace is accepted, it starts a behavior of
  `Init /\ [][N]_v`, and a lasso is a behavior (`accepts_behaves`,
  `lasso_behaves`). Formulas are decided on the lasso as their meaning
  over behaviors says (`holdsOnLasso_iff`). `WF` and `SF` mean what
  *Specifying Systems* says they mean (`wf_iff`, `sf_iff`). A lasso
  `validate` accepts is a fair behavior that violates the property
  (`Model.validate_sound`). Each violation `manyan-sem model` reports is one,
  or a state outside the constraints that violates the property's `[]P`
  or `[][A]_v` (`Model.check_violated`).
- **Temporal formulas.** The formula a property is checked by holds of a
  behavior just where the property does, with `[]`, `<>`, `~>`, `WF` and
  `SF` as *Specifying Systems* defines them (`toLtl_sat`). Where `manyan-sem
  model` says a property holds, it holds of every run it searched that
  satisfies the specification (`Model.check_holds_spec`).
- **Search.** Level `k` of the search holds the states reachable in `k`
  steps and in no fewer. The states counted are the reachable states,
  each once (`Model.states_exact`). The depth reported for an invariant
  or a deadlock is the least position at which some behavior violates
  it, and no behavior violates what is not reported (`explore_*`,
  `firstBad_*`, `Model.explore_eq`). The states checked outside the
  constraints are exactly the initial states and the steps the
  constraints rule out (`Model.outside_exact`). An invariant reported
  violated at depth `d` is false at a state reachable in `d - 1` steps,
  or at one of those outside the constraints found at `d`
  (`Model.check_invariant_witness`). A deadlock reported at depth `d` is
  a state of level `d - 1` the action allows no step from
  (`Model.check_deadlock`, `Model.moves_iff`).
- **Enumeration.** Where it answers, the successors of a state, and the
  initial states, are exactly the states the action or the initial
  predicate allows, each of values with nothing kept unevaluated: none
  left out, none added (`Model.steps_iff`, `Model.initStates_iff`). A
  state is a deadlock exactly when the next-state action allows no step
  from it (`Model.moves_iff`).
- **Properties that hold.** Where `manyan-sem model` says a property holds, no
  run of the system it searched, from an initial state and step by step,
  satisfies the fairness and violates the property
  (`Model.check_holds`, by `Model.violatedIn_false`): each such run is a path of the state graph
  (`graph_path`), and where the tableau's search finds no fair cycle,
  what it built is checked, and then no path satisfies the formula
  (`tableau_none`). Tarjan's algorithm is checked, not proved.

## What is trusted

- The parser. Nothing proves it reads a module the way SANY does. It
  is tested against TLC instead: `make fuzz-layout` (bulleted `/\` and
  `\/` lists under IF, CASE, LET and quantifiers), `make fuzz-notation`
  (the precedence of the infix operators a module may define),
  `make fuzz-modules` (EXTENDS, INSTANCE, LOCAL, RECURSIVE),
  `make fuzz-config` (configurations in the forms people write),
  `make fuzz-traces` (counterexamples as TLC prints them),
  `make fuzz-itf` (counterexamples as Manyan writes them in ITF) and
  `make fuzz-sem` (expressions with parentheses dropped, read as SANY
  reads them).
- Reading a trace: the values in TLC's output and in ITF.
- The translation of a temporal formula into the logic `Ltl.Sat`
  interprets.

[lean/README.md](../lean/README.md) explains where `manyan-sem`'s answers
differ from TLC's and why. When they differ on a verdict, the semantics
is right.
