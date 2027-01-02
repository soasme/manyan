# `\EE` under `-strict`: design

`\EE h : F` hides `h`. A behavior satisfies it when, after adding
stuttering steps, some values of `h` along it make `F` hold: Lamport's
definition (49) in *The Temporal Logic of Actions*, and the precise definition of his
[Hiding, Refinement, and Auxiliary Variables](https://lamport.azurewebsites.net/tla/hiding-and-refinement.pdf)
§2, which adds and removes stuttering steps before assigning `h`;
*Specifying Systems* p. 315 says it in prose (the formula on p. 316 adds no
steps, and is not followed). TLC has no check for it.

## Scope

`F` is a conjunction of initial predicates, `[]P` and `[][A]_v`, through
definitions, instances and further `\EE`: a safety property. `h` takes
finitely many values after any finite behavior. Everything else is an
error, never a verdict.

## Algorithm

Search the finished state graph breadth first with nodes `(s, H)`, `H` the
values `h` may have after the behavior that led to `s`.

1. For an initial state `s`, `H` is the values the initial predicates give,
   closed under step 3.
2. For a step `s -> t`, `H'` is every `h'` with `(s, h) -> (t, h')` allowed
   by the `[A]_v`, for `h` in `H`, closed under step 3.
3. `h` may step while the rest stutters: add every `h'` with
   `(t, h) -> (t, h')` allowed, until no more.
4. Values that fail a `[]P` are dropped. `H` empty: violated.

It decides the property. If every prefix of a behavior leaves `H` nonempty,
the tree of hidden histories over it is infinite and finitely branching,
so by König's lemma it has an infinite path: `h` for the whole behavior.
The fairness of `Spec` is not looked at, which is right only if `Spec` is
machine closed: then the finite behavior that empties `H` starts a fair
one. So with fairness every condition must be `WF` or `SF` of a subaction
of `Next`, which is checked on the graph (every step of the condition's
action from each state is a `Next` step), and there may be no constraint;
else `\EE` is refused.

The values come from Manyan's next-state generator: the hidden identifiers
are variables of the state that only this check has, and the visible
variables are given before `F` is read, so `F` is evaluated as a
next-state action is, assigning what is left.

## Counterexample

The shortest behavior after which no value is left, printed as TLC prints
an action property's, under `Temporal properties were violated: NAME.`
(exit 13). The values of `h` are not printed: none satisfy `F`.

## Cost

`Spec => \EE h : F` asks whether the visible behaviors of `Spec` are among
those of a nondeterministic automaton, `F` with `h` projected away:
language inclusion. For a safety `F` it takes the subset construction
above, whose nodes are at most the states times the subsets of `h`'s
values, exponential in their number. With liveness it takes the complement
of a Büchi automaton, worse again. Lamport's §5 gives this as why TLC is
unlikely ever to check `\EE`. So the check is for a safety `F` and a small
finite domain of `h`, and past a bound it stops with an error:

- 1024 values of `h` after one behavior. A counter stepping while the rest
  stutters is unbounded, though `\EE` may hold by never stepping it; that
  is reported, not decided.
- 2^24 nodes.

## Limits

- No `WF`, `SF` or `<>` in `F`, and none is planned. The way to check
  liveness of a spec with hidden variables is a refinement mapping, with history, prophecy and
  stuttering variables where `h` is not a function of the state (the note's
  §4), checked as any property.
- No `\AA`, `SYMMETRY`, `VIEW`, `-simulate`, `-dfid`, `-symbolic`.

## Open

- The oracle: `manyan-sem` does not decide `\EE`; the expected outputs of
  `tests/spec/liveness/strict_ee_*` are derived by hand and to be
  rechecked against it.
