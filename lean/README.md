# A reference semantics of TLA⁺

TLC is the de facto interpreter of TLA⁺, and Manyan prints what TLC
prints. But TLC can be wrong. This is a definition of what expressions,
actions and temporal formulas mean that does not depend on TLC, in Lean 4, for any tool
to be tested against. It follows *Specifying Systems* (chapter 16) and
the definitions of the standard modules.

```sh
lake build                       # .lake/build/bin/ref
lake build Ref.Sound Ref.Choice Ref.Canon Ref.Lazy Ref.Mono  # checks the proofs below
echo '{x \in 1..5 : x % 2 = 1}' | .lake/build/bin/ref
{1, 3, 5}
printf '<<>>[1]\n' | .lake/build/bin/ref
undefined: a function applied outside its domain
```

A line `EXPR<TAB>VALUE` asks whether `EXPR` equals `VALUE`: `same`, or
`differs: ` and its value. `make fuzz-ref` sends it random expressions
with the values Manyan prints for them.

## Models

```sh
.lake/build/bin/ref model M.tla M.cfg U [TRACE]
```

checks the model `M.tla` with `M.cfg` as TLA⁺ means it, `U` a
definition of `M` naming the universe, a set of records of the variables
that every behavior stays in (`Ref/Check.lean`). Its initial states are
those of `U` that the initial predicate holds of. A step is a pair of
them that the specification's `[][N]_v` allows, so `ENABLED`, `x' \in S`
and a subscript that leaves a variable out mean what they mean in TLA⁺.
It prints the distinct reachable states, the depth, the least depth of
each violated invariant and of a deadlock, and whether each temporal
property holds. A property is decided as a formula of linear-time
temporal logic over the state graph: its negation's tableau and the
graph have a product with a fair cycle, or not. With `TRACE`, a
behavior Manyan prints, it also says whether that is a behavior of the
specification that shows the error. Modules beside `M.tla` that it
extends or instantiates are read too: `I!D` is `D` with the
substitutions of `I == INSTANCE N WITH v <- e`, and `I(p)!D` those of
`I(k) == INSTANCE N WITH v <- e` with `p` for `k`. `CONSTRAINT` is TLC's, not TLA⁺'s:
a state outside it is checked against the invariants, the step to it
against the action properties, and it is not explored.

## One definition, two oracles

`sem O n ρ e` (`Ref/Sem.lean`) is the value of `e`. Some questions
have answers no program computes, like whether `\A x \in Nat : P` holds,
or which value `CHOOSE` picks. The oracle `O` answers them:

- `Oracle.classical χ` answers each one as TLA⁺ does, with `χ` the
  choice function. A question about a set it answers where membership
  in the set is never `unknown`, a value whose membership TLA⁺ leaves
  open (as `"a" \in {1}`) counting as outside, one of the answers TLA⁺
  allows. `sem (Oracle.classical χ)` is the definition, and it is not
  computable.
- `Oracle.exec` answers what it can compute and says `unknown` to the
  rest. `sem Oracle.exec` is the reference that runs, specialized to
  finite values the way TLC is.

Both are the same `sem`, so the two cannot drift apart, and
`Ref/Sound.lean` proves that they agree: where `sem Oracle.exec` has a
value, `sem (Oracle.classical χ)` has no other, for every `χ`
(`sem_agree`). The proof follows the evaluator one level at a time, as
`exec` answers only where every choice function answers alike: `CHOOSE`
among the elements of an enumerated set when exactly one satisfies it.

`CHOOSE` in an enumerated set is χ's choice of a value equal to one of
the elements that satisfy it. `Ref/Choice.lean` proves that this depends
on those elements as a set, not on how the enumeration lists them:
`Val.feq` (the same elements, the same graph) is an equivalence, the
evaluator's `=` is `Val.feq` wherever it answers, at every depth and
with any oracle (`eqSound_tie`), and sets it has equal give equal
choices (`choose_eq`). A value kept unevaluated is `Val.feq` to none, so
among several such values the choice was the enumeration's first:
`{f1, f2} = {f2, f1}` for recursive functions `f1` and `f2`, yet `CHOOSE`
took `f1` from one and `f2` from the other. There it now answers only
for one value (`choose_one`), and from sets the evaluator has equal it
takes values the evaluator has equal (`choose_eq_lazy`).

That `P` answers alike on equal values follows from how the evaluator
keeps them. Every value it computes has its sets and functions sorted by
a code, each element once (`Val.canon`), so a value with nothing kept
unevaluated is written one way. `Ref/Canon.lean` proves it: two such
values the evaluator computes are the same if they are equal
(`computed_eq`, `computed_eq_eval`), so nothing it computes from them
can differ, and sorting does not change what a value is (`canon_feq`).
A value kept unevaluated, as `{x \in Nat : x < 2}`, is not written one
way: it equals `{0, 1}` (`lt2_eq_pair` in `Ref/Lazy.lean`). For sets,
`Ref/Lazy.lean` proves that the definition's answers depend only on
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
evaluator with a relation between values written differently.

And for some sets no such proof exists: a set marked infinite is not
read as its members are. `k = "a"` is `undef` for a number `k`, so the
definition reads every number as outside `Nat \ {"a"}`, which is then
equal to `{x \in Nat \ {"a"} : TRUE}`, which is equal to `{}`, while
`Nat \ {"a"}`, marked infinite, is not (`eq_not_transitive`), and
`\A x \in Nat \ {"a"} : FALSE` holds (`all_natNoA`). Reading a value
whose membership TLA⁺ leaves open as outside is an answer TLA⁺ allows
for each value, not for all of them at once: at most one number is
`"a"`. `make fuzz-ref` tests the rest instead: each random expression has
twins, its sets kept unevaluated (`S \cup {u \in Nat : FALSE}`) or its
functions recursive, and where the reference gives both a value, it is
the same.

## What it decides

- `undefined`: TLA⁺ does not say what the value is, so any value is
  right. This covers `<<>>[1]`, `Tail(<<>>)`, `CHOOSE x \in {} : TRUE`,
  `0 ^ 0`, `1 \div 0`, a set or function TLA⁺ leaves unspecified, and
  `1 = "a"`. TLA⁺ does not say that values of different kinds differ:
  a string might be a set. Applying a non-Boolean with logic is undefined
  too, as in `FALSE /\ <<>>[1]`, even though TLC answers `FALSE`.
- `unknown`: TLA⁺ says what the value is, but the reference cannot
  compute it. That covers a quantifier over `Nat`, or `CHOOSE` among
  several values, whose value only the choice function knows.
- Where the semantics is exact and TLC is stricter, the reference gives
  the semantics. `[f EXCEPT ![k] = e]` with `k` outside the domain is
  `f`, as `[x \in DOMAIN f |-> IF x = k ...]` is. `LET y == <<>>[1] IN 3`
  is 3, and `[{} -> Int]` is `{<<>>}`.

A value Manyan prints that the reference says `differs` is a bug in
Manyan, even where TLC prints the same thing. On a verdict, the
semantics wins. Presentation, meaning how a value or error is printed,
stays TLC's.
