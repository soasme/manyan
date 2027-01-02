# A trusted specification for manyan-sem

Goal: manyan-sem's answers proved correct against a small, independent statement
of TLA⁺'s meaning, so that manyan-sem can be trusted as the reference for any
TLA⁺ model checker, not only cross-checked by tests.

The statement exists: `Manyanlib/Ref/Spec/` ports TLAPS's object logic, and
`Den.lean`, `Temporal.lean` and `Instance.lean` give each construct its meaning in it.
Most theorems are stated against it. Three kinds are not, or not yet
(the list is in [What a green build proves](README.md#what-a-green-build-proves)):

- 19 theorems of `Ref/Audit.lean` (`Frag.mono`, `Frag.good`, `Frag.twins`, `Fits.eq_good`,
  `Fits.functional`, and `len_def` to `isFiniteSet_def`) are stated against the
  older `den` of `Ref/Fragment.lean`. A mistake in those definitions is proved,
  not caught (#2200).
- The invariant, deadlock and `holds_model` theorems quantify over behaviors of the
  record `mkModel` builds from the configuration, not over the behaviors of the
  SPECIFICATION it names (#2192).
- 21 property lines of `tests/ref/proofs.out` are proved of `toLtl`'s formula under
  `Ref.Ltl.Sat`, not of `tden` (#2193).

## The trusted core: TLAPS's object logic

`Manyanlib/Ref/Spec/` ports Isabelle/TLA+ (tlaplus/tlapm, `isabelle/*.thy`), the
logic TLAPS checks proofs in, by reading:

- `PredicateLogic.thy`: `TRUE`, `FALSE`, `IF`, and the connectives defined
  from `IF`, total on every value (`~5` is `TRUE`, `5 /\ TRUE` is `FALSE`);
  `=` and `\in` are Booleans; `CHOOSE` is Hilbert's choice.
- `SetTheory.thy`: extensionality, `UNION`, `SUBSET`, `{e : x \in S}`,
  `{x \in S : P}`, infinity, foundation.
- `Functions.thy`: functions a kind of value of their own: `DOMAIN`,
  application inside the domain, extensionality, `[S -> T]`.
- `Integers.thy`, `IntegerArithmetic.thy`, `IntegerDivision.thy`, `Tuples.thy`,
  `Strings.thy`, `CaseExpressions.thy`: `Nat` and `Int` chosen with `CHOOSE`,
  arithmetic and division, sequences as functions on `1..n`, strings as sequences of
  characters, `CASE` as a choice over the arms.

A model is a value of the structure `Model` (`Spec/Logic.lean:18`) that satisfies
`Model.Axioms` (`:195`). The structure holds the constants and the axioms of
the theories that are equations or rules on them (`refl`, `eq_reflection`, `falseE`,
`condI`, `eqBoolean`, `chooseI`), and `Model.Axioms` the rest. A manyan-sem
answer is a claim about every model:

- a value `v`: `⟦e⟧ = v` in every model;
- `undefined`: two models give `e` different values;
- `unknown`: no claim.

Of these, the proof of the value claim covers the fragment `Core`; the proof that a
model exists is `Spec.consistent`; the proof that `undefined` means two models differ
exists for `<<>>[n]` only (`Spec.apply_open`).

The core also has the standard modules' operators that TLAPS's theories do not have
(`Head`, `Tail`, `Cardinality`, `IsFiniteSet` and the others, `preludeSrc` in
`Spec/Den.lean`), written as the modules write them, and `^` after the book.

Two concrete models are built from sets written in Lean (`Spec/ZF.lean`), which shows the
axioms consistent and gives the witnesses `undefined` needs.

## Behaviors

A behavior is a function `Nat → String → U` (`Spec/Temporal.lean`). `tden` gives
`[]`, `<>`, `~>`, `WF` and `SF` as *Specifying Systems* defines them, `\EE` and
`\AA` as *The Temporal Logic of Actions* does (through stuttering equivalence), and
`-+->` as *Specifying Systems* section 16.2.4 does. Where TLA⁺ leaves a value open,
`tden` is `False`; the bridges exclude those cases (`tsemOk?`).

The liveness verdict of `manyan-sem model` comes from its own tableau and search
(`Ref/Tableau.lean`, `Ref/Graph.lean`), proved sound for the formulas `toLtl` writes.
Lasso's verified LTL checker is not a dependency. #278 proposes it as a cross-check.

## What is proved against the core

1. Constant expressions: `Sem`'s answers hold in every model for the fragment
   (`Spec.Model.ev_sound`, `model_value`, `fragmentOf?_sound` and the row theorems
   of the [verification matrix](README.md#verification-matrix)). Done for 42 of the
   49 constructs on lean-fast by the recount in #2125, with the caveats of #2195.
2. Enumeration: the states `Gen` finds are exactly those `Init` and `Next` allow, in
   every model, for the fragment (`genStates_M`, `states_M`).
3. Model checking: invariants, deadlock, properties, of the behaviors of
   `mkModel`'s record (#2192). Properties are stated of `tden` where `tsemOk?`
   covers them (`model_property_holds_tsem`, `model_property_holds_spec`) and of
   `toLtl`'s formula elsewhere (#2193).
4. Traces: `behavior`, `validate` and `next` say what the states read are
   (`model_trace_*`, `model_validate_*`, `model_next_*`).
5. The command line prints what the proved functions return, nothing more. Not
   proved. What is printed is `Val.show`, read back by tests.

## Trusted and not proved

- The core itself: read against the `.thy` files and the standard modules.
  No script compares them (#2199).
- The parser and the readers of the configuration and of traces (`partial`), and
  `mkWorld` and `mkModel`. Tested against SANY and TLC.
- The premises of each theorem at a given module: decided by the compiled binary,
  over functions the logic cannot unfold (#2197).
- The meaning of "as written": it is read through `Ref.flattenParts` (#2198).
- The Lean kernel and compiler. The kernel is rechecked by `leanchecker`, and once
  by a second independent kernel.

[README.md](README.md#what-a-green-build-proves) lists the trusted files with their sizes
and the assumptions each theorem carries, and [docs/roadmap.md](../docs/roadmap.md),
section 5, the plan.
