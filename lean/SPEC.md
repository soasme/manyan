# A trusted specification for manyan-sem

Goal: manyan-sem's answers proved correct against a small, independent statement
of TLA⁺'s meaning, so that manyan-sem can be trusted as the reference for any
TLA⁺ model checker, not only cross-checked by tests.

Today the proofs relate manyan-sem to definitions written alongside it
(`Sem`'s oracles, `Fragment`'s `den`). A mistake in those definitions is
proved, not caught. The plan replaces them with one trusted core, kept
small enough to read against its source, and proves the rest against it.

## The trusted core: TLAPS's object logic

`Manyanlib/Ref/Spec/` ports Isabelle/TLA+ (tlaplus/tlapm, `isabelle/*.thy`), the
logic TLAPS checks proofs in, line by line:

- `PredicateLogic.thy`: `TRUE`, `FALSE`, `IF`, and the connectives defined
  from `IF`, total on every value (`~5` is `TRUE`, `5 /\ TRUE` is `FALSE`);
  `=` and `\in` are Booleans; `CHOOSE` is Hilbert's choice.
- `SetTheory.thy`: extensionality, `UNION`, `SUBSET`, `{e : x \in S}`,
  `{x \in S : P}`, infinity, foundation.
- `Functions.thy`: functions a kind of value of their own: `DOMAIN`,
  application inside the domain, extensionality, `[S -> T]`.
- `Integers.thy`, `Tuples.thy`, `Strings.thy`: `Nat` and `Int` chosen with
  `CHOOSE`, sequences as functions on `1..n`, strings as sequences of
  characters.

A model is a type with these operations satisfying these axioms. A manyan-sem
answer is a claim about every model:

- a value `v`: `⟦e⟧ = v` in every model;
- `undefined`: two models give `e` different values;
- `unknown`: no claim.

Two concrete models are built from Lean's own sets, which shows the axioms
consistent and gives the witnesses `undefined` needs.

## Behaviors

States, behaviors (`Nat → State`), `[]`, `<>`, `ENABLED` over all states,
`WF` and `SF` as Lamport defines them; verse-lab/Lentil (Apache-2.0, after
coq-tla) states the same and is checked against. Liveness verdicts come
from verse-lab/Lasso (Apache-2.0), an LTL model checker proved end to end,
fairness included (`modelCheckFair_empty_unsat`, `_nonEmpty_sat`), in place
of manyan-sem's own tableau.

## What is proved against the core, in order

1. Constant expressions: `Sem`'s answers hold in every model (replacing
   `Fragment`'s `den`, then widening to the whole language).
2. Enumeration: the states manyan-sem finds are exactly those `Init` and `Next`
   allow, in every model (`Gen`).
3. Model checking: invariants, deadlock, and properties through Lasso.
4. Traces: `behavior` exactly when a behavior of the specification has
   the trace's states.
5. The command line prints what the proved functions return, nothing more.

Trusted and not proved: the core itself (read against the `.thy` files),
the parser (tested against SANY; to be replaced by SANY's own AST or a
proved round trip), the Lean kernel and compiler.

## Effort

About 25 to 35 thousand lines of Lean: the core 2k, the models 3k, step 1
15 to 20k (the bulk; `Walk`, `Mono` and `Sound` carry over), steps 2 to 4
5k, with Lasso saving the hardest part of step 3.
