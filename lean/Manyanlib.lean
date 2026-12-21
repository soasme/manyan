import Manyanlib.Syntax
import Manyanlib.Eval
import Manyanlib.Load
import Manyanlib.Check
import Manyanlib.Semantics
import Manyanlib.Theorems
import Manyanlib.Types

/-!
# Manyanlib

TLA⁺'s semantics in Lean, and `manyan-sem`'s answers proved against it.

* `Manyanlib.Syntax`: parse expressions, modules and configurations;
  print values as TLC does (`Val.show`).
* `Manyanlib.Eval`: `eval`, `equal`; an `Outcome` is a value, or
  `undefined` (TLA⁺ leaves it open) or `unknown` (not computed).
* `Manyanlib.Load`: a module and the modules it uses, from files.
* `Manyanlib.Check`: `check` a model as TLC does; `proofReport`.
* `Manyanlib.Semantics`: the trusted specification, TLAPS's object logic.
* `Manyanlib.Theorems`: `eval_sound`, `equal_sound`, and the theorems of
  a module's verdicts.
* `Manyanlib.Types`: the set each type is, and `hasTy_sound`: a
  well-typed expression's value is in its type.

The names in `Manyanlib` are the library's API, kept stable across
releases; `Manyanlib.Ref.*` is the implementation behind them.
-/
