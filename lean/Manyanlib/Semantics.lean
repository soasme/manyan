import Manyanlib.Ref.Spec.Instance
import Manyanlib.Ref.Spec.Models

/-!
# TLA⁺'s meaning

The trusted specification the theorems are stated against: TLAPS's object
logic, ported line by line from Isabelle/TLA+ (`lean/SPEC.md`). A
`Model U` is a type `U` of values with TLA⁺'s operators; `Model.Axioms`
says it satisfies TLAPS's axioms, and `consistent` that one does.

Of a model `M`:

* `M.den ρ e`, `M.sem ρ defs e`: an expression's meaning, a function of
  the moment (`Moment`: a state and the next), in a scope `ρ` of names;
* `M.modSem mods n m κ e`: its meaning in module `m` as written, its
  `EXTENDS` and `INSTANCE`s read as Specifying Systems defines them.
-/

namespace Manyanlib

export Manyanlib.Ref.Spec (Model Moment consistent)

end Manyanlib
