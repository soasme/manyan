import Manyanlib.Semantics
import Manyanlib.Ref.Spec.TypeRows

/-!
# What types mean

A type annotation `x : T` says `x \in T`: `Ty.den M ν T` is the set `T` is
in a model `M`, its type variables, rows and uninterpreted types what `ν`
gives them. `HasTy K Γ e T` are the rules that give `e` the type `T`,
its names of the types `Γ`, `K s C` where the string `s` is of the
uninterpreted type `C`. `hasTy_sound`: `e`'s value is in `T` where
`M.Need` holds, which says each partial operator of `e` whose value
matters is applied where it is defined. `std_prelude` and `std_cons` give
the scope it asks for, `inTys_nil` and `inTys_bind` the names' values.

`typedRows` are the rows of the Manyan Type Annotation Standard (§6) the
rules cover, each with its text; `typedRows_typed` gives each its type.
An expression no rule types is not covered, and nothing is claimed of it.
-/

namespace Manyanlib

export Manyanlib.Ref.Spec (Ty Assign HasTy)
export Manyanlib.Ref.Spec.Model (hasTy_sound std_prelude std_cons inTys_nil inTys_bind)

/-- The standard's rows whose types are proved. -/
abbrev typedRows := Manyanlib.Ref.Spec.rows

theorem typedRows_typed (K : String → String → Prop) : ∀ r ∈ typedRows, HasTy K r.params r.e r.ty :=
  Manyanlib.Ref.Spec.rows_typed K

end Manyanlib
