import Manyanlib.Check
import Manyanlib.Semantics
import Manyanlib.Ref.Audit

/-!
# What is proved

Each answer the library gives of the fragment it proves is TLA⁺'s in
every model of TLAPS's axioms (`Manyanlib.Model`). Of an expression,
`eval_sound` and `equal_sound`, stated of `eval` and `equal`. Of a module
as written, each verdict `check` reports: the `written_*` theorems
(`Manyanlib/Ref/Spec/Written.lean`); `proofReport` says which verdicts they cover.
Every theorem here rests on Lean's three axioms only.
-/

namespace Manyanlib
open Manyanlib.Ref

/-- Whether `eval_sound` covers an expression: of the fragment the
proofs cover (`Manyanlib.Ref.Spec.Model.core?`), with no module. -/
def inFragment (e : Expr) : Bool := Spec.Model.core? (Spec.Model.kindsOf []) [] [] e

theorem Outcome.ofM_value {α : Type} {r : Manyanlib.Ref.M α} {a : α} (h : Outcome.ofM r = .value a) : r = .ok a := by
  unfold Outcome.ofM at h
  split at h <;> cases h
  rfl

universe u

/-- The value `eval` gives an expression of the fragment is its meaning
in every model of TLAPS's axioms, at every moment not primed, model
values (`ι`) each only itself. -/
theorem eval_sound {e : Expr} (hc : inFragment e = true) {v : Val} (h : eval e = .value v) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v :=
  Spec.Model.model_value (by decide) hc (Outcome.ofM_value h)

/-- Where `equal` decides the values of two expressions of the fragment
equal or not, so are they in every model of TLAPS's axioms. -/
theorem equal_sound {e₁ e₂ : Expr} (hc₁ : inFragment e₁ = true) (hc₂ : inFragment e₂ = true) {a b : Val}
    (ha : eval e₁ = .value a) (hb : eval e₂ = .value b) {r : Bool} (h : equal a b = .value r) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → (r = true ↔ M.sem [] [] e₁ m = M.sem [] [] e₂ m) :=
  Spec.Model.model_same (by decide) hc₁ hc₂ (Outcome.ofM_value ha) (Outcome.ofM_value hb) (Outcome.ofM_value h)

#assert_axioms eval_sound equal_sound

export Manyanlib.Ref.Spec.Model (written_invariant_holds written_invariant_violated written_deadlock_reached
  written_deadlock_free written_property_holds_model)

end Manyanlib
