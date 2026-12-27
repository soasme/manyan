import Manyanlib.Ref.Spec.Models
import Manyanlib.Ref.Spec.Den

/-!
# `[]p ⟹ p` is not a rule of TLAPS's axioms

`Model.op` (`Manyanlib/Ref/Spec/Den.lean`) gives no meaning to `"[]"`: it falls to `M.default`, that is
`M.Choice fun _ => M.FALSE`, and no axiom fixes the choice of a predicate nothing satisfies. So at one
moment `[]p` is a value the axioms leave open, whatever `p` is. `Manyanlib/Ref/Spec/Models.lean` gives that
value `j`: in the model with `j := TRUE`, `[]FALSE` holds.
-/
namespace Manyanlib.Ref.Spec
open ZFSet ZFModel

/-- In the model with `j`, `[]p` is `j`, for each `p`. -/
theorem box_at (j p : ZFSet) : (modelAt j).op "[]" [p] = j := by
  have hn : ¬ ∃ y : ZFSet, empty = T := fun ⟨_, h⟩ => empty_ne_T h
  have hs := Classical.epsilon_spec (p := fun x => empty = T ∨ (¬ ∃ y : ZFSet, empty = T) ∧ x = j) ⟨j, .inr ⟨hn, rfl⟩⟩
  show ZFModel.choice j _ = j
  unfold ZFModel.choice
  exact (hs.resolve_left empty_ne_T).2

/-- A model of the axioms where `[]FALSE` holds but `FALSE` does not: `holds ([] p) → holds p` follows from none. -/
theorem box_open : ∃ M : Model ZFSet, M.Axioms ∧ ∃ p, M.holds (M.op "[]" [p]) ∧ ¬ M.holds p :=
  ⟨modelAt T, axiomsAt T, empty, by rw [Model.holds, box_at]; rfl, fun h => empty_ne_T h⟩

end Manyanlib.Ref.Spec
