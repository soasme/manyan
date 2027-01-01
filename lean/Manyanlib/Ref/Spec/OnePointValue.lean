import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Undefined
import Manyanlib.Ref.Spec.OnePoint

/-!
# What ref finds of an expression with the forms written as their bounded form

`manyan-sem` evaluates `Expr.rewriteForms e` where `e` has a quantifier over all values
(`Manyanlib/Ref/Spec/OnePoint.lean`); `model_value` and `model_same` say what it finds is
the meaning of `e` in every model, as they say of an expression written as it is.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- The prelude binds none of the operators the forms are read by. -/
theorem onePointFree_prelude : OnePointFree (M.preludeScope : Scope U) := fun o ho => by
  apply preludeScope_none
  simp [onePointOps, prelude] at ho ⊢
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

universe u in
/-- `model_value` of an expression with the forms written as their bounded form or value. -/
theorem model_value_forms {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : core? θ [] [] e.rewriteForms = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e.rewriteForms = .ok v) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  obtain ⟨h1, h2⟩ := model_value hk hc ev V M hM ι hι m hm
  refine ⟨h1, ?_⟩
  rw [← h2]
  unfold Model.sem
  rw [M.scopeRec_nil]
  exact (congrFun (den_rewriteForms hM onePointFree_prelude e) m).symm

universe u in
/-- `model_same` of expressions with the forms written as their bounded form or value. -/
theorem model_same_forms {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e₁ e₂ : Expr} (hc₁ : core? θ [] [] e₁.rewriteForms = true)
    (hc₂ : core? θ [] [] e₂.rewriteForms = true) {a b : Val}
    (ea : (world .exec {}).ev .empty [] e₁.rewriteForms = .ok a)
    (eb : (world .exec {}).ev .empty [] e₂.rewriteForms = .ok b)
    {r : Bool} (h : (world .exec {}).eq a b = .ok r) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → (r = true ↔ M.sem [] [] e₁ m = M.sem [] [] e₂ m) := by
  intro V M hM ι hι m hm
  have e : ∀ e : Expr, M.sem [] [] e.rewriteForms m = M.sem [] [] e m := fun e => by
    unfold Model.sem
    rw [M.scopeRec_nil]
    exact congrFun (den_rewriteForms hM onePointFree_prelude e) m
  rw [← e e₁, ← e e₂]
  exact model_same hk hc₁ hc₂ ea eb h V M hM ι hι m hm

end Manyanlib.Ref.Spec.Model
