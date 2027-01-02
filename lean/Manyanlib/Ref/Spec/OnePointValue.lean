import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Undefined
import Manyanlib.Ref.Spec.OnePoint
import Manyanlib.Ref.Spec.Arith

/-!
# What ref finds of an expression with the forms written as their bounded form

`manyan-sem` evaluates `Expr.rewriteForms e` where `e` has a quantifier over all values
(`Manyanlib/Ref/Spec/OnePoint.lean`); `model_value` and `model_same` say what it finds is
the meaning of `e` in every model, as they say of an expression written as it is.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A scope that binds none of the names `Expr.beta` reads by. -/
def BetaFree (ρ : Scope U) : Prop := ∀ o ∈ betaOps, ρ.lookup o = none

theorem BetaFree.cons {ρ : Scope U} (h : BetaFree ρ) {y : _root_.String} (hy : y ∉ betaOps)
    (w : Meaning U) : BetaFree ((y, w) :: ρ) := fun o ho => by
  have : o ≠ y := fun e => hy (e ▸ ho)
  simp only [List.lookup, beq_false_of_ne this]; exact h o ho

theorem betaFree_prelude : BetaFree (M.preludeScope : Scope U) := fun o ho => by
  apply preludeScope_none
  simp [betaOps, prelude] at ho ⊢
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A function over `Nat` or `Int` applied at a numeral of it means its `LET`. -/
theorem den_applyAt (h : M.Axioms) (n : _root_.Int) : ∀ (g r : Expr), g.applyAt n = some r → ∀ {ρ : Scope U}, BetaFree ρ →
    M.den ρ (.op "app" [g, .int n]) = M.den ρ r
  | .bind .fcn x (.name s) b, r, hr, ρ, hρ => by
    simp only [Expr.applyAt] at hr
    split at hr
    · next hc =>
      cases hr
      funext m
      have hS : M.holds (M.mem (M.ofInt n) (M.den ρ (.name s) m)) := by
        rcases (by simpa using hc : s = "Int" ∨ (s = "Nat" ∧ 0 ≤ n)) with rfl | ⟨rfl, hn⟩
        · rw [den, hρ "Int" (by simp [betaOps])]; exact ofInt_mem_Int h n
        · rw [den, hρ "Nat" (by simp [betaOps])]; exact (ofInt_mem_Nat h).2 hn
      rw [den_prim2 (hρ "app" (by simp [betaOps]))]
      show M.fapply (M.Fcn (M.den ρ (.name s) m) _) (M.ofInt n) = _
      rw [Fcn_apply h hS]
      simp [den]
    · cases hr
  | .letIn y [] d g, r, hr, ρ, hρ => by
    simp only [Expr.applyAt] at hr
    split at hr
    · cases hr
    · next hy =>
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 hr
      have hρ' := hρ.cons (y := y) (by simpa using hy) (.exp (M.den ρ d))
      have ih := den_applyAt h n g r' hr' hρ'
      funext m
      rw [den_prim2 (hρ "app" (by simp [betaOps]))]
      rw [den_prim2 (hρ' "app" (by simp [betaOps]))] at ih
      have := congrFun ih m
      simpa [den] using this
  | .bool _, _, hr, _, _ | .int _, _, hr, _, _ | .str _, _, hr, _, _ | .name _, _, hr, _, _ | .op .., _, hr, _, _
  | .lambda .., _, hr, _, _ | .record .., _, hr, _, _ | .recordSet .., _, hr, _, _ | .except .., _, hr, _, _
  | .case .., _, hr, _, _ => by simp [Expr.applyAt] at hr
  | .bind .all .., _, hr, _, _ | .bind .ex .., _, hr, _, _ | .bind .choose .., _, hr, _, _ | .bind .filter .., _, hr, _, _
  | .bind .map .., _, hr, _, _ | .bind .recfcn .., _, hr, _, _ | .bind .select .., _, hr, _, _ => by simp [Expr.applyAt] at hr
  | .letIn _ (_ :: _) .., _, hr, _, _ => by simp [Expr.applyAt] at hr

theorem den_betaApp (h : M.Axioms) {ρ : Scope U} (hρ : BetaFree ρ) (f a : Expr) :
    M.den ρ (Expr.betaApp f a) = M.den ρ (.op "app" [f, a]) := by
  cases a <;> first | rfl | skip
  next n =>
    simp only [Expr.betaApp]
    cases hf : f.applyAt n with
    | none => rfl
    | some r => exact (den_applyAt h n f r hf hρ).symm

/-- `Expr.beta` means the same in every model, in a scope that binds none of the names it reads by. -/
theorem den_beta (h : M.Axioms) {ρ : Scope U} (hρ : BetaFree ρ) (e : Expr) : M.den ρ e.beta = M.den ρ e := by
  unfold Expr.beta
  split
  · next f a =>
    have := den_beta h hρ f
    have := den_beta h hρ a
    rw [den_betaApp h hρ, den_prim2 (hρ "app" (by simp [betaOps])), den_prim2 (hρ "app" (by simp [betaOps])),
      den_beta h hρ f, den_beta h hρ a]
  · next a b =>
    rw [den_prim2 (hρ "=" (by simp [betaOps])), den_prim2 (hρ "=" (by simp [betaOps])), den_beta h hρ a, den_beta h hρ b]
  · next a b =>
    rw [den_prim2 (hρ "#" (by simp [betaOps])), den_prim2 (hρ "#" (by simp [betaOps])), den_beta h hρ a, den_beta h hρ b]
  · rfl
termination_by sizeOf e
decreasing_by all_goals (simp_wf; subst_vars; simp; try omega)

universe u in
/-- `model_value` of an expression with the forms written as their bounded form or value. -/
theorem model_value_forms {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e : Expr} (hc : core? θ [] [] e.rewriteForms.beta = true) {v : Val}
    (ev : (world .exec {}).ev .empty [] e.rewriteForms.beta = .ok v) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → M.Wf ι v ∧ M.sem [] [] e m = M.ofVal ι v := by
  intro V M hM ι hι m hm
  obtain ⟨h1, h2⟩ := model_value hk hc ev V M hM ι hι m hm
  refine ⟨h1, ?_⟩
  rw [← h2]
  unfold Model.sem
  rw [M.scopeRec_nil]
  exact (congrFun ((den_beta hM betaFree_prelude _).trans (den_rewriteForms hM onePointFree_prelude e)) m).symm

universe u in
/-- `model_same` of expressions with the forms written as their bounded form or value. -/
theorem model_same_forms {θ : Kinds} (hk : fuel + 1000 ≤ θ.depth) {e₁ e₂ : Expr} (hc₁ : core? θ [] [] e₁.rewriteForms.beta = true)
    (hc₂ : core? θ [] [] e₂.rewriteForms.beta = true) {a b : Val}
    (ea : (world .exec {}).ev .empty [] e₁.rewriteForms.beta = .ok a)
    (eb : (world .exec {}).ev .empty [] e₂.rewriteForms.beta = .ok b)
    {r : Bool} (h : (world .exec {}).eq a b = .ok r) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ m : Moment V, m.primed = false → (r = true ↔ M.sem [] [] e₁ m = M.sem [] [] e₂ m) := by
  intro V M hM ι hι m hm
  have e : ∀ e : Expr, M.sem [] [] e.rewriteForms.beta m = M.sem [] [] e m := fun e => by
    unfold Model.sem
    rw [M.scopeRec_nil]
    exact congrFun ((den_beta hM betaFree_prelude _).trans (den_rewriteForms hM onePointFree_prelude e)) m
  rw [← e e₁, ← e e₂]
  exact model_same hk hc₁ hc₂ ea eb h V M hM ι hι m hm

end Manyanlib.Ref.Spec.Model
