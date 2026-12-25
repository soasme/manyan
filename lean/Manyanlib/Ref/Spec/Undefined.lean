import Manyanlib.Ref.Spec.Models
import Manyanlib.Ref.Spec.Arith
import Manyanlib.Ref.Spec.Tuples
import Manyanlib.Ref.Spec.Correct

/-!
# Where ref answers `undefined`, TLAPS's axioms leave the value open

`<<>>[n]` is `fapply` of the empty sequence at `1`, outside its domain. TLAPS's
axioms say what `fapply` gives only inside a function's domain (`Functions.thy`), so two
models of them can differ there: `Manyanlib/Ref/Spec/Models.lean` builds one for each value `j`
it gives outside. With `j` taken `{}` and `TRUE`, the models give `<<>>[n]` different values
(`apply_open`), and so every `<<>>[n]`.
-/
namespace Manyanlib.Ref.Spec
open ZFSet ZFModel

/-- Outside its domain, the function `Fcn S e` gives `j` in the model with that `j`. -/
theorem ZFModel.fapply_outside {j v S : ZFSet} {e : ZFSet → ZFSet} (hv : ¬ v ∈ S) : fapply j (Fcn S e) v = j := by
  have : ¬ ∃ y, kpair v y ∈ Fcn S e := fun ⟨y, hy⟩ => hv (kpair_mem_Fcn.1 hy).1
  simp [fapply, this]

/-- `<<>>[n]`: ref says a function is applied outside its domain. -/
def emptyApply (n : _root_.Int) : Manyanlib.Ref.Expr := Manyanlib.Ref.Expr.op "app" [.op "<<>>" [], .int n]

theorem Model.scopeRec_nil {U : Type _} (M : Model U) (ρ : Scope U) : M.scopeRec (([] : Scope U) ++ ρ) [] = ρ := by
  unfold Model.scopeRec Model.runFold Model.runsBy
  simp

theorem Model.prim_app {U : Type _} (M : Model U) (a b : Exp U) : M.prim "app" [a, b] = fun m => M.fapply (a m) (b m) := by
  rfl

theorem Model.tuple_nil {U : Type _} (M : Model U) : M.tuple [] = M.emptySeq := rfl

theorem Model.prim_tuple {U : Type _} (M : Model U) : M.prim "<<>>" [] = fun _ => M.tuple [] := by
  rfl

/-- In the model with `j`, `<<>>[n]` is `j`. -/
theorem apply_at (n : _root_.Int) (j : ZFSet) (m : Moment ZFSet) : Model.sem (modelAt j) [] [] (emptyApply n) m = j := by
  have h := axiomsAt j
  have hn : ¬ (modelAt j).ofInt n ∈ (modelAt j).intvl (modelAt j).one (modelAt j).zero := by
    intro hm
    rw [Model.one_eq h] at hm
    obtain ⟨r, e, h1, h2⟩ := (Model.holds_mem_intvl h (i := 1) (j := 0)).1 (holds_mem.2 hm)
    have := Model.ofInt_inj h e
    omega
  have hl : (modelAt j).preludeScope.lookup "app" = none := Model.preludeScope_none (by decide)
  have hl2 : (modelAt j).preludeScope.lookup "<<>>" = none := Model.preludeScope_none (by decide)
  have hs : (modelAt j).scopeRec ([] ++ (modelAt j).preludeScope) [] = (modelAt j).preludeScope :=
    Model.scopeRec_nil _ _
  simp only [Model.sem, emptyApply, Model.den, hs, hl, hl2, Model.denList]
  rw [Model.prim_app, Model.prim_tuple]
  have hf : (modelAt j).fapply = fapply j := rfl
  have hF : (modelAt j).Fcn = ZFModel.Fcn := rfl
  dsimp only
  rw [Model.tuple_nil, Model.emptySeq, hf, hF]
  exact ZFModel.fapply_outside hn

/-- Two models of TLAPS's axioms give `<<>>[n]` different values: the axioms leave it open. -/
theorem apply_open (n : _root_.Int) : ∃ M₁ M₂ : Model ZFSet, M₁.Axioms ∧ M₂.Axioms ∧
    ∀ m, M₁.sem [] [] (emptyApply n) m ≠ M₂.sem [] [] (emptyApply n) m :=
  ⟨modelAt empty, modelAt T, axiomsAt _, axiomsAt _, fun m => by
    rw [apply_at, apply_at]; exact empty_ne_T⟩

end Manyanlib.Ref.Spec
