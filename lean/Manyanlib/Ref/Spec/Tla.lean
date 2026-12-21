import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.Arith

/-! # `tla`: a goal of TLAPS's model as a goal of Lean's own

What `manyan-sem prove` writes a goal of is in a model of TLAPS's axioms:
`M.holds (M.mem x (M.enum [a, b]))`, `M.fapply (M.update f [k] e) x`.
`tla_simp` turns these into Lean's propositions (`x = a ∨ x = b`, an
`if`), which `grind` then closes or leaves. Each fact here is an `iff` or
an equation of the model that holds in every model of the axioms. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

theorem str_eq_iff (h : M.Axioms) {a b : _root_.String} : M.str a = M.str b ↔ a = b :=
  ⟨str_inj h, congrArg _⟩

theorem ofInt_eq_iff (h : M.Axioms) {a b : _root_.Int} : M.ofInt a = M.ofInt b ↔ a = b :=
  ⟨ofInt_inj h, congrArg _⟩

theorem tuple_eq_iff (h : M.Axioms) {l l' : List U} : M.tuple l = M.tuple l' ↔ l = l' :=
  ⟨tuple_inj h, congrArg _⟩

/-- `k \in a..b`, its bounds any values. -/
theorem holds_mem_intvl' (h : M.Axioms) {k a b : U} :
    M.holds (M.mem k (M.intvl a b)) ↔ M.holds (M.mem k M.Int) ∧ M.holds (M.leq a k) ∧ M.holds (M.leq k b) := by
  unfold intvl; rw [holds_mem_subsetOf h, holds_conj]

open Classical in
/-- `[f EXCEPT ![k] = e][x]`, `x` in `f`'s domain. -/
theorem update_apply (h : M.Axioms) {f k x : U} {e : U → U} (hx : M.holds (M.mem x (M.DOMAIN f))) :
    M.fapply (M.update f [k] e) x = if x = k then e (M.fapply f k) else M.fapply f x := by
  split
  · next e' => subst e'; exact law_except_at h hx
  · next ne => exact law_except_other h hx ne

theorem DOMAIN_update (h : M.Axioms) (f k : U) (p : List U) (e : U → U) :
    M.DOMAIN (M.update f (k :: p) e) = M.DOMAIN f := law_except_domain h f k p e

/-- `[f EXCEPT ![k] = e] \in [S -> T]`. -/
theorem update_mem_FuncSet (h : M.Axioms) {f k S T : U} {e : U → U} :
    M.holds (M.mem (M.update f [k] e) (M.FuncSet S T)) ↔
      M.DOMAIN f = S ∧ ∀ x, M.holds (M.mem x S) → M.holds (M.mem (M.fapply (M.update f [k] e) x) T) := by
  rw [holds_mem_FuncSet h, DOMAIN_update h]
  exact ⟨fun ⟨_, d, v⟩ => ⟨d, v⟩, fun ⟨d, v⟩ => ⟨h.fcnIsAFcn _ _, d, v⟩⟩

theorem isAFcn_update (h : M.Axioms) (f k : U) (p : List U) (e : U → U) :
    M.holds (M.isAFcn (M.update f (k :: p) e)) := h.fcnIsAFcn _ _

end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref.Spec.Model

/-- `tla_close h`, `h : M.Axioms`: a goal of the model's connectives,
sets and functions as Lean's, closed by `grind` with the facts above. -/
syntax "tla_close " term : tactic
macro_rules
  | `(tactic| tla_close $h) => `(tactic| (
    try simp only [holds_imp, holds_conj, holds_disj, holds_iff, holds_eq, holds_bAll, holds_bEx,
      holds_mem_enum $h, holds_mem_union $h, holds_mem_FuncSet $h, isAFcn_update $h, DOMAIN_update $h,
      ($h).fcnIsAFcn, DOMAIN_Fcn $h, str_eq_iff $h, ofInt_eq_iff $h, tuple_eq_iff $h, List.mem_cons,
      List.not_mem_nil, or_false, List.cons.injEq, and_true] at *
    grind [holds_mem_intvl' $h, str_inj $h, update_apply $h, Fcn_apply $h, ($h).fcnIsAFcn, DOMAIN_Fcn $h,
      isAFcn_update $h, DOMAIN_update $h, holds_leq_ofInt $h, ofInt_mem_Int $h]))

end Manyanlib.Ref.Spec
