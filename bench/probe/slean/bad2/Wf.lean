-- False statements about a well-founded-recursion function, for `rfl` and `decide` (elaborator and kernel).
-- `ctl*` are the true ones of the same shape and must pass; `plant*` must be rejected.
def wf (n : Nat) : Nat := if h : n = 0 then 0 else wf (n - 1) + 2
decreasing_by omega
set_option allowUnsafeReducibility true in
attribute [semireducible] wf

theorem ctlRfl : wf 100 = 200 := by rfl
theorem ctlKernel : wf 100 = 200 := by decide +kernel
theorem ctlDeep : wf 3000 = 6000 := by decide +kernel
theorem plantRfl : wf 100 = 201 := by rfl
theorem plantKernel : wf 100 = 201 := by decide +kernel
theorem plantDecide : wf 100 = 201 := by decide
theorem plantRflTerm : wf 100 = 201 := rfl
theorem plant : wf 3000 = 6001 := by decide +kernel
#assert_axioms ctlRfl
#assert_axioms ctlKernel
#assert_axioms ctlDeep
#assert_axioms plant
