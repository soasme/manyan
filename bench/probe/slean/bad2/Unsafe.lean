-- An `unsafe def` reached from a theorem: directly, through `implemented_by`, and through `@[extern]`.
unsafe def succU (n : Nat) : Nat := n + 1
@[implemented_by succU] def idImpl (n : Nat) : Nat := n
@[extern "lean_nat_succ"] def idExt (n : Nat) : Nat := n

theorem plantDirect : succU 1 = 2 := rfl
theorem plantImpl : idImpl 1 = 2 := by native_decide
theorem plantExt : idExt 1 = 2 := by native_decide
theorem plantImplRfl : idImpl 1 = 2 := rfl
theorem plantExtRfl : idExt 1 = 2 := rfl
theorem plant : idImpl 1 = 2 := by native_decide
#assert_axioms plantImpl
#assert_axioms plant
