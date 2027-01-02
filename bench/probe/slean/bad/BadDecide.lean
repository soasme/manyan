theorem two_pow : (2 : Nat) ^ 10 = 1000 := by decide
theorem kernel_false : (2 : Nat) ^ 10 = 1000 := by decide +kernel
theorem native_false : (2 : Nat) ^ 10 = 1000 := by native_decide
theorem bounded_false : ∀ n : Fin 5, n.val < 4 := by decide
