import Ref.Sem

/-!
# Integers, as the Integers module defines them

`a \div b` and `a % b`, for `b > 0`, are the `q` and `r` with
`a = b * q + r` and `0 <= r < b`, of the evaluator at any depth and for
any oracle; for `b <= 0` they are `undef`, which TLA⁺ leaves them
(`divmod`).
-/
namespace Ref

theorem div_int (c : Ctx) (a b : Int) : c.strict2 "\\div" (.int a) (.int b) =
    if b > 0 then pure (.int (a / b)) else undef "\\div by a number that is not positive" := rfl

theorem mod_int (c : Ctx) (a b : Int) : c.strict2 "%" (.int a) (.int b) =
    if b > 0 then pure (.int (a % b)) else undef "% by a number that is not positive" := rfl

/-- `a \div b` and `a % b`: for `b > 0`, the `q` and `r` with
`a = b * q + r` and `0 <= r < b`, the only such; else `undef`. -/
theorem divmod (c : Ctx) (a b : Int) :
    (b > 0 → ∃ q r, c.strict2 "\\div" (.int a) (.int b) = .ok (.int q) ∧
      c.strict2 "%" (.int a) (.int b) = .ok (.int r) ∧ a = b * q + r ∧ 0 ≤ r ∧ r < b ∧
      ∀ q' r', a = b * q' + r' → 0 ≤ r' → r' < b → q' = q ∧ r' = r) ∧
    (b ≤ 0 → (∃ e, c.strict2 "\\div" (.int a) (.int b) = .error (.undef e)) ∧
      ∃ e, c.strict2 "%" (.int a) (.int b) = .error (.undef e)) := by
  refine ⟨fun hb => ⟨a / b, a % b, by rw [div_int, ite_eq_left hb]; rfl, by rw [mod_int, ite_eq_left hb]; rfl,
    (Int.mul_ediv_add_emod a b).symm, Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hb, ?_⟩,
    fun hb => ⟨⟨_, by rw [div_int, ite_eq_right (by omega)]; rfl⟩, ⟨_, by rw [mod_int, ite_eq_right (by omega)]; rfl⟩⟩⟩
  intro q' r' e h0 h1
  have key := Int.mul_ediv_add_emod a b
  have hr := Int.emod_nonneg a (show b ≠ 0 by omega)
  have hr' := Int.emod_lt_of_pos a hb
  -- b * (q' - a / b) = a % b - r', strictly between -b and b, so 0
  have hq : q' = a / b := by
    have : b * (q' - a / b) = a % b - r' := by rw [Int.mul_sub]; omega
    rcases Int.lt_trichotomy (q' - a / b) 0 with h | h | h
    · have : b * (q' - a / b) ≤ b * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · omega
    · have : b * 1 ≤ b * (q' - a / b) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  subst hq
  exact ⟨rfl, by omega⟩

end Ref
