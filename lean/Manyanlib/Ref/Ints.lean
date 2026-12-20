import Manyanlib.Ref.Sem

/-!
# Integers, as the Integers module defines them

`a \div b` and `a % b`, for `b > 0`, are the `q` and `r` with
`a = b * q + r` and `0 <= r < b`, of the evaluator at any depth and for
any oracle; for `b <= 0` they are `undef`, which TLA⁺ leaves them
(`divmod`). `+`, `-`, `*`, `^` and the comparisons are Lean's `Int`'s
(`arith_int`), `^` to a power not positive as ProtoReals has it (`pow_int`), and `a..b` lists the integers from `a` to `b`, each once
(`range_mem`).
-/
namespace Manyanlib.Ref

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

/-- `^`, as ProtoReals defines it: of `a # 0` to any integer power, of
`0` to a positive one. A negative power of an integer other than `1` and
`-1` is a real that is not an integer, which the evaluator cannot give;
`0` to a power not positive is outside the domain. -/
theorem pow_int (c : Ctx) (a b : Int) : c.strict2 "^" (.int a) (.int b) =
    if powTooLarge a b then unknown "a power too large to compute"
    else if b > 0 || (b == 0 && a != 0) then pure (.int (ipow a b.toNat))
    else if a == 1 || a == -1 then pure (.int (ipow a b.natAbs))
    else if a == 0 then undef "0 ^ b for b <= 0, outside ^'s domain"
    else unknown "a negative power, a real number that is not an integer" := rfl

/-- `+`, `-`, `*`, `^` (to a positive power, of at most 2^24 bits) and
the comparisons, of the evaluator at any depth and for any oracle, are
Lean's `Int`'s. -/
theorem arith_int (c : Ctx) (a b : Int) :
    c.strict2 "+" (.int a) (.int b) = .ok (.int (a + b)) ∧
    c.strict2 "-" (.int a) (.int b) = .ok (.int (a - b)) ∧
    c.strict2 "*" (.int a) (.int b) = .ok (.int (a * b)) ∧
    (b > 0 → powTooLarge a b = false → c.strict2 "^" (.int a) (.int b) = .ok (.int (a ^ b.toNat))) ∧
    c.strict2 "<" (.int a) (.int b) = .ok (.bool (decide (a < b))) ∧
    c.strict2 ">" (.int a) (.int b) = .ok (.bool (decide (a > b))) ∧
    c.strict2 "<=" (.int a) (.int b) = .ok (.bool (decide (a ≤ b))) ∧
    c.strict2 ">=" (.int a) (.int b) = .ok (.bool (decide (a ≥ b))) := by
  refine ⟨rfl, rfl, rfl, fun hb hl => ?_, rfl, rfl, rfl, rfl⟩
  rw [pow_int, if_neg (by simp [hl]), ite_eq_left (by simp [hb]), ipow_eq]; rfl

/-- `a..b`, of fewer elements than a set may enumerate: the integers from
`a` to `b`, each once. -/
theorem range_mem (c : Ctx) (a b : Int) (h : b - a < limit) :
    ∃ l, c.strict2 ".." (.int a) (.int b) = .ok (.set l) ∧ l.Nodup ∧
      ∀ v, v ∈ l ↔ ∃ i, v = .int i ∧ a ≤ i ∧ i ≤ b := by
  refine ⟨(List.range (b - a + 1).toNat).map fun (i : Nat) => .int (a + i), ?_, ?_, fun v => ?_⟩
  · show (if b - a ≥ limit then unknown _ else pure _) = _
    rw [ite_eq_right (by omega)]; rfl
  · exact List.Pairwise.map _ (fun i j hij e => hij (by simp only [Val.int.injEq] at e; omega)) List.nodup_range
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨a + i, rfl, by omega, by omega⟩
    · rintro ⟨i, rfl, h1, h2⟩; exact ⟨(i - a).toNat, by omega, by congr 1; omega⟩

end Manyanlib.Ref
