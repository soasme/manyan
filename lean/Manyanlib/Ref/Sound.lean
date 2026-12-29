import Manyanlib.Ref.Walk

/-!
# The reference to run agrees with the definition

`sem Oracle.exec` never has a value where `sem (Oracle.classical χ)`, the
definition, has another, whatever the choice function `χ`: where both
have a value, it is the same. The evaluator is the same for every oracle,
and `exec` answers a question only where every choice function answers
it alike, so the proof follows the evaluator, one level at a time
(`Manyanlib/Ref/Walk.lean`), with `Agree` for the relation.
-/
namespace Manyanlib.Ref

/-- Two results agree where both are values. -/
def Agree {α} (a b : M α) : Prop := ∀ x y, a = .ok x → b = .ok y → x = y

namespace Agree

theorem refl {α} {a : M α} : Agree a a := by
  intro x y h1 h2; rw [h1] at h2; cases h2; exact _root_.rfl

theorem err_left {α} {e} {b : M α} : Agree (.error e) b := by
  intro x y h; cases h

theorem err_right {α} {e} {a : M α} : Agree a (.error e) := by
  intro x y _ h; cases h

theorem bind {α β} {a b : M α} {f g : α → M β} (h : Agree a b) (hf : ∀ x, Agree (f x) (g x)) :
    Agree (a >>= f) (b >>= g) := by
  intro x y h1 h2
  cases ha : a <;> cases hb : b <;> simp_all [Bind.bind, Except.bind]
  rename_i u v
  exact hf u x y h1 (h u v _root_.rfl _root_.rfl ▸ h2)

theorem anyStep_agree {a b r1 r2 : M Bool} (hab : Agree a b) (hr : Agree r1 r2) :
    Agree (anyStep a r1) (anyStep b r2) := by
  intro x y h1 h2
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;>
    rcases r1 with (_ | _) | ⟨_ | _⟩ <;> rcases r2 with (_ | _) | ⟨_ | _⟩ <;>
    simp_all [Ref.anyStep, Agree]

theorem boolean {α} {a b : M α} (h : Agree a b) : Agree (Ref.boolean a) (Ref.boolean b) := by
  rcases a with (_ | _ | _) | x <;> first | exact err_left | (rcases b with (_ | _ | _) | y <;> first | exact err_right | exact h)

theorem soft {α} (what) {a b : M α} (h : Agree a b) : Agree (Ref.soft what a) (Ref.soft what b) := by
  rcases a with (_ | _ | _) | x <;> first | exact err_left | (rcases b with (_ | _ | _) | y <;> first | exact err_right | exact h)

theorem openBool {α} {a b : M α} (h : Agree a b) : Agree (Ref.openBool a) (Ref.openBool b) := by
  rcases a with (_ | _ | _) | x <;> first | exact err_left | (rcases b with (_ | _ | _) | y <;> first | exact err_right | exact h)

theorem bothOpen {α β} {a1 a2 b1 b2 : M α} {k1 k2 : α → α → M β} (ha : Agree a1 a2) (hb : Agree b1 b2)
    (hk : ∀ x y, Agree (k1 x y) (k2 x y)) : Agree (Ref.bothOpen a1 b1 k1) (Ref.bothOpen a2 b2 k2) := by
  rcases a1 with (_ | _ | _) | x <;> rcases b1 with (_ | _ | _) | y <;> first | exact err_left | skip
  rcases a2 with (_ | _ | _) | x' <;> rcases b2 with (_ | _ | _) | y' <;> first | exact err_right | skip
  rw [ha _ _ rfl rfl, hb _ _ rfl rfl]; exact hk _ _

/-- `Agree` is kept by the evaluator. -/
abbrev rel : Rel := ⟨Agree, refl, bind, anyStep_agree, boolean, soft, openBool, bothOpen⟩

end Agree

theorem exec_classical (χ) : ORel Agree.rel Oracle.exec (Oracle.classical χ) where
  all _ _ _ _ _ _ := Agree.err_left
  same _ _ _ _ _ _ := Agree.err_left
  finite _ _ _ _ _ _ := Agree.err_left
  card _ _ _ _ _ _ := Agree.err_left
  apart _ := Agree.err_left
  choose s1 s2 h _ := by
    intro x y h1 h2
    match h with
    | some [w] =>
      simp only [Oracle.exec, Oracle.classical, pure, Except.pure] at h1 h2
      cases h1; cases h2
      simp only [List.find?]
      split <;> rfl
    | some [] => simp [Oracle.exec] at h1
    | some (_ :: _ :: _) => simp [Oracle.exec] at h1
    | none => simp [Oracle.exec] at h1

/-- At every depth, evaluating with `exec` agrees with the definition. -/
theorem tie_agree (χ w) : ∀ n, CRel Agree.rel Eq (tie .exec w n) (tie (.classical χ) w n)
  | 0 => ⟨WRel.refl _ _, SRel.eq _ _, exec_classical χ, fun _ _ _ _ _ => Agree.err_left, fun _ _ => Agree.err_left,
          fun _ _ => Agree.err_left, fun _ _ => Agree.err_left⟩
  | n + 1 => (tie_agree χ w n).succ (exec_classical χ)

/-- Where the reference to run has a value, the definition has no other,
whatever the choice function. -/
theorem sem_agree (χ w n σ ρ e) : Agree (sem .exec w n σ ρ e) (sem (.classical χ) w n σ ρ e) :=
  (tie_agree χ w n).ev σ σ _root_.rfl ρ e

end Manyanlib.Ref
