import Ref.Sound

/-!
# The definition has no `=` for a set kept unevaluated

`Oracle.classical χ` answers a question about a set kept unevaluated,
as `\A x \in Nat : P` or `{x \in Nat : x < 2} = {0, 1}`, only where
membership in it answers for every value. It never does: a value is
forced before it is tested, and forcing a recursive function whose body
has no value has none (`lazy_not_total`). So the definition gives such
questions no value (`all_lazy`, `filter_eq`), and there is no `=` yet
for the evaluator to respect on these sets.
-/
namespace Ref

/-- `f[x \in {0}] == e`, with an `e` that has no value. -/
def odd : Val := .lazy (.fcn (.set [.int 0]) "x" (.lambda [] (.bool true)) [] St.empty)

theorem ev_lambda (O w n σ ρ ps b) : ∃ e, (tie O w n).ev σ ρ (.lambda ps b) = .error e := by
  cases n <;> simp [tie, Ctx.eval, Functor.map, Except.map]

theorem app_odd (O w n k) : ∃ e, (tie O w n).app odd k = .error e := by
  cases n with
  | zero => simp [tie]
  | succ n =>
    show ∃ e, (tie O w n).apply odd k = _
    unfold Ctx.apply odd
    obtain ⟨e, he⟩ := ev_lambda O w n St.empty [("x", .val k), ("$self", .val odd)] [] (.bool true)
    cases hm : (tie O w n).mem k (.set [.int 0]) with
    | error => simp [hm, bind, Except.bind]
    | ok b => cases b <;> simp_all [odd, bind, Except.bind]

theorem force_odd (O w n) : ∃ e, (tie O w n).force odd = .error e := by
  obtain ⟨e, he⟩ := app_odd O w n (.int 0)
  unfold Ctx.force
  simp only [odd] at he ⊢
  simp [he, bind, Except.bind]

/-- Membership in a set kept unevaluated does not answer for every value. -/
theorem lazy_not_total (O w n s) : ¬ total (fun v => (tie O w n).mem v (.lazy s)) := by
  intro h
  cases n with
  | zero => rcases h odd with h | h <;> simp [tie] at h
  | succ n =>
    obtain ⟨e, he⟩ := force_odd O w n
    rcases h odd with h | h <;>
    · change (tie O w n).member odd (.lazy s) = _ at h
      unfold Ctx.member at h
      simp [he, bind, Except.bind] at h

/-- The definition gives a quantifier over a set kept unevaluated no value,
as `\A x \in Nat : x >= 0`. -/
theorem all_lazy (χ O w n s p r) :
    (Oracle.classical χ).all (fun v => (tie O w n).mem v (.lazy s)) p ≠ .ok r := by
  simp [Oracle.classical, lazy_not_total]

theorem same_lazy (χ O w n s b r) :
    (Oracle.classical χ).same (fun v => (tie O w n).mem v (.lazy s)) b ≠ .ok r := by
  simp [Oracle.classical, lazy_not_total]

/-- Nor `{x \in S : P} = T` for an enumerated `T`, as `{x \in Nat : x < 2} = {0, 1}`. -/
theorem filter_eq (χ w n S x p ρ σ l r) :
    (tie (.classical χ) w n).eq (.lazy (.filter S x p ρ σ)) (.set l) ≠ .ok r := by
  cases n with
  | zero => simp [tie]
  | succ n =>
    rw [show (tie (.classical χ) w (n + 1)).eq = (tie (.classical χ) w n).equal from rfl]
    unfold Ctx.equal
    have : (tie (.classical χ) w n).O = .classical χ := by cases n <;> rfl
    simp [Val.isFcn, Val.isSet, Lazy.infinite, this, same_lazy]

end Ref
