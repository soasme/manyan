import Manyanlib.Ref.Choice

/-!
# `ENABLED`, as TLA⁺ defines it

`ENABLED A` is `TRUE` where some state of the universe is a next state
`A` allows; where none is, it is what `A` allows of any state, which one
outside the universe may (*Specifying Systems* §16.2.3): the search with
no universe (`w.enabled`) answers it, or the evaluator does not
(`enabled_sem`).
-/
namespace Manyanlib.Ref

theorem enabled_sem {O : Oracle} {w : World} {n : Nat} {cur : State} {ρ : Env} {A : Expr} {ts : List State}
    (hA : A.marked = false) (hρ : ρ.lookup "ENABLED" = none) (hd : w.defs.lookup "ENABLED" = none) (hts : w.states = some ts)
    {v : Val} (h : sem O w (n + 2) (.mk cur none false) ρ (.op "ENABLED" [A]) = .ok v) :
    ((∃ t ∈ ts, (sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) = .ok true) → v = .bool true) ∧
    (v ≠ .bool true → ∃ f, w.enabled = some f ∧ Val.canon <$> (.bool <$> f cur ρ A : M Val) = .ok v) := by
  have h : Val.canon <$> (
      let any : M Val := match w.enabled with
        | some f => .bool <$> f cur ρ A
        | none => unknown "ENABLED without a universe of states"
      if A.marked then any else do
      if ← anyOf (ts.map fun t => sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) then pure (Val.bool true)
      else any) = .ok v := by
    simp only [sem, tie, Ctx.eval, Ctx.op, Ctx.lookup, hρ, hd, hts] at h ⊢
    exact h
  simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
  rcases e : anyOf (ts.map fun t => sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) with err | b
  · rw [e] at h; cases h
  · rw [e] at h
    cases b
    · refine ⟨fun ⟨t, ht, e'⟩ => (by rw [anyOf_false e _ (List.mem_map_of_mem ht)] at e'; cases e'), fun _ => ?_⟩
      simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at h
      cases hw : w.enabled with
      | none => rw [hw] at h; simp [unknown, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
      | some f => rw [hw] at h; exact ⟨f, rfl, h⟩
    · simp only [bind, Except.bind, ↓reduceIte, pure, Except.pure, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact ⟨fun _ => by simp [Val.canon], fun hv => absurd (by simp [Val.canon]) hv⟩

end Manyanlib.Ref
