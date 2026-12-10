import Ref.Choice

/-!
# `ENABLED`, as TLA⁺ defines it

`ENABLED A` is `TRUE` where some state of the universe is a next state
`A` allows, and `FALSE` where none is, where the evaluator answers
(`enabled_sem`).
-/
namespace Ref

theorem enabled_sem {O : Oracle} {w : World} {n : Nat} {cur : State} {ρ : Env} {A : Expr} {ts : List State}
    (hA : A.marked = false) (hρ : ρ.lookup "ENABLED" = none) (hd : w.defs.lookup "ENABLED" = none) (hts : w.states = some ts)
    {v : Val} (h : sem O w (n + 2) (.mk cur none false) ρ (.op "ENABLED" [A]) = .ok v) :
    (v = .bool true ↔ ∃ t ∈ ts, (sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) = .ok true) ∧
    (v = .bool false ↔ ∀ t ∈ ts, (sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) = .ok false) := by
  have h : Val.canon <$> (if A.marked then (unknown "ENABLED of an instance over a universe" : M Val)
      else .bool <$> anyOf (ts.map fun t => sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool)) = .ok v := by
    simp only [sem, tie, Ctx.eval, Ctx.op, Ctx.lookup, hρ, hd, hts] at h ⊢
    exact h
  simp only [hA, Bool.false_eq_true, ↓reduceIte] at h
  rcases e : anyOf (ts.map fun t => sem O w (n + 1) (.mk cur (some t) false) ρ A >>= asBool) with err | b
  · rw [e] at h; cases h
  · rw [e] at h; cases h
    cases b
    · refine ⟨⟨fun hv => by simp [Val.canon] at hv, fun ⟨t, ht, e'⟩ => by
          rw [anyOf_false e _ (List.mem_map_of_mem ht)] at e'; cases e'⟩, ⟨fun _ t ht => anyOf_false e _ (List.mem_map_of_mem ht), fun _ => by simp [Val.canon]⟩⟩
    · obtain ⟨m, hm, e'⟩ := anyOf_true e
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
      refine ⟨⟨fun _ => ⟨t, ht, e'⟩, fun _ => by simp [Val.canon]⟩, ⟨by simp [Val.canon], fun hall => ?_⟩⟩
      rw [hall t ht] at e'; cases e'

end Ref
