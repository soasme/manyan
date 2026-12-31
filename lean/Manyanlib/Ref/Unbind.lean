import Manyanlib.Ref.Sem

/-!
# What an unbounded quantifier is read as

`unbind?` (`Manyanlib/Ref/Sem.lean`) reads `\E x : x \in S /\ p` and its kin as the quantifier
over a set; its parts, sizes and the contexts it applies in, here.
-/
namespace Manyanlib.Ref

theorem pointOf?_size {x : String} {m s : Expr} {el : Bool} (h : pointOf? x m = some (s, el)) : sizeOf s + 3 < sizeOf m := by
  unfold pointOf? at h
  split at h
  · split at h <;> simp_all <;> omega
  · rename_i a b
    split at h
    · simp_all; omega
    · split at h <;> simp_all; omega
  · cases h

theorem unbindParts?_binder {b : Binder} {x : String} {body s p : Expr} {el : Bool}
    (h : unbindParts? b x body = some (s, el, p)) : b = .all ∨ b = .ex ∨ b = .choose := by
  cases b <;> first | (simp; done) | (simp [unbindParts?] at h)

theorem unbindParts?_size {b : Binder} {x : String} {body s p : Expr} {el : Bool}
    (h : unbindParts? b x body = some (s, el, p)) : sizeOf s < sizeOf body ∧ sizeOf p < sizeOf body := by
  unfold unbindParts? at h
  split at h
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hm, he⟩ := Option.map_eq_some_iff.1 h
    have := pointOf?_size hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp; omega
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hm, he⟩ := Option.map_eq_some_iff.1 h
    have := pointOf?_size hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp; omega
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hm, he⟩ := Option.map_eq_some_iff.1 h
    have := pointOf?_size hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    simp; omega
  · rename_i m
    split at h
    · rename_i s' hm
      have := pointOf?_size hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp; omega
    · cases h
  · rename_i m
    split at h
    · rename_i s' hm
      have := pointOf?_size hm
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp; omega
    · cases h
  · cases h

theorem unbind?_of_ne {b : Binder} {x : String} {s : Expr} (body : Expr) (h : s ≠ .name "$any") :
    unbind? b x s body = none := by
  unfold unbind?; split <;> first | exact absurd rfl h | rfl

theorem pointOf?_eq {x : String} {m s : Expr} {el : Bool} (h : pointOf? x m = some (s, el)) :
    mentions? x s = false ∧ ((el = true ∧ m = .op "\\in" [.name x, s]) ∨
      (el = false ∧ (m = .op "=" [.name x, s] ∨ m = .op "=" [s, .name x]))) := by
  unfold pointOf? at h
  split at h
  · rename_i y t
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨rfl, hm⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hm, .inl ⟨rfl, rfl⟩⟩
    · cases h
  · rename_i a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨ha, hm⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases a <;> simp [isVar] at ha
      subst ha
      exact ⟨hm, .inr ⟨rfl, .inl rfl⟩⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨hb, hm⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        cases b <;> simp [isVar] at hb
        subst hb
        exact ⟨hm, .inr ⟨rfl, .inr rfl⟩⟩
      · cases h
  · cases h

namespace Ctx
variable (c : Ctx)

theorem unbind_of_ne {s : Expr} (ρ : Env) (b : Binder) (x : String) (body : Expr) (h : s ≠ .name "$any") :
    c.unbind ρ b x s body = none := by
  cases b <;> simp [unbind, unbind?_of_ne body h]

/-- A set `eval` gives a value is no unbounded quantifier's `$any`. -/
theorem unbind_of_eval_ok {σ : St} {ρ : Env} {S : Expr} {v : Val} (h : c.eval σ ρ S = .ok v) (b : Binder)
    (x : String) (body : Expr) : c.unbind ρ b x S body = none := by
  by_cases hS : S = .name "$any"
  · subst hS
    have hg : ¬ ((c.lookup ρ "$any").isNone && !c.w.vars.contains "$any") = true := by
      intro hg
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hg
      have hv : "$any" ∉ c.w.vars := by simpa using hg.2
      simp [eval, hg.1, hv, constant, unknown, throw, throwThe, MonadExceptOf.throw] at h
    cases b <;> simp only [unbind, if_neg hg]
  · cases b <;> simp [unbind, unbind?_of_ne body hS]

end Ctx

theorem tie_unbind (O : Oracle) (w : World) (n k : Nat) : (tie O w n).unbind = (tie O w k).unbind := by
  have h : ∀ n, (tie O w n).w = w := fun n => by cases n <;> rfl
  funext ρ b x s body; unfold Ctx.unbind Ctx.lookup; rw [h n, h k]

/-- A set `ev` gives a value is no unbounded quantifier's `$any`. -/
theorem tie_unbind_of_ev_ok {O : Oracle} {w : World} {n : Nat} {σ : St} {ρ : Env} {S : Expr} {v : Val}
    (h : (tie O w n).ev σ ρ S = .ok v) (b : Binder) (x : String) (body : Expr) :
    (tie O w n).unbind ρ b x S body = none := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | succ k =>
    change Val.canon <$> (tie O w k).eval σ ρ S = .ok v at h
    cases he : (tie O w k).eval σ ρ S with
    | error => rw [he] at h; cases h
    | ok v' => rw [tie_unbind O w (k + 1) k]; exact (tie O w k).unbind_of_eval_ok he b x body

end Manyanlib.Ref
