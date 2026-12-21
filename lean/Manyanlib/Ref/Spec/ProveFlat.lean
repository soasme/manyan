import Manyanlib.Ref.Spec.FlatCheck

/-! # A module with instances, its constants any values

`flatOk?_sound` gives `modSem` of a module with instances as the meaning
in `ref`'s flattening of it, its constants each a configuration's value.
`manyan-sem prove` needs it of constants of any values, and of the
flattening without its static checks, which the kernel can compute:
`flatOk?_at` gives it of any `ValScope`, which the constants `xs`, each
`c`'s value, are. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

/-- The constants `xs`, each `c`'s value, are a `ValScope`. -/
theorem valScope_consts (xs : List _root_.String) (c : _root_.String → U) :
    ValScope (xs.map fun y => (y, Meaning.exp fun _ => c y)) xs := fun y => by
  by_cases hy : y ∈ xs
  · refine .inl ⟨hy, fun _ => c y, ?_⟩
    induction xs with
    | nil => simp at hy
    | cons x xs ih =>
      by_cases e : y = x
      · subst e; simp
      · have hb : (y == x) = false := beq_false_of_ne e
        simp only [List.map_cons, List.lookup, hb]
        exact ih ((List.mem_cons.1 hy).resolve_left e)
  · refine .inr ⟨hy, ?_⟩
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have e : y ≠ x := fun e => hy (e ▸ List.mem_cons_self)
      have hb : (y == x) = false := beq_false_of_ne e
      simp only [List.map_cons, List.lookup, hb]
      exact ih (fun h => hy (List.mem_cons_of_mem _ h))

/-- `flatOk?` of one expression gives it of each that avoids the names
the flattening makes: the rest of it is of the module. -/
theorem flatOk?_avoids {mods : List Module} {k : _root_.Nat} {m fm : Module}
    {D : List (_root_.String × List _root_.String × Expr)} {Γ : List _root_.String} {e e' : Expr}
    (h : flatOk? mods k m fm D Γ e = true)
    (ha : avoids? (m.instances.flatMap (instSubsts mods k) ++ hidExt mods k m) e' = true) :
    flatOk? mods k m fm D Γ e' = true := by
  unfold flatOk? at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ha⟩

/-- `modSem` of a module with instances, of constants a `ValScope`: its
meaning in `ref`'s flattening. -/
theorem modSem_flatOk {mods : List Module} {k : _root_.Nat} {m fm : Module} {κ : Scope U}
    {Γ : List _root_.String} {chk : Bool} (hκ : ValScope κ Γ) {e : Expr} (hfl : flattenParts mods m [] (k + 1) chk = .ok fm)
    {D : List (_root_.String × List _root_.String × Expr)} (h : flatOk? mods k m fm D Γ e = true) :
    M.modSem mods (k + 1) m κ e = M.sem κ D e := by
  have hlf : Later D := by
    simp only [flatOk?, Bool.and_eq_true] at h
    exact laterUses?_sound h.1.1.2
  unfold modSem sem
  rw [scopeRec_flat hlf]
  exact flatOk?_at (.inl hκ) hfl h []

/-- What `x` gives, else `d`. -/
def okOr {ε α : Type _} (x : Except ε α) (d : α) : α :=
  match x with
  | .ok a => a
  | .error _ => d

/-- What succeeds is what it gives. -/
theorem eq_ok_of_isOk {ε α : Type _} {x : Except ε α} (d : α) (h : x.isOk = true) : x = .ok (okOr x d) := by
  cases x with
  | ok a => rfl
  | error e => simp [Except.isOk, Except.toBool] at h

end Manyanlib.Ref.Spec.Model
