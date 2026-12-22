import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Liveness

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

/-- `\E x \in s : b` (`\E x : b`, `s` being `$any`). -/
theorem holds_den_ex {ρ : Scope U} {x : _root_.String} {s b : Expr} {m : Moment U} :
    M.holds (M.den ρ (.bind .ex x s b) m) ↔
      ∃ u, (s ≠ .name "$any" → M.holds (M.mem u (M.den ρ s m))) ∧
        M.holds (M.den ((x, .exp fun _ => u) :: ρ) b m) := by
  by_cases hs : s = .name "$any"
  · subst hs; conv => lhs; unfold den
    simp only [↓reduceIte, holds_Ex]
    exact ⟨fun ⟨u, h⟩ => ⟨u, fun h => absurd rfl h, h⟩, fun ⟨u, _, h⟩ => ⟨u, h⟩⟩
  · have e : (match s with | .name "$any" => true | _ => false) = false := by split <;> simp_all
    conv => lhs; unfold den
    simp only [e, Bool.false_eq_true, ↓reduceIte, holds_bEx]
    exact ⟨fun ⟨u, hu, h⟩ => ⟨u, fun _ => hu, h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu hs, h⟩⟩

/-- `PICK x \in s : p` of a context: `\E x \in s : p`, and `g` of each
such `x`, give `g`, where `g` does not mention `x`. -/
theorem closeE_pick {hs : List Hyp} {ρ : Scope U} {x : _root_.String} {s p g : Expr}
    (hρ : ρ.lookup "=>" = none) (hx : ∀ y t, Hyp.new y t ∈ hs → y ≠ "=>") (hxx : x ≠ "=>")
    (hg : x ∉ allNames g) (m : Moment U)
    (h1 : M.holds (M.den ρ (closeE hs (.bind .ex x s p)) m))
    (h2 : M.holds (M.den ρ (closeE hs (.bind .all x s (.op "=>" [p, g]))) m)) :
    M.holds (M.den ρ (closeE hs g) m) := by
  have cons_none : ∀ {ρ : Scope U} {y : _root_.String} (u : Exp U), ρ.lookup "=>" = none → y ≠ "=>" →
      (((y, Meaning.exp u) :: ρ) : Scope U).lookup "=>" = none := fun {ρ y} u hρ hy => by
    have : (("=>" : _root_.String) == y) = false := by simpa using Ne.symm hy
    simp only [List.lookup, this, hρ]
  induction hs generalizing ρ with
  | nil =>
    simp only [closeE] at h1 h2 ⊢
    obtain ⟨u, hu, hp⟩ := holds_den_ex.1 h1
    have h := holds_den_all.1 h2 u hu
    rw [den_prim2 (cons_none _ hρ hxx)] at h
    have hgu := holds_imp.1 h hp
    rwa [den_agree g fun y hy => by
      have hyx : y ≠ x := fun e => hg (e ▸ mentions_allNames hy)
      show List.lookup y ((x, _) :: ρ) = List.lookup y ρ
      rw [List.lookup, beq_false_of_ne hyx]] at hgu
  | cons h hs ih =>
    have hx1 : ∀ y t, Hyp.new y t ∈ hs → y ≠ "=>" := fun y t hm => hx y t (.tail _ hm)
    cases h with
    | fact a =>
      simp only [closeE] at h1 h2 ⊢
      rw [den_prim2 hρ] at h1 h2 ⊢
      exact holds_imp.2 fun ha => ih hρ hx1 (holds_imp.1 h1 ha) (holds_imp.1 h2 ha)
    | new y t =>
      simp only [closeE] at h1 h2 ⊢
      rw [holds_den_all] at h1 h2 ⊢
      exact fun u hu => ih (cons_none _ hρ (hx y t (.head _))) hx1 (h1 u hu) (h2 u hu)

end Manyanlib.Ref.Spec.Model
