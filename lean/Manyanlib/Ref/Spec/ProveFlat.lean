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

/-! ## Of each `x \in s` -/

/-- Binding a name `e` does not mention changes nothing. -/
theorem den_cons_fresh {ρ : Scope U} {y : _root_.String} {w : Meaning U} {e : Expr} (hy : y ∉ allNames e) :
    M.den ((y, w) :: ρ) e = M.den ρ e :=
  den_agree e fun z hz => by
    have hzy : z ≠ y := fun h => hy (h ▸ mentions_allNames hz)
    show List.lookup z ((y, w) :: ρ) = List.lookup z ρ
    rw [List.lookup, beq_false_of_ne hzy]

/-- A state predicate of the definitions is one with a constant bound before them. -/
theorem statePred_cons_of_check {xs : List _root_.String} {c : _root_.String → U}
    {D : List (_root_.String × List _root_.String × Expr)} {e : Expr} (h : stateOkR? D.reverse e = true)
    (y : _root_.String) (u : U) :
    StatePred (M.den ((y, .exp fun _ => u) ::
      M.scopeOf ((xs.map fun z => (z, Meaning.exp fun _ => c z)) ++ M.preludeScope) D) e) := by
  have := stateOkR?_sound (M := M) (AllState.append (consts_state xs c) (preludeScope_state (M := M))) D.reverse e h
  rw [List.reverse_reverse] at this
  exact den_state e (StateIn.append (L := [(y, .exp fun _ => u)]) (fun x v hv => by
    simp only [List.lookup] at hv; split at hv <;> cases hv; exact statePred_const u) this (fun _ hx _ => hx))

theorem lookup_cons_none {ρ : Scope U} {y o : _root_.String} {w : Meaning U} (h : ρ.lookup o = none) (hy : o ≠ y) :
    (((y, w) :: ρ) : Scope U).lookup o = none := by
  simp only [List.lookup, beq_false_of_ne hy, h]

/-- The progress rule of each `x \in s`: its premises of each give `P ~> Q` of each. -/
theorem progress_all {ρ : Scope U} {x : _root_.String} {s P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"], ρ.lookup o = none)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"])
    (hP : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) P))
    (hQ : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) Q))
    (hNv : x ∉ allNames (.op "[A]_" [N, v]))
    (h1 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]],
      .op "\\/" [.op "'" [P], .op "'" [Q]]])) { cur := s', nxt := t }))
    (h2 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]],
      .op "'" [Q]])) { cur := s', nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hfair : ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) → ∀ i,
      (∀ j, i ≤ j → M.holds (M.den ((x, .exp fun _ => u) :: ρ) P (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den ((x, .exp fun _ => u) :: ρ) A,
        M.den ((x, .exp fun _ => u) :: ρ) v] (stepAt b j))) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: ρ) P) (M.den ((x, .exp fun _ => u) :: ρ) Q) b := by
  intro u hu
  exact progress_den (fun o ho => lookup_cons_none (hρ o ho) fun e => hx (by rw [← e]; exact ho)) (hP u) (hQ u)
    (fun s' t => holds_den_all.1 (h1 s' t) u fun _ => hu _)
    (fun s' t => holds_den_all.1 (h2 s' t) u fun _ => hu _) b
    (fun i => by rw [den_cons_fresh hNv]; exact hb i) (hfair u hu)

/-- `P => ENABLED <<A>>_v` of each `x \in s`, at a step of `P`. -/
theorem enabled_all {ρ : Scope U} {x : _root_.String} {s P A v : Expr}
    (hρ : ∀ o ∈ ["=>", "<<A>>_", "ENABLED"], ρ.lookup o = none) (hx : x ∉ ["=>", "<<A>>_", "ENABLED"])
    (h3 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [P, .op "ENABLED" [.op "<<A>>_" [A, v]]]))
      { cur := s', nxt := t }))
    (u : U) (hu : ∀ m, M.holds (M.mem u (M.den ρ s m))) (s' t : _root_.String → U)
    (hp : M.holds (M.den ((x, .exp fun _ => u) :: ρ) P { cur := s', nxt := t })) :
    M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [M.den ((x, .exp fun _ => u) :: ρ) A,
      M.den ((x, .exp fun _ => u) :: ρ) v]] { cur := s', nxt := t }) := by
  have l : ∀ o ∈ ["=>", "<<A>>_", "ENABLED"], (((x, Meaning.exp fun _ => u) :: ρ) : Scope U).lookup o = none :=
    fun o ho => lookup_cons_none (hρ o ho) fun e => hx (by rw [← e]; exact ho)
  have h := holds_den_all.1 (h3 s' t) u fun _ => hu _
  rw [den_prim2 (l "=>" (by simp)), den_prim1 (l "ENABLED" (by simp)), den_prim2 (l "<<A>>_" (by simp))] at h
  exact holds_imp.1 h hp

/-- **WF1 of each `x \in s`.** -/
theorem wf1_all {ρ : Scope U} {x : _root_.String} {s P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"], ρ.lookup o = none)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hP : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) P))
    (hQ : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) Q))
    (hNv : x ∉ allNames (.op "[A]_" [N, v]))
    (h1 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]],
      .op "\\/" [.op "'" [P], .op "'" [Q]]])) { cur := s', nxt := t }))
    (h2 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]],
      .op "'" [Q]])) { cur := s', nxt := t }))
    (h3 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [P, .op "ENABLED" [.op "<<A>>_" [A, v]]]))
      { cur := s', nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hwf : ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) →
      M.WF (M.den ((x, .exp fun _ => u) :: ρ) A) (M.den ((x, .exp fun _ => u) :: ρ) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: ρ) P) (M.den ((x, .exp fun _ => u) :: ρ) Q) b := by
  have s6 : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"],
      o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"] := by decide
  have s3 : ∀ o ∈ ["=>", "<<A>>_", "ENABLED"], o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"] := by
    decide
  exact progress_all (fun o ho => hρ o (s6 o ho)) (fun h => hx (s6 x h)) hP hQ hNv h1 h2 b hb
    fun u hu => fair_wf (enabled_all (fun o ho => hρ o (s3 o ho)) (fun h => hx (s3 x h)) h3 u hu) (hwf u hu)

/-- **SF1 of each `x \in s`**, of `P => ENABLED <<A>>_v`. -/
theorem sf1_all {ρ : Scope U} {x : _root_.String} {s P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"], ρ.lookup o = none)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hP : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) P))
    (hQ : ∀ u, StatePred (M.den ((x, .exp fun _ => u) :: ρ) Q))
    (hNv : x ∉ allNames (.op "[A]_" [N, v]))
    (h1 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]],
      .op "\\/" [.op "'" [P], .op "'" [Q]]])) { cur := s', nxt := t }))
    (h2 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]],
      .op "'" [Q]])) { cur := s', nxt := t }))
    (h3 : ∀ s' t, M.holds (M.den ρ (.bind .all x s (.op "=>" [P, .op "ENABLED" [.op "<<A>>_" [A, v]]]))
      { cur := s', nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hsf : ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) →
      M.SF (M.den ((x, .exp fun _ => u) :: ρ) A) (M.den ((x, .exp fun _ => u) :: ρ) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den ρ s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: ρ) P) (M.den ((x, .exp fun _ => u) :: ρ) Q) b :=
  wf1_all hρ hx hP hQ hNv h1 h2 h3 b hb fun u hu => sf_wf (hsf u hu)

end Manyanlib.Ref.Spec.Model
