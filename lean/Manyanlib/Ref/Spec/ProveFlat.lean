import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.ToLtl

/-! # A module with instances, its constants any values

`flatOk?_sound` gives `modSem` of a module with instances as the meaning
in `ref`'s flattening of it, its constants each a configuration's value.
`manyan-sem prove` needs it of constants of any values, and of the
flattening without its static checks, which the kernel can compute:
`flatOk?_at` gives it of any `ValScope`, which the constants `xs`, each
`c`'s value, are. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

/-- `decide +kernel`, and where the kernel finds the fact false (or cannot
compute it) the goal is left open as `sorry`, as a step it cannot prove is:
what the file builds on stays checked, and no theorem rests on that goal. -/
macro "kdecide" : tactic => `(tactic| first | decide +kernel | sorry)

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

/-- `PICK xs : p` of a context: `\E xs : p`, and `g` of each such `xs`, give
`g`, where `g` mentions none of them. -/
theorem closeE_pick {hs : List Hyp} {ρ : Scope U} {xs : List (_root_.String × Expr)} {p g : Expr}
    (hρ : ρ.lookup "=>" = none) (hx : ∀ y t, Hyp.new y t ∈ hs → y ≠ "=>")
    (hxs : ∀ q ∈ xs, q.1 ≠ "=>" ∧ q.1 ∉ allNames g) (m : Moment U)
    (h1 : M.holds (M.den ρ (closeE hs (xs.foldr (fun q e => .bind .ex q.1 q.2 e) p)) m))
    (h2 : M.holds (M.den ρ (closeE hs (xs.foldr (fun q e => .bind .all q.1 q.2 e) (.op "=>" [p, g]))) m)) :
    M.holds (M.den ρ (closeE hs g) m) := by
  have cons_none : ∀ {ρ : Scope U} {y : _root_.String} (u : Exp U), ρ.lookup "=>" = none → y ≠ "=>" →
      (((y, Meaning.exp u) :: ρ) : Scope U).lookup "=>" = none := fun {ρ y} u hρ hy => by
    have : (("=>" : _root_.String) == y) = false := by simpa using Ne.symm hy
    simp only [List.lookup, this, hρ]
  induction hs generalizing ρ with
  | nil =>
    simp only [closeE] at h1 h2 ⊢
    induction xs generalizing ρ with
    | nil =>
      simp only [List.foldr_nil] at h1 h2
      rw [den_prim2 hρ] at h2
      exact holds_imp.1 h2 h1
    | cons q xs ih =>
      obtain ⟨hq, hg⟩ := hxs q (.head _)
      simp only [List.foldr_cons] at h1 h2
      obtain ⟨u, hu, hp⟩ := holds_den_ex.1 h1
      have hgu := ih (fun q h => hxs q (.tail _ h)) (cons_none _ hρ hq) hp (holds_den_all.1 h2 u hu)
      rwa [den_agree g fun y hy => by
        have hyx : y ≠ q.1 := fun e => hg (e ▸ mentions_allNames hy)
        show List.lookup y ((q.1, _) :: ρ) = List.lookup y ρ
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

/-- The constants of a module: each constant's value, and each operator
constant's operator of values. -/
structure Consts (U : Type _) where
  val : _root_.String → U
  op : _root_.String → List U → U

/-- Operator constant `y`: `c.op y` of its arguments' values, at each
moment (an operator constant is of constant level: of its arguments'
values only). -/
def opConst (c : Consts U) (y : _root_.String) : Meaning U :=
  .op fun as m => c.op y (as.map fun a => Arg.toExp M a m)

/-- The constants `xs` and operator constants `ys`, `c`'s. -/
def constsScope (xs ys : List _root_.String) (c : Consts U) : Scope U :=
  xs.map (fun y => (y, Meaning.exp fun _ => c.val y)) ++ ys.map fun y => (y, M.opConst c y)

theorem constsScope_state (xs ys : List _root_.String) (c : Consts U) : AllState (M.constsScope xs ys c) :=
  AllState.append (consts_state xs c.val) fun x v hv => by
    obtain ⟨y, -, e⟩ := List.mem_map.1 (lookup_mem hv)
    cases e
    intro as has m m' hm
    show c.op _ _ = c.op _ _
    refine congrArg _ (List.map_congr_left fun a ha => ?_)
    cases a with
    | exp e => exact has _ ha m m' hm
    | op _ => rfl

theorem constsScope_nil (xs : List _root_.String) (c : Consts U) :
    M.constsScope xs [] c = xs.map fun y => (y, Meaning.exp fun _ => c.val y) := by
  simp [constsScope]

/-- `statePred_of_check`, of any scope of state meanings. -/
theorem statePred_of_scope {κ : Scope U} (hκ : AllState κ)
    {D : List (_root_.String × List _root_.String × Expr)} {e : Expr} (h : stateOkR? D.reverse e = true) :
    StatePred (M.den (M.scopeOf (κ ++ M.preludeScope) D) e) := by
  have := stateOkR?_sound (M := M) (AllState.append hκ (preludeScope_state (M := M))) D.reverse e h
  rw [List.reverse_reverse] at this
  exact den_state e this

/-- `statePred_cons_of_check`, of any scope of state meanings. -/
theorem statePred_cons_of_scope {κ : Scope U} (hκ : AllState κ)
    {D : List (_root_.String × List _root_.String × Expr)} {e : Expr} (h : stateOkR? D.reverse e = true)
    (y : _root_.String) (u : U) :
    StatePred (M.den ((y, .exp fun _ => u) :: M.scopeOf (κ ++ M.preludeScope) D) e) := by
  have := stateOkR?_sound (M := M) (AllState.append hκ (preludeScope_state (M := M))) D.reverse e h
  rw [List.reverse_reverse] at this
  exact den_state e (StateIn.append (L := [(y, .exp fun _ => u)]) (fun x v hv => by
    simp only [List.lookup] at hv; split at hv <;> cases hv; exact statePred_const u) this (fun _ hx _ => hx))

/-- `scope_none`, of constants and operator constants. -/
theorem constsScope_none {xs ys : List _root_.String} {c : Consts U} {D : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} (h : (D.map (·.1) ++ (xs ++ ys) ++ prelude.map (·.1)).contains x = false) :
    (M.scopeOf (M.constsScope xs ys c ++ M.preludeScope) D).lookup x = none := by
  simp only [List.contains_append, Bool.or_eq_false_iff] at h
  have nm : ∀ {l : List _root_.String}, l.contains x = false → x ∉ l := fun h hm => by
    rw [List.contains_iff_mem.2 hm] at h; cases h
  rw [scopeOf_lookup (nm h.1.1), List.lookup_append, preludeScope_none (nm h.2), constsScope, List.lookup_append]
  have hn : ∀ (l : List _root_.String) (f : _root_.String → Meaning U), x ∉ l → (l.map fun y => (y, f y)).lookup x = none :=
    fun l f hx => by
      cases hl : (l.map fun y => (y, f y)).lookup x with
      | none => rfl
      | some v =>
        obtain ⟨y, hy, e⟩ := List.mem_map.1 (lookup_mem hl)
        cases e; exact absurd hy hx
  rw [hn xs _ (nm h.1.2.1), hn ys _ (nm h.1.2.2)]; rfl

theorem lookup_map_mem {x : _root_.String} (f : _root_.String → Meaning U) :
    ∀ {l : List _root_.String}, x ∈ l → (l.map fun y => (y, f y)).lookup x = some (f x)
  | [], hx => by cases hx
  | y :: l, hx => by
    by_cases e : x = y
    · subst e; simp [List.lookup]
    · simp only [List.map_cons, List.lookup, beq_false_of_ne e]
      exact lookup_map_mem f ((List.mem_cons.1 hx).resolve_left e)

/-- `scope_const`, of constants and operator constants. -/
theorem constsScope_const {xs ys : List _root_.String} {c : Consts U} {D : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} (hd : (D.map (·.1)).contains x = false) (hx : xs.contains x = true) :
    (M.scopeOf (M.constsScope xs ys c ++ M.preludeScope) D).lookup x = some (.exp fun _ => c.val x) := by
  have hD : x ∉ D.map (·.1) := fun hm => by rw [List.contains_iff_mem.2 hm] at hd; cases hd
  rw [scopeOf_lookup hD, constsScope, List.append_assoc, List.lookup_append,
    lookup_map_mem (fun y => Meaning.exp fun _ => c.val y) (List.contains_iff_mem.1 hx)]
  rfl

/-- An operator constant's meaning, of constants and operator constants. -/
theorem constsScope_op {xs ys : List _root_.String} {c : Consts U} {D : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} (hd : (D.map (·.1)).contains x = false) (hx : xs.contains x = false) (hy : ys.contains x = true) :
    (M.scopeOf (M.constsScope xs ys c ++ M.preludeScope) D).lookup x = some (M.opConst c x) := by
  have hD : x ∉ D.map (·.1) := fun hm => by rw [List.contains_iff_mem.2 hm] at hd; cases hd
  have hn : (xs.map fun y => (y, Meaning.exp fun _ => c.val y)).lookup x = none := by
    cases hl : (xs.map fun y => (y, Meaning.exp fun _ => c.val y)).lookup x with
    | none => rfl
    | some v =>
      obtain ⟨y, hy', e⟩ := List.mem_map.1 (lookup_mem hl)
      cases e; rw [List.contains_iff_mem.2 hy'] at hx; cases hx
  rw [scopeOf_lookup hD, constsScope, List.append_assoc, List.lookup_append, hn, List.lookup_append,
    lookup_map_mem (fun y => M.opConst c y) (List.contains_iff_mem.1 hy)]
  rfl

end Manyanlib.Ref.Spec.Model

/-! ## `WITNESS` -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- What a context's claims give, its claim gives: `a` and `b` give `g` in
every scope that names none of `O` as `ρ` does, so in the context `hs`. -/
theorem closeE_lift2 {O : List _root_.String} {hs : List Hyp} {ρ : Scope U} {a b g : Expr}
    (hρ : ∀ o ∈ O, ρ.lookup o = none) (hi : "=>" ∈ O) (hx : (hs.all fun | .new x _ => !O.contains x | .fact _ => true) = true)
    (m : Moment U)
    (f : ∀ ρ' : Scope U, (∀ o ∈ O, ρ'.lookup o = none) → M.holds (M.den ρ' a m) → M.holds (M.den ρ' b m) →
      M.holds (M.den ρ' g m))
    (h1 : M.holds (M.den ρ (closeE hs a) m)) (h2 : M.holds (M.den ρ (closeE hs b) m)) :
    M.holds (M.den ρ (closeE hs g) m) := by
  induction hs generalizing ρ with
  | nil => simp only [closeE] at h1 h2 ⊢; exact f ρ hρ h1 h2
  | cons h hs ih =>
    rw [List.all_cons, Bool.and_eq_true] at hx
    cases h with
    | fact c =>
      simp only [closeE] at h1 h2 ⊢
      rw [den_prim2 (hρ _ hi)] at h1 h2 ⊢
      exact holds_imp.2 fun hc => ih hρ hx.2 (holds_imp.1 h1 hc) (holds_imp.1 h2 hc)
    | new x s =>
      simp only [closeE] at h1 h2 ⊢
      have hρ' : ∀ u : Exp U, ∀ o ∈ O, (((x, Meaning.exp u) :: ρ) : Scope U).lookup o = none := fun u o ho =>
        lookup_cons_none (hρ o ho) fun e => by
          have hxO : x ∉ O := by simpa using hx.1
          exact hxO (e ▸ ho)
      rw [holds_den_all] at h1 h2 ⊢
      exact fun u hu => ih (hρ' _) hx.2 (h1 u hu) (h2 u hu)

/-- `\A x \in {d} : p` of `\E x : p`: its witness is `d`'s value. -/
theorem den_witness (h : M.Axioms) {ρ : Scope U} {x : _root_.String} {s d p : Expr} {m : Moment U}
    (hρ : ρ.lookup "{}" = none) (hm : s ≠ .name "$any" → M.holds (M.mem (M.den ρ d m) (M.den ρ s m)))
    (ha : M.holds (M.den ρ (.bind .all x (.op "{}" [d]) p) m)) : M.holds (M.den ρ (.bind .ex x s p) m) := by
  have he : (Expr.op "{}" [d]) ≠ .name "$any" := by simp
  refine holds_den_ex.2 ⟨M.den ρ d m, hm, holds_den_all.1 ha (M.den ρ d m) fun _ => ?_⟩
  rw [den_prim1 hρ]
  exact (holds_mem_enum h).2 (List.mem_singleton.2 rfl)

/-- `WITNESS d`, of a context `hs`: `d \in a` and `p` of each `x \in {d}`
give `\E x \in a : p`. -/
theorem closeE_witness (h : M.Axioms) {hs : List Hyp} {ρ : Scope U} {x : _root_.String} {a d p : Expr}
    (hρ : ∀ o ∈ ["=>", "\\in", "{}"], ρ.lookup o = none)
    (hx : (hs.all fun | .new x _ => !["=>", "\\in", "{}"].contains x | .fact _ => true) = true) (m : Moment U)
    (h1 : M.holds (M.den ρ (closeE hs (.op "\\in" [d, a])) m))
    (h2 : M.holds (M.den ρ (closeE hs (.bind .all x (.op "{}" [d]) p)) m)) :
    M.holds (M.den ρ (closeE hs (.bind .ex x a p)) m) :=
  closeE_lift2 hρ (by simp) hx m (fun ρ' hρ' h1 h2 => by
    rw [den_prim2 (hρ' "\\in" (by simp))] at h1
    exact den_witness h (hρ' _ (by simp)) (fun _ => h1) h2) h1 h2

/-- `WITNESS d` of `\E x : p`. -/
theorem closeE_witness_any (h : M.Axioms) {hs : List Hyp} {ρ : Scope U} {x : _root_.String} {d p : Expr}
    (hρ : ∀ o ∈ ["=>", "\\in", "{}"], ρ.lookup o = none)
    (hx : (hs.all fun | .new x _ => !["=>", "\\in", "{}"].contains x | .fact _ => true) = true) (m : Moment U)
    (h2 : M.holds (M.den ρ (closeE hs (.bind .all x (.op "{}" [d]) p)) m)) :
    M.holds (M.den ρ (closeE hs (.bind .ex x (.name "$any") p)) m) :=
  closeE_lift2 hρ (by simp) hx m (fun ρ' hρ' _ h2 => den_witness h (hρ' _ (by simp)) (fun hs => absurd rfl hs) h2) h2 h2

end Manyanlib.Ref.Spec.Model

/-! ## SF1 of `[]p => <>ENABLED <<A>>_v` -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A behavior from its `i`th state is weakly fair as it is. -/
theorem WF_suffix {A v : Exp U} {b : _root_.Nat → _root_.String → U} (i : _root_.Nat) (h : M.WF A v b) :
    M.WF A v fun k => b (i + k) := fun ⟨n, hn⟩ k => by
  have he : ∀ j, i + n ≤ j → M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j)) := fun j hj => by
    have := hn (j - i) (by omega)
    rwa [show stepAt (fun k => b (i + k)) (j - i) = stepAt b j from by
      simp only [stepAt]; rw [show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega]] at this
  obtain ⟨j, hj, ha⟩ := h ⟨i + n, he⟩ (i + k)
  refine ⟨j - i, by omega, ?_⟩
  rwa [show stepAt (fun k => b (i + k)) (j - i) = stepAt b j from by
    simp only [stepAt]; rw [show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega]]

/-- A behavior from its `i`th state is strongly fair as it is. -/
theorem SF_suffix {A v : Exp U} {b : _root_.Nat → _root_.String → U} (i : _root_.Nat) (h : M.SF A v b) :
    M.SF A v fun k => b (i + k) := fun hE k => by
  have e : ∀ j, i ≤ j → stepAt (fun k => b (i + k)) (j - i) = stepAt b j := fun j hj => by
    simp only [stepAt]; rw [show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega]
  have hE' : ∀ n, ∃ j, n ≤ j ∧ M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j)) := fun n => by
    obtain ⟨j, hj, he⟩ := hE n
    exact ⟨i + j, by omega, he⟩
  obtain ⟨j, hj, ha⟩ := h hE' (i + k)
  exact ⟨j - i, by omega, by rwa [e j (by omega)]⟩

/-- **SF1**, its premise that `ENABLED <<A>>_v` comes where `P` holds from
some state on. -/
theorem fair_sf_from {P A v : Exp U} {b : _root_.Nat → _root_.String → U}
    (h3 : ∀ i, (∀ j, i ≤ j → M.holds (P (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j)))
    (hsf : M.SF A v b) :
    ∀ i, (∀ j, i ≤ j → M.holds (P (stepAt b j))) → ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j)) :=
  fun i hall => hsf (fun k => (h3 (max i k) fun j hj => hall j (Nat.le_trans (Nat.le_max_left _ _) hj)).imp
    fun _ ⟨hj, he⟩ => ⟨Nat.le_trans (Nat.le_max_right _ _) hj, he⟩) i

theorem ev_sat {Q : Exp U} {b : _root_.Nat → _root_.String → U} :
    (Ltl.eventually (.atom Q true)).Sat (stepI M) b ↔ ∃ j, M.holds (Q (stepAt b j)) := by
  simp [Ltl.Sat, stepI, stepAt]

end Manyanlib.Ref.Spec.Model

/-! ## Fairness of one element

`\A y \in s : WF_v(a)` at `t \in s`: `a` with `t` written for `y` means what
`a` does where `y` has `t`'s value. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `a` with `t` written for `y`, `t` neither bound nor free in `a`. -/
theorem den_elem {ρ ρ0 : Scope U} {y t : _root_.String} {e : Exp U} {a a' : Expr} (ha' : a' = a.renameTo y t)
    (hl : ρ.lookup t = some (.exp e)) (hag : ∀ z, Mentions z a → z ≠ y → ρ.lookup z = ρ0.lookup z)
    (hfix : y ∉ ["@", "$self", "$any", "SelectSeq"] ∧ t ∉ ["@", "$self", "$any", "SelectSeq"])
    (hb : y ∉ a.binders ∧ t ∉ a.binders) (ht : t = y ∨ t ∉ allNames a) :
    M.den ρ a' = M.den ((y, .exp e) :: ρ0) a := by
  let r : _root_.String → Option _root_.String := fun x => if x = y then some t else none
  have hr : ∀ x x', r x = some x' → x = y ∧ x' = t := fun x x' h => by
    simp only [r] at h; split at h
    · exact ⟨‹_›, by cases h; rfl⟩
    · cases h
  have un : ∀ S : List _root_.String, y ∉ S → t ∉ S → Untouched r S := fun S h1 h2 =>
    ⟨fun z hz => by simp only [r]; rw [if_neg fun e : z = y => h1 (e ▸ hz)], fun x x' h => (hr x x' h).2 ▸ h2⟩
  have e1 : a' = a.rename (renamer r) [] := by
    rw [ha', Expr.renameTo]
    congr 1; funext z
    by_cases h : z = y
    · simp only [renamer, r, h, beq_self_eq_true, ↓reduceIte, Option.map_some]
      exact congrArg some (funext fun o => by cases o <;> rfl)
    · simp [renamer, r, h]
  have e2 : M.den ρ (a.rename (renamer r) []) = M.den ((y, .exp e) :: ρ) a := by
    refine den_rename (un _ hfix.1 hfix.2) a ⟨fun x hx hi => ?_, fun x x' h => ?_⟩ (by simp) (un _ hb.1 hb.2)
      fun x hx hn z hz => ?_
    · have hxy : x ≠ y := fun e => by simp [r, e] at hx
      simp only [List.lookup, beq_false_of_ne hxy]
    · obtain ⟨rfl, rfl⟩ := hr x x' h
      simp [hl]
    · obtain ⟨rfl, rfl⟩ := hr z x hz
      rcases ht with e | e
      · simp [r, e] at hn
      · exact e (mentions_allNames hx)
  rw [e1, e2]
  refine den_agree a fun z hz => ?_
  by_cases h : z = y
  · subst h; simp [List.lookup]
  · simp only [List.lookup, beq_false_of_ne h]
    exact hag z hz h

/-- A name bound that `e` does not mention changes nothing. -/
theorem lookup_other {ρ : Scope U} {t z : _root_.String} {w : Meaning U} {e : Expr} (hz : Mentions z e)
    (ht : t ∉ allNames e) : (((t, w) :: ρ) : Scope U).lookup z = ρ.lookup z := by
  have : z ≠ t := fun h => ht (h ▸ mentions_allNames hz)
  simp only [List.lookup, beq_false_of_ne this]

theorem den_skip {ρ : Scope U} {y : _root_.String} {w : Meaning U} {e : Expr} (hy : y ∉ allNames e) :
    M.den ρ e = M.den ((y, w) :: ρ) e := (den_cons_fresh hy).symm

theorem den_other {ρ : Scope U} {t y : _root_.String} {w w' : Meaning U} {e : Expr} (ht : t ∉ allNames e)
    (hy : y ∉ allNames e) : M.den ((t, w) :: ρ) e = M.den ((y, w') :: ρ) e := by
  rw [den_cons_fresh ht, den_cons_fresh hy]

/-- A constant `t` of a set of state level, everywhere: a cited `t \in s`. -/
theorem mem_const {ρ : Scope U} {t : _root_.String} {s : Expr} {u : U}
    (ht : ρ.lookup t = some (.exp fun _ => u)) (hs : StatePred (M.den ρ s)) (hi : ρ.lookup "\\in" = none)
    (h : ∀ c n, M.holds (M.den ρ (.op "\\in" [.name t, s]) { cur := c, nxt := n })) (m : Moment U) :
    M.holds (M.mem u (M.den ρ s m)) := by
  have h' := h m.cur m.nxt
  rw [den_prim2 hi] at h'
  have e : M.den ρ (.name t) = fun _ => u := by funext m'; rw [den, ht]
  rw [e] at h'
  rwa [hs m ⟨m.cur, m.nxt, false⟩ rfl]

end Manyanlib.Ref.Spec.Model

/-! ## Fairness of one element that is a literal

`\A y \in s : WF_v(o(.., y, ..))` at a literal `t \in s`: `o(.., t, ..)`
means what `o(.., y, ..)` does where `y` has `t`'s value. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- The argument `a`, `t` written for it where it is `y`. -/
def litArg (y : _root_.String) (t : Expr) : Expr → Expr
  | .name z => if z = y then t else .name z
  | a => a

/-- An integer or a string. -/
def isLit : Expr → Bool
  | .int _ | .str _ => true
  | _ => false

/-- Whether an argument is `y`, or does not mention it and is no `LAMBDA`. -/
def litOk (y : _root_.String) : Expr → Bool
  | .name _ => true
  | .lambda .. => false
  | a => !(allNames a).contains y

theorem den_lit_args {ρ : Scope U} {y : _root_.String} {t : Expr} {u : U} (ht : isLit t = true)
    (hu : ∀ ρ' : Scope U, M.den ρ' t = fun _ => u) : ∀ args : List Expr, args.all (litOk y) = true →
    M.denList ρ (args.map (litArg y t)) = M.denList ((y, .exp fun _ => u) :: ρ) args ∧
    M.denArgs ρ (args.map (litArg y t)) = M.denArgs ((y, .exp fun _ => u) :: ρ) args
  | [], _ => by simp [denList, denArgs]
  | a :: args, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hl, ha⟩ := den_lit_args (ρ := ρ) ht hu args h.2
    have arg : ∀ e, isLit e = true → ∀ ρ' : Scope U, ∀ l, M.denArgs ρ' (e :: l) = .exp (M.den ρ' e) :: M.denArgs ρ' l :=
      fun e he ρ' l => by
        cases e <;> simp [isLit] at he <;> (conv => lhs; unfold denArgs)
    have other : ∀ z, z ≠ y → List.lookup z (((y, Meaning.exp fun _ => u) :: ρ) : Scope U) = ρ.lookup z := fun z hz => by
      simp only [List.lookup, beq_false_of_ne hz]
    by_cases hn : ∃ z, a = .name z
    · obtain ⟨z, rfl⟩ := hn
      by_cases hz : z = y
      · subst hz
        have e : M.den (((z, .exp fun _ => u) :: ρ) : Scope U) (.name z) = fun _ => u := by
          rw [den]; simp [List.lookup]
        have r : M.denArgs (((z, .exp fun _ => u) :: ρ) : Scope U) (.name z :: args) =
            .exp (fun _ => u) :: M.denArgs ((z, .exp fun _ => u) :: ρ) args := by
          conv => lhs; unfold denArgs
          simp [List.lookup, e]
        simp only [List.map_cons, litArg, ↓reduceIte, denList, hl, e, hu, arg t ht, r, ha, and_self]
      · have e : M.den (((y, .exp fun _ => u) :: ρ) : Scope U) (.name z) = M.den ρ (.name z) := by
          rw [den, den, other z hz]
        simp only [List.map_cons, litArg, if_neg hz, denList, hl, e, denArgs, ha, other z hz, and_self]
    · have hm : litArg y t a = a := by
        unfold litArg; split
        · exact absurd ⟨_, rfl⟩ hn
        · rfl
      have hlam : ∀ ps b, a ≠ .lambda ps b := fun ps b e => by rw [e] at h; simp [litOk] at h
      have hy : y ∉ allNames a := by
        have h1 := h.1
        unfold litOk at h1
        split at h1
        · exact absurd ⟨_, rfl⟩ hn
        · exact absurd rfl (hlam _ _)
        · simpa using h1
      have e := den_cons_fresh (M := M) (ρ := ρ) (w := .exp fun _ => u) hy
      refine ⟨by simp only [List.map_cons, hm, denList, hl, e], ?_⟩
      have d : ∀ ρ' : Scope U, ∀ l, M.denArgs ρ' (a :: l) = .exp (M.den ρ' a) :: M.denArgs ρ' l := fun ρ' l => by
        conv => lhs; unfold denArgs
        split
        · exact absurd rfl (hlam _ _)
        · exact absurd ⟨_, rfl⟩ hn
        · rfl
      rw [List.map_cons, hm, d, d, ha, e]

/-- `o` applied, a literal `t` written for the arguments that are `y`. -/
theorem den_lit {ρ : Scope U} {y o : _root_.String} {t : Expr} {u : U} {args : List Expr} {a' : Expr}
    (ha' : a' = .op o (args.map (litArg y t))) (ht : isLit t = true) (hu : ∀ ρ' : Scope U, M.den ρ' t = fun _ => u)
    (ho : o ≠ y) (h : args.all (litOk y) = true) :
    M.den ρ a' = M.den ((y, .exp fun _ => u) :: ρ) (.op o args) := by
  obtain ⟨hl, ha⟩ := den_lit_args (M := M) (ρ := ρ) ht hu args h
  have e : List.lookup o (((y, Meaning.exp fun _ => u) :: ρ) : Scope U) = ρ.lookup o := by
    simp only [List.lookup, beq_false_of_ne ho]
  rw [ha', den, den, e, hl, ha]
  simp only [List.isEmpty_map]

/-- An expression of one value everywhere, of a set of state level: a cited
`t \in s`. -/
theorem mem_lit {ρ : Scope U} {t s : Expr} {u : U} (ht : M.den ρ t = fun _ => u) (hs : StatePred (M.den ρ s))
    (hi : ρ.lookup "\\in" = none) (h : ∀ c n, M.holds (M.den ρ (.op "\\in" [t, s]) { cur := c, nxt := n }))
    (m : Moment U) : M.holds (M.mem u (M.den ρ s m)) := by
  have h' := h m.cur m.nxt
  rw [den_prim2 hi, ht] at h'
  rwa [hs m ⟨m.cur, m.nxt, false⟩ rfl]

end Manyanlib.Ref.Spec.Model

/-! ## `toLtl`'s formula of `<>q` -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U} {c : Ctx} {r : Expr × Env → Exp U} {ρ : Env}

/-- `<>x`, `x` not temporal: `<>`'s formula. -/
theorem writes_eventually {k : _root_.Nat} {x : Expr} {P : Exp U} (ht : temporal c ρ 64 x = false)
    (h : M.Reads c r ρ x P) :
    M.Writes c r ρ (k + 1) (.op "<>" [x]) ((Ltl.eventually (.atom P true)).Sat (stepI M)) := by
  intro pos d hk
  have hT : temporal c ρ 64 (.op "<>" [x]) = true := temporal_op _ (by decide)
  have hd : ¬ d > 1000 := by omega
  refine ⟨if pos then .eventually (leaf c ρ pos x) else .always (leaf c ρ pos x), ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, toLtl_leaf ht]
    rfl
  cases pos <;>
    simp only [Ltl.Sat, leaf_reads h, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI]

end Manyanlib.Ref.Spec.Model
