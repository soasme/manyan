import Manyanlib.Ref.Spec.TemporalRun

/-! # Temporal operators reached through an operator a module defines, and `LET` operators

`toLtl` (`Ref/Check.lean`) expands a defined operator's body with its parameters bound to its
arguments' expressions where those are not constants, and `LET` binds the same way: an
environment of closures. `ClEnv` says such an environment, and the scope and temporal scope
`tden` reads it in, bind each name alike: a closure's expression is read in the scope it was
made in. -/

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref
open Model (Mentions AtomSat atomIn semIn_nil atomIn_of_none)
universe u

theorem lookup_none_of' {α : Type _} {l : List (_root_.String × α)} {y : _root_.String} (h : y ∉ l.map (·.1)) :
    l.lookup y = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hne : y ≠ p.1 := fun e => h (by simp [e])
    simp only [List.lookup, beq_false_of_ne hne]
    exact ih fun hm => h (List.mem_cons_of_mem _ hm)

/-- Every name `e` mentions is one it names (`namesIn`). -/
theorem mentions_namesIn {z : _root_.String} {e : Expr} (h : Mentions z e) : z ∈ namesIn e := by
  induction h with
  | name => rw [namesIn]; simp
  | op => rw [namesIn]; simp
  | arg ha _ ih => rw [namesIn]; exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ih⟩)
  | bindSet _ ih => rw [namesIn]; simp [ih]
  | bindBody _ _ ih => rw [namesIn]; simp [ih]
  | select e => rw [namesIn]; simp [e]
  | param hp => rw [namesIn]; simp [hp]
  | letDef _ ih => rw [namesIn]; simp [ih]
  | letBody _ _ ih => rw [namesIn]; simp [ih]
  | field hf _ ih =>
    rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨_, hf⟩, List.mem_attach _ _, ih⟩
  | fieldSet hf _ ih =>
    rw [namesIn]; exact List.mem_flatMap.2 ⟨⟨_, hf⟩, List.mem_attach _ _, ih⟩
  | exceptFcn _ ih => rw [namesIn]; simp [ih]
  | exceptKey hq hk _ ih =>
    rw [namesIn]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨_, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, hk⟩, List.mem_attach _ _, ih⟩)
  | exceptVal hq _ ih =>
    rw [namesIn]; refine List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨_, hq⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_right _ ih
  | guard ha _ ih =>
    unfold namesIn; refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_left _ ih
  | arm ha _ ih =>
    unfold namesIn; refine List.mem_append_left _ (List.mem_flatMap.2 ⟨⟨_, ha⟩, List.mem_attach _ _, ?_⟩)
    exact List.mem_append_right _ ih
  | other _ ih => rw [namesIn]; simp [ih]
  | lamParam hp => rw [namesIn]; simp [hp]
  | lamBody _ ih => rw [namesIn]; simp [ih]


/-- `y` names, in `ρ`, a closure whose expression is temporal wherever it is read. -/
def visTemE (ρ : Env) (y : _root_.String) : Bool :=
  match ρ.lookup y with
  | some (.expr d _) => temW? (fun _ => false) d
  | _ => false

section Cl
variable {U : Type u} (M : Model U) (ρ0 : Scope U) (defs : List (_root_.String × List _root_.String × Expr))
  (T Mb : _root_.String → Bool)

/-- An environment of closures, the scope and temporal scope `tden` reads it in: a name bound to
an expression `d` (made in `ρ'`) is `d`'s meaning in the scope `ρ'` has, and temporal where `d` is;
one bound to an operator, the operator it makes there. Below them, the module's scope `ρ0` and a
temporal scope of its definitions. -/
inductive ClEnv : Env → Scope U → TScope U → Prop
  | nil {τ : TScope U} : Model.WScope M ρ0 defs T Mb τ → ClEnv [] ρ0 τ
  | expr {x : _root_.String} {d : Expr} {ρ' : Env} {σ' : Scope U} {τ' : TScope U} {ρ : Env} {σ : Scope U}
      {τ : TScope U} : ClEnv ρ' σ' τ' → ClEnv ρ σ τ → (tem τ' d = true → temW? (fun _ => false) d = true) →
      (∀ y, T y = true → ρ'.lookup y = none → Mentions y d → tflag τ' y = true) →
      ClEnv ((x, .expr d ρ') :: ρ) ((x, .exp (M.den σ' d)) :: σ)
        ((x, if tem τ' d then some (true, fun _ _ => M.tden σ' τ' d) else none) :: τ)
  | op {x : _root_.String} {ps : List _root_.String} {d : Expr} {ρ' : Env} {σ' : Scope U} {τ' : TScope U} {ρ : Env}
      {σ : Scope U} {τ : TScope U} : ps ≠ [] → ClEnv ρ' σ' τ' → ClEnv ρ σ τ →
      tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ') d = false →
      ClEnv ((x, .op ps d ρ') :: ρ) ((x, .op fun as => M.den (M.bindParams ps as ++ σ') d) :: σ)
        ((x, M.entry σ' τ' ps d fun ρ τ => M.tden ρ τ d) :: τ)

variable {M ρ0 defs T Mb}

theorem ClEnv.nil_inv {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb [] σ τ) :
    σ = ρ0 ∧ Model.WScope M ρ0 defs T Mb τ := by
  cases h with
  | nil hw => exact ⟨rfl, hw⟩

/-- A name `ρ` does not bind is read as the base does. -/
theorem ClEnv.lookup_none {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hy : ρ.lookup y = none) :
    ∃ τb, Model.WScope M ρ0 defs T Mb τb ∧ σ.lookup y = ρ0.lookup y ∧ τ.lookup y = τb.lookup y := by
  induction h with
  | nil hw => exact ⟨_, hw, rfl, rfl⟩
  | @expr x d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    have hne : y ≠ x := fun e => by subst e; simp [List.lookup] at hy
    simp only [List.lookup, beq_false_of_ne hne] at hy ⊢
    exact ih hy
  | @op x ps d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    have hne : y ≠ x := fun e => by subst e; simp [List.lookup] at hy
    simp only [List.lookup, beq_false_of_ne hne] at hy ⊢
    exact ih hy

/-- A name `ρ` binds to an expression. -/
theorem ClEnv.expr_lookup {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    {d : Expr} {ρ' : Env} (hy : ρ.lookup y = some (.expr d ρ')) :
    ∃ σ' τ', ClEnv M ρ0 defs T Mb ρ' σ' τ' ∧ σ.lookup y = some (.exp (M.den σ' d)) ∧
      τ.lookup y = some (if tem τ' d then some (true, fun _ _ => M.tden σ' τ' d) else none) ∧
      (tem τ' d = true → temW? (fun _ => false) d = true) ∧
      (∀ y, T y = true → ρ'.lookup y = none → Mentions y d → tflag τ' y = true) := by
  induction h with
  | nil hw => simp [List.lookup] at hy
  | @expr x d0 ρ0' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Def.expr.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨σ', τ', h1, by simp [List.lookup], by simp [List.lookup], h3, h4⟩
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy
  | @op x ps d0 ρ0' σ' τ' ρ σ τ _ h1 h2 _ ih1 ih2 =>
    by_cases e : y = x
    · subst e; simp [List.lookup] at hy
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy

/-- A name `ρ` binds to an operator. -/
theorem ClEnv.op_lookup {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    {ps : List _root_.String} {d : Expr} {ρ' : Env} (hy : ρ.lookup y = some (.op ps d ρ')) :
    ps ≠ [] ∧ ∃ σ' τ', ClEnv M ρ0 defs T Mb ρ' σ' τ' ∧
      σ.lookup y = some (.op fun as => M.den (M.bindParams ps as ++ σ') d) ∧
      τ.lookup y = some (M.entry σ' τ' ps d fun ρ τ => M.tden ρ τ d) ∧
      tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ') d = false := by
  induction h with
  | nil hw => simp [List.lookup] at hy
  | @expr x d0 ρ0' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e; simp [List.lookup] at hy
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy
  | @op x ps0 d0 ρ0' σ' τ' ρ σ τ h0 h1 h2 h3 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      simp only [List.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Def.op.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨h0, σ', τ', h1, by simp [List.lookup], by simp [List.lookup], h3⟩
    · simp only [List.lookup, beq_false_of_ne e] at hy ⊢
      exact ih2 hy

/-- A name the temporal scope calls temporal is the base's, or a closure `ρ` binds that is. -/
theorem ClEnv.tflag {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hy : tflag τ y = true) : (ρ.lookup y = none ∧ Mb y = true) ∨ visTemE ρ y = true := by
  induction h with
  | nil hw => obtain ⟨_, hMb, -⟩ := hw; exact .inl ⟨rfl, hMb y hy⟩
  | @expr x d ρ' σ' τ' ρ σ τ h1 h2 h3 h4 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      right
      by_cases ht : tem τ' d = true
      · simp only [visTemE, List.lookup, beq_self_eq_true, ↓reduceIte]; exact h3 ht
      · simp [Spec.tflag, List.lookup, beq_self_eq_true, ht] at hy
    · rw [tflag_cons_ne e] at hy
      rcases ih2 hy with ⟨hl, hm⟩ | hv
      · exact .inl ⟨by simpa [List.lookup, beq_false_of_ne e] using hl, hm⟩
      · right; simpa [visTemE, List.lookup, beq_false_of_ne e] using hv
  | @op x ps d ρ' σ' τ' ρ σ τ h0 h1 h2 h3 ih1 ih2 =>
    by_cases e : y = x
    · subst e
      exfalso
      cases ps with
      | nil => exact h0 rfl
      | cons p ps' =>
        simp only [List.map_cons, List.cons_append] at h3
        simp [Spec.tflag, List.lookup, beq_self_eq_true, Model.entry, h3] at hy
    · rw [tflag_cons_ne e] at hy
      rcases ih2 hy with ⟨hl, hm⟩ | hv
      · exact .inl ⟨by simpa [List.lookup, beq_false_of_ne e] using hl, hm⟩
      · right; simpa [visTemE, List.lookup, beq_false_of_ne e] using hv

end Cl

/-! ## The `LET`s `leafAtomOf` wraps around an atom mean what the closures do -/

theorem optMapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {ws : List β}, l.mapM g = some ws →
    ∀ b ∈ ws, ∃ a ∈ l, g a = some b
  | [], ws, h, b, hb => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; cases hb
  | a :: l, ws, h, b, hb => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hg : g a with
    | none => rw [hg] at h; cases h
    | some b0 =>
      rw [hg] at h
      cases hl : l.mapM g with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h; simp only [pure, Option.some.injEq] at h; subst h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, .head _, hg⟩
        · obtain ⟨a', ha', e⟩ := optMapM_mem hl b hb
          exact ⟨a', .tail _ ha', e⟩

theorem optMapM_map {α β γ : Type} {g : α → Option β} {k : β → γ} {i : α → γ} (hk : ∀ a b, g a = some b → k b = i a) :
    ∀ {l : List α} {ws : List β}, l.mapM g = some ws → ws.map k = l.map i
  | [], ws, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | a :: l, ws, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hg : g a with
    | none => rw [hg] at h; cases h
    | some b0 =>
      rw [hg] at h
      cases hl : l.mapM g with
      | none => rw [hl] at h; cases h
      | some bs =>
        rw [hl] at h; simp only [pure, Option.some.injEq] at h; subst h
        simp only [List.map_cons, hk a b0 hg, optMapM_map hk hl]

theorem wrapDef_fst {w : Env → Expr → Option Expr} {ρ : Env} {n : _root_.String} {q : _root_.String × List _root_.String × Expr}
    (h : wrapDef w ρ n = some q) : q.1 = n := by
  unfold wrapDef at h
  split at h
  · next x d ρ' hl =>
    cases hw : w ρ' d with
    | none => simp [hw] at h
    | some w' => simp only [hw, Option.map_some, Option.some.injEq] at h; subst h; rfl
  · split at h
    · cases h
    · cases h; rfl
  · cases h

/-- What a `LET` of `n(ps) == w` binds. -/
noncomputable def letEntry {U : Type u} (M : Model U) (ρ0 : Scope U) (q : _root_.String × List _root_.String × Expr) :
    _root_.String × Meaning U :=
  (q.1, if q.2.1.isEmpty then .exp (M.den ρ0 q.2.2) else .op fun as => M.den (M.bindParams q.2.1 as ++ ρ0) q.2.2)

/-- The `LET`s, each of an expression that names none of their names, bind what `letEntry` says. -/
theorem den_wraps {U : Type u} (M : Model U) (ρ0 : Scope U) (e : Expr) :
    ∀ (L : List (_root_.String × List _root_.String × Expr)) (pre : Scope U),
      (∀ q ∈ L, ∀ y ∈ namesIn q.2.2, y ∉ pre.map (·.1) ∧ y ∉ L.map (·.1)) →
      M.den (pre ++ ρ0) (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e) =
        M.den ((L.map (letEntry M ρ0)).reverse ++ pre ++ ρ0) e
  | [], pre, _ => by simp
  | q :: L, pre, h => by
    obtain ⟨n, ps, w⟩ := q
    have hq := h (n, ps, w) (.head _)
    have hag : ∀ as : List (Arg U), Model.Agree (M.bindParams ps as ++ (pre ++ ρ0)) (M.bindParams ps as ++ ρ0) w := fun as =>
      Model.Agree.append (fun y hy => by
        have := (h (n, ps, w) (.head _) y (mentions_namesIn hy)).1
        rw [List.lookup_append, lookup_none_of' this]; rfl) _
    have e1 : M.den (pre ++ ρ0) w = M.den ρ0 w := Model.den_agree w fun y hy => by
      have := (h (n, ps, w) (.head _) y (mentions_namesIn hy)).1
      rw [List.lookup_append, lookup_none_of' this]; rfl
    have key : M.den (pre ++ ρ0) (.letIn n ps w (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e)) =
        M.den (letEntry M ρ0 (n, ps, w) :: (pre ++ ρ0)) (L.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e) := by
      rw [Model.den]
      by_cases hp : ps.isEmpty = true
      · simp only [hp, ↓reduceIte, letEntry, e1]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, letEntry]
        have : (fun as => M.den (M.bindParams ps as ++ (pre ++ ρ0)) w) = fun as => M.den (M.bindParams ps as ++ ρ0) w :=
          funext fun as => Model.den_agree w (hag as)
        rw [this]
    simp only [List.foldr_cons]
    rw [key]
    have ih := den_wraps M ρ0 e L (letEntry M ρ0 (n, ps, w) :: pre) (fun q' hq' y hy => by
      have := h q' (.tail _ hq') y hy
      simp only [List.map_cons, List.mem_cons, not_or] at this ⊢
      exact ⟨⟨fun e' => this.2.1 e', this.1⟩, this.2.2⟩)
    rw [show (letEntry M ρ0 (n, ps, w) :: (pre ++ ρ0)) = (letEntry M ρ0 (n, ps, w) :: pre) ++ ρ0 from rfl, ih]
    simp [List.map_cons, List.reverse_cons, List.append_assoc]


theorem mem_dedupNames {y : _root_.String} : ∀ {l : List _root_.String}, y ∈ dedupNames l ↔ y ∈ l
  | [] => by simp [dedupNames]
  | x :: l => by
    have ih : y ∈ dedupNames l ↔ y ∈ l := mem_dedupNames
    simp only [dedupNames, List.foldr_cons] at ih ⊢
    by_cases hc : (List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l).contains x = true
    · simp only [hc, ↓reduceIte]
      have hx : x ∈ List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l := by simpa using hc
      rw [ih]
      constructor
      · exact fun h => List.mem_cons_of_mem _ h
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact ih.1 hx
        · exact h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupNames : ∀ {l : List _root_.String}, (dedupNames l).Nodup
  | [] => by simp [dedupNames]
  | x :: l => by
    have ih : (dedupNames l).Nodup := nodup_dedupNames
    simp only [dedupNames, List.foldr_cons] at ih ⊢
    by_cases hc : (List.foldr (fun n acc => if acc.contains n = true then acc else n :: acc) [] l).contains x = true
    · simp only [hc, ↓reduceIte]; exact ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.2 ⟨fun h => hc (by simpa using h), ih⟩

/-- Names whose pairs agree on keys give each key's one value. -/
theorem lookup_of_mem_fun {α : Type _} : ∀ {l : List (_root_.String × α)},
    (∀ p ∈ l, ∀ p' ∈ l, p.1 = p'.1 → p = p') → ∀ {y : _root_.String} {a : α}, (y, a) ∈ l → l.lookup y = some a
  | [], _, _, _, h => by cases h
  | (k, b) :: l, hf, y, a, h => by
    by_cases e : y = k
    · subst e
      have : (y, a) = (y, b) := hf _ h _ (.head _) rfl
      obtain ⟨-, rfl⟩ := Prod.mk.inj this
      simp [List.lookup]
    · simp only [List.lookup, beq_false_of_ne e]
      refine lookup_of_mem_fun (fun p hp p' hp' => hf p (.tail _ hp) p' (.tail _ hp')) ?_
      rcases List.mem_cons.1 h with h | h
      · exact absurd (Prod.mk.inj h).1 e
      · exact h

theorem key_nodup {α β : Type _} : ∀ {l : List (α × β)}, (l.map (·.1)).Nodup →
    ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by cases hp
  | r :: l, hn, p, q, hp, hq, he => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with h1 | h1 <;> rcases List.mem_cons.1 hq with h2 | h2
    · rw [h1, h2]
    · exfalso; apply hn.1; rw [h1] at he; rw [he]; exact List.mem_map_of_mem (f := (·.1)) h2
    · exfalso; apply hn.1; rw [h2] at he; rw [← he]; exact List.mem_map_of_mem (f := (·.1)) h1
    · exact key_nodup hn.2 h1 h2 he

section Wrap
variable {U : Type u} {M : Model U} {ρ0 : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
  {T Mb : _root_.String → Bool}

/-- What the closures `wrapEnv` wraps around an expression bind is what `ρ` binds them to. -/
theorem wrapEnv_den : ∀ (f : _root_.Nat) {ρ : Env} {σ : Scope U} {τ : TScope U}, ClEnv M ρ0 defs T Mb ρ σ τ →
    ∀ {e E : Expr}, wrapEnv f ρ e = some E → M.den ρ0 E = M.den σ e
  | 0, _, _, _, _, _, _, h => by simp [wrapEnv] at h
  | f + 1, ρ, σ, τ, hc, e, E, h => by
    unfold wrapEnv at h
    split at h
    · cases h
    next hv =>
    obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.1 h
    have hsafe : wrapSafe (closureNames ρ e) ws = true := by
      cases hs : wrapSafe (closureNames ρ e) ws
      · simp [hs] at h
      · rfl
    simp only [hsafe, ↓reduceIte, Option.some.injEq] at h; subst h
    have hfst : ws.map (·.1) = closureNames ρ e := by
      simpa using optMapM_map (fun n q hq => wrapDef_fst hq) hws
    have hnd : (ws.map (·.1)).Nodup := by rw [hfst]; exact nodup_dedupNames
    -- each entry the `LET`s bind is what `ρ` binds its name to
    have hent : ∀ q ∈ ws, σ.lookup q.1 = some (letEntry M ρ0 q).2 := by
      intro q hq
      obtain ⟨n, hn, hd⟩ := optMapM_mem hws q hq
      have hq1 := wrapDef_fst hd
      unfold wrapDef at hd
      split at hd
      · next x d ρ' hl =>
        obtain ⟨σ', τ', hc', hs, -, -, -⟩ := hc.expr_lookup hl
        cases hw : wrapEnv f ρ' d with
        | none => simp [hw] at hd
        | some w =>
          simp only [hw, Option.map_some, Option.some.injEq] at hd; subst hd
          simp only [letEntry, List.isEmpty_nil, ↓reduceIte]
          rw [hs, wrapEnv_den f hc' hw]
      · next x ps d ρ' hl =>
        split at hd
        · cases hd
        · next hg =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false'] at hg
          obtain ⟨hps, hρ'⟩ := hg
          cases hd
          obtain ⟨-, σ', τ', hc', hs, -, -⟩ := hc.op_lookup hl
          have hρ'e : ρ' = [] := List.isEmpty_iff.1 (by simpa using hρ')
          subst hρ'e
          obtain ⟨rfl, -⟩ := hc'.nil_inv
          simp only [letEntry, hps, Bool.false_eq_true, ↓reduceIte]
          rw [hs]
      · cases hd
    have hlk : ∀ y ∈ closureNames ρ e, σ.lookup y = ((ws.map (letEntry M ρ0)).reverse ++ [] ++ ρ0).lookup y := by
      intro y hy
      rw [← hfst] at hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      have hmem : (q.1, (letEntry M ρ0 q).2) ∈ (ws.map (letEntry M ρ0)).reverse :=
        List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
      have hfun : ∀ p ∈ (ws.map (letEntry M ρ0)).reverse, ∀ p' ∈ (ws.map (letEntry M ρ0)).reverse, p.1 = p'.1 → p = p' := by
        intro p hp p' hp' he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp')
        have : a = a' := key_nodup hnd ha ha' he
        rw [this]
      rw [hent q hq, List.append_nil, List.lookup_append, lookup_of_mem_fun hfun hmem]; rfl
    have hsafe' : ∀ q ∈ ws, ∀ y ∈ namesIn q.2.2, y ∉ ([] : Scope U).map (·.1) ∧ y ∉ ws.map (·.1) := by
      intro q hq y hy
      refine ⟨by simp, fun hm => ?_⟩
      rw [hfst] at hm
      simp only [wrapSafe, List.all_eq_true, Bool.not_eq_true'] at hsafe
      have h1 := hsafe q hq y hm
      have h2 : (namesIn q.2.2).contains y = true := by simp [hy]
      rw [h2] at h1; cases h1
    have hd := den_wraps M ρ0 e ws [] hsafe'
    simp only [List.nil_append] at hd
    rw [hd]
    refine Model.den_agree e fun y hy => ?_
    by_cases hy' : y ∈ closureNames ρ e
    · exact (hlk y hy').symm
    · have hρy : ρ.lookup y = none := by
        cases hl : ρ.lookup y with
        | none => rfl
        | some d =>
          exfalso
          cases d with
          | val v =>
            apply hv
            unfold valNamed
            simp only [List.any_eq_true]
            exact ⟨y, mentions_namesIn hy, by simp [hl]⟩
          | expr d ρ' =>
            apply hy'
            unfold closureNames; rw [mem_dedupNames]
            exact List.mem_filter.2 ⟨mentions_namesIn hy, by simp [hl, Def.isClosure]⟩
          | op ps d ρ' =>
            apply hy'
            unfold closureNames; rw [mem_dedupNames]
            exact List.mem_filter.2 ⟨mentions_namesIn hy, by simp [hl, Def.isClosure]⟩
      obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hρy
      rw [hσ, List.append_assoc, List.nil_append, List.lookup_append, lookup_none_of']
      · rfl
      · intro hm
        apply hy'
        rw [← hfst]
        simp only [List.map_reverse, List.mem_reverse, List.map_map] at hm
        simpa [Function.comp_def, letEntry] using hm


theorem wrapEnv_nil (f : _root_.Nat) (e : Expr) : wrapEnv (f + 1) [] e = some e := by
  have h1 : valNamed [] e = false := by simp [valNamed, List.lookup]
  have hf : ∀ l : List _root_.String, l.filter (fun _ => false) = [] := fun l => by
    induction l <;> simp_all [List.filter]
  have h2 : closureNames [] e = [] := by simp [closureNames, List.lookup, dedupNames, hf]
  simp [wrapEnv, h1, h2, wrapSafe]

/-- What `wrapEnv` makes of an expression is it or a `LET`. -/
theorem wrapEnv_shape {f : _root_.Nat} {ρ : Env} {e E : Expr} (h : wrapEnv f ρ e = some E) :
    E = e ∨ ∃ n ps w b, E = .letIn n ps w b := by
  cases f with
  | zero => simp [wrapEnv] at h
  | succ f =>
    unfold wrapEnv at h
    split at h
    · cases h
    · obtain ⟨ws, -, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        cases ws with
        | nil => exact .inl rfl
        | cons q ws => obtain ⟨n, ps, w⟩ := q; exact .inr ⟨n, ps, w, _, rfl⟩
      · cases h

/-- No instance marks what `wrapEnv` makes of an expression no instance marks. -/
theorem enabledMarks_wrapEnv {f : _root_.Nat} {ρ : Env} {y y' : Expr} (h : wrapEnv f ρ y = some y')
    (hy : enabledMarks y = none) : enabledMarks y' = none := by
  rcases wrapEnv_shape h with rfl | ⟨n, ps, w, b, rfl⟩
  · exact hy
  · rfl

/-- An environment with no closure is empty. -/
theorem ClEnv.any_closure {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ)
    (hc : ρ.any (·.2.isClosure) = false) : ρ = [] := by
  cases h with
  | nil _ => rfl
  | expr _ _ _ _ => simp [Def.isClosure] at hc
  | op _ _ _ _ => simp [Def.isClosure] at hc

theorem leafAtomOf_enabled {ρ : Env} {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) {y y' : Expr}
    (h : wrapEnv 64 ρ y = some y') : leafAtomOf ρ (.op "ENABLED" [y]) = (.op "ENABLED" [y'], []) := by
  unfold leafAtomOf
  by_cases ha : ρ.any (·.2.isClosure) = true
  · simp [ha, h, enabledArg]
  · have ha' : ρ.any (·.2.isClosure) = false := by simpa using ha
    obtain rfl := hc.any_closure ha'
    rw [wrapEnv_nil] at h
    simp only [Option.some.injEq] at h; subst h
    simp [List.any, enabledArg]

theorem leafAtomOf_plain {ρ : Env} {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) {e e' : Expr}
    (hne : enabledArg e = none) (h : wrapEnv 64 ρ e = some e') : leafAtomOf ρ e = (e', []) := by
  unfold leafAtomOf
  by_cases ha : ρ.any (·.2.isClosure) = true
  · simp [ha, hne, h]
  · have ha' : ρ.any (·.2.isClosure) = false := by simpa using ha
    obtain rfl := hc.any_closure ha'
    rw [wrapEnv_nil] at h
    simp only [Option.some.injEq] at h; subst h
    simp [List.any]

end Wrap

/-- A part of a temporal formula the bridge reads as an atom: no instance marks an `ENABLED` in it,
and `wrapEnv` wraps the closures it names around it (of `ENABLED`, around an operator it applies). -/
def clLeaf (ρ : Env) (e : Expr) : Bool :=
  !marksIn e && match enabledArg e with
    | some y => (match y with | .op _ _ => true | _ => false) && (wrapEnv 64 ρ y).isSome && (ρ.lookup "ENABLED").isNone
    | none => (wrapEnv 64 ρ e).isSome

/-- An operator applied to the same arguments, read in scopes that look it up alike, means alike where the
arguments do and are neither names nor `LAMBDA`s. -/
theorem den_op_args {U : Type u} {M : Model U} {ρ ρ' : Scope U} {o : _root_.String} {y y' : Expr}
    (ho : ρ.lookup o = ρ'.lookup o) (hy : M.den ρ y = M.den ρ' y')
    (n1 : ∀ g, y ≠ .name g) (n2 : ∀ g, y' ≠ .name g) (l1 : ∀ ps b, y ≠ .lambda ps b) (l2 : ∀ ps b, y' ≠ .lambda ps b) :
    M.den ρ (.op o [y]) = M.den ρ' (.op o [y']) := by
  have e1 : M.denArgs ρ [y] = [.exp (M.den ρ y)] := by
    cases y with
    | name g => exact absurd rfl (n1 g)
    | lambda ps b => exact absurd rfl (l1 ps b)
    | _ => simp [Model.denArgs]
  have e2 : M.denArgs ρ' [y'] = [.exp (M.den ρ' y')] := by
    cases y' with
    | name g => exact absurd rfl (n2 g)
    | lambda ps b => exact absurd rfl (l2 ps b)
    | _ => simp [Model.denArgs]
  rw [Model.den, Model.den, ho, e1, e2, Model.denList_eq, Model.denList_eq]
  simp [hy]

theorem enabledArg_eq {e y : Expr} (h : enabledArg e = some y) : e = .op "ENABLED" [y] := by
  unfold enabledArg at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · cases h


section Check
variable (c : Ctx) (defs : List (_root_.String × List _root_.String × Expr)) (T Mb : _root_.String → Bool)

/-- Where `ρ` binds a name to a closure, the names `temW?` takes as temporal: those the module's
definitions give and `ρ` does not bind, and those `ρ` binds to an expression temporal wherever read. -/
def temT (ρ : Env) (y : _root_.String) : Bool := (T y && (ρ.lookup y).isNone) || visTemE ρ y

/-- The names that may be temporal where `ρ` binds some: the module's, and `ρ`'s temporal closures. -/
def quietMb (ρ : Env) (y : _root_.String) : Bool := Mb y || visTemE ρ y

/-- An expression a name is bound to by a closure: temporal wherever read, or quiet. -/
def admit? (ρ : Env) (a : Expr) : Bool := quiet? (quietMb Mb ρ) a || temW? (fun _ => false) a

/-- An argument that stays an expression (`toLtl` folds it to no value): an expression `admit?` finds
temporal or quiet, that no operator can be read as: neither a `LAMBDA` nor the name of one. -/
def stayArg? (ρ : Env) (a : Expr) : Bool :=
  (match foldDef c (c.arg ρ a) with | .expr _ _ => true | _ => false) && admit? Mb ρ a &&
    match a with
    | .lambda .. => false
    | .name g => (ρ.lookup g).isSome || (defs.lookup g).any (·.1.isEmpty)
    | _ => true

/-- A part not temporal that `toLtl` writes as an atom with the closures it names wrapped around it. -/
def clLeafOk? (ρ : Env) (e : Expr) : Bool :=
  (constBool c ρ e).isNone && quiet? (quietMb Mb ρ) e && clLeaf ρ e

/-- Whether the bridge for closures covers `e` (`~e`, if not `pos`), as `toLtl` writes it of an environment `ρ` of
closures: the connectives, `[]`, `<>`, `~>`, `WF`, `SF` and `IF`; a name of a temporal definition, or of a closure
`ρ` binds to a temporal expression; an operator the module defines, its arguments expressions that stay so; a `LET`
of an expression that is temporal or quiet, or of an operator of a quiet expression; each part it reads as an atom
`clLeafOk?`. -/
def clOk? (ρ : Env) (pos : Bool) (e : Expr) (depth : _root_.Nat := 0) : Bool :=
  if !temporal c ρ 64 e then clLeafOk? c Mb ρ e else
  if _h : depth > 1000 then false else
  temW? (temT T ρ) e && (match e with
    | .op o _ => (ρ.lookup o).isNone
    | _ => true) && match e with
  | .op "~" [a] => clOk? ρ (!pos) a depth
  | .op "/\\" [a, b] => clOk? ρ pos a depth && clOk? ρ pos b depth
  | .op "\\/" [a, b] => clOk? ρ pos a depth && clOk? ρ pos b depth
  | .op "=>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth
  | .op "<=>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth &&
      clOk? ρ (!pos) b depth && clOk? ρ pos a depth
  | .op "[]" [a] => clOk? ρ pos a depth
  | .op "<>" [a] => clOk? ρ pos a depth
  | .op "~>" [a, b] => clOk? ρ (!pos) a depth && clOk? ρ pos b depth
  | .op "WF_" [v, a] => clLeafOk? c Mb ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      clLeafOk? c Mb ρ (.op "<<A>>_" [a.unmark, v])
  | .op "SF_" [v, a] => clLeafOk? c Mb ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) &&
      clLeafOk? c Mb ρ (.op "<<A>>_" [a.unmark, v])
  | .op "IF" [p, a, b] => clLeafOk? c Mb ρ p && clOk? ρ pos a depth && clOk? ρ pos b depth
  | .letIn x ps d body =>
    if ps.isEmpty then
      (match foldDef c (.expr d ρ) with | .expr _ _ => true | _ => false) && admit? Mb ρ d &&
        clOk? ((x, .expr d ρ) :: ρ) pos body depth
    else quiet? (quietMb Mb ρ) d && clOk? ((x, .op ps d ρ) :: ρ) pos body depth
  | .name x => match ρ.lookup x with
    | some (.expr d ρ') => clOk? ρ' pos d (depth + 1)
    | some _ => false
    | none => T x && match c.lookup ρ x with
      | some (.expr d []) => clOk? [] pos d (depth + 1)
      | _ => false
  | .op f args => T f && match c.lookup ρ f with
    | some (.op ps body []) =>
      ps.length == args.length && args.all (stayArg? c defs Mb ρ) &&
        clOk? (ps.zip (args.map (foldDef c ∘ c.arg ρ))) pos body (depth + 1)
    | _ => false
  | _ => false
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega)

end Check

section ClLeaf
variable {U : Type u} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
  {defs : List (_root_.String × List _root_.String × Expr)} {T Mb : _root_.String → Bool}

/-- A part of a temporal formula that `clLeaf` accepts, as `toLtl` writes it, is its atom: it holds of a step
where `tden` reads the part as an atom of the scope the environment makes. -/
theorem leafAtom_cl {c : Ctx} {ρ : Env} {σ : Scope U} {τ : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {pos : Bool} {e : Expr}
    (hn : constBool c ρ e = none) (hl : clLeaf ρ e = true) (b : Behavior U) :
    (leafAtom c ρ pos e).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.atom σ e b ↔ pos = true) := by
  unfold leafAtom
  rw [hn]
  simp only [Ltl.Sat, AtomSat]
  unfold clLeaf at hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
  obtain ⟨hmk, hl⟩ := hl
  rw [M.atom_plain hmk]
  suffices key : M.holds (atomIn M ι (M.constScope ι Γ) defs (leafAtomOf ρ e).2 (leafAtomOf ρ e).1 ⟨b 0, b 1, false⟩) ↔
      M.holds (M.den σ e ⟨b 0, b 1, false⟩) by rw [key]
  cases hea : enabledArg e with
  | none =>
    rw [hea] at hl
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hl
    rw [leafAtomOf_plain hc hea he']
    have hnE : ∀ z, e' = .op "ENABLED" [z] → enabledMarks z = none := by
      intro z hz
      rcases wrapEnv_shape he' with rfl | ⟨n, ps, w', b', rfl⟩
      · rw [hz] at hea; simp [enabledArg] at hea
      · cases hz
    rw [atomIn_of_none hnE, semIn_nil, Model.sem, wrapEnv_den 64 hc he']
  | some y =>
    rw [hea] at hl
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hl
    obtain ⟨⟨hy, hw⟩, hE⟩ := hl
    obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 hw
    obtain rfl := enabledArg_eq hea
    rw [leafAtomOf_enabled hc hy']
    have hm : enabledMarks y = none := by
      simpa [marksIn] using hmk
    have hm' := enabledMarks_wrapEnv hy' hm
    rw [atomIn_of_none (fun z hz => by
      simp only [Expr.op.injEq, List.cons.injEq, and_true, true_and] at hz; subst hz; exact hm'),
      semIn_nil, Model.sem]
    obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hE
    have hden := wrapEnv_den 64 hc hy'
    cases y with
    | op o args =>
      have hshape : (∀ g, y' ≠ .name g) ∧ (∀ ps b', y' ≠ .lambda ps b') := by
        rcases wrapEnv_shape hy' with rfl | ⟨n', ps', w', b', rfl⟩
        · exact ⟨fun g h => Expr.noConfusion h, fun ps b h => Expr.noConfusion h⟩
        · exact ⟨fun g h => Expr.noConfusion h, fun ps b h => Expr.noConfusion h⟩
      exact Iff.of_eq (congrArg (fun f => M.holds (f ⟨b 0, b 1, false⟩))
        (den_op_args hσ.symm hden hshape.1 (fun g h => Expr.noConfusion h) hshape.2
          (fun ps b' h => Expr.noConfusion h)))
    | _ => simp at hy

end ClLeaf

theorem foldDef_stay {c : Ctx} {ρ : Env} {d : Expr} (h : (match foldDef c (.expr d ρ) with | .expr _ _ => true | _ => false) = true) :
    foldDef c (.expr d ρ) = .expr d ρ := by
  by_cases hl : c.constLevel 100 ρ d = true
  · cases hv : c.ev .empty ρ d with
    | ok v => simp [foldDef, hl, hv] at h
    | error e => simp [foldDef, hl, hv]
  · simp [foldDef, hl]

section Params
open Model
variable {U : Type u} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
  {defs : List (_root_.String × List _root_.String × Expr)} {T Mb : _root_.String → Bool}

/-- No name an environment of closures binds is bound to a value. -/
theorem ClEnv.no_val {ρ : Env} {σ : Scope U} {τ : TScope U}
    (h : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {g : _root_.String} {v : Val} :
    ρ.lookup g ≠ some (.val v) := by
  induction h with
  | nil _ => simp [List.lookup]
  | @expr x d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    by_cases e : g = x
    · subst e; simp [List.lookup]
    · simpa [List.lookup, beq_false_of_ne e] using ih
  | @op x ps d ρ' σ' τ' ρ σ τ _ _ _ _ _ ih =>
    by_cases e : g = x
    · subst e; simp [List.lookup]
    · simpa [List.lookup, beq_false_of_ne e] using ih

theorem arg_stay_expr {c : Ctx} {ρ : Env} {a : Expr}
    (h : (match foldDef c (c.arg ρ a) with | .expr _ _ => true | _ => false) = true) :
    c.arg ρ a = .expr a ρ ∧ foldDef c (.expr a ρ) = .expr a ρ := by
  rcases arg_cases c ρ a with e | ⟨ps, d, ρ', e⟩
  · rw [e] at h ⊢; exact ⟨rfl, foldDef_stay h⟩
  · rw [e] at h; simp [foldDef] at h

theorem denArgs_stay {σ : Scope U} : ∀ {args : List Expr},
    (∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) →
    M.denArgs σ args = args.map fun a => Arg.exp (M.den σ a)
  | [], _ => rfl
  | a :: args, h => by
    have ih := denArgs_stay (fun a' ha' => h a' (.tail _ ha'))
    obtain ⟨hl, hn⟩ := h a (.head _)
    rw [List.map_cons, ← ih]
    cases a with
    | lambda ps b => exact absurd rfl (hl ps b)
    | name g =>
      cases hσ : σ.lookup g with
      | none => simp [Model.denArgs, hσ]
      | some m =>
        cases m with
        | exp e => simp [Model.denArgs, hσ]
        | op f => exact absurd hσ (hn g rfl f)
    | _ => simp [Model.denArgs]

theorem targ_stay {σ : Scope U} {τ : TScope U} {a : Expr} {te : TProp U} {tb : Scope U → TScope U → TProp U}
    (hl : ∀ ps b, a ≠ .lambda ps b) (hn : ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) :
    M.targ σ τ a te tb = if tem τ a then some (true, fun _ _ => te) else none := by
  unfold Model.targ
  cases a with
  | lambda ps b => exact absurd rfl (hl ps b)
  | name g =>
    cases hσ : σ.lookup g with
    | none => simp [hσ]
    | some m =>
      cases m with
      | exp e => simp [hσ]
      | op f => exact absurd hσ (hn g rfl f)
  | _ => rfl

theorem bindTemporal_stay {σ : Scope U} {τ : TScope U} : ∀ (ps : List _root_.String) (args : List Expr),
    ps.length = args.length →
    (∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f)) →
    bindTemporal ps (args.map fun e => M.targ σ τ e (M.tden σ τ e) (fun ρ τ => M.tdenLam ρ τ e)) =
      ps.zip (args.map fun a => (if tem τ a then some (true, fun _ _ => M.tden σ τ a) else none))
  | [], args, hl, _ => by
    cases args with
    | nil => rfl
    | cons => simp at hl
  | p :: ps, args, hl, h => by
    cases args with
    | nil => simp at hl
    | cons a args =>
      obtain ⟨h1, h2⟩ := h a (.head _)
      simp only [List.map_cons, Model.bindTemporal, List.zip_cons_cons]
      rw [targ_stay h1 h2, bindTemporal_stay ps args (by simpa using hl) (fun a' ha' => h a' (.tail _ ha'))]
      by_cases ht : tem τ a = true <;> simp [ht]

theorem zip_lookup_not_mem {α : Type _} {y : _root_.String} : ∀ {ps : List _root_.String} {l : List α}, y ∉ ps →
    (ps.zip l).lookup y = none
  | [], _, _ => rfl
  | p :: ps, [], _ => rfl
  | p :: ps, d :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.lookup, beq_false_of_ne h.1]
    exact zip_lookup_not_mem h.2

/-- The parameters of an operator of the module bound to expressions that stay so. -/
theorem ClEnv.params {ρ : Env} {σ : Scope U} {τ : TScope U} {τo : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ)
    (hb : Model.WScope M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb τo) :
    ∀ (ps : List _root_.String) (args : List Expr), ps.length = args.length →
      (∀ a ∈ args, (tem τ a = true → temW? (fun _ => false) a = true) ∧
        ∀ y, T y = true → ρ.lookup y = none → Mentions y a → Spec.tflag τ y = true) →
      ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb
        (ps.zip (args.map fun a => Def.expr a ρ))
        (ps.zip (args.map fun a => Meaning.exp (M.den σ a)) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (ps.zip (args.map fun a => (if tem τ a then some (true, fun _ _ => M.tden σ τ a) else none)) ++ τo)
  | [], args, hl, _ => by
    cases args with
    | nil => exact .nil hb
    | cons => simp at hl
  | p :: ps, args, hl, h => by
    cases args with
    | nil => simp at hl
    | cons a args =>
      obtain ⟨h1, h2⟩ := h a (.head _)
      have ih := ClEnv.params hc hb ps args (by simpa using hl) (fun a' ha' => h a' (.tail _ ha'))
      simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
      exact ClEnv.expr hc ih h1 h2

/-- Arguments `stayArg?` accepts are neither `LAMBDA`s nor names that the scope reads as operators. -/
theorem stay_args_plain {θ : Kinds} {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {c : Ctx} {ρ : Env}
    {σ : Scope U} {τ : TScope U}
    (hc : ClEnv M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs T Mb ρ σ τ) {args : List Expr}
    (hs : ∀ a ∈ args, stayArg? c defs Mb ρ a = true) :
    ∀ a ∈ args, (∀ ps b, a ≠ .lambda ps b) ∧ ∀ g, a = .name g → ∀ f, σ.lookup g ≠ some (.op f) := by
  intro a ha
  have h := hs a ha
  unfold stayArg? at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hA, -⟩, hC⟩ := h
  refine ⟨fun ps b e => by subst e; simp at hC, fun g e f hf => ?_⟩
  subst e
  by_cases hρ : (ρ.lookup g).isSome = true
  · obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.1 hρ
    cases d0 with
    | val v => exact hc.no_val hd0
    | expr d ρ' =>
      obtain ⟨σ', τ', -, hσ, -⟩ := hc.expr_lookup hd0
      rw [hσ] at hf; cases hf
    | op ps d ρ' =>
      obtain ⟨hps, -⟩ := hc.op_lookup hd0
      have := (arg_stay_expr hA).1
      unfold Ctx.arg at this
      simp only [hd0, Option.some_or] at this
      cases ps with
      | nil => exact hps rfl
      | cons p ps => simp at this
  · have hn : ρ.lookup g = none := by
      cases hh : ρ.lookup g with
      | none => rfl
      | some _ => simp [hh] at hρ
    simp only [hρ, Bool.false_or, Bool.false_eq_true] at hC
    cases hl : defs.lookup g with
    | none => simp [hl] at hC
    | some q =>
      obtain ⟨ps', d'⟩ := q
      simp only [hl, Option.any_some, List.isEmpty_iff] at hC
      subst hC
      have hm : (g, [], d') ∈ defs := mem_of_lookup hl
      obtain ⟨-, Δ₀, hlk, -⟩ := mo.lookup_def hm (M.constScope ι Γ ++ M.preludeScope)
      obtain ⟨τb, -, hσ, -⟩ := hc.lookup_none hn
      rw [hσ, hlk] at hf; cases hf

end Params

section ClBridge
open Model
variable {U : Type u} {M : Model U} (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  {n : _root_.Nat} {T Mb : _root_.String → Bool}

local notation "ρ0" => M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs

/-- A closure that is temporal wherever it is read is a temporal name of the scope. -/
theorem ClEnv.visTem_tflag {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {y : _root_.String}
    (hv : visTemE ρ y = true) : Spec.tflag τ y = true := by
  unfold visTemE at hv
  cases hl : ρ.lookup y with
  | none => simp [hl] at hv
  | some d =>
    cases d with
    | val v => simp [hl] at hv
    | op ps d ρ' => simp [hl] at hv
    | expr d ρ' =>
      rw [hl] at hv
      obtain ⟨σ', τ', -, -, hτ, -, -⟩ := h.expr_lookup hl
      have ht : tem τ' d = true := temW_sound (fun y hy => by simp at hy) hv
      simp [Spec.tflag, hτ, ht]

theorem admit_tem {ρ : Env} {σ : Scope U} {τ : TScope U} (h : ClEnv M ρ0 defs T Mb ρ σ τ) {a : Expr}
    (ha : admit? Mb ρ a = true) : tem τ a = true → temW? (fun _ => false) a = true := by
  intro ht
  unfold admit? at ha
  rcases Bool.or_eq_true_iff.1 ha with hq | hq
  · have hMb : ∀ y, Spec.tflag τ y = true → quietMb Mb ρ y = true := fun y hy => by
      rcases h.tflag hy with ⟨-, hm⟩ | hv
      · simp [quietMb, hm]
      · simp [quietMb, hv]
    rw [quiet_sound hMb hq] at ht; cases ht
  · exact hq

theorem clLeafOk?_iff {c : Ctx} {ρ : Env} {e : Expr} (h : clLeafOk? c Mb ρ e = true) :
    constBool c ρ e = none ∧ quiet? (quietMb Mb ρ) e = true ∧ clLeaf ρ e = true := by
  unfold clLeafOk? at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

include hM hι mo hw hwd hwv in
/-- The formula `toLtl` writes of a formula `clOk?` covers, of an environment of closures, holds of a behavior just where
`tden` says the formula does. -/
theorem toLtl_tden_cl (ρ : Env) {σ : Scope U} {τ : TScope U} (hc : ClEnv M ρ0 defs T Mb ρ σ τ) (pos : Bool) (e : Expr)
    (depth : _root_.Nat) {f : Formula} {Z : Calm}
    (h : toLtl (tie Oracle.exec w n) ρ pos e depth Z = .ok f)
    (hb : clOk? (tie Oracle.exec w n) defs T Mb ρ pos e depth = true)
    (hT : ∀ y, T y = true → ρ.lookup y = none → Mentions y e → tflag τ y = true) (b : Behavior U) :
    f.Sat (AtomSat M ι (M.constScope ι Γ) defs) b ↔ (M.tden σ τ e b ↔ pos = true) := by
  have hMb : ∀ y, tflag τ y = true → quietMb Mb ρ y = true := fun y hy => by
    rcases hc.tflag hy with ⟨-, hm⟩ | hv
    · simp [quietMb, hm]
    · simp [quietMb, hv]
  unfold toLtl at h
  unfold clOk? at hb
  cases ht : temporal (tie Oracle.exec w n) ρ 64 e
  · simp only [ht, Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h hb
    subst h
    obtain ⟨hn, hq, hl⟩ := clLeafOk?_iff hb
    rw [tden_quiet M (quiet_sound hMb hq)]
    exact leafAtom_cl hc hn hl b
  simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hb
  by_cases hd : depth > 1000
  · simp [hd] at hb
  simp only [hd, dite_false, Bool.and_eq_true] at h hb
  obtain ⟨⟨hW, hop⟩, hb⟩ := hb
  have htem : tem τ e = true := temW_sound (fun y hy hm => by
      simp only [temT, Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hy
      rcases hy with ⟨hy, hl⟩ | hv
      · exact hT y hy hl hm
      · exact hc.visTem_tflag hv) hW
  have hcon : ∀ o args, e = .op o args → o ∈ connectives → τ.lookup o = none := by
    rintro o args rfl ho
    simp only [Option.isNone_iff_eq_none] at hop
    obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hop
    rw [hτ]; obtain ⟨_, -, hcn, -⟩ := hk; exact hcn o ho
  have sub : ∀ {o args a}, e = .op o args → a ∈ args →
      ∀ y, T y = true → ρ.lookup y = none → Mentions y a → tflag τ y = true :=
    fun he ha y hy hl hm => hT y hy hl (he ▸ .arg ha hm)
  split at h
  · -- ~a
    next a =>
    rw [toLtl_tden_cl ρ hc (!pos) a depth h hb (sub rfl (.head _)) b,
      tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    cases pos <;> simp [Model.tprim]
  · -- a /\ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden_cl ρ hc pos a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden σ τ a b <;> simp [hA]
    · simp only [↓reduceIte, Ltl.conj_sat, iF, iG]; simp
  · -- a \/ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden_cl ρ hc pos a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Ltl.disj_sat, iF, iG]; simp
  · -- a => g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := toLtl_tden_cl ρ hc (!pos) a depth hF hb.1 (sub rfl (.head _)) b
    have iG := toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _))) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Ltl.disj_sat, iF, iG]
      by_cases hA : M.tden σ τ a b <;> simp [hA]
  · -- a <=> g
    next a g =>
    obtain ⟨F1, hF1, h⟩ := bind_ok h
    obtain ⟨G1, hG1, h⟩ := bind_ok h
    obtain ⟨F2, hF2, h⟩ := bind_ok h
    obtain ⟨G2, hG2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have i1 := toLtl_tden_cl ρ hc (!pos) a depth hF1 hb.1.1.1 (sub rfl (.head _)) b
    have i2 := toLtl_tden_cl ρ hc pos g depth hG1 hb.1.1.2 (sub rfl (.tail _ (.head _))) b
    have i3 := toLtl_tden_cl ρ hc (!pos) g depth hF2 hb.1.2 (sub rfl (.tail _ (.head _))) b
    have i4 := toLtl_tden_cl ρ hc pos a depth hG2 hb.2 (sub rfl (.head _)) b
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden σ τ a b <;>
        by_cases hB : M.tden σ τ g b <;> simp [hA, hB]
    · simp only [↓reduceIte, Ltl.conj_sat, Ltl.disj_sat, i1, i2, i3, i4]
      by_cases hA : M.tden σ τ a b <;>
        by_cases hB : M.tden σ τ g b <;> simp [hA, hB]
  · -- []a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden_cl ρ hc pos a depth hF hb (sub rfl (.head _)) (fun k => b (j + k))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- <>a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_tden_cl ρ hc pos a depth hF hb (sub rfl (.head _)) (fun k => b (j + k))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Ltl.Sat, i]; simp
    · simp only [↓reduceIte, Ltl.Sat, i]; simp
  · -- a ~> g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have iF := fun j => toLtl_tden_cl ρ hc (!pos) a depth hF hb.1 (sub rfl (.head _)) (fun k => b (j + k))
    have iG := fun j l => toLtl_tden_cl ρ hc pos g depth hG hb.2 (sub rfl (.tail _ (.head _)))
      (fun k => b (j + (l + k)))
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, iF, iG]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, iF, iG]
      simp [Classical.or_iff_not_imp_left]
  · -- WF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, clLeafOk? (tie Oracle.exec w n) Mb ρ X = true →
        ((leafAtom (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom σ X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => by obtain ⟨hn, -, hl⟩ := clLeafOk?_iff hx; exact leafAtom_cl hc hn hl _
    have wf := wf_logic (fun m => M.atom σ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom σ (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom σ X (fun k => b (i + (j + k))) ↔ M.atom σ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← wf]; simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← wf]; simp
  · -- SF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    try simp only [Bool.and_eq_true] at hb
    have ix : ∀ (X : Expr) p {i j}, clLeafOk? (tie Oracle.exec w n) Mb ρ X = true →
        ((leafAtom (tie Oracle.exec w n) ρ p X).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun k => b (i + (j + k))) ↔
          (M.atom σ X (fun k => b (i + (j + k))) ↔ p = true)) :=
      fun X p i j hx => by obtain ⟨hn, -, hl⟩ := clLeafOk?_iff hx; exact leafAtom_cl hc hn hl _
    have sf := sf_logic (fun m => M.atom σ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
      (fun m => M.atom σ (.op "<<A>>_" [a.unmark, v]) fun k => b (m + k))
    have ha : ∀ X {i j}, M.atom σ X (fun k => b (i + (j + k))) ↔ M.atom σ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim]
    cases pos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.Sat, Ltl.conj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      simp only [iff_false]; rw [← sf]; simp only [not_or, Classical.not_forall, not_exists, Classical.not_not]
      simp
    · simp only [↓reduceIte, Bool.not_true, Ltl.Sat, Ltl.disj_sat, ix _ _ hb.1, ix _ _ hb.2]
      simp only [ha]
      rw [← sf]; simp
  · -- IF p THEN a ELSE g
    next p a g =>
    try simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hp, hba⟩, hbg⟩ := hb
    obtain ⟨hnp, -, hlp⟩ := clLeafOk?_iff hp
    rw [tden_prim M htem (hcon _ _ rfl (by simp [connectives])) (by decide)]
    simp only [Model.tprim, List.map_cons, List.map_nil]
    split at h
    · next q hq => rw [hq] at hnp; cases hnp
    · next hq =>
      obtain ⟨A, hA, h⟩ := bind_ok h
      obtain ⟨G, hG, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have iA := toLtl_tden_cl ρ hc pos a depth hA hba (sub rfl (.tail _ (.head _))) b
      have iG := toLtl_tden_cl ρ hc pos g depth hG hbg (sub rfl (.tail _ (.tail _ (.head _)))) b
      have iP := fun p' => leafAtom_cl hc (pos := p') hnp hlp b
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom σ p b <;> simp [hq]
      · simp only [↓reduceIte, Bool.not_true, Ltl.conj_sat, Ltl.disj_sat, iA, iG, iP]
        by_cases hq : M.atom σ p b <;> simp [hq]
  · -- CASE
    simp at hb
  · -- LET
    next x ps d body =>
    have hTb : ∀ (t : Option (TEntry U)) (d' : Def), (∀ y, T y = true → ρ.lookup y = none → Mentions y (.letIn x ps d body) →
        tflag τ y = true) → ∀ y, T y = true → ((x, d') :: ρ).lookup y = none → Mentions y body →
        tflag ((x, t) :: τ) y = true := fun t d' hT' y hy hl hm => by
      have hne : y ≠ x := by rintro rfl; simp [List.lookup] at hl
      have hl' : ρ.lookup y = none := by simpa [List.lookup, beq_false_of_ne hne] using hl
      rw [tflag_cons_ne hne]; exact hT' y hy hl' (.letBody hne hm)
    by_cases hps : ps.isEmpty = true
    · have hps' : ps = [] := List.isEmpty_iff.1 hps
      subst hps'
      simp only [List.isEmpty_nil, ↓reduceIte, Bool.and_eq_true] at hb h
      obtain ⟨⟨hfd, hadm⟩, hb⟩ := hb
      rw [foldDef_stay hfd] at h
      have hcl := ClEnv.expr (x := x) hc hc (admit_tem hc hadm) (fun y hy hl hm => hT y hy hl (.letDef hm))
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, Model.entry]
      exact toLtl_tden_cl _ hcl pos body depth h hb (hTb _ _ hT) b
    · have hps' : ps ≠ [] := by rintro rfl; simp at hps
      simp only [hps, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hb h
      obtain ⟨hq, hb⟩ := hb
      have hfd : foldDef (tie Oracle.exec w n) (.op ps d ρ) = .op ps d ρ := rfl
      rw [hfd] at h
      have hq' : tem (ps.map ((·, (none : Option (TEntry U)))) ++ τ) d = false :=
        quiet_sound (fun y hy => hMb y (tflag_params_none hy)) hq
      have hcl := ClEnv.op (x := x) hps' hc hc hq'
      rw [Model.tden]
      simp only [htem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hps]
      exact toLtl_tden_cl _ hcl pos body depth h hb (hTb _ _ hT) b
  · -- \A
    simp at hb
  · -- \E
    simp at hb
  · -- a name
    next x =>
    split at h
    · next d ρ' hl =>
      cases hρx : ρ.lookup x with
      | none =>
        simp only [hρx, Bool.and_eq_true] at hb
        obtain ⟨hTx, hb⟩ := hb
        rw [hl] at hb
        cases ρ' with
        | cons => simp at hb
        | nil =>
          simp only at hb
          have hm : (x, [], d) ∈ defs := by
            simp only [Ctx.lookup, hρx, tie_w] at hl; rw [hwd] at hl; exact world_expr hl
          obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hρx
          have hfl : tflag τb x = true := by
            have := hT x hTx hρx .name
            unfold tflag at this ⊢; rwa [hτ] at this
          obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
          have he := hent x [] d hm hTx hfl
          have ht' : tem (sc x) d = true := by
            unfold tflag at hfl; rw [he] at hfl; revert hfl; simp only [Model.entry]; split <;> simp_all
          have hn : M.tden σ τ (.name x) b ↔ M.tden ρ0 (sc x) d b := by
            rw [Model.tden, hτ, he]; simp only [Model.entry, ht', ↓reduceIte]
          rw [hn]
          exact toLtl_tden_cl [] (ClEnv.nil (hsc x [] d hm hTx hfl)) pos d (depth + 1) h hb
            (fun y hy _ hm' => hmen x [] d hm hTx hfl y hy (by simp) hm') b
      | some d0 =>
        cases d0 with
        | val v => simp [hρx] at hb
        | op ps d1 ρ1 => simp [hρx] at hb
        | expr d1 ρ1 =>
          simp only [Ctx.lookup, hρx, Option.some_or, Option.some.injEq, Def.expr.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          simp only [hρx] at hb
          obtain ⟨σ', τ', hc', hσ, hτ, hv3, hT4⟩ := hc.expr_lookup hρx
          have hvis : temW? (fun _ => false) d = true := by
            simp only [temW?, temT, hρx, visTemE, Bool.or_eq_true, Bool.and_eq_true] at hW
            rcases hW with ⟨-, hn⟩ | hv
            · simp at hn
            · exact hv
          have ht' : tem τ' d = true := temW_sound (fun y hy => by simp at hy) hvis
          have hn : M.tden σ τ (.name x) b ↔ M.tden σ' τ' d b := by
            rw [Model.tden, hτ]; simp [ht']
          rw [hn]
          exact toLtl_tden_cl _ hc' pos d (depth + 1) h hb hT4 b
    · next d ρ' hl =>
      cases hρx : ρ.lookup x with
      | none =>
        simp only [hρx, Bool.and_eq_true] at hb
        rw [hl] at hb; simp at hb
      | some d0 =>
        simp only [hρx] at hb
        cases d0 with
        | val v => simp at hb
        | op ps d1 ρ1 => simp at hb
        | expr d1 ρ1 =>
          simp only [Ctx.lookup, hρx, Option.some_or] at hl; cases hl
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · -- an operator's definition applied
    next o args h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    split at hb
    all_goals try (exfalso; first
      | (obtain ⟨rfl, rfl⟩ := Expr.op.inj ‹Expr.op o args = Expr.op _ _›
         first
         | exact h1 _ rfl rfl
         | exact h2 _ _ rfl rfl
         | exact h3 _ _ rfl rfl
         | exact h4 _ _ rfl rfl
         | exact h5 _ _ rfl rfl
         | exact h6 _ rfl rfl
         | exact h7 _ rfl rfl
         | exact h8 _ _ rfl rfl
         | exact h9 _ _ rfl rfl
         | exact h10 _ _ rfl rfl
         | exact h11 _ _ _ rfl rfl)
      | exact Expr.noConfusion ‹Expr.op o args = _›)
    · next f' args' _ _ _ _ _ _ _ _ _ _ _ heq =>
      obtain ⟨rfl, rfl⟩ := Expr.op.inj heq
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hTf, hb⟩ := hb
      simp only [Option.isNone_iff_eq_none] at hop
      split at h
      · next ps body ρ' hl =>
        rw [hl] at hb
        cases ρ' with
        | cons => simp at hb
        | nil =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          obtain ⟨⟨hlen, hargs⟩, hb⟩ := hb
          split at h
          · next hne => simp [hlen] at hne
          rw [List.append_nil] at h
          obtain ⟨hm, hps⟩ : (o, ps, body) ∈ defs ∧ ps ≠ [] := by
            simp only [Ctx.lookup, hop, tie_w] at hl; rw [hwd] at hl; exact world_op hl
          obtain ⟨τb, hk, -, hτ⟩ := hc.lookup_none hop
          have hfl : tflag τb o = true := by
            have := hT o hTf hop .op
            unfold tflag at this ⊢; rwa [hτ] at this
          obtain ⟨sc, -, -, hent, hmen, hsc⟩ := hk
          have he := hent o ps body hm hTf hfl
          have hstay : ∀ a ∈ args, stayArg? (tie Oracle.exec w n) defs Mb ρ a = true := fun a ha =>
            List.all_eq_true.1 hargs a ha
          have hplain := stay_args_plain mo hc hstay
          have hds : args.map (foldDef (tie Oracle.exec w n) ∘ (tie Oracle.exec w n).arg ρ) =
              args.map fun a => Def.expr a ρ := by
            refine List.map_congr_left fun a ha => ?_
            have hh := hstay a ha
            unfold stayArg? at hh
            simp only [Bool.and_eq_true] at hh
            obtain ⟨e1, e2⟩ := arg_stay_expr hh.1.1
            simp only [Function.comp_apply, e1, e2]
          rw [hds] at h hb
          have hadm : ∀ a ∈ args, (tem τ a = true → temW? (fun _ => false) a = true) ∧
              ∀ y, T y = true → ρ.lookup y = none → Mentions y a → tflag τ y = true := fun a ha => by
            have hh := hstay a ha
            unfold stayArg? at hh
            simp only [Bool.and_eq_true] at hh
            exact ⟨admit_tem hc hh.1.2, fun y hy hl' hm' => hT y hy hl' (.arg ha hm')⟩
          have hnew := ClEnv.params hc (hsc o ps body hm hTf hfl) ps args hlen hadm
          let ts := args.map fun e => M.targ σ τ e (M.tden σ τ e) (fun ρ τ => M.tdenLam ρ τ e)
          obtain ⟨k, t, het, hta⟩ := M.entry_apply (ρ := ρ0) (τ := sc o) (d := body) hps (M.denArgs σ args) ts b
          have hlk : τ.lookup o = some (some (k, t)) := by rw [hτ, he, het]
          have hbp : M.bindParams ps (args.map fun a => Arg.exp (M.den σ a)) =
              ps.zip (args.map fun a => Meaning.exp (M.den σ a)) := by
            have := bindParams_exps (M := M) ps (args.map (M.den σ)) (by simpa using hlen)
            simpa [List.map_map, Function.comp_def] using this
          rw [tden_entry M htem hlk ⟨fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved]),
            fun e => (mo.hr _ hm).1 (by rw [e]; simp [reserved])⟩ b, hta, denArgs_stay hplain, hbp,
            bindTemporal_stay ps args hlen hplain]
          exact toLtl_tden_cl _ hnew pos body (depth + 1) h hb
            (fun y hy hl' hm' => by
              have hyp : y ∉ ps := zip_lookup_none (by simp [hlen]) hl'
              have := hmen o ps body hm hTf hfl y hy hyp hm'
              unfold tflag at this ⊢
              rw [List.lookup_append, zip_lookup_not_mem hyp]; simpa using this) b
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
    · simp at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
termination_by (1001 - depth, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (subst_vars; first | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) |
        (apply Prod.Lex.right; simp; omega) |
        (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem hq; have := pair_snd_lt q; simp at *; omega))

end ClBridge

end Manyanlib.Ref.Spec
