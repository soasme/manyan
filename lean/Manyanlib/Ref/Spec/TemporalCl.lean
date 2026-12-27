import Manyanlib.Ref.Spec.TemporalRun

/-! # Temporal operators reached through an operator a module defines, and `LET` operators

`toLtl` (`Ref/Check.lean`) expands a defined operator's body with its parameters bound to its
arguments' expressions where those are not constants, and `LET` binds the same way: an
environment of closures. `ClEnv` says such an environment, and the scope and temporal scope
`tden` reads it in, bind each name alike: a closure's expression is read in the scope it was
made in. -/

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref
open Model (Mentions)
universe u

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

end Manyanlib.Ref.Spec
