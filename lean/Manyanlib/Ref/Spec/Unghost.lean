import Manyanlib.Ref.Spec.Instance

/-! # A module without instances no one can see

A module with no definitions of its own whose instances are all `LOCAL`, as
TLAPS's `SequenceTheorems`, exports what it extends exports and nothing of
those instances. `unghost` drops them, so that the module is plain, and
`modSem_unghost` gives that a module extending it means the same. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- Whether nothing `e`'s instances define can be seen. -/
def ghost (e : Module) : Bool := e.defs.isEmpty && e.instances.all (·.isLocal)

/-- `e` without the instances no one can see. -/
def unghost (e : Module) : Module := bif ghost e then { e with instances := [] } else e

theorem unghost_name (e : Module) : (unghost e).name = e.name := by unfold unghost; cases ghost e <;> rfl
theorem unghost_extends (e : Module) : (unghost e).extends_ = e.extends_ := by unfold unghost; cases ghost e <;> rfl
theorem unghost_consts (e : Module) : (unghost e).consts = e.consts := by unfold unghost; cases ghost e <;> rfl
theorem unghost_vars (e : Module) : (unghost e).vars = e.vars := by unfold unghost; cases ghost e <;> rfl
theorem unghost_arities (e : Module) : (unghost e).arities = e.arities := by unfold unghost; cases ghost e <;> rfl

theorem find_unghost (mods : List Module) (x : _root_.String) :
    (mods.map unghost).find? (·.name == x) = (mods.find? (·.name == x)).map unghost := by
  rw [List.find?_map]
  congr 2
  funext e
  simp [unghost_name]

theorem declared_unghost (mods : List Module) : ∀ n m,
    declared (mods.map unghost) n (unghost m) = declared mods n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declared, unghost_extends, unghost_consts, unghost_vars]
    congr 3
    funext x
    rw [find_unghost]
    cases mods.find? (·.name == x) <;> simp [declared_unghost mods n]

theorem declaredArity_unghost (mods : List Module) (c : _root_.String) : ∀ n m,
    declaredArity (mods.map unghost) n (unghost m) c = declaredArity mods n m c
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declaredArity, unghost_extends, unghost_arities]
    congr 1
    funext k x
    rw [find_unghost]
    cases mods.find? (·.name == x) <;> simp [declaredArity_unghost mods c n]

theorem unitMentions_unghost (mods : List Module) (n : _root_.Nat) :
    unitMentions (mods.map unghost) n = unitMentions mods n := by
  funext y u
  cases u with
  | inl q => rfl
  | inr i =>
    simp only [unitMentions, find_unghost]
    cases mods.find? (·.name == i.module) <;> simp [declared_unghost]

theorem mem_runsBy {τ : Type _} (d : τ → List _root_.String) (ment : _root_.String → τ → Prop) :
    ∀ (l : List τ) g, g ∈ runsBy d ment l → ∀ u ∈ g, u ∈ l
  | [], g, h => by simp [runsBy] at h
  | v :: post, g, h => by
    rw [runsBy] at h
    intro u hu
    rcases List.mem_cons.1 h with rfl | h
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact .head _
      · exact .tail _ (List.mem_of_mem_take hu)
    · exact .tail _ (List.mem_of_mem_drop (mem_runsBy d ment _ g h u hu))
termination_by l => l.length
decreasing_by simp; omega

/-- What units none of which exports a name define, none of it exported. -/
theorem runFold_hidden {τ : Type _} {d : τ → List _root_.String} {ment : _root_.String → τ → Prop}
    {entries : List _root_.String → Scope U → τ → List (Bool × _root_.String × Meaning U)}
    {seen : List _root_.String} {base : Scope U} {units : List τ}
    (h : ∀ u ∈ units, ∀ s ρ, ∀ e ∈ entries s ρ u, e.1 = false) :
    ∀ e ∈ M.runFold d ment entries seen base units, e.1 = false := by
  have step : ∀ (g : List τ), (∀ u ∈ g, u ∈ units) → ∀ out : List (Bool × _root_.String × Meaning U),
      (∀ e ∈ out, e.1 = false) → ∀ e ∈ M.runStep d ment entries seen base out g, e.1 = false := by
    intro g hg out ho e he
    have mean : ∀ (ρr : Scope U) (g' : List τ), (∀ u ∈ g', u ∈ units) →
        ∀ acc : List (Bool × _root_.String × Meaning U), (∀ e ∈ acc, e.1 = false) →
        ∀ e ∈ g'.foldl (fun acc u =>
          entries (acc.map (·.2.1) ++ out.map (·.2.1) ++ seen) (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ base) u
            ++ acc) acc, e.1 = false := by
      intro ρr g'
      induction g' with
      | nil => exact fun _ _ ha => ha
      | cons u g' ih =>
        intro hg' acc ha
        refine ih (fun v hv => hg' v (.tail _ hv)) _ fun e he => ?_
        rcases List.mem_append.1 he with he | he
        · exact h u (hg' u (.head _)) _ _ e he
        · exact ha e he
    unfold runStep at he
    rcases List.mem_append.1 he with he | he
    · split at he
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
        rw [List.getElem_zipWith]
        rw [List.length_zipWith] at hi
        have k := mean [] g hg [] (by simp) _ (List.getElem_mem (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)))
        exact k
      · exact mean _ g hg [] (by simp) e he
    · exact ho e he
  have all : ∀ (gs : List (List τ)), (∀ g ∈ gs, ∀ u ∈ g, u ∈ units) →
      ∀ out : List (Bool × _root_.String × Meaning U), (∀ e ∈ out, e.1 = false) →
      ∀ e ∈ gs.foldl (M.runStep d ment entries seen base) out, e.1 = false := by
    intro gs
    induction gs with
    | nil => exact fun _ _ ho => ho
    | cons g gs ih =>
      intro hg out ho
      exact ih (fun g' hg' => hg g' (.tail _ hg')) _ (step g (hg g (.head _)) out ho)
  exact all _ (mem_runsBy d ment units) [] (by simp)

theorem defined_unghost (mods : List Module) : ∀ n m (σ : Scope U),
    (M.defined (mods.map unghost) n (unghost m) σ).filter (·.1) = (M.defined mods n m σ).filter (·.1) ∧
    (ghost m = false → M.defined (mods.map unghost) n (unghost m) σ = M.defined mods n m σ)
  | 0, _, _ => ⟨rfl, fun _ => rfl⟩
  | n + 1, m, σ => by
    have ih := fun m σ => (defined_unghost mods n m σ).1
    have hext : extWith (mods.map unghost) (fun e => M.defined (mods.map unghost) n e σ) (unghost m)
        = extWith mods (fun e => M.defined mods n e σ) m := by
      unfold extWith
      rw [unghost_extends]
      congr 1
      funext ρ x
      rw [find_unghost]
      cases mods.find? (·.name == x) <;> simp [ih]
    have same : ghost m = false →
        M.defined (mods.map unghost) (n + 1) (unghost m) σ = M.defined mods (n + 1) m σ := by
      intro hm
      have e : unghost m = m := by simp [unghost, hm]
      rw [e] at hext ⊢
      simp only [defined, hext, unitMentions_unghost]
      congr 2
      funext seen ρ u
      cases u with
      | inl q => rfl
      | inr i =>
        simp only [find_unghost]
        cases mods.find? (·.name == i.module) with
        | none => rfl
        | some N => simp only [Option.map_some, declared_unghost, declaredArity_unghost, ih]
    refine ⟨?_, same⟩
    cases hm : ghost m with
    | false => rw [same hm]
    | true =>
      have hg := hm
      simp only [ghost, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hg
      have e : unghost m = { m with instances := [] } := by simp [unghost, hm]
      have hu : units { m with instances := [] } = [] := by simp [units, hg.1]
      rw [e] at hext ⊢
      simp only [defined, hext, hu, List.filter_append]
      congr 1
      simp only [runFold, runsBy, List.foldl_nil, List.filter_nil]
      symm
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [Bool.not_eq_true]
      refine M.runFold_hidden (fun u hu s ρ y hy => ?_) x hx
      simp only [units, hg.1, List.length_nil, Nat.zero_add, List.range_one, List.flatMap_cons,
        List.flatMap_nil, List.getElem?_nil, Option.map_none, Option.toList_none, List.append_nil,
        List.mem_map, List.mem_filter] at hu
      obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hu
      simp only at hy
      split at hy
      · cases hy
      · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
        simp [hg.2 i hi]

/-- A module that is no ghost means the same without what no one can see. -/
theorem modSem_unghost {mods : List Module} {n : _root_.Nat} {m : Module} (hm : ghost m = false)
    (κ : Scope U) (e : Expr) : M.modSem (mods.map unghost) n m κ e = M.modSem mods n m κ e := by
  have h := (M.defined_unghost mods n m (κ ++ M.preludeScope)).2 hm
  rw [show unghost m = m by simp [unghost, hm]] at h
  simp only [modSem, h]

end Manyanlib.Ref.Spec.Model
