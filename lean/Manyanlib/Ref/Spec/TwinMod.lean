import Manyanlib.Ref.Spec.Prune
import Manyanlib.Ref.Spec.FlatCheck

/-! The twin as an ordinary module: an instance's `ENABLED` (§17.8) means
the same where each instantiated module of `T` is replaced by its twin
(`modSem_twin`). The twin renames every primed variable under its
`ENABLED`s, so it flattens without an instance renaming one. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `k` as an instance reads it, where `T` names it. -/
def twinNamed (T : List _root_.String) (mods : List Module) (k : Module) : Module :=
  if T.contains k.name then twinMod mods mods.length k else k

/-- Whether replacing the modules of `T` by their twins changes nothing of
`m`, `m` nesting `n` deep: it extends none of them, and each instance's
module twins to the same before and after. -/
def twins? (T : List _root_.String) (mods : List Module) : _root_.Nat → Module → Bool
  | 0, _ => true
  | n + 1, m =>
    m.extends_.all (fun x => !T.contains x && match mods.find? (·.name == x) with
      | some e => twins? T mods n e
      | none => true) &&
    m.instances.all (fun i => match mods.find? (·.name == i.module) with
      | some N => sameDefs? (twinMod mods n (twinNamed T mods N)).defs (twinMod mods n N).defs &&
          twins? T mods n (twinMod mods n N)
      | none => true)

theorem twinOf_eta (xs : List _root_.String) (N : Module) : twinOf xs N = { N with defs := (twinOf xs N).defs } := by
  dsimp only [twinOf]; split <;> rfl

theorem twinNamed_eta (T : List _root_.String) (mods : List Module) (k : Module) :
    twinNamed T mods k = { k with defs := (twinNamed T mods k).defs } := by
  unfold twinNamed
  split
  · exact twinOf_eta _ _
  · rfl

section
variable (T : List _root_.String) (mods : List Module)

theorem find?_twinNamed (x : _root_.String) :
    (mods.map (twinNamed T mods)).find? (·.name == x) = (mods.find? (·.name == x)).map (twinNamed T mods) := by
  rw [List.find?_map]
  congr 2
  funext m
  show ((twinNamed T mods m).name == x) = (m.name == x)
  rw [twinNamed_eta]

theorem declaredVars_twinNamed : ∀ n m, declaredVars (mods.map (twinNamed T mods)) n m = declaredVars mods n m
  | 0, _ => rfl
  | n + 1, m => by
    have e : ∀ N, declaredVars mods n (twinNamed T mods N) = declaredVars mods n N := fun N => by
      rw [twinNamed_eta]; cases n <;> rfl
    simp only [declaredVars]
    congr 2
    funext x
    rw [find?_twinNamed]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some N => simp only [Option.map_some]; rw [declaredVars_twinNamed n, e]

theorem declared_twinNamed_self (n : _root_.Nat) (e : Module) :
    declared mods n (twinNamed T mods e) = declared mods n e := by
  rw [twinNamed_eta]; cases n <;> rfl

theorem declared_twinNamed : ∀ n m, declared (mods.map (twinNamed T mods)) n m = declared mods n m
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declared]
    congr 3
    funext x
    rw [find?_twinNamed]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some e => simp only [Option.map_some]; rw [declared_twinNamed n, declared_twinNamed_self]

theorem declaredArity_twinNamed_self (c : _root_.String) (n : _root_.Nat) (e : Module) :
    declaredArity mods n (twinNamed T mods e) c = declaredArity mods n e c := by
  rw [twinNamed_eta]; cases n <;> rfl

theorem declaredArity_twinNamed (c : _root_.String) : ∀ n m,
    declaredArity (mods.map (twinNamed T mods)) n m c = declaredArity mods n m c
  | 0, _ => rfl
  | n + 1, m => by
    simp only [declaredArity]
    congr 1
    funext k x
    rw [find?_twinNamed]
    cases mods.find? (·.name == x) with
    | none => rfl
    | some e => simp only [Option.map_some]; rw [declaredArity_twinNamed c n, declaredArity_twinNamed_self]

theorem defined_twin : ∀ (n : _root_.Nat) (m : Module), twins? T mods n m = true → ∀ σ : Scope U,
    M.defined (mods.map (twinNamed T mods)) n m σ = M.defined mods n m σ
  | 0, _, _, _ => by simp [defined]
  | n + 1, m, h, σ => by
    simp only [twins?, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨he, hi⟩ := h
    have ext : extWith (mods.map (twinNamed T mods)) (fun e => M.defined (mods.map (twinNamed T mods)) n e σ) m
        = extWith mods (fun e => M.defined mods n e σ) m := by
      unfold extWith
      refine foldl_congr_mem _ _ fun x hx ρ => ?_
      rw [find?_twinNamed]
      cases hf : mods.find? (·.name == x) with
      | none => rfl
      | some e =>
        have := he x hx
        rw [hf] at this
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        have en : e.name = x := by simpa using List.find?_some hf
        have id : twinNamed T mods e = e := by unfold twinNamed; rw [en, this.1]; rfl
        simp only [Option.map_some, id]
        rw [defined_twin n e this.2]
    have ment : unitMentions (mods.map (twinNamed T mods)) n = unitMentions mods n := by
      funext y u
      cases u with
      | inl q => rfl
      | inr i =>
        simp only [unitMentions, find?_twinNamed]
        cases mods.find? (·.name == i.module) with
        | none => rfl
        | some N => simp only [Option.map_some, declared_twinNamed, declared_twinNamed_self]
    simp only [defined, ext, ment]
    congr 1
    unfold runFold
    refine foldl_congr_mem _ _ fun g hg out => ?_
    have sub : ∀ u ∈ g, u ∈ units m := fun u hu => by
      rw [← runsBy_flatten unitNames (unitMentions mods n) (units m)]; exact List.mem_flatten.2 ⟨g, hg, hu⟩
    refine M.runStep_congr _ _ _ _ g fun u hu s ρ => ?_
    cases u with
    | inl q => rfl
    | inr i =>
      simp only [find?_twinNamed]
      cases hf : mods.find? (·.name == i.module) with
      | none => rfl
      | some N =>
        have := hi i (units_inr (sub _ hu))
        rw [hf] at this
        simp only [Bool.and_eq_true] at this
        have tw : twinMod (mods.map (twinNamed T mods)) n (twinNamed T mods N) = twinMod mods n N := by
          have d : declaredVars (mods.map (twinNamed T mods)) n (twinNamed T mods N)
              = declaredVars mods n (twinNamed T mods N) := declaredVars_twinNamed ..
          have e : twinMod mods n (twinNamed T mods N)
              = { N with defs := (twinMod mods n (twinNamed T mods N)).defs } := by
            rw [show twinMod mods n (twinNamed T mods N)
              = { twinNamed T mods N with defs := (twinMod mods n (twinNamed T mods N)).defs } from twinOf_eta ..]
            rw [twinNamed_eta]
          unfold twinMod at e ⊢
          rw [d, e, sameDefs?_sound this.1, ← twinOf_eta]
        have ih := defined_twin n _ this.2
        simp only [Option.map_some, declared_twinNamed, declared_twinNamed_self, declaredArity_twinNamed,
          declaredArity_twinNamed_self, tw, ih]
end

/-- A module means the same where the modules of `T` are replaced by their
twins, as `twins?` allows. -/
theorem modSem_twin (T : List _root_.String) (mods : List Module) (n : _root_.Nat) (m : Module)
    (h : twins? T mods n m = true) (κ : Scope U) (e : Expr) :
    M.modSem (mods.map (twinNamed T mods)) n m κ e = M.modSem mods n m κ e := by
  unfold modSem
  rw [defined_twin T mods n m h]

end Manyanlib.Ref.Spec.Model
