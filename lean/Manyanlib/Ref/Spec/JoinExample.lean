import Manyanlib.Ref.Spec.Join
import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Try

/-! `atomIn_eq_modSem` on `I == INSTANCE N WITH v <- 0`, `Moves == ENABLED (v' # v)`:
ref's marked reading of `I!Moves` is what it means in the module as written. -/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

def joinMods : List Module := [
  { name := "InstEnabledN", extends_ := [], consts := [], vars := ["v"],
    arities := [], locals := [], declAt := [("v", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("Moves", [], .op
  "ENABLED"
  [.op
     "#"
     [.op "'" [.name "v"], .name "v"]])] }]

def joinM : Module :=
  { name := "InstEnabled", extends_ := [], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [{ name := "I", params := [], module := "InstEnabledN", substs := [("v", .int 0)], isLocal := false, after := 0 }],
    assumes := [],
    defs := [
      ("Goal", [], .op "=>" [.name "I!Moves", .name "I!Moves"])] }

def joinFm : Module := okOr (flattenParts joinMods joinM [] (joinMods.length + 1) false) joinM
def joinFm' : Module :=
  okOr (flattenParts (joinMods.map (twinNamed ["InstEnabledN"] joinMods)) joinM [] (joinMods.length + 1) false) joinM

/-- The variables the marked `ENABLED` takes as its own. -/
def joinXs : List (_root_.String × _root_.String) := [("v^2.InstEnabledN", "I!$v")]

/-- The marked `ENABLED`'s parts, as `joinFm` has them. -/
def joinParts : Expr × Expr × Expr :=
  match joinFm.defs.find? (·.1 == "I!Moves") with
  | some (_, _, .op "ENABLED" [.op "$in" [a, tup, t]]) => (a, tup, t)
  | _ => (.bool false, .bool false, .bool false)

theorem join_marked : joinFm.defs = [("I!$v", [], .int 0),
    ("I!Moves", [], .op "ENABLED" [.op "$in" [joinParts.1, joinParts.2.1, joinParts.2.2]]),
    ("Goal", [], .op "=>" [.name "I!Moves", .name "I!Moves"])] :=
  sameDefs?_sound (by decide +kernel)

theorem join_moves {U : Type _} (M : Model U) (ι : _root_.String → U) (s : Moment U) :
    atomIn M ι [] joinFm.defs [] (.op "ENABLED" [.op "$in" [joinParts.1, joinParts.2.1, joinParts.2.2]]) s =
      M.modSem joinMods (joinMods.length + 1) joinM [] (.name "I!Moves") s := by
  have ht : joinParts.2.2 = .op "#" [.op "'" [.name "v^2.InstEnabledN"], .name "I!$v"] :=
    Expr.eq_of_same _ (by decide +kernel)
  have hl : laterUses? joinFm.defs = true := by decide +kernel
  have hsc : M.scopeRec ([] ++ M.preludeScope) joinFm.defs
      = M.scopeOf M.preludeScope joinFm.defs := by
    rw [List.nil_append, scopeRec_flat (laterUses?_sound hl)]
  have hnone : ∀ x, x ∉ prelude.map (·.1) → x ≠ "I!$v" → x ≠ "I!Moves" → x ≠ "Goal" →
      (M.scopeRec ([] ++ M.preludeScope) joinFm.defs).lookup x = none := fun x hx h1 h2 h3 => by
    rw [hsc, scopeOf_lookup (by simp [join_marked, h1, h2, h3])]
    exact preludeScope_none hx
  refine atomIn_eq_modSem (Γ := []) (Θ := []) (fm' := joinFm') (chk := false) ["InstEnabledN"] (by decide +kernel)
    (fun y => .inr (.inr ⟨by simp, by simp, rfl⟩)) (eq_ok_of_isOk joinM (by decide +kernel)) (xs := joinXs)
    (by decide +kernel) ?_ (nodup_of_keys (by decide +kernel)) hl (by decide +kernel) (by decide +kernel)
    (by with_unfolding_all rfl) (by decide +kernel) (by decide +kernel) (fun _ _ h => by cases h) rfl
    (hnone _ (by decide) (by decide) (by decide) (by decide)) s
  · rw [ht]; with_unfolding_all exact .tail _ (.head _)

def tryFm : Module := okOr (flattenParts [tryN] tryM [] 2 false) tryM
def tryFm' : Module := okOr (flattenParts ([tryN].map (twinNamed ["N"] [tryN])) tryM [] 2 false) tryM

/-- ref's flattening does mark here. -/
theorem try_marked : sameDefs? tryFm.defs (unmarkedDefs tryFm.defs) = false := by decide +kernel

/-- `Goal == Try(q' = 2)`, §17.8's TRUE (`modSem_try`), is what ref's
flattening of the `Try` example means, its mark read unmarked. -/
theorem join_try {U : Type _} (M : Model U) :
    M.modSem [tryN] 2 tryM [] (.name "Goal") = M.sem [] (unmarkedDefs tryFm.defs) (.name "Goal") :=
  modSem_eq_unmarked (k := 1) (fm' := tryFm') (Γ := []) (Θ := []) (chk := false) ["N"] (by decide +kernel)
    (fun y => .inr (.inr ⟨by simp, by simp, rfl⟩)) (eq_ok_of_isOk tryM (by decide +kernel)) (by decide +kernel)
    (by decide +kernel)

/-- `Fair == WF_v(v' = v)`, a variable of an instantiated module. -/
def wfN : Module :=
  { name := "N", extends_ := [], consts := [], vars := ["v"],
    arities := [], locals := [], declAt := [("v", 0)],
    instances := [],
    assumes := [],
    defs := [("Fair", [], .op "WF_" [.name "v", .op "=" [.op "'" [.name "v"], .name "v"]])] }

/-- An instance reads `WF_v(A)` as its definition (§17.8): in `ENABLED <<A>>_v`
each prime of `v`, the subscript's too, is renamed apart; the `<<A>>_v`
outside it is as written. -/
theorem wf_twinned : sameDefs? (twinOf ["v"] wfN).defs [("Fair", [],
    let renamed := Expr.op "=" [.op "'" [.name "v^2.N"], .name "v"]
    .op "[]" [.op "=>" [.op "[]" [.op "ENABLED" [.op "/\\" [renamed, .op "~" [renamed]]]],
      .op "<>" [.op "<<A>>_" [.op "=" [.op "'" [.name "v"], .name "v"], .name "v"]]]])] = true := by decide +kernel

end Manyanlib.Ref.Spec.Model
