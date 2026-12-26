import Manyanlib.Ref.Spec.Join
import Manyanlib.Ref.Spec.Correct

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
  have hv : (M.scopeRec ([] ++ M.preludeScope) joinFm.defs).lookup "I!$v"
      = some (.exp (M.den M.preludeScope (.int 0))) := by
    rw [hsc, join_marked]
    exact scopeOf_lookup_def (A := []) (by simp)
  refine atomIn_eq_modSem (Γ := []) (fm' := joinFm') (chk := false) ["InstEnabledN"] (by decide +kernel)
    (fun y => .inr ⟨by simp, rfl⟩) (eq_ok_of_isOk joinM (by decide +kernel)) (xs := joinXs)
    (by decide +kernel) ?_ (nodup_of_keys (by decide +kernel)) hl (by decide +kernel) (by decide +kernel)
    (by with_unfolding_all rfl) (by decide +kernel) ?_ (hnone _ (by decide) (by decide) (by decide) (by decide)) s
  · rw [ht]; with_unfolding_all exact .tail _ (.head _)
  · rw [ht]
    have only : ∀ x, NowMentions x (.op "#" [.op "'" [.name "v^2.InstEnabledN"], .name "I!$v"]) →
        x = "#" ∨ x = "I!$v" := fun x h => by
      cases h with
      | op => exact .inl rfl
      | arg ha h _ =>
        rcases List.mem_cons.1 ha with rfl | ha
        · cases h with
          | op h' => exact absurd rfl h'
          | arg _ _ h' => exact absurd ⟨rfl, rfl⟩ h'
        · rw [List.mem_singleton] at ha; subst ha; cases h; exact .inr rfl
    refine ⟨hnone _ (by decide) (by decide) (by decide) (by decide), fun h => ?_, fun x hx => ?_⟩
    · rcases only _ h with h | h <;> exact absurd h (by decide)
    · rcases only x hx with rfl | rfl
      · exact ⟨fun _ => by decide, fun v e => by
          rw [hnone _ (by decide) (by decide) (by decide) (by decide)] at e; cases e⟩
      · refine ⟨fun e => (by rw [hv] at e; cases e), fun v e => ?_⟩
        rw [hv] at e; cases e
        intro m m' _; simp only [den]

end Manyanlib.Ref.Spec.Model
