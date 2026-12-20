import Manyanlib.Eval
import Manyanlib.Ref.Graph
import Manyanlib.Ref.Spec.Report

/-!
# Checking a model

A module and a configuration, checked as TLC checks them: the
assumptions, then the states the specification reaches, its invariants,
deadlock and properties. Each verdict of the fragment is a theorem of
every model of TLAPS's axioms (`Manyanlib.Theorems`); `proofReport` says
which.
-/

namespace Manyanlib
open Manyanlib.Ref

export Manyanlib.Ref (Verdict)

/-- The module and configuration `manyan-sem` checks: `m` flattened, and each
override of a built-in, `Nat <- D`, as `D` written in its place, as TLC
reads it (`Spec.Model.overrides`). Every command checks these, so what
`manyan-sem model` checks is what `manyan-sem proof`'s theorems are of. -/
def checked (mods : List Module) (m : Module) (cfg : Config) : M (Module × Config) := do
  pure (Spec.Model.overrides (← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++
    cfg.modConsts.map (fun (n, x, _) => (n, x)))) cfg)

/-- What checking a model gives. -/
inductive Result where
  /-- An assumption is `FALSE`. -/
  | assumeFalse
  /-- The configuration names no behavior, and each assumption holds. -/
  | assumptionsHold
  /-- The whole search's verdict. -/
  | verdict (v : Verdict)
  /-- With no universe, a search cut short at `depth` with the errors its
  levels show: each invariant violated and its least depth, and a deadlock. -/
  | cut (depth : Nat) (invariants : List (String × Nat)) (deadlock : Option Nat)

/-- Check `m` of the modules `mods` (`load`) under `cfg`. Without a
universe the search deepens, level by level, and may be cut short. -/
def check (mods : List Module) (m : Module) (cfg : Config) (univ : Option Expr := none) : Outcome Result :=
  .ofM do
    let (m, cfg) ← checked mods m cfg
    let c := world .exec (← mkWorld m cfg)
    for a in m.assumes do
      if !(← c.ev .empty [] a >>= asBool) then return .assumeFalse
    if cfg.spec.isNone && cfg.init.isNone && cfg.next.isNone then return .assumptionsHold
    let md ← mkModel m cfg univ
    match ← if md.univ.isNone then md.answer [16, 256, 4096, 65536] else .whole <$> md.check with
    | .whole v => return .verdict v
    | .cut n invariants deadlock => return .cut n invariants deadlock

/-- Which verdicts of `check` (with no universe) are theorems of every
model of TLAPS's axioms, and of the module as written or only as `ref`
flattens it: a line for each, as `manyan-sem proof` prints. -/
def proofReport (mods : List Module) (m : Module) (cfg : Config) : Outcome (List String) :=
  .ofM do
    -- the modules as written, each §17.3 name `D!p` defined as the part it selects
    let (m₀, mods₀) := match withParts (m :: mods) with
      | m' :: mods' => (m', mods')
      | [] => (m, mods)
    let cfg₀ := cfg
    let (m, cfg) ← checked mods m cfg
    -- the overrides `checked` wrote in place, `Nat <- NatOverride`
    let O := cfg₀.substs.filter (!cfg.substs.contains ·)
    let Ns := cfg.allSubsts.map (·.1)
    match hw : mkWorld m cfg with
    | .error e => throw e
    | .ok w =>
      if cfg.spec.isNone && cfg.init.isNone && cfg.next.isNone then
        pure (Spec.Model.assumeReport mods₀ m₀ Ns O m cfg w hw)
      else match hmd : mkModel m cfg none with
        | .error e => throw e
        | .ok md => pure (Spec.Model.proofReport mods₀ m₀ Ns O m cfg w hw md hmd)

end Manyanlib
