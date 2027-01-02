import Manyanlib.Eval
import Manyanlib.Ref.Graph
import Manyanlib.Ref.OpenCheck
import Manyanlib.Ref.Spec.Report
import Manyanlib.Ref.Spec.OnePoint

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

/-- `k` and the modules whose definitions it has as its own, not as copies:
those it extends, and of an instance without a name that is not `LOCAL`,
those with no constant or variable. -/
def sharedModules (mods : List Module) : Nat → Module → List Module
  | 0, _ => []
  | fuel + 1, k =>
    let find (x : String) := mods.find? (·.name == x)
    let has (x : String) := ((find x).map (sharedModules mods fuel)).getD []
    let bare (s : Module) := (sharedModules mods fuel s).all fun t => t.consts.isEmpty && t.vars.isEmpty
    k :: k.extends_.flatMap has ++
      (k.instances.filter fun i => i.name.isEmpty && !i.isLocal).flatMap fun i => (has i.module).filter bare

/-- Of each named instance under `k`, one whose module has the definitions of
`s`: the prefix of its definitions and how many parameters it adds to them. -/
def instancesOf (mods : List Module) (s : String) : Nat → String → Nat → Module → List (String × Nat)
  | 0, _, _, _ => []
  | fuel + 1, pre, n, k =>
    (sharedModules mods fuel k).flatMap fun k' => k'.instances.flatMap fun i =>
      match mods.find? (·.name == i.module) with
      | some used =>
        if i.name.isEmpty then [] else
        -- `hideLocals`' name of a `LOCAL` instance of a module `k` has
        let hidden := if k'.name != k.name && k'.locals.contains i.name then k'.name ++ "$" else ""
        let p := pre ++ hidden ++ i.name ++ "!"
        let n := n + i.params.length
        (if (sharedModules mods fuel used).any (·.name == s) then [(p, n)] else []) ++
          instancesOf mods s fuel p n used
      | none => []

/-- `fm`, `m` flattened, with TLC's reading of a configuration that replaces
`x`, `x <- D` or `x = v`, a definition `m` has from another module: an
instance of that module copies the definitions that use `x`, which still use
`m`'s, while its `I!x` is a definition of its own. -/
def replacedInInstances (mods : List Module) (m : Module) (xs : List String) (fm : Module) : Module :=
  let fuel := mods.length + 1
  let subs : List (String × String × Nat) := xs.flatMap fun x =>
    (sharedModules mods fuel m).flatMap fun s =>
      if s.name == m.name || s.locals.contains x || !s.defs.any (·.1 == x) then [] else
      (instancesOf mods s.name fuel "" 0 m).map fun (p, n) => (p, x, n)
  { fm with defs := fm.defs.map fun (d, ps, e) =>
      (d, ps, e.rename fun y => (subs.find? fun (p, x, _) => d.startsWith p && y == p ++ x).map fun (_, x, n) => fun
        | some as => if (as.drop n).isEmpty then .name x else .op x (as.drop n)
        | none => .name x) }

/-- `fm`, `m` flattened, with TLC's reading of a configuration that replaces
`x`, `x <- D` or `x = v`, a definition an instance without a name adds to
`m`, one that is `LOCAL` or of a module with a constant or variable: it
changes the root's references to `x`, not those of the instance's own
definitions, which keep the instance's `x`, here `N$x` for the instance's module `N`. -/
def ownInInstances (mods : List Module) (m : Module) (xs : List String) (fm : Module) : M Module := do
  let mut fm := fm
  for i in m.instances.filter (·.name.isEmpty) do
    let some n := mods.find? (·.name == i.module) | continue
    let n := hideLocals (← flatten mods n)
    if n.consts.isEmpty && n.vars.isEmpty && !i.isLocal then continue   -- its definitions are shared (`sharedModules`)
    let added := (instanceDefs i n).map (·.1)
    let kept := xs.filter fun x => added.contains x && n.defs.any (·.1 == x) && !m.defs.any (·.1 == x)
    let priv (x : String) := i.module ++ "$" ++ x
    let r (e : Expr) : Expr := e.rename fun y => if kept.contains y then some fun
      | some as => .op (priv y) as
      | none => .name (priv y) else none
    fm := { fm with defs := fm.defs.flatMap fun (d, ps, e) =>
      let e := if added.contains d && !m.defs.any (·.1 == d) then r e else e
      (d, ps, e) :: if kept.contains d then [(priv d, ps, e)] else [] }
  pure fm

/-- `fm`, `m` flattened under the configuration, with each definition the
configuration names (`fm0`, `m` flattened under none, has it as written) kept
as written: as TLC reads a `[N]` line, it changes the references to a
definition, not the definition `D` the configuration names. Each reference to
`D` is its `$cfg!N!D`, which the configuration gives. An unscoped line for `D`
wins over a `[N]` line: `D` is what it gives, and the references' too. -/
def keepNamed (fm fm0 : Module) (cfg : Config) : Module :=
  let unscoped := cfg.substs.map (·.1) ++ cfg.consts.map (·.1) ++ cfg.rows.map (·.1)
  let named := cfg.init.toList ++ cfg.next.toList ++ cfg.spec.toList ++ cfg.invariants ++ cfg.properties ++
    cfg.constraints ++ cfg.actionConstraints
  let given : List (String × String) := (named.filter (!unscoped.contains ·)).eraseDups.filterMap fun x =>
    match fm.defs.find? (·.1 == x) with
    | some (_, _, .name y) | some (_, _, .op y _) => if y.startsWith "$cfg!" then some (x, y) else none
    | _ => none
  let r (e : Expr) : Expr := e.rename fun z => (given.lookup z).map fun y => fun | none => .name y | some args => .op y args
  { fm with defs := fm.defs.map fun (x, ps, e) =>
      match given.lookup x, fm0.defs.find? (·.1 == x) with
      | some _, some (_, ps₀, e₀) => (x, ps₀, r e₀)
      | _, _ => (x, ps, r e) }

/-- `m` and `cfg` with each substitution `x <- y` that `mkWorld` reads as a
value or as an operator of the language, as what it reads it as: of a constant
`y` that `cfg` gives (`D <- K`), `x` a constant of `y`'s value; of an operator
`y` of the language or a standard module (`Plus <- +`, `PLen <- Len`) that
nothing defines, a definition `x(p, q) == y(p, q)`, the parameters as many as
`mkWorld` gives `x`: the same definition, in the module's. A substitution is
left where `x` is a constant, another substitution's `y`, or one of two for `x`; of an operator,
where `x` or `y` is defined by `m`. -/
def substsAsDefs (m : Module) (cfg : Config) : Module × Config :=
  let all := cfg.allSubsts
  let cs := cfg.allConsts
  let free (x : String) := !(cs.any (·.1 == x)) && !(all.any (·.2 == x)) && (all.filter (·.1 == x)).length == 1
  let asConst (p : String × String) : Option (String × Expr) :=
    if free p.1 then (cs.lookup p.2).map (p.1, ·) else none
  let asDef (p : String × String) : Option (String × List String × Expr) :=
    let binary := (infixes.lookup p.2).isSome
    if free p.1 && !(m.defs.any (·.1 == p.1)) && !(cs.any (·.1 == p.2)) && !(m.defs.any (·.1 == p.2)) && (binary || (builtinModule p.2).isSome) then
      let ps := (List.range (if binary then 2 else (m.arities.lookup p.1).getD 0)).map (s!"${·}")
      some (p.1, ps, if ps.isEmpty then .name p.2 else .op p.2 (ps.map .name))
    else none
  let done (p : String × String) := (asConst p).isSome || (asDef p).isSome
  ({ m with defs := m.defs ++ all.filterMap asDef },
   { cfg with substs := cfg.substs.filter (!done ·), modSubsts := cfg.modSubsts.filter fun (n, x, y) => !done (s!"$cfg!{n}!{x}", y),
              consts := cfg.consts ++ all.filterMap asConst })

/-- The substitutions of `cfg₀` that `checked` wrote in place as what `overrides` makes of a
built-in (`Nat <- NatOverride`), not as `substsAsDefs` makes of them. -/
def writtenOverrides (cfg₀ : Config) (m : Module) (cfg : Config) : List (String × String) :=
  cfg₀.substs.filter fun p => !cfg.substs.contains p && !m.defs.any (·.1 == p.1) && !cfg.consts.any (·.1 == p.1)

/-- `m` with each definition of an operator of the language or of a standard
module (`-.`, `Head`, `IsFiniteSet`) that `cfg` does not name, as the
operator `$user!-.`, each use of it that: the definition wins over the operator
of the language where `m` defines one, and the fragment holds no definition
of a name it reads as the operator's. -/
def userOps (m : Module) (cfg : Config) : Module :=
  let named := cfg.allSubsts.flatMap (fun p => [p.1, p.2]) ++ cfg.allConsts.map (·.1)
  let xs := (m.defs.map (·.1)).filter fun x => (Spec.Model.coreOps.contains x || Spec.prelude.any (·.1 == x)) && !named.contains x
  let new (x : String) := s!"$user!{x}"
  let r (bound : List String) (e : Expr) : Expr :=
    e.rename (fun z => if xs.contains z then some fun | none => .name (new z) | some args => .op (new z) args else none) bound
  { m with defs := m.defs.map fun (x, ps, e) => (if xs.contains x then new x else x, ps, r ps e),
           assumes := m.assumes.map (r []) }

/-- The module and configuration `manyan-sem` checks: `m` flattened, and each
override of a built-in, `Nat <- D`, as `D` written in its place, as TLC
reads it (`Spec.Model.overrides`), and each operator the configuration gives
by rows as a definition (`Spec.Model.rowsAsDefs`), and each substitution of a
constant or of an operator of the language as such (`substsAsDefs`), and each definition of
one a different name (`userOps`), and each form `\E x : x = e /\ P` that TLC refuses as the
bounded form or value it is, and each `e = e` of an unbounded `CHOOSE` as `TRUE`, as `Expr.openNode` has it (`Module.rewriteForms`). Every command checks these, so what
`manyan-sem model` checks is what `manyan-sem proof`'s theorems are of. -/
def checked (mods : List Module) (m : Module) (cfg : Config) : M (Module × Config) := do
  let fm ← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++
    cfg.modConsts.map (fun (n, x, _) => (n, x)))
  let fm ← if cfg.modSubsts.isEmpty && cfg.modConsts.isEmpty then pure fm else
    pure (keepNamed fm (← flatten mods m) cfg)
  checkNames mods m
  let cfg := cfg.userNames fm
  let xs := cfg.substs.map (·.1) ++ cfg.consts.map (·.1)
  let (m, cfg) := Spec.Model.overrides (replacedInInstances mods m xs (← ownInInstances mods m xs fm)) cfg
  let (m, cfg) := Spec.Model.rowsAsDefs m cfg
  let (m, cfg) := substsAsDefs (userOps m cfg) cfg
  -- a quantifier over all values TLC refuses, as the bounded form or value it is (`den_onePoint`)
  pure (m.rewriteForms, cfg)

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
    | .whole v => return .verdict (While.verdict md v)
    | .cut n invariants deadlock => return .cut n invariants deadlock

/-- Which verdicts of `check` (with no universe) are theorems of every
model of TLAPS's axioms, and of the module as written or only as `ref`
flattens it: a line for each, as `manyan-sem proof` prints. -/
def proofReport (mods : List Module) (m : Module) (cfg : Config) : Outcome (List String) :=
  .ofM do
    let (m₀, mods₀) := asWritten mods m cfg
    let cfg₀ := cfg
    let (m, cfg) ← checked mods m cfg
    -- the overrides `checked` wrote in place, `Nat <- NatOverride`
    let O := writtenOverrides cfg₀ m cfg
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
