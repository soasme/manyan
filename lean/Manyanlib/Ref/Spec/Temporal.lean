import Manyanlib.Ref.Spec.Den

/-!
# What a temporal formula means

`tden` says what a temporal formula means of a behavior of a model:
`[]` as *Specifying Systems* defines it, and `<>`, `~>`, `WF` and `SF` as
Lamport defines them from it. A part that is not temporal means what `den`
says of the behavior's first step. This file, with `Den.lean` and
`Logic.lean`, is what a reader trusts of a property.

Names are read as `den` reads them: a definition's meaning is made once,
in the scope of those before it, so no expansion has fuel or a depth. A
temporal scope gives each name that means a temporal formula what it means
of a behavior, of its arguments; a name bound to no temporal formula is
`none` there, and `den` reads it.
-/
namespace Manyanlib.Ref.Spec
universe u

/-- A behavior of a model: a state at each moment. -/
abbrev Behavior (U : Type u) := _root_.Nat → _root_.String → U

/-- A property of behaviors. -/
abbrev TProp (U : Type u) := Behavior U → Prop

/-- What a temporal name means: of its arguments, as `den` reads them and,
for those that are temporal, as `tden` does, a property of behaviors. -/
abbrev TFn (U : Type u) := List (Arg U) → List (Option (TProp U)) → Behavior U → Prop

/-- A temporal scope's entry: whether the name is temporal of itself (its
parameters, if any, given no temporal formula), and what it means. An
operator with parameters always has one, as its arguments may make it
temporal; a name without, only if it is temporal. -/
abbrev TEntry (U : Type u) := Bool × TFn U

abbrev TScope (U : Type u) := List (_root_.String × Option (TEntry U))

/-- The operators that make a formula temporal. -/
def temporalOps : List _root_.String := ["[]", "<>", "~>", "WF_", "SF_"]

mutual
/-- `e` is temporal: it applies a temporal operator, or names a temporal
formula, or gives one as an argument. -/
def tem {U : Type u} (τ : TScope U) : Expr → Bool
  | .name x => match τ.lookup x with
    | some (some (true, _)) => true
    | _ => false
  | .op o args => temporalOps.contains o || (match τ.lookup o with
    | some (some (true, _)) => true
    | _ => false) || temList τ args
  | .bind _ x s body => tem τ s || tem ((x, none) :: τ) body
  | .letIn x ps d body => tem (ps.map ((·, none)) ++ τ) d || tem ((x, none) :: τ) body
  | .case arms o => temArms τ arms || (match o with
    | some e => tem τ e
    | none => false)
  | _ => false
  termination_by structural e => e

def temList {U : Type u} (τ : TScope U) : List Expr → Bool
  | [] => false
  | e :: es => tem τ e || temList τ es
  termination_by structural l => l

def temArms {U : Type u} (τ : TScope U) : List (Expr × Expr) → Bool
  | [] => false
  | (p, e) :: as => tem τ p || tem τ e || temArms τ as
  termination_by structural l => l
end

namespace Model
variable {U : Type u} (M : Model U)

/-- `e` is true of `b`'s first step, as `den` reads it. -/
def atom (ρ : Scope U) (e : Expr) (b : Behavior U) : Prop :=
  M.holds (M.den ρ e ⟨b 0, b 1, false⟩)

/-- `u` is in the bound `s` of a quantifier, as `den` reads it at `b`'s
first step: any value, where `s` is `$any` (an unbounded one). -/
def inBound (ρ : Scope U) (s : Expr) (u : U) (b : Behavior U) : Prop :=
  s = .name "$any" ∨ M.holds (M.mem u (M.den ρ s ⟨b 0, b 1, false⟩))

/-- `CASE`: the arm of the one guard that holds, else `OTHER` if no guard
holds; else nothing is true. -/
def caseSat (arms : List (Prop × Prop)) (other : Option Prop) : Prop :=
  (∃ i : Fin arms.length, arms[i].1 ∧ (∀ j : Fin arms.length, j ≠ i → ¬ arms[j].1) ∧ arms[i].2) ∨
    ((∀ g ∈ arms, ¬ g.1) ∧ ∃ p, other = some p ∧ p)

/-- An operator's parameters bound to its temporal arguments; one given
none, or no argument, is not temporal. -/
def bindTemporal : List _root_.String → List (Option (TProp U)) → TScope U
  | [], _ => []
  | p :: ps, t :: ts => (p, t.map fun f => (true, fun _ _ => f)) :: bindTemporal ps ts
  | p :: ps, [] => (p, none) :: bindTemporal ps []

/-- The temporal operators and the propositional ones, of their
arguments `args` and those arguments' meanings: `WF` and `SF` read theirs
by `den`, as `IF` its condition; an instance's mark on the action
(`markEnabled`) is for `ENABLED` alone. -/
def tprim (ρ : Scope U) : _root_.String → List Expr → List (TProp U) → TProp U
  | "~", _, [a] => fun b => ¬ a b
  | "/\\", _, [a, g] => fun b => a b ∧ g b
  | "\\/", _, [a, g] => fun b => a b ∨ g b
  | "=>", _, [a, g] => fun b => a b → g b
  | "<=>", _, [a, g] => fun b => (a b ↔ g b)
  | "[]", _, [a] => fun b => ∀ i, a fun k => b (i + k)
  -- `<>F == ~[]~F`
  | "<>", _, [a] => fun b => ¬ ∀ i, ¬ a fun k => b (i + k)
  -- `F ~> G == [](F => <>G)`
  | "~>", _, [a, g] => fun b => ∀ i, a (fun k => b (i + k)) → ¬ ∀ j, ¬ g fun k => b (i + (j + k))
  -- `WF_v(A) == []([]ENABLED <<A>>_v => <><<A>>_v)`
  | "WF_", [v, a], _ => fun b => ∀ i, (∀ j, M.atom ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ¬ ∀ j, ¬ M.atom ρ (.op "<<A>>_" [a.unmark, v]) fun k => b (i + (j + k))
  -- `SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v`
  | "SF_", [v, a], _ => fun b => (∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "<<A>>_" [a.unmark, v]) fun k => b (i + (j + k))
  | "IF", [p, _, _], [_, a, g] => fun b => (M.atom ρ p b → a b) ∧ (¬ M.atom ρ p b → g b)
  | _, _, _ => fun _ => False

mutual
/-- What the temporal formula `e` means of the behavior `b`, its names
read in `ρ` and, those that are temporal, in `τ`. -/
noncomputable def tden (ρ : Scope U) (τ : TScope U) (e : Expr) (b : Behavior U) : Prop :=
  match e with
  | .name x => match τ.lookup x with
    | some (some (true, t)) => t [] [] b
    | _ => M.atom ρ (.name x) b
  | .op o args => if !tem τ (.op o args) then M.atom ρ (.op o args) b else match τ.lookup o with
    | some (some (_, t)) => tdenArgs ρ τ args fun ts => t (M.denArgs ρ args) ts b
    | some none => False
    | none => tdenList ρ τ args fun ps => M.tprim ρ o args ps b
  | .bind .all x s body => if !tem τ (.bind .all x s body) then M.atom ρ (.bind .all x s body) b else
      ∀ u, M.inBound ρ s u b →
        tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) body b
  | .bind .ex x s body => if !tem τ (.bind .ex x s body) then M.atom ρ (.bind .ex x s body) b else
      ∃ u, M.inBound ρ s u b ∧
        tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) body b
  | .letIn x ps d body => if !tem τ (.letIn x ps d body) then M.atom ρ (.letIn x ps d body) b else
    let ρ' := if ps.isEmpty then (x, .exp (M.den ρ d)) :: ρ
      else (x, .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ
    let t : Option (TEntry U) := if ps.isEmpty then (if tem τ d then some (true, fun _ _ => tden ρ τ d) else none)
      else some (tem (ps.map ((·, none)) ++ τ) d, fun as ts b =>
        if tem (bindTemporal ps ts ++ τ) d then tden (M.bindParams ps as ++ ρ) (bindTemporal ps ts ++ τ) d b
        else M.atom (M.bindParams ps as ++ ρ) d b)
    tden ρ' ((x, t) :: τ) body b
  | .case arms other => if !tem τ (.case arms other) then M.atom ρ (.case arms other) b else
    tdenArms ρ τ arms b fun gs => tdenOther ρ τ other b (caseSat gs)
  | e => if !tem τ e then M.atom ρ e b else False
  termination_by structural e

/-- `k` of the arguments' meanings. (The list is given to `k`, so that
this is a `Prop`, as `tden` is.) -/
noncomputable def tdenList (ρ : Scope U) (τ : TScope U) : List Expr → (List (TProp U) → Prop) → Prop
  | [], k => k []
  | e :: es, k => tdenList ρ τ es fun ps => k (tden ρ τ e :: ps)
  termination_by structural l => l

/-- `k` of the arguments' meanings, those that are temporal. -/
noncomputable def tdenArgs (ρ : Scope U) (τ : TScope U) : List Expr → (List (Option (TProp U)) → Prop) → Prop
  | [], k => k []
  | e :: es, k => tdenArgs ρ τ es fun ts => k ((if tem τ e then some (tden ρ τ e) else none) :: ts)
  termination_by structural l => l

/-- `k` of `CASE`'s arms: whether each guard holds of `b`, and what its arm
means of it. -/
noncomputable def tdenArms (ρ : Scope U) (τ : TScope U) : List (Expr × Expr) → Behavior U → (List (Prop × Prop) → Prop) → Prop
  | [], _, k => k []
  | (p, e) :: as, b, k => tdenArms ρ τ as b fun gs => k ((M.atom ρ p b, tden ρ τ e b) :: gs)
  termination_by structural l => l

/-- `k` of what `CASE`'s `OTHER` arm means of `b`, if it has one. -/
noncomputable def tdenOther (ρ : Scope U) (τ : TScope U) : Option Expr → Behavior U → (Option Prop → Prop) → Prop
  | none, _, k => k none
  | some o, b, k => k (some (tden ρ τ o b))
  termination_by structural o => o

end

/-- The temporal scope of definitions `x(ps) == d`, each read in the scope
of those before it (so a `RECURSIVE` one's use of itself is read by
`den`), their other names in `ρ`, the module's scope. -/
noncomputable def tscopeOf (ρ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) : TScope U :=
  defs.foldl (fun τ (x, ps, d) =>
    (x, if ps.isEmpty then (if tem τ d then some (true, fun _ _ => M.tden ρ τ d) else none)
      else some (tem (ps.map ((·, none)) ++ τ) d, fun as ts b =>
        if tem (bindTemporal ps ts ++ τ) d then M.tden (M.bindParams ps as ++ ρ) (bindTemporal ps ts ++ τ) d b
        else M.atom (M.bindParams ps as ++ ρ) d b)) :: τ) []

/-- What the temporal formula `e` means of `b` in a module whose
definitions are `defs`, its constants' values `κ`, as `sem` reads it. -/
noncomputable def tsem (κ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr)
    (b : Behavior U) : Prop :=
  let ρ := M.scopeRec (κ ++ M.preludeScope) defs
  M.tden ρ (M.tscopeOf ρ defs) e b

end Model
end Manyanlib.Ref.Spec
