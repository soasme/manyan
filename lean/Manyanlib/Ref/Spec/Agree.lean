import Manyanlib.Ref.Spec.Frame
import Manyanlib.Ref.Spec.Try

/-! `manyan-sem` and `modSem` on an instance's `ENABLED`. ref marks it
(`Expr.instEnabled`) where the spec twins the module (`twinOf`). With the
marks stripped (`unmark`), ref's definitions are the twin's, checked a
module at a time (`twinAgrees`); and what `atomIn` reads of a mark is what
the stripped `ENABLED` means (`atomIn_unmark`). -/

namespace Manyanlib.Ref

/-- `e` with each marked `ENABLED $in(a, tup, T)` as `ENABLED T`, and each
marked action of a `WF_v` or `SF_v` as written. -/
def Expr.unmarked : Expr → Expr
  | .op "ENABLED" [.op "$in" [_, _, t]] => .op "ENABLED" [t.unmarked]
  | .op "WF_" [v, .op "$in" [a, _, _]] => .op "WF_" [v.unmarked, a.unmarked]
  | .op "SF_" [v, .op "$in" [a, _, _]] => .op "SF_" [v.unmarked, a.unmarked]
  | .op o args => .op o (args.attach.map fun ⟨a, _⟩ => a.unmarked)
  | .bind b x s body => .bind b x s.unmarked body.unmarked
  | .lambda ps body => .lambda ps body.unmarked
  | .letIn x ps d body => .letIn x ps d.unmarked body.unmarked
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)

/-- Whether ref's definitions of an instance of `N`, their marks stripped,
are those the spec reads (`twinMod`). -/
def twinAgrees (mods : List Module) (n : _root_.Nat) (N : Module) : Bool :=
  let ref := instEnabledAll N.name (Spec.Model.declaredVars mods n N) N.defs N.defs
  let tw := (Spec.Model.twinMod mods n N).defs
  tw.length == ref.length && (tw.zip ref).all fun (a, b) =>
    a.1 == b.1 && a.2.1 == b.2.1 && b.2.2.unmarked.same a.2.2

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- The `Try` example's module agrees. -/
theorem agrees_tryN : twinAgrees [tryN] 1 tryN = true := by with_unfolding_all rfl

/-- What ref reads of a marked `ENABLED` is what the `ENABLED` of its twin
`t` means, where the scope binds no `ENABLED` and, with `t`, reads no
marked name's current value. -/
theorem atomIn_unmark {ι : _root_.String → U} {κ : Scope U}
    {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env} {a tup t : Expr}
    {xs : List (_root_.String × _root_.String)}
    (hm : enabledMarks (.op "$in" [a, tup, t]) = some (xs, t))
    (hxs : ∀ p ∈ xs, marked? p.1 = true)
    (hF : FrameIn (fun z => marked? z = true)
      (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs) t)
    (hE : (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs).lookup "ENABLED" = none)
    (m : Moment U) :
    atomIn M ι κ defs ρ (.op "ENABLED" [.op "$in" [a, tup, t]]) m =
      semIn M ι κ defs ρ (.op "ENABLED" [t]) m := by
  rw [atomIn_marked hm hxs hF]
  unfold semIn
  rw [den, hE]
  simp only [prim, denList]

end Manyanlib.Ref.Spec.Model
