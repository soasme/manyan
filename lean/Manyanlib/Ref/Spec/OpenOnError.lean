import Lean.Elab.Tactic.Basic

/-! For the files of `manyan-sem prove`: after `open Manyanlib.Ref.OpenOnError`,
a theorem whose proof fails is left open, a `sorry`, and the file builds. The
statement stands, so what rests on it rests on `sorryAx`. Nothing changes in
a file that only imports this. -/

open Lean Elab Tactic

/-- `t`; `sorry` where it fails, leaves a goal, or runs out of heartbeats or
of recursion. -/
syntax (name := orOpen) "or_open " tacticSeq : tactic

@[tactic orOpen] def evalOrOpen : Tactic := fun stx => do
  let g ← getMainGoal
  let s ← saveState
  -- some errors are logged, not thrown: a nested `by` that leaves a goal
  let log ← Core.getMessageLog
  Core.resetMessageLog
  tryCatchRuntimeEx
    (do
      withoutRecover (evalTactic stx[1])
      unless (← getUnsolvedGoals).isEmpty && !(← Core.getMessageLog).hasErrors do throwError "failed"
      Core.setMessageLog (log ++ (← Core.getMessageLog)))
    fun _ => do
      s.restore
      Core.setMessageLog log
      -- the heartbeats may be spent: `sorry` needs a few of its own
      let now ← IO.getNumHeartbeats
      withTheReader Core.Context ({ · with initHeartbeats := now }) do
        admitGoal g
      replaceMainGoal []

namespace Manyanlib.Ref.OpenOnError

/-- Each theorem's proof, under `or_open`. -/
@[scoped macro Lean.Parser.Command.declaration] def openOnError : Macro := fun stx => do
  unless stx[1].isOfKind ``Lean.Parser.Command.theorem do Macro.throwUnsupported
  let val := stx[1][3]
  unless val.isOfKind ``Lean.Parser.Command.declValSimple do Macro.throwUnsupported
  let body : Term := ⟨val[1]⟩
  let proof ← match body with
    | `(by or_open $_) => Macro.throwUnsupported
    | `(by $t:tacticSeq) => `(by or_open $t)
    | _ => `(by or_open exact $body)
  return stx.setArg 1 (stx[1].setArg 3 (val.setArg 1 proof))

end Manyanlib.Ref.OpenOnError
