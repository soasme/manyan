import Manyanlib
import Manyanlib.Ref.Spec.TlaArith

/-! Manyanlib used as a library is, through its API only: built by `make proofs-sem`. -/

open Manyanlib

def shown (s : String) : String :=
  match evalString s with
  | .ok (.value v) => v.show
  | .ok (.undefined _) => "undefined"
  | .ok (.unknown _) => "unknown"
  | .error _ => "error"

#guard shown "{1, 2} \\cup {3}" == "{1, 2, 3}"
#guard shown "[x \\in 1..2 |-> x * x][2]" == "4"
#guard shown "<<>>[1]" == "undefined"
#guard shown "\\A x \\in Nat : x >= 0" == "unknown"
#guard shown "1 +" == "error"
#guard (parseExpr "1 + 1").toOption.map inFragment == some true
#guard (match eval (.int 3), eval (.int 3) with
  | .value a, .value b => equal a b == .value true
  | _, _ => false)

/-- `eval_sound` applies as stated: a value `eval` gives is TLA⁺'s in every model. -/
example {e : Expr} {v : Val} (hc : inFragment e = true) (h : eval e = .value v) (M : Model Nat) (hM : M.Axioms)
    (ι : String → Nat) (hι : M.Fresh ι) (m : Moment Nat) (hm : m.primed = false) :
    M.sem [] [] e m = M.ofVal ι v :=
  (eval_sound hc h Nat M hM ι hι m hm).2

/-- A typed expression's value is in its type: `x + 1`, of an integer `x`. -/
example (M : Model Nat) (hM : M.Axioms) (ν : Assign Nat) (hν : ν.Ok) (v : Nat) (hv : M.In v M.Int) (m : Moment Nat) :
    M.In (M.den (("x", .exp fun _ => v) :: M.preludeScope) (.op "+" [.name "x", .int 1]) m) M.Int :=
  hasTy_sound (K := fun _ _ => False) (T := .int) hM hν (fun _ _ h => h.elim)
    (.op .add (.cons (.name (by decide) rfl) (.cons .int .nil))) (std_cons (by decide) (std_prelude M))
    (inTys_bind (T := .int) hv (inTys_nil (σ := []))) (.inr fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · trivial
      · rcases List.mem_cons.1 ha with rfl | ha
        · trivial
        · cases ha)

#guard typedRows.any (·.src == "Head(s)")

/-! `tla_frame`: a clause of the invariant over variables a branch leaves as they were. -/
section Frame
variable {U : Type} (s t : String → U) (P Q : U → Prop)

example (h : (P (s "x") ∧ Q (s "y")) ∧ ((t "x" = s "x" ∧ t "y" = s "y") ∨ (t "y" = s "x" ∧ t "x" = s "x"))) :
    P (t "x") := by
  tla_frame

/-- A branch that sets `x`: nothing is framed. -/
example (hP : ∀ v, P v) (_h : (P (s "x") ∧ Q (s "y")) ∧ ((t "x" = s "x" ∧ t "y" = s "y") ∨ t "x" = s "y")) :
    P (t "x") := by
  fail_if_success tla_frame
  exact hP _

/-- Where every branch sets `x`. -/
example (hP : ∀ v, P v) (_h : (P (s "x") ∧ Q (s "y")) ∧ (t "x" = s "y" ∨ t "x" = s "y")) :
    P (t "x") := by
  fail_if_success tla_frame
  exact hP _

end Frame

/-! A step's wall-clock cap (`tla.wallSecs`) fails like any tactic: the next alternative runs,
and the theorem is kept. Synchronous, as the generated steps are: there an interrupt that
`tla_bounded` left alone went past `first` and dropped the theorem. -/

section Wall
open Lean Elab Tactic
set_option Elab.async false

/-- An endless loop that looks at the cancel token, as `grind` does; it gives up on its own
after 20 s, so that a cap that does not fire cannot hang the run. -/
elab "spin" : tactic => do
  let t0 ← IO.monoMsNow
  repeat
    Core.checkInterrupted
    if (← IO.monoMsNow) - t0 > 20000 then throwError "spin: gave up"

/-- `first | tla_bounded 2000000 spin | trivial`: fails the file unless the cap, not `spin`'s
own give-up, ended the spin, and nothing after the step sees the cap's token set. -/
elab "wall_case" : tactic => do
  let t0 ← IO.monoMsNow
  evalTactic (← `(tactic| first | tla_bounded 2000000 spin | trivial))
  let secs := ((← IO.monoMsNow) - t0) / 1000
  unless 2 ≤ secs && secs < 10 do throwError "the cap did not end the spin: {secs} s"
  Core.checkInterrupted

set_option tla.wallSecs 2 in
theorem wall_case : True := by wall_case

/-- info: 'wall_case' does not depend on any axioms -/
#guard_msgs in
#print axioms wall_case

end Wall
