import Manyanlib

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

/-- `tla_branches`: a goal for each branch of the step. -/
example (hs : P (s "x") ∧ P (s "y")) (h : t "x" = s "x" ∨ t "x" = s "y") : P (t "x") := by
  tla_branches
  all_goals simp_all

example (hs : P (s "x")) (h : t "x" = s "x") : P (t "x") := by
  fail_if_success tla_branches
  simp_all

end Frame
