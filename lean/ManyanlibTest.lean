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
