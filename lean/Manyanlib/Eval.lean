import Manyanlib.Syntax
import Manyanlib.Ref.Check

/-!
# What an expression means

`manyan-sem` gives an expression a value, or says why it does not:
`undefined`, TLA⁺ leaves the value open (`<<>>[1]`), so every value is
right; `unknown`, the reference cannot compute it (`\A x \in Nat : x >= 0`).
Where it gives a value of an expression of the fragment it proves, the
value is TLA⁺'s in every model of TLAPS's axioms (`Manyanlib.eval_sound`).
-/

namespace Manyanlib

/-- An answer: a value, or why there is none. -/
inductive Outcome (α : Type) where
  | value (a : α)
  | undefined (why : String)
  | unknown (why : String)
  deriving Repr, BEq

/-- The reference's own answers (`Manyanlib.Ref.M`) as an `Outcome`. -/
def Outcome.ofM {α : Type} : Manyanlib.Ref.M α → Outcome α
  | .ok a => .value a
  | .error (.undef why) | .error (.undefBool why) => .undefined why
  | .error (.unknown why) => .unknown why

/-- The value of a constant expression. -/
def eval (e : Expr) : Outcome Val := .ofM ((Manyanlib.Ref.world .exec {}).ev .empty [] e)

/-- Whether two values are equal, as TLA⁺'s `=`. -/
def equal (a b : Val) : Outcome Bool := .ofM ((Manyanlib.Ref.world .exec {}).eq a b)

/-- The value of a constant expression written as text. -/
def evalString (s : String) : Except String (Outcome Val) := eval <$> parseExpr s

end Manyanlib
