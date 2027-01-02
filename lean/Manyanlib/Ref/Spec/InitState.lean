import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.Induction

/-!
# What `Bridge.lean` asks of the initial atoms

The model's initial atoms read a step as they read its first state (`InitState`, `Bridge.lean`), where they
are state predicates: no operator of actions, in definitions that each mention none made after it.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- Whether the model's initial atoms are state predicates of a module whose definitions each mention none
made after it: no operator of actions, `stateOkR?`. -/
def initStateOk? (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Bool :=
  laterOk? defs && md.init.all fun f => match f with
    | .atom (e, _) _ => stateOkR? defs.reverse e
    | _ => true

end Manyanlib.Ref.Spec.Model
