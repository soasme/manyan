import Manyanlib.Ref.Spec.FlatCheck

namespace Manyanlib.Ref

/-- Whether `e` has a quantifier over all values, or names one of the definitions `T` that do: a value `ref`
leaves open, as `CHOOSE x : TRUE`. -/
def Expr.opens (T : List String) (e : Expr) : Bool := mentions? "$any" e || T.any (mentions? · e)

/-- The expression `TRUE`. -/
def Expr.isTrue : Expr → Bool
  | .bool true => true
  | _ => false

/-- The expression `FALSE`. -/
def Expr.isFalse : Expr → Bool
  | .bool false => true
  | _ => false

/-- `den` reads an operator's argument by its shape where it is a name or
a `LAMBDA`. -/
def Expr.argLike : Expr → Bool
  | .name _ | .lambda .. => false
  | _ => true

/-- What TLA⁺ fixes of an operator whatever an open operand is: `e = e` is `TRUE` and `e # e` is `FALSE`,
`e \/ TRUE` and `TRUE \/ e` are `TRUE`, `e /\ FALSE` and `FALSE /\ e` are `FALSE`, `e => TRUE` and `FALSE => e`
are `TRUE`, as `IF` makes them; `IF FALSE THEN e ELSE b` is `b` and `IF TRUE THEN a ELSE e` is `a`, the branch not
taken being no part of the value. `ref` answers so, and `Expr.onePoint` writes each so. -/
def Expr.openNode (T : List String) : Expr → Expr
  | e@(.op "=" [a, b]) => if a.same b && a.opens T then .bool true else e
  | e@(.op "#" [a, b]) => if a.same b && a.opens T then .bool false else e
  | e@(.op "\\/" [a, b]) =>
    if (a.isTrue && b.opens T) || (b.isTrue && a.opens T) then .bool true else e
  | e@(.op "/\\" [a, b]) =>
    if (a.isFalse && b.opens T) || (b.isFalse && a.opens T) then .bool false else e
  | e@(.op "=>" [a, b]) =>
    if (a.isFalse && b.opens T) || (b.isTrue && a.opens T) then .bool true else e
  | e@(.op "IF" [c, a, b]) =>
    if c.isFalse && a.opens T && b.argLike then b else if c.isTrue && b.opens T && a.argLike then a else e
  | e => e

/-- `LET x == d IN e` of a definition that is open and not used is `e`, where `e` is not an operator's argument
`den` reads another way. -/
def Expr.unusedLet (T : List String) : Expr → Expr
  | e@(.letIn x _ d body) =>
    if d.opens T && body.argLike && !(Spec.Model.allNames body).contains x then body else e
  | e => e

/-- A bounded quantifier over `{}`: `\A x \in {} : e` is `TRUE` and `\E x \in {} : e` is `FALSE`, whatever
`e` is, so where it is open. -/
def Expr.emptyBound (T : List String) : Expr → Expr
  | e@(.bind .all _ (.op "{}" []) body) => if body.opens T then .bool true else e
  | e@(.bind .ex _ (.op "{}" []) body) => if body.opens T then .bool false else e
  | e => e

end Manyanlib.Ref
