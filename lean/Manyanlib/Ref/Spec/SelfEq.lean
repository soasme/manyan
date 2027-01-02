import Manyanlib.Ref.Sem

namespace Manyanlib.Ref

/-- `e = e` is `TRUE` and `e # e` is `FALSE`, whatever `e` is: TLA⁺ has a value for each expression, the
unspecified ones included. Where `e` has a quantifier over all values, `CHOOSE x : TRUE` as such, `ref` leaves
the value open; the expression it is in is read without it (`Expr.onePoint`). -/
def Expr.selfNode : Expr → Expr
  | e@(.op "=" [a, b]) => if a.same b && mentions? "$any" a then .bool true else e
  | e@(.op "#" [a, b]) => if a.same b && mentions? "$any" a then .bool false else e
  | e => e

end Manyanlib.Ref
