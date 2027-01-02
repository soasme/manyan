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

/-- A call of an operator `f` that does not read some of its arguments, `Ig` each such operator with the positions of
those (from 0): `TRUE` in the place of each such argument that has a quantifier over all values, or names a
definition that has one. -/
def Expr.callNode (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) : Expr → Expr
  | e@(.op f args) =>
    match Ig.lookup f with
    | some I => .op f (args.mapIdx fun j a => if I.contains j && a.opens T then .bool true else a)
    | none => e
  | e => e

theorem Expr.callNode_op (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (o : _root_.String)
    (args : List Expr) : ∃ args', (Expr.op o args).callNode T Ig = .op o args' := by
  simp only [Expr.callNode]
  cases Ig.lookup o <;> exact ⟨_, rfl⟩

/-- The names `Expr.beta` reads by what they mean: no scope it is read in binds them. -/
def betaOps : List String := ["app", "Nat", "Int", "=", "#"]

/-- `[x \in Nat |-> b][n]` (`Int`: any `n`) as `LET x == n IN b`, and where a `LET` holds the function, inside it. -/
def Expr.applyAt (n : Int) : Expr → Option Expr
  | .bind .fcn x (.name s) b => if s == "Int" || (s == "Nat" && 0 ≤ n) then some (.letIn x [] (.int n) b) else none
  | .letIn y [] d g => if betaOps.contains y then none else (g.applyAt n).map (.letIn y [] d)
  | _ => none

/-- A function over `Nat` or `Int` applied to a numeral, as the `LET`s of its arguments. -/
def Expr.betaApp : Expr → Expr → Expr
  | f, .int n => (f.applyAt n).getD (.op "app" [f, .int n])
  | f, a => .op "app" [f, a]

/-- `e` with each function over `Nat` or `Int` applied to a numeral, through `=`, `#` and applications, written
as the `LET`s of its arguments: ref keeps such a function unevaluated, where a `LET` is a value. -/
def Expr.beta : Expr → Expr
  | .op "app" [f, a] => Expr.betaApp f.beta a.beta
  | .op "=" [a, b] => .op "=" [a.beta, b.beta]
  | .op "#" [a, b] => .op "#" [a.beta, b.beta]
  | e => e

end Manyanlib.Ref
