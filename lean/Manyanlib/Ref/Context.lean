import Manyanlib.Ref.Syntax

/-!
# The context of a step of a proof

What an `ASSUME`, a `SUFFICES ASSUME` or a `CASE` assumes, for the steps
of its proof: `closeE` makes a claim of it.
-/
namespace Manyanlib.Ref

/-- What a step of a proof assumes, of its `ASSUME`s, `SUFFICES` and `CASE`s:
`NEW x \in s` (`s` being `$any` of `NEW x`), or a fact. -/
inductive Hyp where
  | new (x : String) (s : Expr)
  | fact (e : Expr)
  deriving Repr, Inhabited

/-- `e` of the context `hs`: `\A x \in s : a => ... => e`. -/
def closeE : List Hyp → Expr → Expr
  | [], e => e
  | .new x s :: hs, e => .bind .all x s (closeE hs e)
  | .fact a :: hs, e => .op "=>" [a, closeE hs e]

end Manyanlib.Ref
