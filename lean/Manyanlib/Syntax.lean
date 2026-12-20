import Manyanlib.Ref.Parse
import Manyanlib.Ref.Print
import Manyanlib.Ref.Sem

/-!
# TLA⁺ as text

Expressions, modules and configurations as `manyan-sem` reads them, and
values as TLC prints them. `Manyanlib.Expr`, `Module`, `Config` and `Val`
are the reference's own types (`Manyanlib.Ref.*`), named here so that code using
the library depends on these names only.
-/

namespace Manyanlib

export Manyanlib.Ref (Expr Module Instance Config Val)

/-- An expression, as SANY reads one. -/
def parseExpr (s : String) : Except String Expr := Manyanlib.Ref.parse s

/-- The modules of a file, the first its main module, then those it has
inside it and after it. -/
def parseModules (s : String) : Except String (List Module) := Manyanlib.Ref.parseModules s

/-- A TLC configuration file. -/
def parseConfig (s : String) : Except String Config := Manyanlib.Ref.parseConfig s

end Manyanlib

/-- A value as TLC prints it. -/
partial def Manyanlib.Ref.Val.show : Manyanlib.Ref.Val → String
  | .bool b => if b then "TRUE" else "FALSE"
  | .int n => toString n
  | .str s => s!"\"{s}\""
  | .model m => m
  | .set l => "{" ++ ", ".intercalate (l.map Val.show) ++ "}"
  | v@(.fcn g) => match v.seq? with
    | some l => "<<" ++ ", ".intercalate (l.map Val.show) ++ ">>"
    | none =>
      if g.all (fun (k, _) => match k with | .str _ => true | _ => false) then
        "[" ++ ", ".intercalate (g.map fun (k, v) => match k with
          | .str f => s!"{f} |-> {v.show}" | _ => "") ++ "]"
      else "(" ++ " @@ ".intercalate (g.map fun (k, v) => s!"{k.show} :> {v.show}") ++ ")"
  | .lazy s => match s with
    | .nat => "Nat" | .int => "Int" | .string => "STRING"
    | _ => "<a set or function not enumerated>"
