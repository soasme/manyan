open Lean Elab Command in
/-- Adds a declaration to the kernel without the elaborator. -/
def forge (n : Name) (lps : List Name) (ty v : Expr) (thm := false) : CommandElabM Unit :=
  liftCoreM <| addDecl <| if thm then .thmDecl { name := n, levelParams := lps, type := ty, value := v }
    else .defnDecl { name := n, levelParams := lps, type := ty, value := v, hints := .abbrev, safety := .safe }

-- the elaborator
def plantA.{u} : Type u := Type u
def plantB : Type := Type
theorem plantC : Type 1 = Type 2 := rfl
inductive PlantD : Type where | mk : Type → PlantD

-- the kernel alone: `Sort 1 : Sort 1`, a level parameter that is not declared, and a theorem whose type is not a proposition
open Lean Elab Command in
run_cmd forge `plantE [] (mkSort (Level.succ Level.zero)) (mkSort (Level.succ Level.zero))
open Lean Elab Command in
run_cmd forge `plantF [] (mkSort (Level.param `u)) (mkSort (Level.succ (Level.param `u)))
open Lean Elab Command in
run_cmd forge `plant [`u] (mkSort (Level.param `u)) (mkSort (Level.param `u)) true
#assert_axioms plant
