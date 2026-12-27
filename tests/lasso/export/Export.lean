import Manyanlib.Check
import Manyanlib.Load

/-!
`export M.tla M.cfg` writes, for each of the configuration's properties, what
Lasso is to decide of it (`../check/Check.lean`): `manyan-sem`'s state graph,
the specification's fairness and the property's negation as formulas over
atoms, and each atom's value on each step. Nothing here searches the graph but
`manyan-sem`'s own verdict, written beside it to compare.
-/

open Manyanlib Manyanlib.Ref

/-- `f` in prefix, its atoms numbered from `atoms.size` in the order written. -/
def write : Formula → Array (Expr × Env) → String × Array (Expr × Env)
  | .atom a pos, atoms => ((if pos then "a " else "n ") ++ toString atoms.size, atoms.push a)
  | .tt, atoms => ("T", atoms)
  | .ff, atoms => ("F", atoms)
  | .and f g, atoms => two "&" (write f atoms) g
  | .or f g, atoms => two "|" (write f atoms) g
  | .always f, atoms => let (s, atoms) := write f atoms; ("G " ++ s, atoms)
  | .eventually f, atoms => let (s, atoms) := write f atoms; ("E " ++ s, atoms)
where two (op : String) (a : String × Array (Expr × Env)) (g : Formula) : String × Array (Expr × Env) :=
  let (s, atoms) := write g a.2; (s!"{op} {a.1} {s}", atoms)

def said : Outcome Bool → String
  | .value b => toString b
  | .undefined why | .unknown why => "unknown " ++ why.replace "\n" " "

def property (md : Model) (g : Graph) (edges : Array (Nat × Nat)) (found : List (Option State × State × Nat))
    (e : Expr) : Outcome (List String) := .ofM do
  let neg ← toLtl md.c [] false e
  let (fair, atoms) := md.fairness.foldl (init := ([], #[])) fun (out, atoms) f =>
    let (s, atoms) := write f atoms; (out ++ [s!"fair {s}"], atoms)
  let (neg, atoms) := write neg atoms
  let mut rows := []
  for h : k in [0:atoms.size] do
    let mut bits := ""
    for (s, t) in edges do
      bits := bits.push (if ← md.atom atoms[k] g.states[s]! g.states[t]! then '1' else '0')
    rows := s!"atom {k} {bits}" :: rows
  pure (fair ++ s!"neg {neg}" :: rows.reverse)

def lines (mods : List Module) (m : Module) (cfg : Config) : Outcome (List String) := .ofM do
  let (m, cfg) ← checked mods m cfg
  let c := world .exec (← mkWorld m cfg)
  for a in m.assumes do
    if !(← c.ev .empty [] a >>= asBool) then unknown "an assumption is FALSE"
  let md ← mkModel m cfg none
  let (levels, initOutside) ← md.explore
  let g := graph levels
  let edges := (g.succ.mapIdx fun s ts => (ts.eraseDups.map (s, ·)).toArray).flatten
  let found := md.found levels initOutside
  let mut out := [s!"states {g.states.size}", "init " ++ " ".intercalate (g.init.map toString)] ++
    edges.toList.map fun (s, t) => s!"edge {s} {t}"
  for (name, e) in md.properties do
    let box := said (.ofM (boxViolates md.c found e))
    let tableau := said (.ofM (md.violatedIn g e))
    out := out ++ [s!"property {name}", s!"box {box}", s!"tableau {tableau}"] ++
      match property md g edges found e with
      | .value ls => ls ++ ["end"]
      | .undefined why | .unknown why => ["skip " ++ why.replace "\n" " ", "end"]
  pure out

def main (args : List String) : IO UInt32 := do
  let [mPath, cPath] := args | throw (IO.userError "usage: export M.tla M.cfg")
  let .ok (m :: own) := Manyanlib.Ref.parseModules (← IO.FS.readFile mPath)
    | IO.println "error: cannot parse the module"; return 1
  let .ok cfg := Manyanlib.Ref.parseConfig (← IO.FS.readFile cPath)
    | IO.println "error: cannot parse the configuration"; return 1
  let mods ← Manyanlib.modulesIn [(System.FilePath.mk mPath).parent.getD "."] m own
  match lines mods m cfg with
  | .value ls => ls.forM IO.println; pure 0
  | .undefined why | .unknown why => IO.println ("error: " ++ why.replace "\n" " "); pure 1
