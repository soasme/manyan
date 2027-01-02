import Manyanlib
import Lean.Util.CollectAxioms
open Lean

/-!
# Facts about declarations, read from the compiled library

`lean --run lean/tools/Facts.lean OUT NAME...` writes a JSON object to `OUT` with, of each
named declaration, its kind, module, line, the axioms it rests on, the modules of
Manyanlib its statement reaches through definitions (not through proofs), the `partial`
functions it reaches, and a hash of its statement. Of the whole library it gives the
number of theorems and the axioms any of them rests on. A name written `?NAME` gets only its
full name: whether it exists is all that is asked. `tests/ref_matrix.py` runs it.
Run with `LEAN_PATH` holding `.lake/build/lib/lean`.
-/

def modOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!).toString
  | none => ""

def mine (env : Environment) (n : Name) : Bool := (modOf env n).startsWith "Manyanlib"

/-- The declarations of Manyanlib a statement mentions, through the bodies of definitions. -/
partial def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if !mine env c then continue
      match env.find? c with
      | none => continue
      | some ci =>
        let mut cs := ci.type.getUsedConstants
        match ci with
        | .defnInfo d => cs := cs ++ d.value.getUsedConstants
        | .inductInfo d => cs := cs ++ d.ctors.toArray
        | .ctorInfo d => cs := cs.push d.induct
        | _ => pure ()
        todo := cs.toList ++ todo
  return seen

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .axiomInfo _ => "axiom"
  | _ => "other"

def resolve (env : Environment) (s : String) : Option Name :=
  let n := s.toName
  [n, `Manyanlib ++ n, `Manyanlib.Ref ++ n, `Manyanlib.Ref.Spec ++ n, `Manyanlib.Ref.Spec.Model ++ n].find? env.contains

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [System.FilePath.mk ".lake/build/lib/lean"]
  let env ← importModules #[{module := `Manyanlib}, {module := `Manyanlib.Ref.Audit}] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
  let axiomsOf (c : Name) : IO (Array Name) := (Core.CoreM.toIO (collectAxioms c) ctx { env }).map (·.1)
  let out := args.head!
  let mut decls : Array Json := #[]
  for s in args.tail! do
    let (s, light) := if s.startsWith "?" then (s.drop 1 |>.toString, true) else (s, false)
    match resolve env s with
    | none => decls := decls.push (Json.mkObj [("name", s), ("found", false)])
    | some n =>
      if light then
        decls := decls.push (Json.mkObj [("name", n.toString), ("found", true)])
      else
        let ci := env.find? n |>.get!
        let r := reach env n
        let mods := r.toList.foldl (fun (acc : Std.HashSet String) c => if mine env c then acc.insert (modOf env c) else acc) {}
        let opaques := r.toList.filter fun c => mine env c && (match env.find? c with | some (.opaqueInfo _) => true | _ => false)
        let line := match declRangeExt.find? env n with | some r => r.range.pos.line | none => 0
        let axs ← axiomsOf n
        decls := decls.push <| Json.mkObj [
          ("name", n.toString), ("found", true), ("kind", kindOf ci), ("module", modOf env n), ("line", line),
          ("axioms", toJson (axs.map toString)),
          ("statementModules", toJson (mods.toList.toArray.qsort (· < ·))),
          ("partialFunctions", toJson ((opaques.map toString).toArray.qsort (· < ·))),
          ("statementHash", toString ci.type.hash)]
  -- the whole library
  let mut thms : Nat := 0
  let mut consts : Nat := 0
  let mut axs : NameSet := {}
  for (c, ci) in env.constants.map₁.toList do
    if !mine env c then continue
    consts := consts + 1
    if let .thmInfo _ := ci then
      thms := thms + 1
      for a in ← axiomsOf c do axs := axs.insert a
  IO.FS.writeFile out <| (Json.mkObj [
    ("declarations", Json.arr decls),
    ("library", Json.mkObj [("constants", consts), ("theorems", thms),
      ("axioms", toJson (axs.toList.map toString |>.toArray.qsort (· < ·)))])]).pretty
