import Manyanlib.Syntax
import Manyanlib.Ref.Check

/-!
# Finding a module's modules

The modules a module extends and instantiates, read from files as SANY
finds them: beside it, then in the library's directories, else SANY's
own standard modules.
-/

namespace Manyanlib
open Manyanlib.Ref

/-- The modules `m` uses that are files in `dirs`, the first that has
one, each with the modules inside it, and theirs: SANY's own modules only
from the first. One neither there, nor of SANY's own, nor of `own` (the
others of `m`'s file) is an error, as SANY has it. -/
partial def usesIn (dirs : List System.FilePath) (own : List String) (m : Module) (seen : List Module := []) :
    IO (List Module) := do
  let mut seen := seen
  for x in m.extends_ ++ m.instances.map (·.module) do
    if seen.any (·.name == x) then continue
    -- one nested in a module `m` extends (Specifying Systems 17.5.7)
    if let some n := seen.find? (fun n => n.name.endsWith ("/" ++ x) &&
        m.extends_.contains ((n.name.splitOn "/").headD "")) then
      seen := seen ++ [{ n with name := x }]
      continue
    -- a file beside, else one of SANY's own, else a file in the library
    let dirs := if libraryModules.contains x then dirs.take 1 else dirs
    let path ← dirs.findM? fun d => (d / (x ++ ".tla")).pathExists
    let path := (path.getD ".") / (x ++ ".tla")
    let text ← if ← path.pathExists then IO.FS.readFile path else match libraryText x with
      | some t => pure t
      | none => if libraryModules.contains x || own.contains x then continue else
        throw (IO.userError s!"cannot find the module {x}")
    match parseModules text with
    | .ok (n :: ns) =>
      let ns := ns.filter (·.name.startsWith (n.name ++ "/"))   -- not those after it
      seen ← (n :: ns).foldlM (fun seen n => usesIn dirs own n seen) (seen ++ n :: ns)
    | .ok [] => throw (IO.userError s!"{path}: no module")
    | .error why => throw (IO.userError s!"{path}: {why}")
  pure seen

/-- The modules `m` uses, `own` the others of its file, in SANY's order:
one inside a module where it is seen (`moduleP`), a file in the first of `dirs`
that has it (the module's own directory first, then the library), one of SANY's own, then one after `m` in its file. -/
def modulesIn (dirs : List System.FilePath) (m : Module) (own : List Module) : IO (List Module) := do
  let inner := own.filter (·.name.startsWith (m.name ++ "/"))
  let after := own.filter fun n => !inner.any (·.name == n.name)
  let files ← (m :: inner ++ after).foldlM (fun seen n => usesIn dirs (own.map (·.name)) n seen) inner
  pure (files ++ after.filter fun n =>
    !files.any (·.name == n.name) && !libraryModules.contains n.name)

/-- The module in the file at `path`, and the modules it uses: those in
its file, then files beside it, then in `library`, as `-DTLA-Library`. -/
def load (path : System.FilePath) (library : List System.FilePath := []) : IO (Module × List Module) := do
  match parseModules (← IO.FS.readFile path) with
  | .ok (m :: own) => pure (m, ← modulesIn ((path.parent.getD ".") :: library) m own)
  | .ok [] => throw (IO.userError s!"{path}: no module")
  | .error why => throw (IO.userError s!"{path}: {why}")

end Manyanlib
