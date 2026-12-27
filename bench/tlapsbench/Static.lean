import Manyanlib.Ref.Proof
import Manyanlib.Load
open Manyanlib.Ref
mutual
partial def cntP : Proof → List String
  | .steps ss => ss.flatMap cntS
  | _ => []
partial def cntS : ProofStep → List String
  | .claim _ _ pf => "claim" :: cntP pf
  | .qed _ pf => "qed" :: cntP pf
  | .assume _ _ _ pf => "assume" :: cntP pf
  | .suffices _ _ _ pf => "suffices" :: cntP pf
  | .case_ _ _ pf => "case" :: cntP pf
  | .pick _ _ _ pf => "pick" :: cntP pf
  | .take .. => ["take"]
  | .witness _ _ pf => "witness" :: cntP pf
  | .have_ _ _ pf => "have" :: cntP pf
  | .define .. => ["define"]
  | .use .. => ["use"] | .hide .. => ["hide"]
  | .other _ k => [s!"OTHER:{k}"]
end
def count (sub s : String) : Nat := (s.splitOn sub).length - 1
def main (args : List String) : IO Unit := do
  let list ← IO.FS.lines (System.FilePath.mk args[0]!)
  let root := args[1]!
  for p in list do
    let n := (p.drop root.length).toString
    let s ← IO.FS.readFile (System.FilePath.mk p)
    let kw := count "\nTHEOREM " s + count "\nLEMMA " s + count "\nCOROLLARY " s + count "\nPROPOSITION " s
    try
      let (m, mods) ← Manyanlib.load p (args.drop 2 |>.map System.FilePath.mk)
      match theoremsOf s with
      | .error e => IO.println s!"{n}\tTHMS-ERR\t{kw}\t{e}"
      | .ok ts =>
        let ks := ts.flatMap fun (t : Theorem) => cntP t.pf
        let others := ks.filter (·.startsWith "OTHER")
        let kinds := String.intercalate "," (ks.eraseDups.map fun k => s!"{k}={ks.count k}")
        -- the module's own theorems, as `goalsLean` names them
        let own := String.intercalate "," (ts.zipIdx.map fun (t, i) => t.name.getD s!"thm{i + 1}")
        match goalsLean mods m ts with
        | .ok out =>
          IO.println s!"{n}\tOK\t{kw}\t{ts.length}\t{ks.length}\t{others.length}\t{count "\ntheorem " out}\t{count "first | tla" out}\t{count "  sorry\n" out}\t{count "-- " out}\t{kinds}\t{own}"
        | .error e => IO.println s!"{n}\tGEN-ERR\t{kw}\t{ts.length}\t{ks.length}\t{others.length}\t{e}"
    catch e => IO.println s!"{n}\tLOAD-ERR\t{kw}\t{e}"
