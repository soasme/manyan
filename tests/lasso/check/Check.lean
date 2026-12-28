import Lasso.ModelCheck

/-!
`check FILE` reads what `../export/Export.lean` writes and says of each
property whether Lasso finds a fair behavior that violates it:
`property NAME violated`, `holds` or `skip WHY`.
-/

open Lasso

/-- A formula in prefix, and the words after it. -/
partial def parse : List String → Option (Formula Nat × List String)
  | "a" :: k :: rest => k.toNat?.map fun k => (.atom k, rest)
  | "n" :: k :: rest => k.toNat?.map fun k => (.not (.atom k), rest)
  | "T" :: rest => some (.tt, rest)
  | "F" :: rest => some (.ff, rest)
  | "G" :: rest => (parse rest).map fun (f, rest) => (.always f, rest)
  | "E" :: rest => (parse rest).map fun (f, rest) => (.eventually f, rest)
  | op :: rest => do
    let (f, rest) ← parse rest
    let (g, rest) ← parse rest
    match op with
    | "&" => some (.and f g, rest)
    | "|" => some (.or f g, rest)
    | _ => none
  | [] => none

structure Prop' where
  name : String
  fair : List (Formula Nat) := []
  neg : Option (Formula Nat) := none
  atoms : Array (Array Bool) := #[]
  skip : Option String := none

/-- Whether some fair behavior of the graph satisfies `neg`. An atom the same
on every step from each state is the state's; another is the step's. -/
def violated (n : Nat) (init : List Nat) (edges : Array (Nat × Nat)) (p : Prop') (neg : Formula Nat) : Bool :=
  let out : Array (Array Nat) := Id.run do
    let mut out := Array.replicate n #[]
    for h : i in [0:edges.size] do
      out := out.modify edges[i].1 (·.push i)
    out
  let stateAtom : Array Bool := p.atoms.map fun bits =>
    out.all fun es => es.all fun i => bits[i]! == bits[es[0]!]!
  let step (s : Nat) : Array (LStep Nat Nat) × Std.HashSet Nat :=
    let es := out[s]!
    let letter (i : Nat) (state : Bool) := (List.range p.atoms.size).foldl (init := (∅ : Std.HashSet Nat)) fun l k =>
      if stateAtom[k]! == state && p.atoms[k]![i]! then l.insert k else l
    (es.map fun i => (letter i false, edges[i]!.2), if h : 0 < es.size then letter es[0] true else ∅)
  let fair := p.fair.foldl .and .tt
  match modelCheckFairRoutedOfStep (.implies fair (.not neg)) init step (fun k => !stateAtom[k]!) with
  | .empty _ => false
  | .nonEmpty .. => true

def main (args : List String) : IO UInt32 := do
  let [path] := args | throw (IO.userError "usage: check FILE")
  let mut n := 0
  let mut init : List Nat := []
  let mut edges : Array (Nat × Nat) := #[]
  let mut p : Prop' := { name := "" }
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let formula (words : List String) : IO (Formula Nat) := do
      let some (f, []) := parse words | throw (IO.userError s!"not a formula: {line}")
      pure f
    match line.splitOn " " with
    | ["states", k] => n := k.toNat!
    | "init" :: ks => init := (ks.filter (· ≠ "")).map (·.toNat!)
    | ["edge", s, t] => edges := edges.push (s.toNat!, t.toNat!)
    | "property" :: name => p := { name := " ".intercalate name }
    | "fair" :: words => p := { p with fair := p.fair ++ [← formula words] }
    | "neg" :: words => p := { p with neg := some (← formula words) }
    | ["atom", _, bits] => p := { p with atoms := p.atoms.push (bits.toList.map (· == '1')).toArray }
    | "skip" :: why => p := { p with skip := some (" ".intercalate why) }
    | ["end"] =>
      let answer := match p.skip, p.neg with
        | none, some neg =>
          -- a behavior goes on: without a step from every state Lasso would
          -- add one of no atom, which is not TLA⁺'s stuttering
          if (List.range n).all fun s => edges.contains (s, s) then
            if violated n init edges p neg then "violated" else "holds"
          else "skip a state with no stuttering step"
        | why, _ => "skip " ++ why.getD "no formula"
      IO.println s!"property {p.name} {answer}"
    | _ => pure ()
  pure 0
