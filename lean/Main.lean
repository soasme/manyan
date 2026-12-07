import Ref.Trace

/-!
`ref` reads lines from its input and writes one line for each.

    EXPR           its value, as TLC prints values
    EXPR<TAB>VALUE `same` if EXPR equals VALUE, else `differs: ` and the value

or `undefined: ` (TLA⁺ does not say what EXPR is), `unknown: ` (the
reference cannot compute it) or `error: ` (it does not parse), with why.

`ref model M.tla M.cfg [UNIVERSE] [TRACE]` writes the verdict of a model,
UNIVERSE the set of states its behaviors take, as `U` or `[x : 0..2]`,
or `-` (or none) to enumerate them (`Ref/Gen.lean`):

    states N          the distinct reachable states
    init N            the initial ones
    depth N           the levels of the breadth-first search
    invariant I N     I is violated, first by a state at depth N
    deadlock N        a reachable state at depth N has no next state
    property P holds  or `violated`

TRACE, a behavior Manyan prints, is a line `invariant I`, `deadlock`,
`stuck` (no next state in the constraints, which TLC's simulator
reports as a deadlock),
`safety P` (a prefix that violates P) or `property P`, a line for each
state (a record of the variables), and for a property's lasso a line
`loop J`, the state (from 0) the last goes back to; `ref` adds
`trace valid N` or `trace invalid N`, N its states.

`ref trace M.tla M.cfg TRACE [UNIVERSE]` checks a behavior any checker
prints, as TLC prints it or in ITF (as Apalache, Quint and Manyan's
`-run-dir` write it), against what TLA⁺ means. With a universe, `ENABLED` ranges over it;
without, over the states an action enumerates:

    states N          the trace's states
    behavior          its states start a behavior of the specification
    not a behavior K  or not: state K (from 1) is not initial, or the step to it is not allowed
    invariant I K     I is violated, first by state K
    loop J            the last state goes back to state J (from 1)
    fair yes          the lasso satisfies the specification's fairness, or `no`
    property P holds  P holds of the lasso, or `violated`
-/
open Ref

partial def Ref.Val.show : Val → String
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

def answer (r : M String) : String :=
  match r with
  | .ok s => s
  | .error (.undef why) => s!"undefined: {why}"
  | .error (.unknown why) => s!"unknown: {why}"

def evalE (e : Expr) : M Val := (world .exec {}).ev .empty [] e

def line (s : String) : String :=
  match s.splitOn "\t" with
  | [e, v] =>
    match parse e, parse v with
    | .ok e, .ok v => answer do
      let a ← evalE e
      let b ← evalE v
      pure (if ← (world .exec {}).eq a b then "same" else s!"differs: {a.show}")
    | .error why, _ | _, .error why => s!"error: {why}"
  | _ => match parse s with
    | .ok e => answer (Val.show <$> evalE e)
    | .error why => s!"error: {why}"

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let s ← stdin.getLine
  if s.isEmpty then return
  stdout.putStrLn (line (s.dropEndWhile (· == '\n')).toString)
  stdout.flush
  loop stdin stdout

def report (v : Verdict) : String :=
  "\n".intercalate ([s!"states {v.states}", s!"init {v.init}", s!"depth {v.depth}"] ++
    v.invariants.map (fun (x, d) => s!"invariant {x} {d}") ++
    (v.deadlock.map (fun d => [s!"deadlock {d}"])).getD [] ++
    v.properties.map (fun (x, h) => s!"property {x} {if h then "holds" else "violated"}"))

/-- The behavior of a trace file, and what it shows violated. -/
def readTrace (md : Model) (vars : List String) (text : String) :
    M (String × List State × Option Nat × Option Expr) := do
  let lines := (text.splitOn "\n").filter (· != "")
  let some what := lines.head? | undef "an empty trace"
  let mut states := []
  let mut loopTo := none
  for l in lines.tail do
    if l.startsWith "loop " then loopTo := (l.drop 5).toString.toNat?
    else match parse l with
      | .ok e => states := states ++ [← asState vars (← md.c.ev .empty (modelValues md.c.w.defs e) e)]
      | .error why => undef s!"a state that does not parse: {why}"
  let prop := match what.splitOn " " with
    | ["property", p] | ["safety", p] => some (Expr.name p)
    | _ => none
  if what.startsWith "safety " then loopTo := some (states.length - 1)
  pure (what, states, loopTo, prop)

/-- Whether the last state of a safety trace violates what it shows. -/
def ends (md : Model) (what : String) (s : State) : M Bool :=
  match what.splitOn " " with
  | ["invariant", x] => do pure !(← holds md.c s none [] (.name x))
  | ["deadlock"] => match md.next with
    | some n => do pure !(← md.moves n s)
    | none => pure false
  | ["stuck"] => match md.next with   -- as TLC's simulator stops: no next state in the constraints
    | some n => do pure !(← md.moves n s (md.inModel (some s)))
    | none => pure false
  | _ => pure true

/-- The modules `m` uses that are files beside it, and theirs. -/
partial def uses (dir : System.FilePath) (m : Module) (seen : List Module := []) : IO (List Module) := do
  let mut seen := seen
  for x in m.extends_ ++ m.instances.map (·.module) do
    let path := dir / (x ++ ".tla")
    if seen.any (·.name == x) || !(← path.pathExists) then continue
    match parseModule (← IO.FS.readFile path) with
    | .ok n => seen ← uses dir n (n :: seen)
    | .error why => throw (IO.userError s!"{path}: {why}")
  pure seen

def model (args : List String) : IO UInt32 := do
  let (mPath, cPath, univ, trace) ← match args with
    | [m, c] => pure (m, c, "-", none)
    | [m, c, u] => pure (m, c, u, none)
    | [m, c, u, t] => pure (m, c, u, some t)
    | _ => throw (IO.userError "usage: ref model M.tla M.cfg [UNIVERSE] [TRACE]")
  let mText ← IO.FS.readFile mPath
  let cText ← IO.FS.readFile cPath
  let tText ← match trace with | some t => some <$> IO.FS.readFile t | none => pure none
  let m ← match parseModule mText with
    | .ok m => pure m
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← uses ((System.FilePath.mk mPath).parent.getD ".") m
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← if univ == "-" then pure none else some <$> parse univ
    pure <| answer do
      let m ← flatten mods m
      let md ← mkModel m cfg univ
      for a in m.assumes do
        if !(← md.c.ev .empty [] a >>= asBool) then return "assume FALSE"
      let mut text := report (← md.check)
      if let some t := tText then
        let (what, states, loopTo, prop) ← readTrace md m.vars t
        let ok ← md.validate states loopTo prop !(what.startsWith "safety ")
        let last ← match states.getLast? with
          | some s => ends md what s
          | none => pure false
        text := text ++ s!"\ntrace {if ok && last then "valid" else "invalid"} {states.length}"
      pure text
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

/-- The first state of `trace` (from 1) that is not initial, or not a
step from the one before, if any. -/
def firstWrong (md : Model) (trace : List State) : M (Option Nat) := do
  let some s0 := trace.head? | pure (some 1)
  if !(← md.init.allM (·.holdsInit md.c s0)) then return some 1
  for ((s, t), i) in (trace.zip trace.tail).zipIdx do
    if !(← md.step s t) then return some (i + 2)
  pure none

/-- What a trace is: a behavior or not, the invariants it violates, and,
for a lasso, whether it is fair and the properties it satisfies, each
line answered on its own. -/
def traceReport (md : Model) (trace : List State) (loopTo : Option Nat) : M (List String) := do
  let mut out := [s!"states {trace.length}"]
  if let some k ← firstWrong md trace then return out ++ [s!"not a behavior {k}"]
  out := out ++ ["behavior"]
  for (x, e) in md.invariants do
    let bad : M String := do
      match ← trace.zipIdx.findM? fun (s, _) => do pure !(← holds md.c s none [] e) with
      | some (_, k) => pure s!"invariant {x} {k + 1}"
      | none => pure ""
    out := out ++ [answer bad]
  let some j := loopTo | return out.filter (· != "")
  if h : ¬ j < trace.length then undef s!"loop {j}, past the trace's last state" else
  have h : j < trace.length := Classical.not_not.1 h
  if !(← md.step trace.getLast! trace[j]) then return out ++ [s!"not a behavior {j + 1}"]
  out := out ++ [s!"loop {j + 1}"]
  let on (f : Formula) (yes no : String) : M String := do
    pure (if ← holdsOnLasso md.atom trace j h f 0 then yes else no)
  if !md.fairness.isEmpty then
    out := out ++ [s!"fair {answer (on (md.fairness.foldl .and .tt) "yes" "no")}"]
  for (x, e) in md.properties do
    out := out ++ [s!"property {x} {answer do on (← toLtl md.c [] true e) "holds" "violated"}"]
  pure (out.filter (· != ""))

def checkTrace (args : List String) : IO UInt32 := do
  let (mPath, cPath, tPath, univ) ← match args with
    | [m, c, t] => pure (m, c, t, none)
    | [m, c, t, u] => pure (m, c, t, some u)
    | _ => throw (IO.userError "usage: ref trace M.tla M.cfg TRACE [UNIVERSE]")
  let cText ← IO.FS.readFile cPath
  let tText ← IO.FS.readFile tPath
  let m ← match parseModule (← IO.FS.readFile mPath) with
    | .ok m => pure m
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← uses ((System.FilePath.mk mPath).parent.getD ".") m
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← univ.mapM parse
    pure <| answer do
      let m ← flatten mods m
      let md ← mkModel m cfg univ
      let (trace, loopTo) ← readTraceText md m.vars tText
      pure ("\n".intercalate (← traceReport md trace loopTo))
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "model" :: rest => model rest
  | "trace" :: rest => checkTrace rest
  | _ => loop (← IO.getStdin) (← IO.getStdout); pure 0
