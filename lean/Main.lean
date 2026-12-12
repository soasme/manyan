import Ref.Trace
import Ref.Validate
import Ref.Print
import Ref.Spec.Decide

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

`ref print [M.tla ...]` writes each expression back as TLA⁺
(`Ref/Print.lean`) and checks that it reads back as itself: of each line
of its input, the writing or `error: ` and why; of each definition and
assumption of the modules given, each that does not, and `read back N,
K files not read`, N those with a writing, K files `ref` does not read.

`ref validate M.tla M.cfg TRACE` checks a trace in ITF whose states
name some of the variables, as `-validateTrace` does: `states N`, then
`behavior` if some behavior's states are as its states have them, each
after the first a step of the next-state relation (`Ref/Validate.lean`),
or `not a behavior K` if some behavior has its first K − 1 states and
none its first K. `ref next M.tla M.cfg TRACE` prints, in ITF, a line
each, the states that follow the trace one step further, or the initial
states, of a trace of no states (`Model.reachedNext_iff`).

`ref trace M.tla M.cfg TRACE [UNIVERSE]` checks a behavior any checker
prints, as TLC prints it or in ITF (as Apalache, Quint and Manyan's
`-run-dir` write it), against what TLA⁺ means. With a universe, `ENABLED` ranges over it;
without, over the states an action enumerates:

    states N          the trace's states
    behavior          its states start a behavior of the specification
    not a behavior K  or not: state K (from 1) is not initial, or the step to it is not allowed
    invariant I K     I is violated, first by state K
    loop J            the last state goes back to state J (from 1)
    not a lasso J     or there is no state J, or the step back to it is not allowed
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
  | .error (.undef why) | .error (.undefBool why) => s!"undefined: {why}"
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
    v.properties.map fun (x, h) => s!"property {x} {match h with
      | .ok true => "holds" | .ok false => "violated"
      | .error (.undef why) | .error (.undefBool why) => s!"undefined: {why}"
      | .error (.unknown why) => s!"unknown: {why}"}")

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
      | .error why => unknown s!"a state the reference cannot read: {why}"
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

/-- The modules `m` uses that are files beside it, each with the modules
inside it, and theirs. -/
partial def uses (dir : System.FilePath) (m : Module) (seen : List Module := []) : IO (List Module) := do
  let mut seen := seen
  for x in m.extends_ ++ m.instances.map (·.module) do
    let path := dir / (x ++ ".tla")
    if seen.any (·.name == x) then continue
    -- the file beside, else a standard module ref reads as TLA⁺
    let text ← if ← path.pathExists then IO.FS.readFile path else match libraryText x with
      | some t => pure t
      | none => continue
    match parseModules text with
    | .ok (n :: ns) =>
      let ns := ns.filter (·.name.startsWith (n.name ++ "/"))   -- not those after it
      seen ← (n :: ns).foldlM (fun seen n => uses dir n seen) (seen ++ n :: ns)
    | .ok [] => throw (IO.userError s!"{path}: no module")
    | .error why => throw (IO.userError s!"{path}: {why}")
  pure seen

/-- The modules `m` uses, `own` the others of its file, in SANY's order:
one inside a module where it is seen (`moduleP`), a file in `dir`, one
of SANY's own, then one after `m` in its file. -/
def modules (dir : System.FilePath) (m : Module) (own : List Module) : IO (List Module) := do
  let inner := own.filter (·.name.startsWith (m.name ++ "/"))
  let after := own.filter fun n => !inner.any (·.name == n.name)
  let files ← (m :: inner ++ after).foldlM (fun seen n => uses dir n seen) inner
  pure (files ++ after.filter fun n =>
    !files.any (·.name == n.name) && !libraryModules.contains n.name)

def model (args : List String) : IO UInt32 := do
  let (mPath, cPath, univ, trace) ← match args with
    | [m, c] => pure (m, c, "-", none)
    | [m, c, u] => pure (m, c, u, none)
    | [m, c, u, t] => pure (m, c, u, some t)
    | _ => throw (IO.userError "usage: ref model M.tla M.cfg [UNIVERSE] [TRACE]")
  let mText ← IO.FS.readFile mPath
  let cText ← IO.FS.readFile cPath
  let tText ← match trace with | some t => some <$> IO.FS.readFile t | none => pure none
  let (m, own) ← match parseModules mText with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← modules ((System.FilePath.mk mPath).parent.getD ".") m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← if univ == "-" then pure none else some <$> parse univ
    pure <| answer do
      let m ← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++ cfg.modConsts.map (fun (n, x, _) => (n, x)))
      -- The assumptions first, as TLC; with no behavior named, they are all there is to check.
      let c := world .exec (← mkWorld m cfg)
      for a in m.assumes do
        if !(← c.ev .empty [] a >>= asBool) then return "assume FALSE"
      if cfg.spec.isNone && cfg.init.isNone && cfg.next.isNone then return "assumptions hold"
      let md ← mkModel m cfg univ
      -- With no universe the levels may never end: deepen the search, and
      -- where its levels show an error, report the errors of those levels.
      if md.univ.isNone && tText.isNone then
        for fuel in [16, 256, 4096, 65536] do
          let (levels, cut, outside) ← md.exploreTo fuel
          if !cut then break
          let (invariants, deadlock) ← md.errors levels outside
          if ((invariants.map (·.2) ++ deadlock.toList).min?).any (· ≤ levels.length) then
            return "\n".intercalate (s!"cut {levels.length}" :: invariants.map (fun (x, d) => s!"invariant {x} {d}") ++
              (deadlock.map (fun d => [s!"deadlock {d}"])).getD [])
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

/-- Which verdicts of `ref model` (with no universe) are theorems
(`Spec.Model.proofReport`), one line each. -/
def proof (args : List String) : IO UInt32 := do
  let (mPath, cPath) ← match args with
    | [m, c] => pure (m, c)
    | _ => throw (IO.userError "usage: ref proof M.tla M.cfg")
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← modules ((System.FilePath.mk mPath).parent.getD ".") m own
  match parseConfig (← IO.FS.readFile cPath) with
  | .error why => IO.println s!"error: {why}"
  | .ok cfg => IO.println <| answer do
    let m ← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++ cfg.modConsts.map (fun (n, x, _) => (n, x)))
    let (m, cfg) := Spec.Model.overrides m cfg
    pure ("\n".intercalate (Spec.Model.proofReport m cfg (← mkWorld m cfg) (← mkModel m cfg none)))
  pure 0

/-- `r`, its error saying it came from state `k` (from 1). -/
def atState (k : Nat) (r : M α) : M α :=
  match r with
  | .error (.undef why) => undef s!"{why}, at state {k}"
  | .error (.undefBool why) => .error (.undefBool s!"{why}, at state {k}")
  | .error (.unknown why) => unknown s!"{why}, at state {k}"
  | ok => ok

/-- The first `k` (from 1) of `n` that `bad` holds of, if any. Where
TLA⁺ leaves it open at one, a later one it holds of shows it holds of
some, but not which is first: `unknown`, not `undef`. -/
def firstBad (n : Nat) (bad : Nat → M Bool) : M (Option Nat) := go 1 none (n + 1)
where
  go (k : Nat) (opened : Option Err) : Nat → M (Option Nat)
    | 0 => pure none
    | fuel + 1 => if k > n then (match opened with | some e => .error e | none => pure none) else
      match atState k (bad k) with
      | .ok true => match opened with
        | none => pure (some k)
        | some (.undef why) | some (.undefBool why) | some (.unknown why) =>
          unknown s!"which is first, as TLA⁺ leaves one before {k} open: {why}"
      | .ok false => go (k + 1) opened fuel
      | .error (.unknown why) => unknown why
      | .error e => go (k + 1) (opened <|> some e) fuel

/-- The first state (from 1) that is not initial, or the step to it not
allowed, if any. -/
def firstWrong (md : Model) (trace : List State) : M (Option Nat) := do
  let some s0 := trace.head? | pure (some 1)
  let steps := (trace.zip trace.tail).toArray
  firstBad trace.length fun k => if k == 1 then (! ·) <$> md.init.allM (·.holdsInit md.c s0)
    else match steps[k - 2]? with
      | some (s, t) => (! ·) <$> md.step s t
      | none => pure false

/-- What a trace is: a behavior or not, the invariants it violates, and,
for a lasso, whether it is fair and the properties it satisfies, each
line answered on its own. -/
def traceReport (md : Model) (trace : List State) (loopTo : Option Nat) : List String := Id.run do
  let mut out := [s!"states {trace.length}"]
  match firstWrong md trace with
  | .ok (some k) => return out ++ [s!"not a behavior {k}"]
  | .ok none => out := out ++ ["behavior"]
  | r => return out ++ [s!"behavior {answer (r.map fun _ => "")}"]
  for (x, e) in md.invariants do
    let states := trace.toArray
    let bad := firstBad trace.length fun k => match states[k - 1]? with
      | some s => (! ·) <$> holds md.c s none [] e
      | none => pure false
    match bad with
    | .ok none => pure ()
    | .ok (some k) => out := out ++ [s!"invariant {x} {k}"]
    | r => out := out ++ [s!"invariant {x} {answer (r.map fun _ => "")}"]
  let some j := loopTo | return out
  if h : ¬ j < trace.length then return out ++ [s!"not a lasso {j + 1}"] else
  have h : j < trace.length := Classical.not_not.1 h
  match md.step trace.getLast! trace[j] with
  | .ok false => return out ++ [s!"not a lasso {j + 1}"]
  | .ok true => out := out ++ [s!"loop {j + 1}"]
  | r => return out ++ [s!"loop {answer (r.map fun _ => "")}"]
  let on (f : Formula) (yes no : String) : M String := do
    pure (if ← holdsOnLasso md.atom trace j h f 0 then yes else no)
  if !md.fairness.isEmpty then
    out := out ++ [s!"fair {answer (on (md.fairness.foldl .and .tt) "yes" "no")}"]
  for (x, e) in md.properties do
    out := out ++ [s!"property {x} {answer do on (← toLtl md.c [] true e) "holds" "violated"}"]
  pure out

/-- Whether TLC prints the states of `trace` under the ALIAS `a`: it
prints a state as it is where `a` is not defined or its value on the
step to the next state (the last state's to itself) is not a record,
and else the record, which is the state where it gives each variable
as it is. -/
def aliasShowsStates (md : Model) (vars : List String) (a : String) (trace : List State) : M Bool :=
  match md.c.lookup [] a with
  | none => pure true
  | some (.expr (.record fs) _) | some (.op [] (.record fs) _) =>
    pure (vars.all fun v => fs.any fun (f, e) => f == v && e.same (.name v))
  | some _ => (trace.zip (trace.tail ++ trace.getLast?.toList)).allM fun (s, t) => do
    match md.c.ev (.mk s (some t) false) [] (.name a) with
    | .ok (.fcn g) => pure !(g.all fun | (.str _, _) => true | _ => false)
    | .ok _ => pure true
    | .error _ => pure false

def checkTrace (args : List String) : IO UInt32 := do
  let (mPath, cPath, tPath, univ) ← match args with
    | [m, c, t] => pure (m, c, t, none)
    | [m, c, t, u] => pure (m, c, t, some u)
    | _ => throw (IO.userError "usage: ref trace M.tla M.cfg TRACE [UNIVERSE]")
  let cText ← IO.FS.readFile cPath
  let tText ← IO.FS.readFile tPath
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← modules ((System.FilePath.mk mPath).parent.getD ".") m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← univ.mapM parse
    pure <| answer do
      let m ← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++ cfg.modConsts.map (fun (n, x, _) => (n, x)))
      let md ← mkModel m cfg univ
      let (trace, loopTo) ← match readTraceText md m.vars tText with
        | .error (.undef why) =>
          match cfg.alias, cfg.other.contains "VIEW" with
          | some a, _ => unknown s!"a trace TLC prints under ALIAS {a}, its values in place of states ({why})"
          | none, true => unknown s!"a trace TLC prints under VIEW, the view's values in place of states ({why})"
          | none, false => undef why
        | r => r
      if let some a := cfg.alias then
        if !(← aliasShowsStates md m.vars a trace) then
          unknown s!"a trace TLC prints under ALIAS {a}, which does not give each variable as it is"
      pure ("\n".intercalate (traceReport md trace loopTo))
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

def printBack : List String → IO UInt32
  | [] => do
    let stdin ← IO.getStdin
    let mut bad := 0
    repeat
      let s ← stdin.getLine
      if s.isEmpty then break
      match parse (s.dropEndWhile (· == '\n')).toString with
      | .error why => IO.println s!"error: {why}"
      | .ok e =>
        match readsBack e, print e with
        | some (.error why), _ => bad := bad + 1; IO.println s!"error: {why}"; IO.eprintln why
        | _, some w => IO.println w
        | _, none => IO.println "error: an expression with a name the parser makes for itself"
    pure (if bad == 0 then 0 else 1)
  | files => do
    let mut n := 0
    let mut bad := 0
    let mut unread := 0
    for f in files do
      match parseModules (← IO.FS.readFile f) with
      | .error _ => unread := unread + 1
      | .ok ms =>
        for m in ms do
          for (x, e) in m.defs.map (fun (x, _, e) => (x, e)) ++ m.assumes.map ("ASSUME", ·) do
            match readsBack e with
            | none => pure ()
            | some (.ok ()) => n := n + 1
            | some (.error why) => IO.println s!"{f}: {m.name}!{x}: {why}"; bad := bad + 1
    IO.println s!"read back {n}, {unread} files not read"
    pure (if bad == 0 then 0 else 1)

/-- A value in ITF: a sequence an array, a record an object. -/
partial def Ref.Val.itf : Val → Lean.Json
  | .bool b => .bool b
  | .int n => Lean.Json.mkObj [("#bigint", .str (toString n))]
  | .str s => .str s
  | .model m => .str m
  | .set l => Lean.Json.mkObj [("#set", .arr (l.map Val.itf).toArray)]
  | v@(.fcn g) => match v.seq? with
    | some l => .arr (l.map Val.itf).toArray
    | none =>
      if g.all (fun (k, _) => k matches .str _) then
        Lean.Json.mkObj (g.map fun (k, x) => (match k with | .str f => f | _ => "", x.itf))
      else Lean.Json.mkObj [("#map", .arr (g.map fun (k, x) => Lean.Json.arr #[k.itf, x.itf]).toArray)]
  | _ => .null

/-- `ref validate` and `ref next`: `f` of the model of M.tla and M.cfg, its
variables, and the ITF trace TRACE's states. -/
def onTrace (cmd : String) (args : List String) (f : Model → List Event → M String) : IO UInt32 := do
  let (mPath, cPath, tPath) ← match args with
    | [m, c, t] => pure (m, c, t)
    | _ => throw (IO.userError s!"usage: ref {cmd} M.tla M.cfg TRACE")
  let cText ← IO.FS.readFile cPath
  let tText ← IO.FS.readFile tPath
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← modules ((System.FilePath.mk mPath).parent.getD ".") m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    pure <| answer do
      let m ← flatten mods m (cfg.modSubsts.map (fun (n, x, _) => (n, x)) ++ cfg.modConsts.map (fun (n, x, _) => (n, x)))
      let md ← mkModel m cfg none
      f md (← readEvents md m.vars tText)
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

/-- `ref validate`: how many of a trace's states some behavior has. -/
def validateTrace (args : List String) : IO UInt32 :=
  onTrace "validate" args fun md trace => do
    let k ← md.followed trace
    pure s!"states {trace.length}\n{if k == trace.length then "behavior" else s!"not a behavior {k + 1}"}"

/-- `ref next`: the states that follow a trace one step further, in ITF. -/
def nextStates (args : List String) : IO UInt32 :=
  onTrace "next" args fun md trace => do
    let ts ← md.reachedNext trace
    pure ("\n".intercalate (ts.map fun t => (Lean.Json.mkObj (t.map fun (x, v) => (x, v.itf))).compress))

def main (args : List String) : IO UInt32 := do
  match args with
  | "model" :: rest => model rest
  | "proof" :: rest => proof rest
  | "trace" :: rest => checkTrace rest
  | "validate" :: rest => validateTrace rest
  | "next" :: rest => nextStates rest
  | "print" :: rest => printBack rest
  | _ => loop (← IO.getStdin) (← IO.getStdout); pure 0
