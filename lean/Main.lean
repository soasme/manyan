import Manyanlib.Ref.Trace
import Manyanlib.Ref.Validate
import Manyanlib.Ref.Print
import Manyanlib.Ref.Spec.Written
import Manyanlib.Ref.Spec.Undefined
import Manyanlib.Check
import Manyanlib.Load
import Manyanlib.Ref.Proof
import Manyanlib.Ref.Spec.SetValue
import Manyanlib.Ref.Spec.OnePointValue

/-!
`manyan-sem` reads lines from its input and writes one line for each.

    EXPR           its value, as TLC prints values
    EXPR<TAB>VALUE `same` if EXPR equals VALUE, else `differs: ` and the value

or `undefined: ` (TLA⁺ does not say what EXPR is), `unknown: ` (the
reference cannot compute it) or `error: ` (it does not parse), with why.

`manyan-sem model M.tla M.cfg [UNIVERSE] [TRACE]` writes the verdict of a model,
UNIVERSE the set of states its behaviors take, as `U` or `[x : 0..2]`,
or `-` (or none) to enumerate them (`Manyanlib/Ref/Gen.lean`):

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
`loop J`, the state (from 0) the last goes back to; `manyan-sem` adds
`trace valid N` or `trace invalid N`, N its states.

`manyan-sem print [M.tla ...]` writes each expression back as TLA⁺
(`Manyanlib/Ref/Print.lean`) and checks that it reads back as itself: of each line
of its input, the writing or `error: ` and why; of each definition and
assumption of the modules given, each that does not, and `read back N,
K files not read`, N those with a writing, K files `manyan-sem` does not read,
each named on stderr with why.

`manyan-sem validate M.tla M.cfg TRACE` checks a trace in ITF whose states
name some of the variables, as `-validateTrace` does: `states N`, then
`behavior` if some behavior's states are as its states have them, each
after the first a step of the next-state relation (`Manyanlib/Ref/Validate.lean`),
or `not a behavior K` if some behavior has its first K − 1 states and
none its first K. `manyan-sem next M.tla M.cfg TRACE` prints, in ITF, a line
each, the states that follow the trace one step further, or the initial
states, of a trace of no states (`Model.reachedNext_iff`).

`manyan-sem trace M.tla M.cfg TRACE [UNIVERSE]` checks a behavior any checker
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
open Manyanlib.Ref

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
      checkValue e
      checkValue v
      let a ← evalE e.rewriteForms
      let b ← evalE v.rewriteForms
      pure (if ← (world .exec {}).eq a b then "same" else s!"differs: {a.show}")
    | .error why, _ | _, .error why => s!"error: {why}"
  | _ => match parse s with
    | .ok e => answer (checkValue e *> Val.show <$> evalE e.rewriteForms)
    | .error why => s!"error: {why}"

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let s ← stdin.getLine
  if s.isEmpty then return
  stdout.putStrLn (line (s.dropEndWhile (· == '\n')).toString)
  stdout.flush
  loop stdin stdout

/-- `DOMAIN [x \in Nat |-> e]` (or `Int`, `STRING`): ref keeps the set unevaluated, so no value written out says
what it is, and it means `Nat` (`Spec.Model.model_domain_same`). -/
def domLazy (e : Expr) : String :=
  let open_ := "not proved: manyan-sem leaves it open"
  match e with
  | .op "DOMAIN" [.bind .fcn x (.name n) b] =>
    if hx : decide (x ∈ Spec.Model.reserved) = false ∧ (n == "Nat" || n == "Int" || n == "STRING") = true then
      match evalE e, evalE (.name n) with
      | .ok v, .ok v' =>
        if v.code == v'.code then
          Spec.Model.claim (Spec.Model.model_domain_same.{0} (θ := Spec.Model.letKinds e) (s := .name n) (b := b)
            (Spec.Model.letKinds_depth e) (by simpa using hx.1)) "proved"
        else "not proved: not of the fragment"
      | .error (.undef _), _ => "not proved: manyan-sem leaves it open"
      | _, _ => open_
    else "not proved: not of the fragment"
  | _ => "not proved: not of the fragment"

/-- Whether a theorem says `line`'s answer is right in every model of
TLAPS's axioms (`Spec.Model.model_value`, `model_same`): each `proved`
is made of the theorem, of the values `line` finds. -/
def proofLine (s : String) : String :=
  let core (θ : Spec.Model.Kinds) (e : Expr) := Spec.Model.core? θ [] [] e
  let open_ := "not proved: manyan-sem leaves it open"
  -- where `manyan-sem` says `undefined`: some two models of TLAPS's axioms differ (`Spec.apply_open`)
  let undef (e : Expr) := match e with
    | .op "app" [.op "<<>>" [], .int n] =>
      Spec.Model.claim (Spec.apply_open n) "proved open: two models of TLAPS's axioms give it different values"
    | _ => open_
  match s.splitOn "\t" with
  | [e, v] =>
    match parse e, parse v with
    | .ok e₁, .ok e₂ =>
      if let .error _ := checkValue e₁ *> checkValue e₂ then open_ else
      let θ := Spec.Model.letKinds (.op "=" [e₁.rewriteForms, e₂.rewriteForms])
      if h₁ : core θ e₁.rewriteForms then if h₂ : core θ e₂.rewriteForms then
        match ha : evalE e₁.rewriteForms, hb : evalE e₂.rewriteForms with
        | .ok a, .ok b =>
          match hr : (world .exec {}).eq a b with
          | .ok _ => Spec.Model.claim (Spec.Model.model_same_forms.{0} (θ := θ) (Spec.Model.letKinds_depth _) h₁ h₂ ha hb hr) "proved"
          | .error _ => open_
        | _, _ => open_
      else "not proved: not of the fragment" else "not proved: not of the fragment"
    | .error why, _ | _, .error why => s!"error: {why}"
  | _ =>
    match parse s with
    | .ok e =>
      if let .error _ := checkValue e then open_ else
      if hc : core (Spec.Model.letKinds e.rewriteForms) e.rewriteForms then
        match hv : evalE e.rewriteForms with
        | .ok _ => Spec.Model.claim (Spec.Model.model_value_forms.{0} (θ := Spec.Model.letKinds e.rewriteForms) (Spec.Model.letKinds_depth _) hc hv) "proved"
        | .error (.undef _) => undef e
        | .error _ => open_
      -- a set expression, or a tuple, record or function of set expressions, whose value ref writes out
      else if hs : Spec.Model.setE? (Spec.Model.letKinds e) [] [] e then
        match hv : evalE e with
        | .ok v =>
          if hg : Spec.Model.groundCanon? v then
            Spec.Model.claim (Spec.Model.model_setvalue.{0} (θ := Spec.Model.letKinds e) (Spec.Model.letKinds_depth e) hs hv hg) "proved"
          else domLazy e
        | .error (.undef _) => undef e
        | .error _ => open_
      else if hp : Spec.Model.partE? (Spec.Model.letKinds e) [] [] e then
        match hv : evalE e with
        | .ok v =>
          if hg : Spec.Model.groundCanon? v then
            Spec.Model.claim (Spec.Model.model_partvalue.{0} (θ := Spec.Model.letKinds e) (Spec.Model.letKinds_depth e) hp hv hg) "proved"
          else "not proved: not of the fragment"
        | .error (.undef _) => undef e
        | .error _ => open_
      else if hq : Spec.Model.setsE? (Spec.Model.letKinds e) [] [] e then
        match hv : evalE e with
        | .ok v =>
          if hg : Spec.Model.groundCanon? v then
            Spec.Model.claim (Spec.Model.model_setsvalue.{0} (θ := Spec.Model.letKinds e) (Spec.Model.letKinds_depth e) hq hv hg) "proved"
          else "not proved: not of the fragment"
        | .error (.undef _) => undef e
        | .error _ => open_
      -- functions kept unevaluated, applied (`Spec.Model.lazyE?`)
      else if hl : Spec.Model.lazyE? (Spec.Model.letKinds e) [] [] [] [] 0 e then
        match hv : evalE e with
        | .ok _ => Spec.Model.claim (Spec.Model.model_value_lazy.{0} (θ := Spec.Model.letKinds e) (Spec.Model.letKinds_depth e) hl hv) "proved"
        | .error (.undef _) => undef e
        | .error _ => open_
      else domLazy e
    | .error why => s!"error: {why}"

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

/-- The directories of `-DTLA-Library=d1:d2...`: searched in order after
the module's own, for a module not of SANY's own, as TLC finds
CommunityModules on its class path. -/
initialize library : IO.Ref (List System.FilePath) ← IO.mkRef []

def model (args : List String) : IO UInt32 := do
  let (mPath, cPath, univ, trace) ← match args with
    | [m, c] => pure (m, c, "-", none)
    | [m, c, u] => pure (m, c, u, none)
    | [m, c, u, t] => pure (m, c, u, some t)
    | _ => throw (IO.userError "usage: manyan-sem model M.tla M.cfg [UNIVERSE] [TRACE]")
  let mText ← IO.FS.readFile mPath
  let cText ← IO.FS.readFile cPath
  let tText ← match trace with | some t => some <$> IO.FS.readFile t | none => pure none
  let (m, own) ← match parseModules mText with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← Manyanlib.modulesIn (((System.FilePath.mk mPath).parent.getD ".") :: (← library.get)) m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← if univ == "-" then pure none else some <$> parse univ
    pure <| match tText with
    | none => match Manyanlib.check mods m cfg univ with
      | .value .assumeFalse => "assume FALSE"
      | .value .assumptionsHold => "assumptions hold"
      | .value (.verdict v) => report v
      -- With no universe the levels may never end: the search deepened,
      -- its answer the whole search's verdict (`Model.answer_whole`) or the
      -- errors of levels cut short (`Model.answer_cut`).
      | .value (.cut n invariants deadlock) =>
        "\n".intercalate (s!"cut {n}" :: invariants.map (fun (x, d) => s!"invariant {x} {d}") ++
          (deadlock.map (fun d => [s!"deadlock {d}"])).getD [])
      | .undefined why => s!"undefined: {why}"
      | .unknown why => s!"unknown: {why}"
    | some t => answer do
      let (m, cfg) ← Manyanlib.checked mods m cfg
      -- The assumptions first, as TLC; with no behavior named, they are all there is to check.
      let c := world .exec (← mkWorld m cfg)
      for a in m.assumes do
        if !(← c.ev .empty [] a >>= asBool) then return "assume FALSE"
      if cfg.spec.isNone && cfg.init.isNone && cfg.next.isNone then return "assumptions hold"
      let md ← mkModel m cfg univ
      let text := report (← md.check)
      let (what, states, loopTo, prop) ← readTrace md m.vars t
      let ok ← md.validate states loopTo prop !(what.startsWith "safety ")
      let last ← match states.getLast? with
        | some s => ends md what s
        | none => pure false
      pure (text ++ s!"\ntrace {if ok && last then "valid" else "invalid"} {states.length}")
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

/-- What a trace is: a behavior or not, the invariants it violates, and,
for a lasso, whether it is fair and the properties it satisfies, each
line answered on its own. -/
def traceReport (md : Model) (trace : List State) (loopTo : Option Nat) : List String := Id.run do
  let mut out := [s!"states {trace.length}"]
  match md.firstWrong trace with
  | .ok (some k) => return out ++ [s!"not a behavior {k}"]
  | .ok none => out := out ++ ["behavior"]
  | r => return out ++ [s!"behavior {answer (r.map fun _ => "")}"]
  for (x, e) in md.invariants do
    match md.firstViolation trace e with
    | .ok none => pure ()
    | .ok (some k) => out := out ++ [s!"invariant {x} {k}"]
    | r => out := out ++ [s!"invariant {x} {answer (r.map fun _ => "")}"]
  let some j := loopTo | return out
  if h : ¬ j < trace.length then return out ++ [s!"not a lasso {j + 1}"] else
  have h : j < trace.length := Classical.not_not.1 h
  match md.step (trace[trace.length - 1]'(by omega)) trace[j] with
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

/-- The states of a trace TLC (or another checker) prints, and the
state its loop goes back to, as `manyan-sem trace` reads them: under an `ALIAS`
or a `VIEW`, only where they are the states. -/
def traceOf (md : Model) (m : Module) (cfg : Config) (text : String) : M (List State × Option Nat) := do
  let (trace, loopTo) ← match readTraceText md m.vars text with
    | .error (.undef why) =>
      match cfg.alias, cfg.other.contains "VIEW" with
      | some a, _ => unknown s!"a trace TLC prints under ALIAS {a}, its values in place of states ({why})"
      | none, true => unknown s!"a trace TLC prints under VIEW, the view's values in place of states ({why})"
      | none, false => undef why
    | r => r
  if let some a := cfg.alias then
    if !(← aliasShowsStates md m.vars a trace) then
      unknown s!"a trace TLC prints under ALIAS {a}, which does not give each variable as it is"
  pure (trace, loopTo)

def checkTrace (args : List String) : IO UInt32 := do
  let (mPath, cPath, tPath, univ) ← match args with
    | [m, c, t] => pure (m, c, t, none)
    | [m, c, t, u] => pure (m, c, t, some u)
    | _ => throw (IO.userError "usage: manyan-sem trace M.tla M.cfg TRACE [UNIVERSE]")
  let cText ← IO.FS.readFile cPath
  let tText ← IO.FS.readFile tPath
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← Manyanlib.modulesIn (((System.FilePath.mk mPath).parent.getD ".") :: (← library.get)) m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    let univ ← univ.mapM parse
    pure <| answer do
      let (m, cfg) ← Manyanlib.checked mods m cfg
      let md ← mkModel m cfg univ
      let (trace, loopTo) ← traceOf md m cfg tText
      pure ("\n".intercalate (traceReport md trace loopTo))
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

/-- Which verdicts of `manyan-sem model` (with no universe) are theorems
(`Spec.Model.proofReport`, or of assumptions only `assumeReport`), or
with a trace, which lines of `manyan-sem trace` (`traceProofReport`), one line
each. -/
def proof (args : List String) : IO UInt32 := do
  let (cmd, args) := match args with
    | "-validate" :: rest => (some "validate", rest)
    | "-next" :: rest => (some "next", rest)
    | "-values" :: rest => (some "values", rest)
    | _ => (none, args)
  if cmd == some "values" then
    let stdin ← IO.getStdin
    repeat
      let s ← stdin.getLine
      if s.isEmpty then break
      IO.println (proofLine (s.dropEndWhile (· == '\n')).toString)
    return 0
  let (mPath, cPath, tPath) ← match args, cmd with
    | [m, c], none => pure (m, c, none)
    | [m, c, t], _ => pure (m, c, some t)
    | _, _ => throw (IO.userError "usage: manyan-sem proof [-validate | -next] M.tla M.cfg [TRACE], manyan-sem proof -values")
  let tText ← tPath.mapM IO.FS.readFile
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← Manyanlib.modulesIn (((System.FilePath.mk mPath).parent.getD ".") :: (← library.get)) m own
  match parseConfig (← IO.FS.readFile cPath) with
  | .error why => IO.println s!"error: {why}"
  | .ok cfg => IO.println <| match tText with
    | none => match Manyanlib.proofReport mods m cfg with
      | .value lines => "\n".intercalate lines
      | .undefined why => s!"undefined: {why}"
      | .unknown why => s!"unknown: {why}"
    | some t => answer do
    let (m₀, mods₀) := Manyanlib.Ref.asWritten mods m cfg
    let cfg₀ := cfg
    let (m, cfg) ← Manyanlib.checked mods m cfg
    -- the overrides `checked` wrote in place, `Nat <- NatOverride`
    let O := Manyanlib.writtenOverrides cfg₀ m cfg
    let Ns := cfg.allSubsts.map Prod.fst
    match hw : mkWorld m cfg with
    | .error e => throw e
    | .ok w =>
    "\n".intercalate <$> if cfg.spec.isNone && cfg.init.isNone && cfg.next.isNone then
      pure (Spec.Model.assumeReport mods₀ m₀ Ns O m cfg w hw) else do
    match hmd : mkModel m cfg none with
    | .error e => throw e
    | .ok md =>
    if let some cmd := cmd then
      pure (Spec.Model.onTraceProofReport mods₀ m₀ Ns O cmd m cfg w hw md hmd (← readEvents md m.vars t)) else
    let (trace, loopTo) ← traceOf md m cfg t
    pure (Spec.Model.traceProofReport mods₀ m₀ Ns O m cfg w hw md hmd trace loopTo)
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
      | .error why => unread := unread + 1; IO.eprintln s!"{f}: not read: {why}"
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
partial def Manyanlib.Ref.Val.itf : Val → Lean.Json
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

/-- `manyan-sem validate` and `manyan-sem next`: `f` of the model of M.tla and M.cfg, its
variables, and the ITF trace TRACE's states. -/
def onTrace (cmd : String) (args : List String) (f : Model → List Event → M String) : IO UInt32 := do
  let (mPath, cPath, tPath) ← match args with
    | [m, c, t] => pure (m, c, t)
    | _ => throw (IO.userError s!"usage: manyan-sem {cmd} M.tla M.cfg TRACE")
  let cText ← IO.FS.readFile cPath
  let tText ← IO.FS.readFile tPath
  let (m, own) ← match parseModules (← IO.FS.readFile mPath) with
    | .ok (m :: own) => pure (m, own)
    | .ok [] => IO.println "error: no module"; return 0
    | .error why => IO.println s!"error: {why}"; return 0
  let mods ← Manyanlib.modulesIn (((System.FilePath.mk mPath).parent.getD ".") :: (← library.get)) m own
  let out : Except String String := do
    let cfg ← parseConfig cText
    pure <| answer do
      let (m, cfg) ← Manyanlib.checked mods m cfg
      let md ← mkModel m cfg none
      f md (← readEvents md m.vars tText)
  match out with
  | .ok s => IO.println s
  | .error why => IO.println s!"error: {why}"
  pure 0

/-- `manyan-sem validate`: how many of a trace's states some behavior has. -/
def validateTrace (args : List String) : IO UInt32 :=
  onTrace "validate" args fun md trace => do
    let k ← md.followed trace
    pure s!"states {trace.length}\n{if k == trace.length then "behavior" else s!"not a behavior {k + 1}"}"

/-- The modules a module extends that have a file, each after those it extends. -/
partial def extendedFiles (dirs : List System.FilePath) (x : String)
    (st : List String × List String) : IO (List String × List String) := do
  if st.1.contains x || Manyanlib.Ref.libraryModules.contains x then return st
  let st := (st.1 ++ [x], st.2)
  let some d ← dirs.findM? fun d => (d / (x ++ ".tla")).pathExists | return st
  match Manyanlib.parseModules (← IO.FS.readFile (d / (x ++ ".tla"))) with
  | .ok (n :: _) =>
    let st ← n.extends_.foldlM (fun st y => extendedFiles dirs y st) st
    return (st.1, st.2 ++ [x])
  | _ => return st

/-- `s` without its TLA+ comments (`(* .. *)`, nested, and `\* ..` to the line's end). -/
def stripComments (s : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  let mut line := false
  let cs := s.toList.toArray
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let d := cs[i + 1]?.getD ' '
    if line then
      if c == '\n' then line := false; out := out.push c
      i := i + 1
    else if c == '(' && d == '*' then depth := depth + 1; i := i + 2
    else if depth > 0 && c == '*' && d == ')' then depth := depth - 1; i := i + 2
    else if depth > 0 then i := i + 1
    else if c == '\\' && d == '*' then line := true; i := i + 2
    else out := out.push c; i := i + 1
  return out

/-- The names (letters, digits, `_`) of `s`. -/
def tlaWords (s : String) : List String :=
  ((s.split fun c => !(c.isAlphanum || c == '_')).map (·.toString)).toList.filter (!·.isEmpty)

/-- Each theorem's text of a module: its name and the names its text (its first two
words, the keyword and its own name, aside) mentions. -/
def theoremTexts (text : String) : List (String × List String) := Id.run do
  let mut out : List (String × List String) := []
  let mut cur : Option (String × List String) := none
  for l in (stripComments text).splitOn "\n" do
    let ws := tlaWords l
    let starts := ["THEOREM", "LEMMA", "PROPOSITION", "COROLLARY"].any (l.startsWith ·)
    if starts || l.startsWith "====" then
      if let some c := cur then out := out ++ [c]
      cur := if starts then some (ws.getD 1 "", ws.drop 2) else none
    else if let some (n, w) := cur then cur := some (n, w ++ ws)
  if let some c := cur then out := out ++ [c]
  return out

/-- The named theorems with a proof of the modules `m` extends that are files in `dirs` (the
module's own directory: not the library's, whose theorems would be every
module's), in EXTENDS order: facts a proof of `m` cites. Only those it cites, by a name in its
text, or a cited one cites, are goals: another's proof is the extended module's to check, and
here would be compiled for nothing (and open steps of it counted against `m`). -/
def extendedTheorems (dirs : List System.FilePath) (m : Module) (text : String) : IO (List Theorem) := do
  let (_, order) ← m.extends_.foldlM (fun st y => extendedFiles dirs y st) ([m.name], [])
  let mut ext : List (Theorem × List String) := []
  for x in order do
    if let some d ← dirs.findM? fun d => (d / (x ++ ".tla")).pathExists then
      let src ← IO.FS.readFile (d / (x ++ ".tla"))
      if let .ok ts := theoremsOf src then
        let texts := theoremTexts src
        -- a theorem whose text is not found keeps every name of the module's text; Sets' CardinalityZero and
        -- CardinalityOne are facts of its axiom (`Proof.lean`), their proofs no goals
        let all := tlaWords (stripComments src)
        ext := ext ++ (ts.filter fun t => t.name.isSome && !(match t.pf with | .omitted => true | _ => false)).map
          fun t => (t, if all.contains "CardinalityAxiom" && ["CardinalityZero", "CardinalityOne"].contains (t.name.getD "")
            then [] else ((texts.find? (·.1 == t.name.getD "")).map (·.2)).getD all)
  let mut cited := tlaWords (stripComments text)
  let mut keep : List String := []
  let mut again := true
  while again do
    again := false
    for (t, ws) in ext do
      let n := t.name.getD ""
      if cited.contains n && !keep.contains n then
        keep := keep ++ [n]; cited := cited ++ ws; again := true
  pure (ext.filterMap fun (t, _) => if keep.contains (t.name.getD "") then some t else none)

/-- `manyan-sem prove M.tla`: a Lean file of the goals of the module's
theorems, one for each step of their proofs (`goalsLean`). -/
def prove (args : List String) : IO UInt32 := do
  -- what it prints is a Lean file, so an error is none of it
  let fail (why : String) : IO UInt32 := do IO.eprintln s!"error: {why}"; pure 1
  try
    let [mPath] := args | fail "usage: manyan-sem prove M.tla"
    let text ← IO.FS.readFile mPath
    let (m, mods) ← Manyanlib.load mPath (← library.get)
    let ext ← extendedTheorems [(System.FilePath.mk mPath).parent.getD "."] m text
    match theoremsOf text >>= fun ts => goalsLean mods m (ext ++ ts) ext.length with
    | .ok out => IO.print out; pure 0
    | .error why => fail why
  catch e => fail (toString e)

/-- `manyan-sem next`: the states that follow a trace one step further, in ITF. -/
def nextStates (args : List String) : IO UInt32 :=
  onTrace "next" args fun md trace => do
    let ts ← md.reachedNext trace
    pure ("\n".intercalate (ts.map fun t => (Lean.Json.mkObj (t.map fun (x, v) => (x, v.itf))).compress))

def main (args : List String) : IO UInt32 := do
  let opt := "-DTLA-Library="
  library.set (args.filter (·.startsWith opt) |>.flatMap fun a => System.SearchPath.parse (a.drop opt.length).toString)
  -- a file it cannot find or read is an answer, `error: ` and why
  try
    match args.filter (!·.startsWith opt) with
    | "model" :: rest => model rest
    | "proof" :: rest => proof rest
    | "prove" :: rest => prove rest
    | "trace" :: rest => checkTrace rest
    | "validate" :: rest => validateTrace rest
    | "next" :: rest => nextStates rest
    | "print" :: rest => printBack rest
    | _ => loop (← IO.getStdin) (← IO.getStdout); pure 0
  catch e => IO.println s!"error: {e}"; pure 0
