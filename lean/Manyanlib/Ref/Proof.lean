import Manyanlib.Ref.Spec.TwinMod
import Manyanlib.Ref.Check
import Manyanlib.Ref.Context
import Manyanlib.Ref.Print
import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.ToLtl
import Manyanlib.Ref.Spec.ToLtlSet
import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Inline
import Manyanlib.Ref.Spec.Splice
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Pointwise
import Manyanlib.Ref.Spec.Prune

/-!
# Theorems and their proofs, as goals for Lean

A module's `THEOREM`s and their proofs, as TLAPS reads them: steps
`<1>1`, `<1>2`, ..., each a claim and its proof (`BY` facts `DEF`
names, `OBVIOUS`, `OMITTED`, or steps a level deeper), `USE` and `HIDE`,
and `QED`, which proves what the steps are of. `theoremsP` reads them;
`goals` writes, for each step, a Lean statement of what it claims: that
where the module's assumptions and the facts the step cites hold, so
does its claim, of every two states, the constants left open, in every
model of TLAPS's axioms.

A claim with temporal operators is read of behaviors, and only as
`Init /\ [][Next]_v => []P`, its definitions expanded as the step's
`DEF` says, `Init`, `Next`, `v` and `P` without temporal operators:
`P` holds at each step of each behavior whose first step `Init` holds
of and each step `[Next]_v`. Its facts are then valid: true of every two
states. `lean/README.md` says which steps and temporal claims are proved;
each other step is read, and left open.
-/

namespace Manyanlib.Ref

/-- What a step cites: an earlier step, or a name. -/
inductive Fact where
  | step (label : String)
  | name (x : String)
  deriving Repr, BEq, Inhabited

mutual
/-- A proof: none written, `OBVIOUS`, `OMITTED`, `BY` facts `DEF` names, or
steps. -/
inductive Proof where
  | none
  | obvious
  | omitted
  | by_ (facts : List Fact) (defs : List String)
  | steps (ss : List ProofStep)
  deriving Repr, Inhabited

/-- A step: its label (`<1>2`, or `<1>` alone), what it is, its proof. -/
inductive ProofStep where
  | claim (label : String) (e : Expr) (pf : Proof)
  | qed (label : String) (pf : Proof)
  | use (label : String) (facts : List Fact) (defs : List String)
  | hide (label : String) (facts : List Fact) (defs : List String)
  /-- `ASSUME hs PROVE g`. -/
  | assume (label : String) (hs : List Hyp) (g : Expr) (pf : Proof)
  /-- `SUFFICES ASSUME hs PROVE e` (`SUFFICES e`, `hs` none): what the steps
  after it prove, of its context, in place of the goal. -/
  | suffices (label : String) (hs : List Hyp) (e : Expr) (pf : Proof)
  /-- `PICK x \in s, y \in t : p`: the steps after it of such an `x` and `y`. A
  tuple `<<y, z>>` is one name `#y,z`, which `p` takes apart. -/
  | pick (label : String) (xs : List (String × Expr)) (p : Expr) (pf : Proof)
  /-- `TAKE x1 \in s1, ...`, of a goal `\A x1 \in s1 : ...`. -/
  | take (label : String) (xs : List (String × Expr))
  /-- `HAVE e`, of a goal `e' => g`: `e` of `e'`. -/
  | have_ (label : String) (e : Expr) (pf : Proof)
  /-- `WITNESS e1, ...`, of a goal `\E x1 \in s1 : ...`. -/
  | witness (label : String) (es : List Expr) (pf : Proof)
  /-- `DEFINE x(ps) == d ...`, or `x[y \in s] == d`: written out in the steps
  after it. -/
  | define (label : String) (ds : List (String × List String × Expr))
  /-- `CASE p`: the goal, `p` assumed. -/
  | case_ (label : String) (p : Expr) (pf : Proof)
  /-- A step of a kind not read: its keyword. -/
  | other (label : String) (kind : String)
  deriving Repr, Inhabited
end

/-- A theorem: `ASSUME hyps PROVE goal`, or `goal` (`hyps` none). `uses`
and `defs` are what the module's `USE`s before it give its proof. -/
structure Theorem where
  name : Option String
  hyps : List Hyp := []
  goal : Expr
  pf : Proof
  /-- The names the file declares by `NEW VARIABLE`: of no definition. -/
  vars : List String := []
  uses : List Fact := []
  defs : List String := []
  deriving Repr, Inhabited

/-- What a theorem claims. -/
def Theorem.stmt (t : Theorem) : Expr := closeE t.hyps t.goal

def Hyp.mapE (f : Expr → Expr) : Hyp → Hyp
  | .new x s => .new x (f s)
  | .fact e => .fact (f e)

mutual
/-- `pf`, `f` of each expression it has. -/
partial def Proof.mapE (f : Expr → Expr) : Proof → Proof
  | .steps ss => .steps (ss.map (·.mapE f))
  | pf => pf

partial def ProofStep.mapE (f : Expr → Expr) : ProofStep → ProofStep
  | .claim l e pf => .claim l (f e) (pf.mapE f)
  | .qed l pf => .qed l (pf.mapE f)
  | .assume l hs g pf => .assume l (hs.map (·.mapE f)) (f g) (pf.mapE f)
  | .suffices l hs e pf => .suffices l (hs.map (·.mapE f)) (f e) (pf.mapE f)
  | .case_ l p pf => .case_ l (f p) (pf.mapE f)
  | .pick l xs p pf => .pick l (xs.map fun (x, s) => (x, f s)) (f p) (pf.mapE f)
  | .take l xs => .take l (xs.map fun (x, s) => (x, f s))
  | .have_ l e pf => .have_ l (f e) (pf.mapE f)
  | .witness l es pf => .witness l (es.map f) (pf.mapE f)
  | st => st
end

/-- `e` with `x`, defined `x(ps) == d`, written as its definition. -/
def Expr.unfoldDef (e : Expr) (x : String) (ps : List String) (d : Expr) : Expr :=
  e.rename fun y => if y != x then none else some fun
    | none => if ps.isEmpty then d else .name x
    | some as => if as.length != ps.length then .op x as else
      d.rename fun z => ((ps.zip as).lookup z).map fun a => fun _ => a

/-- The tokens with each step label `<n>`, `<n>x`, `<n>x.` made one name. -/
def stepTokens (ts : Array Token) : Array Token := Id.run do
  let mut out := #[]
  let mut i := 0
  while h : i < ts.size do
    let t := ts[i]
    let adj (k : Nat) (c : Nat) : Bool := match ts[i + k]? with
      | some u => u.col == c
      | none => false
    match t.tok, (ts[i + 1]?.map (·.tok) : Option Tok), (ts[i + 2]?.map (·.tok) : Option Tok) with
    | .sym "<", some (.num n), some (.sym ">") =>
      if adj 1 (t.col + 1) && adj 2 (t.col + 1 + (toString n).length) then
        let mut text := s!"<{n}>"
        let mut j := i + 3
        let mut c := t.col + text.length
        -- the label after it, as `1` or `a`, and the dot
        if let some u := ts[j]? then
          if u.col == c then
            match u.tok with
            | .num k => text := text ++ toString k; c := c + (toString k).length; j := j + 1
            | .id x => if !["QED", "BY", "OBVIOUS", "OMITTED", "USE", "HIDE"].contains x then
                text := text ++ x; c := c + x.length; j := j + 1
            | _ => pure ()
        if let some u := ts[j]? then
          if u.col == c && u.tok == .sym "." then j := j + 1
        out := out.push { tok := .id text, col := t.col }
        i := j
      else
        out := out.push t; i := i + 1
    | _, _, _ => out := out.push t; i := i + 1
  out

/-- Whether the token is a step label, and its level. -/
def stepLevel : Tok → Option Nat
  | .id x => if x.startsWith "<" then ((x.drop 1).takeWhile Char.isDigit).toString.toNat? else none
  | _ => none

/-- The names TLAPS's back ends go by, which a `BY` may cite. -/
def backends : List String :=
  ["PTL", "SMT", "SMTT", "Zenon", "ZenonT", "Isa", "IsaT", "IsaM", "IsaMT", "LS4", "SimpleArithmetic",
   "CVC3", "CVC3T", "CVC4", "CVC4T", "Yices", "YicesT", "Z3", "Z3T", "Spass", "SpassT", "Blast", "Auto", "Force",
   "Simplification", "SlowSimp", "Tableau"]

/-- A name, of an instance's too: `I!x`. -/
partial def qualP (x : String) : P String := do
  if (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) then
    let _ ← next
    qualP (x ++ "!" ++ (← ident))
  else pure x

/-- A positional name's `!2`, `!(a)`, `!:`, `!<<` after a name or a step
label: what it names is part of that fact, so the whole is cited. -/
partial def positionP : P Unit := do
  while ← isSym "!" do
    let _ ← next
    match ← next with
    | .sym "(" =>
      let mut depth := 1
      while depth > 0 do
        let t ← next
        if t == .sym "(" then depth := depth + 1
        if t == .sym ")" then depth := depth - 1
        if t == .sym "end" then throw "a positional name"
    | _ => pure ()

/-- Whether no more of the fact before it follows. -/
def factEnds : P Bool := do
  let first := (← peekToken).all (·.col == 1)
  let t ← peek
  pure (first || t == .sym "," || t == .id "DEF" || t == .id "DEFS" || t == .sym "====" || (stepLevel t).isSome)

/-- Facts, separated by commas, up to `DEF`, `DEFS` or the end. A fact that
is an expression, no name or step, is not cited: the step has less to go by. -/
partial def factsP : P (List Fact) := do
  let mut out := []
  repeat
    let t ← peek
    if let some _ := stepLevel t then
      let .id x ← next | throw "a step"
      positionP
      out := out ++ [.step x]
    else if t == .id "DEF" || t == .id "DEFS" then break
    else
      let name ← try some <$> (do
          let x ← qualP (← ident)
          positionP
          if !(← factEnds) then throw "an expression"
          pure x)
        catch _ => pure none
      match name with
      | some x => out := out ++ [.name x]
      | none => let _ ← expr
    if !(← isSym ",") then break
    let _ ← next
  pure out

/-- `DEF` names, an operator's its symbol: `**`. -/
def defsP : P (List String) := do
  if (← isId "DEF") || (← isId "DEFS") then
    let _ ← next
    let mut out := []
    repeat
      let x ← match ← peek with
        | .sym o => do
          if (infixes.lookup o).isNone && !postfixes.contains o then throw "DEF of no operator"
          let _ ← next; pure o
        | _ => qualP (← ident)
      out := out ++ [x]
      positionP
      if !(← isSym ",") then break
      let _ ← next
    pure out
  else pure []

/-- A step's definition, any a module has: `x == d`, `x(p) == d`,
`x[y \in s] == d`. -/
partial def defP : P (String × List String × Expr) := do
  let (x, ps, d) ← definition
  pure (x, ps, lower d)

/-- `ASSUME h1, ..., hn PROVE g` after its `ASSUME`: what it assumes, and
`g`. `NEW x \in S`, `NEW x` and `NEW CONSTANT x` are `\A x`. `NEW
VARIABLE x` assumes nothing: `x`, no definition, is read of the states,
which every claim is of all. None of a `NEW` of another kind (`STATE`,
`ACTION`, `TEMPORAL`, an operator): a variable is not an arbitrary one of
those (`ENABLED` gives it any next value). -/
partial def assumeP : P (Option (List Hyp × Expr)) := do
  let mut hs : List (Option Hyp) := []
  repeat
    if ← isId "NEW" then
      let _ ← next
      -- `NEW CONSTANT x`, `NEW VARIABLE x`; of another kind, or an operator `NEW F(_)`, not read
      let kind ← match ← peek with
        | .id k => if ["CONSTANT", "VARIABLE", "STATE", "ACTION", "TEMPORAL"].contains k then
            do let _ ← next; pure k else pure "CONSTANT"
        | _ => pure "CONSTANT"
      let x ← ident
      if ← isSym "(" then
        let mut depth := 0
        repeat
          let t ← next
          if t == .sym "(" then depth := depth + 1
          if t == .sym ")" then depth := depth - 1
          if depth == 0 || t == .sym "end" then break
        hs := hs ++ [none]
      else if ← isSym "\\in" then
        let _ ← next
        let set := lower (← expr)
        hs := hs ++ [if kind == "CONSTANT" then some (.new x set) else none]
      else if kind != "VARIABLE" then
        hs := hs ++ [if kind == "CONSTANT" then some (.new x (.name "$any")) else none]
    else hs := hs ++ [some (.fact (lower (← expr)))]
    if !(← isSym ",") then break
    let _ ← next
  if !(← isId "PROVE") then throw "PROVE"
  let _ ← next
  let g := lower (← expr)
  pure ((hs.mapM id).map (·, g))

/-- Nothing, for what does not parse for the reason `why`; unless it rejects the module. -/
def skipped {α} (why : String) : P (Option α) :=
  if why.startsWith rejected then throw why else pure none

mutual
/-- A proof of a step of level `n`, or of a theorem (`n = 0`). -/
partial def proofP (n : Nat) : P Proof := do
  if ← isId "PROOF" then let _ ← next
  match ← peek with
  | .id "OBVIOUS" => let _ ← next; pure .obvious
  | .id "OMITTED" => let _ ← next; pure .omitted
  | .id "BY" =>
    let _ ← next
    if ← isId "ONLY" then let _ ← next
    pure (.by_ (← factsP) (← defsP))
  | t => match stepLevel t with
    | some k => if k > n then pure (.steps (← stepsP k)) else pure .none
    | none => pure .none

/-- Whether a step, or what follows its proof, begins here. -/
partial def stepEnds : P Bool := do
  let first := (← peekToken).all (·.col == 1)
  let t ← peek
  pure (first || (stepLevel t).isSome || t == .sym "end" || t == .sym "====")

/-- The steps of level `k`, up to their `QED`. -/
partial def stepsP (k : Nat) : P (List ProofStep) := do
  let mut out := []
  -- after a `SUFFICES` not read, the steps of the level are of a context not known: open
  let mut lost := false
  -- the definitions of the steps so far, written out in the steps after them
  let mut σ : Expr → Expr := id
  repeat
    let t ← peek
    if stepLevel t != some k then break
    let .id label ← next | throw "a step"
    let qed := (← peek) == .id "QED"
    -- a step that does not parse (a positional name, a form not read): skipped, open
    let mut read ← try some <$> stepP label k lost catch why => skipped why
    -- one that leaves tokens before the next step was not read to its end
    if !qed && !(← stepEnds) then read := none
    match read with
    | some (.define _ ds, l) =>
      for (x, ps, d) in ds do
        let f := σ
        σ := fun e => f (e.unfoldDef x ps d)
      lost := l
    | some (st, l) =>
      out := out ++ [st.mapE σ]; lost := l
      -- the names of a tuple a `PICK` takes are its parts in the steps after it
      if let .pick _ xs .. := st then
        for (t, _) in xs do
          if t.startsWith "#" then
            for (x, i) in ((t.drop 1).toString.splitOn ",").zipIdx do
              let f := σ
              σ := fun e => f (e.unfoldDef x [] (.op "app" [.name t, .int (i + 1)]))
    | none =>
      repeat
        let u ← peek
        if u == .sym "end" || u == .sym "====" || (stepLevel u).any (· ≤ k) then break
        skip
      out := out ++ [if qed then .qed label .none else .other label "unread"]
    if qed then break
  pure out

/-- `x, y \in S, z \in T`, or `x, y` of no set. -/
partial def boundsP : P (List (String × Expr)) := do
  let mut xs := []
  let mut names := []
  repeat
    names := names ++ [← ident]
    if ← isSym "\\in" then
      let _ ← next
      let set := lower (← expr)
      xs := xs ++ names.map (·, set); names := []
    if !(← isSym ",") then break
    let _ ← next
  return xs ++ names.map (·, Expr.name "$any")

/-- A step of level `k` after its label, and whether the steps after it are
of a context not known. -/
partial def stepP (label : String) (k : Nat) (lost : Bool) : P (ProofStep × Bool) := do
  match ← peek with
  | .id "QED" =>
    let _ ← next
    let pf ← proofP k
    pure (.qed label (if lost then .none else pf), lost)
  | .id "USE" => let _ ← next; pure (.use label (← factsP) (← defsP), lost)
  | .id "HIDE" =>
    let _ ← next
    pure (.hide label (← factsP) (← defsP), lost)
  | .id "ASSUME" =>
    let _ ← next
    let a ← assumeP
    let pf ← proofP k
    pure (match a, lost with
      | some (hs, g), false => .assume label hs g pf
      | _, _ => .other label "ASSUME", lost)
  | .id "SUFFICES" =>
    let _ ← next
    let a ← if ← isId "ASSUME" then do let _ ← next; assumeP
      else pure (some ([], lower (← expr)))
    let pf ← proofP k
    pure (match a, lost with
      | some (hs, e), false => (.suffices label hs e pf, false)
      | _, _ => (.other label "SUFFICES", true))
  | .id "CASE" =>
    let _ ← next
    let p := lower (← expr)
    let pf ← proofP k
    pure (if lost then .other label "CASE" else .case_ label p pf, lost)
  | .id "TAKE" =>
    let _ ← next
    let xs ← boundsP
    pure (if lost then .other label "TAKE" else .take label xs, lost)
  | .id "HAVE" =>
    let _ ← next
    let e := lower (← expr)
    let pf ← proofP k
    pure (if lost then .other label "HAVE" else .have_ label e pf, lost)
  | .id "DEFINE" =>
    let _ ← next
    let mut ds := [← defP]
    repeat
      match ← try some <$> defP catch _ => pure none with
      | some d => ds := ds ++ [d]
      | none => break
    pure (.define label ds, lost)
  | .id "PICK" =>
    let _ ← next
    let gs ← bounds true
    expect ":"
    let mut p ← expr
    let mut xs := []
    for (ps, s) in gs do
      for q in ps do
        match q with
        | .name x => xs := xs ++ [(x, lower s)]
        | .op _ ys =>
          let t := "#" ++ ",".intercalate (ys.filterMap fun | .name y => some y | _ => none)
          xs := xs ++ [(t, lower s)]
          p := bindPat .ex q (.name t) p
        | _ => pure ()
    p := lower p
    let pf ← proofP k
    pure (if lost then .other label "PICK" else .pick label xs p pf, lost)
  | .id w =>
    if w == "WITNESS" then
      let _ ← next
      let mut es := []
      repeat
        es := es ++ [lower (← expr)]
        if !(← isSym ",") then break
        let _ ← next
      let pf ← proofP k
      pure (if lost then .other label w else .witness label es pf, lost)
    -- `x == d`, a definition without `DEFINE`
    else match ← try some <$> defP catch _ => pure none with
      | some d => pure (.define label [d], lost)
      | none => pure (← claimP label lost k, lost)
  | _ => pure (← claimP label lost k, lost)

/-- A step `label. e` of level `k` and its proof; open if `lost`. -/
partial def claimP (label : String) (lost : Bool) (k : Nat) : P ProofStep := do
  let e := lower (← expr)
  let pf ← proofP k
  pure (if lost then .other label "SUFFICES" else .claim label e pf)
end

/-- The `THEOREM`s of the tokens of a file, in order. -/
partial def theoremsP : P (List Theorem) := do
  let mut out := []
  let mut uses : List Fact := []
  let mut defs : List String := []
  repeat
    -- a `USE` or `HIDE` of the module's, at no indent: a step's is indented
    let top := (← peekToken).any (·.col == 1)
    match ← peek with
    | .sym "end" => break
    | .id "USE" =>
      let _ ← next
      let fs ← factsP
      let ds ← defsP
      if top then uses := uses ++ fs; defs := defs ++ ds
    | .id "HIDE" =>
      let _ ← next
      let fs ← factsP
      let ds ← defsP
      if top then
        uses := uses.filter (!fs.contains ·); defs := defs.filter (!ds.contains ·)
    | .id "THEOREM" | .id "LEMMA" | .id "PROPOSITION" | .id "COROLLARY" =>
      let _ ← next
      let name ← if (← peek 1) == .sym "==" then do
          let x ← ident; let _ ← next; pure (some x)
        else pure none
      -- one that does not parse, or of a `NEW` not read: skipped
      let t ← try some <$> (do
          if ← isId "ASSUME" then
            let _ ← next
            match ← assumeP with
            | some (hyps, goal) => pure (some ({ name, hyps, goal, pf := ← proofP 0 } : Theorem))
            | none => let _ ← proofP 0; pure none
          else
            let goal := lower (← expr)
            pure (some { name, goal, pf := ← proofP 0 }))
        catch why => skipped why
      match t with
      | some (some t) => out := out ++ [{ t with uses, defs }]
      | some none => pure ()
      | none => skip
    | _ => skip
  pure out

/-- The theorems of a file's text. -/
def theoremsOf (s : String) : Except String (List Theorem) := do
  let toks ← tokenize s
  let (ts, _) ← theoremsP.run { toks := stepTokens toks }
  let vars := (List.range toks.size).filterMap fun i =>
    match (toks[i]?.map (·.tok) : Option Tok), (toks[i + 1]?.map (·.tok) : Option Tok), (toks[i + 2]?.map (·.tok) : Option Tok) with
    | some (.id "NEW"), some (.id "VARIABLE"), some (.id x) => some x
    | _, _, _ => none
  pure (ts.map ({ · with vars }))

/-! ## Goals -/

/-- `e` as a Lean term, on one line: the indentation of a wrapped one is
half the bytes of a big module's file. -/
def exprLit (e : Expr) : String :=
  (((repr e).pretty 1000000).replace "Manyanlib.Ref.Expr." ".").replace "Manyanlib.Ref.Binder." "."

/-- `a` and `b` are written alike. -/
def sameE (a b : Expr) : Bool := a.same b

def strsLit (xs : List String) : String := toString (xs.map String.quote)

/-- `m` as a Lean term. -/
def moduleLit (m : Module) : String :=
  let defs := m.defs.map fun (x, ps, e) => s!"({x.quote}, {strsLit ps}, {exprLit e})"
  let insts := m.instances.map fun i =>
    s!"\{ name := {i.name.quote}, params := {strsLit i.params}, module := {i.module.quote}, " ++
    s!"substs := [{", ".intercalate (i.substs.map fun (x, e) => s!"({x.quote}, {exprLit e})")}], " ++
    s!"isLocal := {i.isLocal}, after := {i.after} }"
  s!"\{ name := {m.name.quote}, extends_ := {strsLit m.extends_}, consts := {strsLit m.consts}, " ++
  s!"vars := {strsLit m.vars},\n    arities := {repr m.arities}, locals := {strsLit m.locals}, " ++
  s!"declAt := {repr m.declAt},\n    instances := [{",\n      ".intercalate insts}],\n" ++
  s!"    assumes := [{",\n      ".intercalate (m.assumes.map exprLit)}],\n" ++
  s!"    defs := [\n      {",\n      ".intercalate defs}] }"

/-- Whether `e` has a temporal operator. -/
partial def hasTemporal : Expr → Bool
  | .op o es => ["[]", "<>", "~>", "WF_", "SF_", "\\EE", "\\AA", "-+->"].contains o || es.any hasTemporal
  | .bind _ _ s b => hasTemporal s || hasTemporal b
  | _ => false

/-- `e` with what an instance substitutes (`I!$c`, a name the flattening
makes) written as it is: a statement names only what the module does. -/
def inlineSubsts (m : Module) (e : Expr) : Expr :=
  e.rename fun x => if !x.contains '$' then none else match m.defs.find? (·.1 == x) with
    | some (_, [], d) => some fun | none => d | some as => .op x as
    | _ => none

/-- `e` with the name of a definition of no parameters at its top
replaced by its body, again until it is not one. -/
partial def unfoldTop (m : Module) (ok : String → Bool := fun _ => true) : Expr → Expr
  | .name x => match m.defs.find? (·.1 == x) with
    | some (_, [], d) => if ok x then unfoldTop m ok d else .name x
    | _ => .name x
  | e => inlineSubsts m e

/-- `Init /\ [][Next]_v => []P` of the claim, its names unfolded where
they must be: `(Init, Next, v, P)`. -/
def invShape (m : Module) (e : Expr) (ok : String → Bool := fun _ => true) : Option (Expr × Expr × Expr × Expr) :=
  match unfoldTop m ok e with
  | .op "=>" [a, g] => match unfoldTop m ok a, unfoldTop m ok g with
    | .op "/\\" [i, b], .op "[]" [p] => match unfoldTop m ok b with
      | .op "[]" [.op "[A]_" [n, v]] =>
        if hasTemporal i || hasTemporal n || hasTemporal v || hasTemporal p then none else some (i, n, v, p)
      | _ => none
    | _, _ => none
  | _ => none

/-- The conjuncts of a temporal `e`, its names unfolded where they must
be; one not temporal as it is written. -/
partial def conjuncts (m : Module) (ok : String → Bool) (e : Expr) : List Expr :=
  match unfoldTop m ok e with
  | e'@(.op "/\\" [a, b]) => if hasTemporal e' then conjuncts m ok a ++ conjuncts m ok b else [e]
  | e' => if hasTemporal e' then [e'] else [e]

/-- A fairness condition: strong or weak, `v`, `A`, and the `x \in s` it
is of each of, if any. -/
structure Fair where
  strong : Bool
  v : Expr
  a : Expr
  bound : Option (String × Expr)

/-- A liveness claim `S => (P ~> Q)`, `S` an `Init` (or none), `[][N]_v`
and fairness conditions, its names unfolded where they must be. -/
structure Live where
  init : Option Expr
  n : Expr
  v : Expr
  fair : List Fair
  p : Expr
  q : Expr
  /-- The `x \in s` the claim is of each of, if any: `\A x \in s : P ~> Q`. -/
  bound : Option (String × Expr)
  /-- For `<Thm>_spec`: the claim is `S => <>q`, `S` having `[]p` (`Ev`), and
  `[][n]_v` unless `noBox`. -/
  ev : Bool := false
  noBox : Bool := false
  /-- What a set written in place is called in `<Thm>_spec`'s premises. -/
  keys : List (Expr × String) := []

/-- `label` as a Lean name. -/
def leanName (label : String) : String :=
  String.ofList (label.toList.filter fun c => c.isAlphanum)

/-- The scope of `x`'s value `u`. -/
def boundScope (x : String) : String := s!"(({x.quote}, .exp fun _ => u) :: S M c)"

/-- `u` is in `s`, `SEM` each expression's meaning. -/
def memText (s : Expr) : String := s!"(∀ m, M.holds (M.mem u (SEM({exprLit s}) m)))"

/-- The meaning of `e`, of the bound `x`'s value `u` if any. -/
def semOf (b : Option (String × Expr)) (e : Expr) : String :=
  match b with
  | some (x, _) => s!"M.den {boundScope x} ({exprLit e})"
  | none => s!"SEM({exprLit e})"

/-- `t` in parentheses, if of a bound `x`: a hypothesis. -/
def paren (b : Option (String × Expr)) (t : String) : String := if b.isSome then s!"({t})" else t

/-- `∀ u, u \in s → ` of the bound `x \in s`, if any. -/
def forallText (b : Option (String × Expr)) : String :=
  match b with
  | some (_, s) => s!"∀ u, {memText s} → "
  | none => ""

/-- The fairness condition a conjunct is, if one. -/
def fairOf : Expr → Option Fair
  | .op "WF_" [v, a] => some ⟨false, v, a, none⟩
  | .op "SF_" [v, a] => some ⟨true, v, a, none⟩
  | .bind .all x s (.op "WF_" [v, a]) => some ⟨false, v, a, some (x, s)⟩
  | .bind .all x s (.op "SF_" [v, a]) => some ⟨true, v, a, some (x, s)⟩
  | _ => none

/-- The `n` and `v` of a conjunct `[][n]_v`. -/
def boxOf : Expr → Option (Expr × Expr)
  | .op "[]" [.op "[A]_" [n, v]] => some (n, v)
  | _ => none

/-- A claim `S => <>q`, `S` a `[]p`, `p` and `q` state predicates, and, if
any, `[][N]_v` and fairness conditions; no `Init`: what SF1's third
premise may be. -/
structure Ev where
  box : Option (Expr × Expr)
  fair : List Fair
  p : Expr
  q : Expr

/-- Whether `e` reaches no variable, so means the same at every moment: only
such a `\A x \in e` over a temporal formula is read, as `∀ u` of every `m`
(`forallText`), where TLA⁺ takes `e` in the first state. -/
def rigidIn (defs : List (String × List String × Expr)) (vars : List String) (e : Expr) : Bool :=
  let step := fun (ns : List String) => (ns ++ ns.flatMap fun x =>
    ((defs.find? (·.1 == x)).map fun q => Spec.Model.allNames q.2.2).getD []).eraseDups
  (Spec.Model.fixpoint step (defs.length + 1) (Spec.Model.allNames e).eraseDups).all (!vars.contains ·)

def rigid (m : Module) (e : Expr) : Bool := rigidIn m.defs m.vars e

/-- The `S => <>q` of the claim, if it is one. -/
def evShape (m : Module) (e : Expr) (ok : String → Bool := fun _ => true) : Option Ev :=
  match unfoldTop m ok e with
  | .op "=>" [s, g] => match unfoldTop m ok g with
    | .op "<>" [q] => do
      let cs := conjuncts m ok s
      let always : Expr → Option Expr
        | .op "[]" [p] => if (boxOf (.op "[]" [p])).isSome then none else some p
        | _ => none
      let p ← match cs.filterMap always with | [p] => some p | _ => none
      let box ← match cs.filterMap boxOf with | [] => some none | [b] => some (some b) | _ => none
      let fair ← (cs.filter fun c => (always c).isNone && (boxOf c).isNone).mapM fairOf
      let es := [p, q] ++ (box.map fun (n, v) => [n, v]).getD [] ++
        fair.flatMap fun f => [f.v, f.a] ++ (f.bound.map fun (_, s) => [s]).getD []
      if es.any hasTemporal || !fair.all (fun f => f.bound.all fun (_, s) => rigid m s) then none
      else some { box, fair, p, q }
    | _ => none
  | _ => none

/-- What it assumes, of `SEM`'s meanings, but `[]p`: each hypothesis, and
the name its proof gives it. -/
def Ev.hyps (l : Ev) : List (String × String) :=
  (l.box.map fun (n, v) => (s!"(∀ k, M.holds (SEM(.op \"[A]_\" [{exprLit n}, {exprLit v}]) (stepAt b k)))", "Hb")).toList ++
  l.fair.zipIdx.map fun (f, k) =>
    (paren f.bound s!"{forallText f.bound}M.{if f.strong then "SF" else "WF"} ({semOf f.bound f.a}) ({semOf f.bound f.v}) b", s!"F{k}")

def Ev.stmt (l : Ev) : String :=
  s!"∀ b, {String.join (l.hyps.map (·.1 ++ " →\n      "))}(∀ k, M.holds (SEM({exprLit l.p}) (stepAt b k))) →\n      " ++
  s!"∃ j, M.holds (SEM({exprLit l.q}) (stepAt b j))"

def Ev.satStmt (l : Ev) : String :=
  let sat (f : String) := s!"({f}).Sat (stepI M) b"
  let hs := (l.box.map fun (n, v) => sat s!"ltlBox (SEM(.op \"[A]_\" [{exprLit n}, {exprLit v}]))").toList ++
    l.fair.map fun f => paren f.bound (forallText f.bound ++
      sat s!"{if f.strong then "ltlSF" else "ltlWF"} M ({semOf f.bound f.a}) ({semOf f.bound f.v})")
  s!"∀ b, {String.join (hs.map (· ++ " →\n      "))}{sat s!"ltlBox (SEM({exprLit l.p}))"} →\n      " ++
    sat s!"Ltl.eventually (.atom (SEM({exprLit l.q})) true)"

def Ev.exprs (l : Ev) : List String :=
  (l.box.map fun (n, v) => s!"(.op \"[A]_\" [{exprLit n}, {exprLit v}])").toList ++
  l.fair.flatMap (fun f => match f.bound with
    | some (_, s) => [s!"({exprLit s})"]
    | none => [s!"({exprLit f.a})", s!"({exprLit f.v})"]) ++
  [s!"({exprLit l.p})", s!"({exprLit l.q})"]

/-- The `S => (P ~> Q)` of the claim, if it is one. -/
def liveShape (m : Module) (e : Expr) (ok : String → Bool := fun _ => true) : Option Live :=
  -- `\A x \in s : (S => g)`, of a context, is `S => \A x \in s : g`
  let e := match unfoldTop m ok e with
    | .bind .all x s (.op "=>" [sp, g]) => if Spec.Model.allNames sp |>.contains x then e else .op "=>" [sp, .bind .all x s g]
    | e => e
  match unfoldTop m ok e with
  | .op "=>" [s, g] =>
    let (bound, g) := match unfoldTop m ok g with
      | .bind .all x s g => (some (x, s), g)
      | g => (none, g)
    match unfoldTop m ok g with
    | .op "~>" [p, q] => do
      let cs := conjuncts m ok s
      let (n, v) ← match cs.filterMap boxOf with | [b] => some b | _ => none
      let fair ← (cs.filter fun c => hasTemporal c && (boxOf c).isNone).mapM fairOf
      let init ← match cs.filter (!hasTemporal ·) with | [] => some none | [i] => some (some i) | _ => none
      let sets := (bound :: fair.map (·.bound)).filterMap (·.map (·.2))
      if ([n, v, p, q] ++ sets ++ fair.flatMap (fun f => [f.v, f.a])).any hasTemporal || !sets.all (rigid m) then none
      else some { init, n, v, fair, p, q, bound }
    | _ => none
  | _ => none

/-- The name a `\A`'s set has in `<Thm>_spec`'s premises. -/
def Live.key (l : Live) (set : Expr) : String :=
  match l.keys.find? (sameE set ·.1), set with
  | some (_, k), _ => k
  | none, .name x => leanName x
  | none, _ => "_"

/-- What a liveness claim assumes of `b`, `SEM` each expression's meaning,
and the names its proof gives them. -/
def Live.hyps (l : Live) : List (String × String) :=
  (l.init.map fun i => (s!"M.holds (SEM({exprLit i}) (stepAt b 0))", "H0")).toList ++
  [(s!"(∀ k, M.holds (SEM(.op \"[A]_\" [{exprLit l.n}, {exprLit l.v}]) (stepAt b k)))", "Hb")] ++
  l.fair.zipIdx.map fun (f, k) =>
    (paren f.bound s!"{forallText f.bound}M.{if f.strong then "SF" else "WF"} ({semOf f.bound f.a}) ({semOf f.bound f.v}) b", s!"F{k}")

/-- Its statement, `SEM` each expression's meaning. -/
def Live.stmt (l : Live) : String :=
  s!"∀ b, {String.join (l.hyps.map (·.1 ++ " →\n      "))}{forallText l.bound}∀ k, M.holds ({semOf l.bound l.p} (stepAt b k)) → " ++
  s!"∃ j, k ≤ j ∧ M.holds ({semOf l.bound l.q} (stepAt b j))"

/-- Its statement, of `Ltl.Sat` as the checker reads a temporal formula. -/
def Live.satStmt (l : Live) : String :=
  let sat (f : String) := s!"({f}).Sat (stepI M) b"
  let hs := (l.init.map fun i => sat s!"Ltl.atom (SEM({exprLit i})) true").toList ++
    [sat s!"ltlBox (SEM(.op \"[A]_\" [{exprLit l.n}, {exprLit l.v}]))"] ++
    l.fair.map fun f => paren f.bound (forallText f.bound ++
      sat s!"{if f.strong then "ltlSF" else "ltlWF"} M ({semOf f.bound f.a}) ({semOf f.bound f.v})")
  s!"∀ b, {String.join (hs.map (· ++ " →\n      "))}{forallText l.bound}{sat s!"ltlLeadsTo ({semOf l.bound l.p}) ({semOf l.bound l.q})"}"

/-- The expressions its statement reads. -/
def Live.exprs (l : Live) : List String :=
  (l.init.map fun i => s!"({exprLit i})").toList ++ [s!"(.op \"[A]_\" [{exprLit l.n}, {exprLit l.v}])"] ++
  l.fair.flatMap (fun f => match f.bound with
    | some (_, s) => [s!"({exprLit s})"]
    | none => [s!"({exprLit f.a})", s!"({exprLit f.v})"]) ++
  match l.bound with
  | some (_, s) => [s!"({exprLit s})"]
  | none => [s!"({exprLit l.p})", s!"({exprLit l.q})"]

/-- Its proof: of a cited `p => q`, or a cited `S' => (p ~> q)` that assumes
no more. -/
def evProof (l : Ev) (facts : List (String × Expr)) (lives : List (String × Live)) : Option String :=
  let intro := s!"intro b {" ".intercalate (l.hyps.map (·.2))} HP\n  "
  match facts.find? fun (_, c) => sameE c (.op "=>" [l.p, l.q]) with
  | some (f, _) => some s!"{intro}exact (imp_lt M c h_{f} b 0 (HP 0)).elim fun j h => ⟨j, h.2⟩"
  | none => lives.findSome? fun (f, l') => do
    if !(sameE l'.p l.p && l'.bound.isNone) then none else
    let args ← l'.hyps.mapM fun h => (l.hyps.find? fun u => u.1 == h.1).map (·.2)
    let lt := s!"{intro}obtain ⟨j, _, hr⟩ := h_{f} b {" ".intercalate args} 0 (HP 0)\n  "
    let find (c : Expr) := (facts.find? fun (_, c') => sameE c' c).map (·.1)
    if sameE l'.q l.q then some s!"{lt}exact ⟨j, hr⟩" else
    match find (.op "=>" [l'.q, l.q]), find (.op "=>" [.op "/\\" [l.p, l'.q], l.q]) with
    | some g, _ => some s!"{lt}exact (imp_lt M c h_{g} b j hr).elim fun k h => ⟨k, h.2⟩"
    | _, some g => some (s!"{lt}exact (imp_lt M c h_{g} b j (by\n    rw [den_prim2 (S_none M c \"/\\\\\" (by decide +kernel))]\n" ++
        "    exact holds_conj.2 ⟨HP j, hr⟩)).elim fun k h => ⟨k, h.2⟩")
    | _, _ => none

/-- A cited `S' => <>q` of `p` and `q` as SF1's third premise: `q` comes where
`p` holds from some state on, by the claim of the behavior from there. -/
def sfEv (l : Live) (p q : Expr) (evs : List (String × Ev)) : Option String :=
  evs.findSome? fun (f, l') => do
    if !(sameE l'.p p && sameE l'.q q) then none else
    let args ← l'.hyps.mapM fun h => do
      let (_, n) ← l.hyps.find? fun u => u.1 == h.1
      if n == "Hb" then pure "(fun k => Hb (i + k))" else
      let k ← (n.drop 1).toString.toNat?
      let fr ← l.fair[k]?
      let suf := if fr.strong then "Model.SF_suffix i" else "Model.WF_suffix i"
      pure (if fr.bound.isSome then s!"(fun u hu => {suf} ({n} u hu))" else s!"({suf} {n})")
    some (s!"(fun i hall => (h_{f} (fun k => b (i + k)) {" ".intercalate args} (fun k => hall (i + k) (Nat.le_add_right _ _))).elim " ++
      "fun j h => ⟨i + j, Nat.le_add_right _ _, h⟩)")

/-- The proof of a liveness step from the cited steps: implication, WF1,
SF1, transitivity or disjunction; else none. A cited leads-to step may
assume less than the goal does: an `Init` or fairness fewer. -/
def liveProof (l : Live) (facts : List (String × Expr)) (lives : List (String × Live))
    (evs : List (String × Ev)) (consts : List String) : Option String := do
  let same := sameE
  let find (c : Expr) := (facts.find? fun (_, c') => same c' c).map (·.1)
  let hs := " ".intercalate (l.hyps.map (·.2))
  let uhu := if l.bound.isSome then "u hu " else ""
  let intro := s!"intro b {hs} {uhu}k hk\n  "
  let sameB (a b : Option (String × Expr)) := match a, b with
    | none, none => true
    | some (x, s), some (y, t) => x == y && same s t
    | _, _ => false
  -- a cited `S' => (P ~> Q)`, each of whose assumptions the goal has: it, applied to them
  let args (l' : Live) : Option String :=
    if !same l'.n l.n || !same l'.v l.v || !sameB l'.bound l.bound then none else
    let pick (h : String × String) : Option String := (l.hyps.find? fun (u : String × String) => u.1 == h.1).map Prod.snd
    (l'.hyps.mapM pick).map (" ".intercalate ·)
  let mine : List (String × Live) := lives.filterMap fun (f, l') => (args l').map fun a => (s!"{f} b {a} {uhu}", l')
  let lt (p q : Expr) := (mine.find? fun (_, l') => same l'.p p && same l'.q q).map (·.1)
  -- of `\A y \in s : WF_v(A)`, that of one element `t` of `s`: the claim's own `t \in s`,
  -- by another name, or a constant `t` a cited step gives is in `s`
  let insts : List (Fair × String × String) := (l.fair.zipIdx.flatMap fun (f, k) => match f.bound with
    | none => []
    | some (y, s) =>
      let fresh (t : String) := !(Spec.Model.allNames f.v).contains y && !(Spec.Model.allNames f.v).contains t &&
        (t == y || !(Spec.Model.allNames f.a).contains t) && !f.a.binders.contains t && !f.a.binders.contains y
      let a' (t : String) := f.a.renameTo y t
      let fair := if f.strong then "SF" else "WF"
      let den (t : String) (rho : String) := s!"M.den {rho} ({exprLit (a' t)})"
      let ren := "(by simp [Expr.renameTo, Expr.rename])"
      let side := "(by decide +kernel) (by decide +kernel) (by decide +kernel)"
      match l.bound with
      | some (t, s') =>
        if t == y || !same s s' || !fresh t then [] else
        let rho := s!"({boundScope t})"
        [({ f with a := a' t, bound := some (t, s') }, s!"G{k}",
          s!"have G{k} : ∀ u, {(memText s).replace "SEM" "M.den (S M c) "} → M.{fair} ({den t rho}) (M.den {rho} ({exprLit f.v})) b := fun u hu => by\n" ++
          s!"    rw [den_elem (ρ := {rho}) (ρ0 := S M c) (y := {y.quote}) (t := {t.quote}) (a := {exprLit f.a}) (a' := {exprLit (a' t)}) {ren} (e := fun _ => u) (by simp [List.lookup]) " ++
          s!"(fun z hz _ => lookup_other hz {"(by decide +kernel)"}) {side},\n      " ++
          s!"den_other (t := {t.quote}) (y := {y.quote}) (e := {exprLit f.v}) (by decide +kernel) (by decide +kernel)]\n    exact F{k} u hu\n  ")]
      | none => facts.filterMap fun (g, cl) => match cl with
        | .op "\\in" [.name t, s'] =>
          if !same s s' || !consts.contains t || !fresh t then none else
          some ({ f with a := a' t, bound := none }, s!"G{k}_{g}",
            s!"have G{k}_{g} : M.{fair} ({den t "(S M c)"}) (M.den (S M c) ({exprLit f.v})) b := by\n" ++
            s!"    rw [den_elem (ρ := S M c) (ρ0 := S M c) (y := {y.quote}) (t := {t.quote}) (a := {exprLit f.a}) (a' := {exprLit (a' t)}) {ren} (const_{leanName t} M c) (fun _ _ _ => rfl) {side},\n" ++
            s!"      den_skip (y := {y.quote}) (w := .exp fun _ => c.val {t.quote}) (e := {exprLit f.v}) (by decide +kernel)]\n" ++
            s!"    exact F{k} (c.val {t.quote}) (mem_const (const_{leanName t} M c) " ++
            s!"(by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide)) " ++
            s!"(S_none M c \"\\\\in\" (by decide +kernel)) h_{g})\n  ")
        -- or a literal, `A` an operator applied to `y`
        | .op "\\in" [t, s'] =>
          let value := match t with
            | .int n => some s!"M.ofInt ({n})"
            | .str str => some s!"M.str {str.quote}"
            | _ => none
          match value, f.a with
          | some value, .op o args =>
            if !same s s' || (Spec.Model.allNames f.v).contains y || o == y || !args.all (Spec.Model.litOk y) then none else
            let a' := Expr.op o (args.map (Spec.Model.litArg y t))
            let val := s!"(u := {value}) "
            some ({ f with a := a', bound := none }, s!"G{k}_{g}",
              s!"have G{k}_{g} : M.{fair} (M.den (S M c) ({exprLit a'})) (M.den (S M c) ({exprLit f.v})) b := by\n" ++
              s!"    rw [den_lit (ρ := S M c) (y := {y.quote}) (o := {o.quote}) (t := {exprLit t}) {val}(args := [{", ".intercalate (args.map exprLit)}]) " ++
              s!"(a' := {exprLit a'}) (by simp [litArg]) rfl (fun _ => by rw [Model.den]) (by decide +kernel) (by decide +kernel),\n" ++
              s!"      den_skip (y := {y.quote}) (w := .exp fun _ => {value}) (e := {exprLit f.v}) (by decide +kernel)]\n" ++
              s!"    exact F{k} ({value}) (mem_lit (t := {exprLit t}) (u := {value}) (by rw [Model.den]) " ++
              s!"(by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide)) " ++
              s!"(S_none M c \"\\\\in\" (by decide +kernel)) h_{g})\n  ")
          | _, _ => none
        | _ => none)
  let fairs : List (Fair × String) := l.fair.zipIdx.map (fun (f, k) => (f, s!"F{k}")) ++ insts.map fun (f, n, _) => (f, n)
  -- the instances a proof uses, before it
  let haves (n : String) := ((insts.find? fun (_, m, _) => m == n).map fun (_, _, h) => h).getD ""
  -- of each `x \in s`: WF1 or SF1 of a fairness condition of each, premises of each
  if let some (x, s) := l.bound then
    let all (e : Expr) := find (.bind .all x s e)
    let progress := fairs.findSome? fun (f, n) => if !same f.v l.v || !sameB f.bound l.bound then none else do
      let f1 ← all (.op "=>" [.op "/\\" [l.p, .op "[A]_" [l.n, l.v]], .op "\\/" [.op "'" [l.p], .op "'" [l.q]]])
      let f2 ← all (.op "=>" [.op "/\\" [l.p, .op "<<A>>_" [.op "/\\" [l.n, f.a], l.v]], .op "'" [l.q]])
      let f3 ← all (.op "=>" [l.p, .op "ENABLED" [.op "<<A>>_" [f.a, l.v]]])
      some (s!"intro b {hs}\n  {haves n}exact {if f.strong then "sf1a" else "wf1a"} M c (by decide +kernel) (by decide +kernel) " ++
        s!"(by decide +kernel) (by decide +kernel) h_{f1} h_{f2} h_{f3} b Hb {n}")
    if let some pf := progress then return pf
  -- P => Q
  if let some f := (if l.bound.isSome then none else find (.op "=>" [l.p, l.q])) then
    return s!"{intro}exact imp_lt M c h_{f} b k hk"
  -- WF1 or SF1, of a fairness condition on `<<A>>_v`
  let progress := fairs.findSome? fun (f, n) =>
    let (st, v', a) := (f.strong, f.v, f.a)
    if !same v' l.v || f.bound.isSome || l.bound.isSome then none else do
    let f1 ← find (.op "=>" [.op "/\\" [l.p, .op "[A]_" [l.n, l.v]], .op "\\/" [.op "'" [l.p], .op "'" [l.q]]])
    let f2 ← find (.op "=>" [.op "/\\" [l.p, .op "<<A>>_" [.op "/\\" [l.n, a], l.v]], .op "'" [l.q]])
    let en := Expr.op "ENABLED" [.op "<<A>>_" [a, l.v]]
    let pre := s!"{intro}{haves n}exact {if st then "sf1" else "wf1"} M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2}"
    match find (.op "=>" [l.p, en]) with
    | some f3 => some s!"{pre} h_{f3} b Hb {n} k hk"
    | none => if !st then none else match lt l.p en with
      | some f3 => some s!"{intro}{haves n}exact sf1lt M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2} b Hb {n} (h_{f3}) k hk"
      | none => do
        let h3 ← sfEv l l.p en evs
        some (s!"{intro}{haves n}exact progress M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2} b Hb " ++
          s!"(Model.fair_sf_from {h3} {n}) k hk")
  if let some pf := progress then return pf
  -- P ~> R, R ~> Q
  let trans := mine.findSome? fun (f1, l1) => if !same l1.p l.p then none else
    (lt l1.q l.q).map fun f2 => s!"{intro}obtain ⟨j, hj, hr⟩ := h_{f1} k hk\n  " ++
      s!"obtain ⟨j', hj', hq⟩ := h_{f2} j hr\n  exact ⟨j', Nat.le_trans hj hj', hq⟩"
  if let some pf := trans then return pf
  -- P1 ~> Q, P2 ~> Q
  if l.bound.isSome then none
  let (p1, p2) ← match l.p with
    | .op "\\/" [p1, p2] => some (p1, p2)
    | _ => none
  let f1 ← lt p1 l.q
  let f2 ← lt p2 l.q
  return s!"{intro}rcases or_lt M c (by decide +kernel) b k hk with hk | hk\n  " ++
    s!"· exact h_{f1} k hk\n  · exact h_{f2} k hk"

/-- `Init /\ [][N]_v => AInit /\ [][AN]_w` of the claim (`Init /\ [][N]_v`
of more conjuncts, its fairness, too), its names unfolded where they must
be: `(Init, N, v, AInit, AN, w)`. -/
def refShape (m : Module) (e : Expr) (ok : String → Bool := fun _ => true) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  match unfoldTop m ok e with
  | .op "=>" [s, g] => do
    let box (cs : List Expr) := cs.findSome? fun | .op "[]" [.op "[A]_" [n, v]] => some (n, v) | _ => none
    let one (cs : List Expr) := match cs.filter (!hasTemporal ·) with | [i] => some i | _ => none
    let cs := conjuncts m ok s
    let ds := conjuncts m ok g
    let (n, v) ← box cs
    let (an, w) ← box ds
    let i ← one cs
    let ai ← one ds
    if ds.length != 2 || [n, v, an, w].any hasTemporal then none else some (i, n, v, ai, an, w)
  | _ => none

/-- Of the cited steps, the four refinement needs: `i => ai`, `i => I`,
`I /\ [n]_v => I'`, `I /\ [n]_v => [an]_w`. -/
def refOf (facts : List (String × Expr)) (i n v ai an w : Expr) : Option (Expr × String × String × String × String) := do
  let find (c : Expr) := (facts.find? fun (_, c') => sameE c' c).map (·.1)
  let f1 ← find (.op "=>" [i, ai])
  facts.findSome? fun (f2, c2) => match c2 with
    | .op "=>" [i', I] => if !sameE i' i then none else do
      let f3 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "'" [I]])
      let f4 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "[A]_" [an, w]])
      pure (I, f1, f2, f3, f4)
    | _ => none

/-- The names `e` is defined through, and what they define it as: `vars`, of `vars == <<x, y>>`,
is `[vars]` and `<<x, y>>`. -/
partial def defChain (m : Module) : Expr → List String × Expr
  | .name x => match m.defs.find? (·.1 == x) with
    | some (_, [], d) => let (xs, e) := defChain m d; (x :: xs, e)
    | _ => ([], .name x)
  | e => ([], e)

/-- `ρ` gives none of the operators `os` another meaning: the scope's, of the generated file. -/
def noOps (os : List String) : String :=
  s!"(fun o ho => S_none M c o ((by decide +kernel : ∀ o ∈ {strsLit os}, (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false) o ho))"

/-- The proof that `den w = den v`, of the names `ls` the definitions unfold through. -/
def meantPf (ls : List String) : String :=
  if ls.isEmpty then "rfl" else s!"(by unfold_defs [{", ".intercalate (ls.map fun x => s!"«lookup_{x}»")}])"

/-- Of the cited steps `(name, claim)`, one `a /\\ [n]_v => q`, or `[n]_v /\\ a => q`, of a `q` that `ok`
takes: its proof read at `v`, and `q`. The subscript `w` of the step may be another name of `v` (`meant w v`:
the names they unfold through). -/
def boxStep (meant : Expr → Expr → Option (List String)) (facts : List (String × Expr)) (a n v : Expr)
    (ok : Expr → Bool) : Option (String × Expr) :=
  facts.findSome? fun (f, c) => match c with
    | .op "=>" [.op "/\\" [x, y], q] =>
      if !ok q then none else
      let (box, h) := if sameE x a then (y, s!"h_{f}") else (x, s!"(imp_and_comm {noOps ["=>", "/\\"]} h_{f})")
      match box with
      | .op "[A]_" [n', w] =>
        if (!sameE x a && !sameE y a) || !sameE n' n then none
        else if sameE w v then some (h, q)
        else (meant w v).map fun ls => (s!"(imp_box_sub {noOps ["=>", "/\\", "[A]_"]} {meantPf ls} {h})", q)
      | _ => none
    | _ => none

/-- Of the cited steps `(name, claim)`, the three INV1 needs for
`i /\\ [][n]_v => []p`: `i => I`, `I /\\ [n]_v => I'`, `I => p`. Where `p` is
`I` itself the third need not be a step. Gives `I` and the three proofs. -/
def inv1Of (meant : Expr → Expr → Option (List String)) (facts : List (String × Expr)) (i n v p : Expr) :
    Option (Expr × String × String × String) :=
  facts.findSome? fun (f1, c1) => match c1 with
    | .op "=>" [i', I] => if !sameE i' i then none else do
      let (step2, _) ← boxStep meant facts I n v (sameE · (.op "'" [I]))
      let f3 ← (facts.find? fun (_, c) => sameE c (.op "=>" [I, p])).map (s!"h_{·.1}") <|>
        if sameE I p then some "(fun _ _ => closeE_imp_self (hs := []) (S_none M c \"=>\" (by decide +kernel)) (by simp) _)"
        else none
      pure (I, s!"h_{f1}", step2, f3)
    | _ => none

/-- Where `js` (a cited step and its `J`) are invariants of `i /\\ [][n]_v`, of the cited steps the proof of
`i /\\ [][n]_v => []p` needs, `p` of states: `i => p` and `J /\\ p /\\ [n]_v => p'`. Gives `J`'s step and the two proofs. -/
def invCiteOf (meant : Expr → Expr → Option (List String)) (js facts : List (String × Expr)) (i n v p : Expr) :
    Option (String × String × String) :=
  js.findSome? fun (j, J) => do
    let (f1, _) ← facts.find? fun (_, c) => sameE c (.op "=>" [i, p])
    let (step2, _) ← boxStep meant facts (.op "/\\" [J, p]) n v (sameE · (.op "'" [p]))
    pure (j, s!"h_{f1}", step2)

/-- `a` and `b` are the same action, of subscripts meaning the same: the names they unfold through. -/
def meantAction (meant : Expr → Expr → Option (List String)) : Expr → Expr → Option (List String)
  | .op "[A]_" [a, v], .op "[A]_" [b, w] => if sameE a b then meant v w else none
  | a, b => if sameE a b then some [] else none

/-- Where `js` are invariants of `Init /\\ [][n]_v`, of the cited steps the proof of `[]a` needs, `a` the action
`[A]_w` of a cited `J /\\ [n]_v => [A]_w`. Gives `J`'s step, the step and the proof that its action is `a`. -/
def boxCiteOf (meant : Expr → Expr → Option (List String)) (js facts : List (String × Expr)) (n v a : Expr) :
    Option (String × String × String) :=
  js.findSome? fun (j, J) => do
    let (step, q) ← boxStep meant facts J n v fun q => (meantAction meant q a).isSome
    let ls ← meantAction meant q a
    pure (j, step, meantPf ls)

/-- A goal: its Lean name, the TLA⁺ step, the facts it may use (the Lean
names of the goals they are), the definitions it may unfold, and its
claim. -/
structure Goal where
  name : String
  text : String
  facts : List String
  defs : List String
  claim : Expr

/-- The Lean names of the goals of the facts `fs`. -/
def factNames (known : List (String × String)) (fs : List Fact) : List String :=
  fs.filterMap fun
    | .step l => known.lookup l
    | .name x => known.lookup x

/-- The Lean name of the goal that proves a claim, its own `n`, of the proof `pf`:
of steps, their QED's. -/
partial def provedBy (n : String) : Proof → String
  | .steps ss => match ss.findSome? fun | .qed _ pf => some pf | _ => none with
    | some pf => provedBy s!"{n}_qed" pf
    | none => s!"{n}_qed"
  | _ => n

/-- The name of the goal of the QED of the steps after step `n`, of the proof
`pf`: that of `n`'s own steps is `n_qed` already. -/
def restQed (n : String) : Proof → String
  | .steps _ => s!"{n}_rest"
  | _ => s!"{n}_qed"

mutual
/-- The goals of a proof of `claim` of the context `hs` (`closeE`), its
Lean name `base`, the facts known being `known` (a label or name, and its
goal's Lean name), and `USE`d being the facts `uf` and the definitions
`ud`. -/
partial def proofGoals (base : String) (known : List (String × String)) (uf ud : List String)
    (hs : List Hyp) (claim : Expr) (text : String) : Proof → List Goal
  | .steps ss => stepsGoals base s!"{base}_qed" known uf ud hs claim text ss
  | .by_ fs ds =>
    let facts := (uf ++ factNames known fs).eraseDups
    [{ name := base, text, claim := closeE hs claim, facts, defs := (ud ++ ds).eraseDups }]
  | _ => [{ name := base, text, claim := closeE hs claim, facts := uf, defs := ud }]

/-- The goals of the steps `ss` of a proof of `claim` of the context `hs`,
the goal of their QED named `qed`. -/
partial def stepsGoals (base qed : String) (known : List (String × String)) (uf ud : List String)
    (hs : List Hyp) (claim : Expr) (text : String) : List ProofStep → List Goal
  | [] => []
  | st :: ss =>
    -- a label again, as `<1>` alone is: a Lean name of its own
    let nameOf (l : String) :=
      let k := known.countP (·.1 == l)
      s!"{base}_{leanName l}" ++ if k == 0 then "" else s!"_u{k + 1}"
    -- the fact of a step of no label of its own, `<1>`, which no `BY` can
    -- name, the steps after it use; `~` marks it a late fact (`goalsLean`)
    let goals (l : String) (hs' : List Hyp) (e : Expr) (t : String) (pf : Proof) :=
      let n := nameOf l
      let uf' := if l.endsWith ">" then uf ++ ["~" ++ provedBy n pf] else uf
      proofGoals n known uf ud hs' e s!"{l}. {t}" pf ++
        stepsGoals base qed ((l, provedBy n pf) :: known) uf' ud hs claim text ss
    let after (l : String) (c : Expr) (t : String) (pf : Proof) (hs' : List Hyp) (e : Expr) :=
      let n := nameOf l
      let sq := restQed n pf
      let rest := stepsGoals base sq ((l, provedBy n pf) :: known) uf ud (hs ++ hs') e text ss
      proofGoals n known uf ud hs c s!"{l}. {t}" pf ++
        rest ++ match ss.findSome? fun | .qed _ pf => some pf | _ => none with
        | some qpf =>
          let facts := (uf ++ [provedBy n pf, provedBy sq qpf]).eraseDups
          [{ name := qed, text := "QED of " ++ text, claim := closeE hs claim, defs := ud, facts := facts }]
        | none => []
    match st with
    | .claim l e pf => goals l hs e ((print e).getD "?") pf
    | .assume l hs' g pf => goals l (hs ++ hs') g s!"ASSUME ... PROVE {(print g).getD "?"}" pf
    | .case_ l p pf => goals l (hs ++ [.fact p]) claim s!"CASE {(print p).getD "?"}" pf
    -- a step `st` of the context `hs` and the steps after it of `hs ++ hs'`,
    -- their goal `e`: `claim` of the two
    | .suffices l hs' e pf => after l (.op "=>" [closeE hs' e, claim]) s!"SUFFICES {(print e).getD "?"}" pf hs' e
    -- `PICK x \in s : p`: `\E x \in s : p`, the steps after it of such an `x`
    | .pick l xs p pf =>
      after l (xs.foldr (fun (x, s) e => .bind .ex x s e) p) s!"PICK {", ".intercalate (xs.map (·.1))}" pf
        (xs.map (fun (x, s) => .new x s) ++ [.fact p]) claim
    | .qed l pf => proofGoals qed known uf ud hs claim s!"{l} QED of {text}" pf
    | .use _ fs ds => stepsGoals base qed known (uf ++ factNames known fs) (ud ++ ds) hs claim text ss
    | .hide _ fs ds =>
      let hid := factNames known fs
      stepsGoals base qed known (uf.filter (!hid.contains ·)) (ud.filter (!ds.contains ·)) hs claim text ss
    -- `TAKE x \in s` of `\A x \in s : g`: the steps after it of such an `x`, their goal `g`
    | .take _ xs =>
      let rec peel : List (String × Expr) → Expr → Option Expr
        | [], g => some g
        | (x, s) :: xs, .bind .all y s' g => if x == y && sameE s s' then peel xs g else none
        | _, _ => none
      match peel xs claim with
      | some g => stepsGoals base qed known uf ud (hs ++ xs.map fun (x, s) => .new x s) g text ss
      | none => stepsGoals base qed known uf ud hs claim text ss
    -- `HAVE e` of `e' => g`: `e` of `e'`, the steps after it of `e'`, their goal `g`
    | .have_ l e pf => match claim with
      | .op "=>" [e', g] =>
        let n := nameOf l
        proofGoals n known uf ud (hs ++ [.fact e']) e s!"{l}. HAVE {(print e).getD "?"}" pf ++
          stepsGoals base qed ((l, provedBy n pf) :: known) uf ud (hs ++ [.fact e']) g text ss
      | _ => stepsGoals base qed known uf ud hs claim text ss
    -- `WITNESS d` of `\E x \in s : p`: `d \in s`, the steps after it of `x \in {d}`,
    -- their goal `p`
    | .witness _ [] _ => stepsGoals base qed known uf ud hs claim text ss
    | .witness l (w :: ws) pf => match claim with
      | .bind .ex x s p =>
        let any := sameE s (.name "$any")
        -- `WITNESS d \in t`, `t` the set the goal's `x` is in
        let d := match any, w with
          | false, .op "\\in" [d, t] => if sameE s t then some d else none
          | _, _ => some w
        match d with
        | none => stepsGoals base qed known uf ud hs claim text ss
        | some d =>
          let n := nameOf l
          let sq := restQed n pf
          let member := Expr.op "\\in" [d, s]
          let hs' := [Hyp.new x (.op "{}" [d])]
          let known := if any then known else (l, provedBy n pf) :: known
          let rest := stepsGoals base sq known uf ud (hs ++ hs') p text (.witness (l ++ "w") ws pf :: ss)
          (if any then [] else proofGoals n known uf ud hs member s!"{l}. WITNESS {(print d).getD "?"}" pf) ++
            rest ++ match ss.findSome? fun | .qed _ pf => some pf | _ => none with
            | some qpf =>
              let facts := (uf ++ (if any then [] else [provedBy n pf]) ++
                [if ws.isEmpty then provedBy sq qpf else sq]).eraseDups
              [{ name := qed, text := "QED of " ++ text, claim := closeE hs claim, defs := ud, facts := facts }]
            | none => []
      | _ => stepsGoals base qed known uf ud hs claim text ss
    | .other .. | .define .. => stepsGoals base qed known uf ud hs claim text ss
end

/-- `c = closeE hs g`, `c1 = closeE hs (\E xs : p)` and
`c2 = closeE hs (\A xs : p => g)`, `g` of none of `xs`: `(hs, xs, p, g)`. -/
partial def pickOf (c c1 c2 : Expr) : Option (List Hyp × List (String × Expr) × Expr × Expr) :=
  match binds c1 c2 with
  | some (x :: xs, p) => some ([], x :: xs, p, c)
  | _ => peel
where
  binds : Expr → Expr → Option (List (String × Expr) × Expr)
    | p, .op "=>" [p', g] => if sameE p p' && sameE g c then some ([], p) else none
    | .bind .ex x s p, .bind .all x' s' q =>
      if x == x' && sameE s s' && !(Spec.Model.allNames c).contains x then
        (binds p q).map fun (xs, p) => ((x, s) :: xs, p) else none
    | _, _ => none
  peel := match c, c1, c2 with
    | .op "=>" [h, c], .op "=>" [h1, c1], .op "=>" [h2, c2] =>
      if sameE h h1 && sameE h h2 then (pickOf c c1 c2).map fun (hs, r) => (.fact h :: hs, r) else none
    | .bind .all y s c, .bind .all y1 s1 c1, .bind .all y2 s2 c2 =>
      if y == y1 && y == y2 && sameE s s1 && sameE s s2 then
        (pickOf c c1 c2).map fun (hs, r) => (.new y s :: hs, r) else none
    | _, _, _ => none

/-- `c = closeE hs (\E x \in s : p)`, `c2 = closeE hs (\A x \in {d} : p)` and,
`s` a set, `c1 = closeE hs (d \in s)`: `(hs, x, s, d, p)`. -/
partial def witnessOf (c : Expr) (c1 : Option Expr) (c2 : Expr) : Option (List Hyp × String × Expr × Expr × Expr) :=
  match c, c2 with
  | .bind .ex x s p, .bind .all x' (.op "{}" [d]) p' =>
    let any := sameE s (.name "$any")
    let member := match c1 with
      | some c1 => !any && sameE c1 (.op "\\in" [d, s])
      | none => any
    if x == x' && sameE p p' && member then some ([], x, s, d, p) else peel
  | _, _ => peel
where
  peel := match c, c2 with
    | .op "=>" [h, c], .op "=>" [h2, c2] => do
      let c1 ← match c1 with
        | none => some none
        | some (.op "=>" [h1, c1]) => if sameE h h1 then some (some c1) else none
        | _ => none
      if sameE h h2 then (witnessOf c c1 c2).map fun (hs, r) => (.fact h :: hs, r) else none
    | .bind .all y s c, .bind .all y2 s2 c2 => do
      let c1 ← match c1 with
        | none => some none
        | some (.bind .all y1 s1 c1) => if y == y1 && sameE s s1 then some (some c1) else none
        | _ => none
      if y == y2 && sameE s s2 then (witnessOf c c1 c2).map fun (hs, r) => (.new y s :: hs, r) else none
    | _, _ => none

/-- `c = closeE hs (a => a)`: `(hs, a)`. -/
partial def selfOf (c : Expr) : Option (List Hyp × Expr) :=
  let same := sameE
  match c with
  | .op "=>" [a, b] => if same a b then some ([], a) else (selfOf b).map fun (hs, a') => (.fact a :: hs, a')
  | .bind .all x s b => (selfOf b).map fun (hs, a) => (.new x s :: hs, a)
  | _ => none

/-- `c = closeE hs g`, `c1 = closeE hs (a => g)` and `c2 = closeE hs a`:
`(hs, a, g)`, for modus ponens of a context. -/
partial def mpOf (c c1 c2 : Expr) : Option (List Hyp × Expr × Expr) :=
  let same := sameE
  if same c1 (.op "=>" [c2, c]) then some ([], c2, c) else
  match c, c1, c2 with
  | .op "=>" [h, c], .op "=>" [h1, c1], .op "=>" [h2, c2] =>
    if same h h1 && same h h2 then (mpOf c c1 c2).map fun (hs, a, g) => (.fact h :: hs, a, g) else none
  | .bind .all x s c, .bind .all x1 s1 c1, .bind .all x2 s2 c2 =>
    if x == x1 && x == x2 && same s s1 && same s s2 then
      (mpOf c c1 c2).map fun (hs, a, g) => (.new x s :: hs, a, g) else none
  | _, _, _ => none

/-- The name of the lemma that unfolds `x`. -/
def lookupName (x : String) : String := s!"«lookup_{x}»"

/-- Whether goal `g` unfolds `x`: one of its `DEF`s, or what an instance
substitutes for a constant or variable (`I!$c`), no definition. -/
def unfolds (g : Goal) (x : String) : Bool := g.defs.contains x || x.contains '$'

/-- The names `seed` has, and those the definitions of `D` of each of them mention, in turn. -/
def reachedFrom (D : List (String × List String × Expr)) (seed : List String) : List String :=
  Spec.Model.fixpoint (fun (ns : List String) => (ns ++ ns.flatMap fun x =>
    ((D.find? (·.1 == x)).map fun q => Spec.Model.allNames q.2.2).getD []).eraseDups) (D.length + 1) seed

/-- The definitions without parameters that `g`'s unfolded definitions use, of an interval that
reaches no variable: `ProcSet == 1..N`. `DEF` leaves them as names, which `tla` reads at the
step's two states as two terms, though they mean one set: `tla_rigid`. -/
def rigidUses (D : List (String × List String × Expr)) (vars : List String) (g : Goal) : List String :=
  let reached := reachedFrom D (D.map (·.1) |>.filter (unfolds g))
  D.filterMap fun (x, ps, e) => match e with
    | .op ".." _ => if ps.isEmpty && !unfolds g x && reached.contains x && rigidIn D vars e then some x else none
    | _ => none

/-- The names a step of a module with instances `D` unfolds for its substitutions: what an
instance substitutes (`I!$c`), and a name that one of them mentions, as the step's
`I!c` and its cited facts' `c` are then one. -/
def substitutedNames (D : List (String × List String × Expr)) : List String :=
  let subs := D.filter fun (y, _, _) => y.contains '$'
  (D.map (·.1)).filter fun x => x.contains '$' || subs.any fun (_, _, d) => mentions? x d

/-- The constants of `m` and of the modules it extends, as `flatPlain`
orders their definitions; their operator constants; their assumptions. -/
def allConsts (mods : List Module) : Nat → Module → List String × List (String × Nat) × List Expr
  | 0, _ => ([], [], [])
  | n + 1, m =>
    let ext := m.extends_.map fun x => match mods.find? (·.name == x) with
      | some e => allConsts mods n e
      | none => ([], [], [])
    (ext.flatMap (·.1) ++ m.consts, ext.flatMap (·.2.1) ++ m.arities, ext.flatMap (·.2.2) ++ m.assumes)

/-! ## A liveness theorem of `toLtl`'s formula

`<Thm>_spec`: the formula `toLtl` writes of the theorem, in the checker's
context of the module's definitions, its constants given any values, is
satisfied by each behavior. Its proof follows the claim as `toLtl` does (`Spec/ToLtl.lean`),
so it is written only where each of its steps is known to check: what is
temporal, and what is folded, are computed here, on that world. -/

/-- The state variables of the module and of those it extends. -/
def allVars (mods : List Module) : Nat → Module → List String
  | 0, _ => []
  | n + 1, m => (m.extends_.flatMap fun x => ((mods.find? (·.name == x)).map (allVars mods n)).getD []) ++ m.vars

/-- A proof of `Hot` for `e`, and the definitions it goes through. -/
partial def hotProof (γ : Ctx) (T : List String) (fuel : Nat) (e : Expr) : Option (String × Nat) :=
  if fuel == 0 then none else match e with
  | .op o args =>
    if temporalOps.contains o then some (".op (n := 0) (by decide)", 0) else match args with
    | [a, b] => if temporal γ [] 64 a then
        (hotProof γ T (fuel - 1) a).map fun (p, n) => (s!".left (by decide) ({p})", n)
      else if calm T a then
        (hotProof γ T (fuel - 1) b).map fun (p, n) => (s!".right (by decide) (by decide +kernel) ({p})", n)
      else none
    | _ => none
  | .name x =>
    let at_ (d : Expr) (op : Bool) := if !T.contains x then none else
      (hotProof γ T (fuel - 1) d).map fun (p, n) =>
        (s!".name (d := {exprLit d}) (by decide +kernel) (by decide) ({if op then ".inr" else ".inl"} (lk _ _ rfl)) ({p})", n + 1)
    match γ.lookup [] x with
    | some (.expr d []) => at_ d false
    | some (.op [] d []) => at_ d true
    | _ => none
  | _ => none

/-- The `Writes` term of a claim of the form `l`; the pattern that takes
apart what it assumes; and `_steps`'s arguments, each with its place. -/
partial def writesProof (γ : Ctx) (T : List String) (closed : String) (l : Live) (fuel : Nat) (e : Expr) :
    Option (String × String × List (Nat × String)) := do
  if fuel == 0 then none
  let calmP := "(temporal_calm calm_world (by decide +kernel) 64)"
  let reads := s!"(reads_of_atom (nf _ _ (by {closed})) (hr _ (fun _ h => by simp at h)))"
  let calmAtom (a : Expr) : Bool := calm T a && !γ.constLevel 100 [] a &&
    (match a with | .op "ENABLED" _ => false | _ => true)
  if !temporal γ [] 64 e then
    -- `Init`
    if !calmAtom e || !(l.init.any (sameE e)) then none
    return (s!"(writes_atom {calmP} {reads})", "H0", [(0, "(atom_sat.1 H0)")])
  -- `\A x \in s : WF_v(a)`, `s` a constant: of each of its values `w`
  if let .bind .all x set (.op o [v, a]) := e then
    if o != "WF_" && o != "SF_" then none
    let k ← l.fair.findIdx? fun f => f.bound.any (fun (y, t) => y == x && sameE t set) &&
      f.strong == (o == "SF_") && sameE f.v v && sameE f.a a
    if !calm T v || !calm T a || !sameE a.unmark a || (enabledMarks (.op "<<A>>_" [a, v])).isSome then none
    let (rule, sat) := if o == "SF_" then ("writes_sf_den", "sf_sat") else ("writes_wf_den", "wf_sat")
    let none_ (y : String) := s!"(S_none M _ {y.quote} (by decide +kernel))"
    let lk (y : String) := s!"(lk_in {x.quote} w {y.quote} rfl rfl)"
    return (s!"(writes_all (x := {x.quote}) (s := {exprLit set}) h_v_{l.key set} " ++
      s!"(temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => {rule} " ++
      s!"(Δ := ({x.quote}, .exp fun _ => M.ofVal ι w) :: S M c) {(none_ "ENABLED").replace "M _" "M c"} {(none_ "<<A>>_").replace "M _" "M c"} " ++
      s!"(hr_in [({x.quote}, .val w)]) rfl rfl {lk "ENABLED"} {lk "<<A>>_"}))", s!"F{k}",
      [(2 + k, s!"((forall_set h ι hA_{l.key set} _).1 (fun w hw => {sat}.1 (F{k} w hw)))")])
  let hot ← (hotProof γ T 64 e).map fun (p, _) => s!"(temporal_hot calm_world ({p}) (by decide))"
  match e with
  | .name x => match γ.lookup [] x with
    | some (.expr d []) | some (.op [] d []) =>
      let side := match γ.lookup [] x with | some (.expr ..) => ".inl" | _ => ".inr"
      let (t, pat, args) ← writesProof γ T closed l (fuel - 1) d
      return (s!"(writes_name {hot} ({side} (lk _ _ rfl)) {t})", pat, args)
    | _ => none
  | .op "/\\" [a, b] =>
    let (ta, pa, xa) ← writesProof γ T closed l (fuel - 1) a
    let (tb, pb, xb) ← writesProof γ T closed l (fuel - 1) b
    return (s!"(writes_and {hot} {ta} {tb})", s!"⟨{pa}, {pb}⟩", xa ++ xb)
  | .op "[]" [a] =>
    if !calmAtom a then none
    if !l.noBox && sameE a (.op "[A]_" [l.n, l.v]) then
      return (s!"(writes_box {calmP} {reads})", "Hb", [(1, "(box_sat.1 Hb)")])
    if !(l.ev && sameE a l.p) then none
    return (s!"(writes_box {calmP} {reads})", "HP", [(2 + l.fair.length, "(box_sat.1 HP)")])
  | .op o [v, a] =>
    if o != "WF_" && o != "SF_" then none
    let k ← l.fair.findIdx? fun f => f.strong == (o == "SF_") && f.bound.isNone && sameE f.v v && sameE f.a a
    if !sameE a.unmark a || (enabledMarks (.op "<<A>>_" [a, v])).isSome then none
    let (rule, sat) := if o == "SF_" then ("writes_sf_den", "sf_sat") else ("writes_wf_den", "wf_sat")
    return (s!"({rule} (S_none M _ \"ENABLED\" (by decide +kernel)) (S_none M _ \"<<A>>_\" (by decide +kernel)) " ++
      "hr rfl rfl (lk_none _ rfl) (lk_none _ rfl))", s!"F{k}", [(2 + k, s!"({sat}.1 F{k})")])
  | _ => none

/-- `writesProof` of the whole claim `S => G`, its names unfolded: the
`Writes` term and the proof of what it says of every behavior. `G` is
`P ~> Q`, `[]P`, or of a refinement `ref` (`AInit`, `AN`, `w`) the
conjunction `AInit /\ [][AN]_w`, whose atoms `_steps` may have `inl`ined:
what an instance substitutes (`I!$c`, `substs` their lookups) written as it
is, and so read the same. -/
partial def specProof (γ : Ctx) (T : List String) (closed : String) (l : Live) (steps : String)
    (ref : Option (Expr × Expr × Expr)) (inl : Expr → Expr) (substs : String) (fuel : Nat) (e : Expr) :
    Option (String × String) := do
  if fuel == 0 || !temporal γ [] 64 e then none
  let hot ← (hotProof γ T 64 e).map fun (p, _) => s!"(temporal_hot calm_world ({p}) (by decide))"
  match e with
  | .name x => match γ.lookup [] x with
    | some (.expr d []) | some (.op [] d []) =>
      let side := match γ.lookup [] x with | some (.expr ..) => ".inl" | _ => ".inr"
      let (t, pf) ← specProof γ T closed l steps ref inl substs (fuel - 1) d
      return (s!"(writes_name {hot} ({side} (lk _ _ rfl)) {t})", pf)
    | _ => none
  | .op "=>" [s, g] =>
    let (ts, pat, args) ← writesProof γ T closed l fuel s
    -- the goal, through the names it is written with: its `Writes` term, and
    -- the proof of it of `_steps`'s result
    let ok (a : Expr) := calm T a && !γ.constLevel 100 [] a &&
      (match a with | .op "ENABLED" _ => false | _ => true)
    let c := "(temporal_calm calm_world (by decide +kernel) 64)"
    let r := s!"(reads_of_atom (nf _ _ (by {closed})) (hr _ (fun _ h => by simp at h)))"
    -- an atom of the goal as written, read as `_steps` has it
    let read (a : Expr) := if sameE a (inl a) then r else
      s!"(reads_of_atom (nf _ _ (by {closed})) ((hr _ (fun _ h => by simp at h)).trans " ++
        s!"(by first | (unfold_defs [{substs}]; done) | sorry)))"
    -- a refinement's `AInit`
    let atom (g : Expr) : Option (String × (String → String)) := do
      let (ai, _, _) ← ref
      if !sameE (inl g) ai || !ok g then none
      return (s!"(writes_atom {c} {read g})", fun s => s!"atom_sat.2 ({s}).1")
    let rec goal (fuel : Nat) (g : Expr) : Option (String × (String → String)) := do
      if fuel == 0 then none
      let hot := (hotProof γ T 64 g).map fun (p, _) => s!"(temporal_hot calm_world ({p}) (by decide))"
      if let .bind .all x set (.op "~>" [p, q]) := g then
        if !(l.bound.any fun (y, t) => y == x && sameE t set) || l.ev || !sameE p l.p || !sameE q l.q then none
        -- the atoms, `x` a value `w`
        let ok (a : Expr) := calm T a && !γ.constLevel 100 [(x, .val (.bool true))] a &&
          (match a with | .op "ENABLED" _ => false | _ => true)
        if !ok p || !ok q then none
        let c := "(temporal_calm_values calm_world (Temporal.values_cons Temporal.values_nil _ _) (by decide +kernel) 64)"
        let r := "(reads_of_atom (nf _ _ (by with_unfolding_all rfl)) (hr_in _ _ (fun _ h => by simp at h)))"
        return (s!"(writes_all (x := {x.quote}) (s := {exprLit set}) h_v_{l.key set} " ++
          s!"(temporal_all calm_world (by decide +kernel) (by decide) 64) (fun w _ => writes_leadsTo {c} {c} {r} {r}))",
          fun s => s!"fun w hw => leadsTo_sat.2 ((forall_set h ι hA_{l.key set} _).2 ({s}) w hw)")
      match g with
      | .name x => match γ.lookup [] x with
        | some (.expr d []) | some (.op [] d []) =>
          match hot with
          | some hot =>
            let side := match γ.lookup [] x with | some (.expr ..) => ".inl" | _ => ".inr"
            let (t, pf) ← goal (fuel - 1) d
            return (s!"(writes_name {hot} ({side} (lk _ _ rfl)) {t})", pf)
          | none => atom g
        | _ => none
      | .op "~>" [p, q] =>
        if l.ev || ref.isSome || !sameE p l.p || !sameE q l.q || !ok p || !ok q then none
        return (s!"(writes_leadsTo {c} {c} {r} {r})", fun s => s!"leadsTo_sat.2 ({s})")
      | .op "[]" [p] =>
        let (want, part) := match ref with
          | some (_, an, w) => (Expr.op "[A]_" [an, w], ".2")
          | none => (l.q, "")
        if l.ev || !sameE (inl p) want || !ok p then none
        return (s!"(writes_box {c} {read p})", fun s => s!"box_sat.2 ({s}){part}")
      | .op "<>" [q] =>
        if !l.ev || !sameE q l.q || !ok q then none
        return (s!"(writes_eventually {c} {r})", fun s => s!"ev_sat.2 ({s})")
      | .op "/\\" [a, b] =>
        if ref.isNone then none
        let (ta, pa) ← goal (fuel - 1) a
        let (tb, pb) ← goal (fuel - 1) b
        return (s!"(writes_and {← hot} {ta} {tb})", fun s => s!"⟨{pa s}, {pb s}⟩")
      | _ => atom g
    let (tg, goalPf) ← goal fuel g
    let args := args.toArray.qsort (·.1 < ·.1) |>.toList
    let want := (if l.init.isSome then [0] else []) ++ (if l.noBox then [] else [1]) ++
      (List.range l.fair.length).map (2 + ·) ++ (if l.ev then [2 + l.fair.length] else [])
    if args.map (·.1) != want then none
    return (s!"(writes_imp {hot} {ts} {tg})",
      s!"fun b {pat} => {goalPf s!"{steps} b {" ".intercalate (args.map (·.2))}"}")
  | _ => none

/-- `flat_ok`, `flatOk?` of `m` a part at a time (`flatOk?_parts`): each
instance unit's parts, then the units around them. -/
def flatOkLean (m : Module) : String := Id.run do
  let k := "mods.length"
  let mut out := s!"
theorem fm_defs : fm.defs = D := sameDefs?_sound (by kdecide)

theorem W_eq : extFlat mods {k} m ++ (units m).flatMap (unitDefs mods {k} m) = D := sameDefs?_sound (by kdecide)
"
  -- `units m` cut at its instances, and the definitions before each
  let us := Spec.Model.units m
  let cuts := us.zipIdx.filterMap fun | (.inr _, p) => some p | _ => none
  let seg (a b : Nat) := s!"(((units m).drop {a}).take {b - a})"
  let mut before := s!"(extFlat mods {k} m)"
  let mut start := 0
  let mut shape := ""
  let mut proof := ""
  for (p, j) in cuts.zipIdx do
    let D := s!"({before} ++ {seg start p}.flatMap (unitDefs mods {k} m))"
    let n' := s!"(hideLocals F{j})"
    let part (name claim : String) := s!"theorem I{j}_{name} : {claim} = true := by kdecide\n"
    let decl := s!"({n'}.vars ++ {n'}.consts)"
    let dn := s!"({n'}.defs.map (·.1))"
    let i := s!"I{j}"
    out := out ++ s!"
def I{j} : Instance := m.instances[{j}]'(by decide)
def N{j} : Module := (mods.find? (·.name == I{j}.module)).getD m
def F{j} : Module := okOr (flattenParts mods N{j} [] {k} false) m
theorem F{j}_flat : flattenParts mods N{j} [] {k} false = .ok F{j} :=
  eq_ok_of_isOk (x := flattenParts mods N{j} [] {k} false) m (by kdecide)
theorem I{j}_nodup : {decl}.Nodup := nodup_of_keys (by kdecide)
theorem I{j}_names : {dn}.Nodup := nodup_of_keys (by kdecide)
" ++ part "plain" s!"plain? mods {k} N{j}"
      ++ part "twin" s!"untwinned? mods {k} N{j}"
      ++ part "scoped" s!"scopedFast? mods ((flatPlain mods {k} N{j}).map (·.1)) {k} N{j}"
      ++ part "enabled" s!"sameDefs? (instEnabledAll {i}.module (instXs {i} {n'}) {n'}.defs {n'}.defs) {n'}.defs"
      ++ part "apart" s!"({decl}.all (fun c => !{dn}.contains c) && {decl}.all (fun c => {dn}.all fun x => instInner {i} {n'} c != instPre {i} ++ x))"
      ++ part "kept" s!"({decl}.all (fun c => !instKept {i} c || (!(substNames {i} {n'}).contains c && (isExp? {D} cnames c || unbound? {D} (cnames ++ onames) c && keptFree? {i} {n'} c))) && {decl}.all (fun c => !instKept {i} c || declaredArity mods {k} N{j} c == 0))"
      ++ part "subs" s!"(({decl}.filter (!instKept {i} ·)).all (fun c => (substNames {i} {n'}).all fun z => (instSub {i} {n'} c).1.contains z || !mentions? z (instSub {i} {n'} c).2) && ({decl}.filter (!instKept {i} ·)).all (subOk? mods {k} N{j} {i} {n'} {D} onames))"
      ++ part "later" s!"laterUses? {n'}.defs"
      ++ part "free" s!"freeAll (fun y => {decl}.contains y || (!({decl}.map (instInner {i} {n'})).contains y && bare? {D} (cnames ++ onames) y)) [] {n'}.defs"
      ++ part "untouched" s!"untouched? {i} {n'} [\"@\", \"$self\", \"$any\", \"SelectSeq\"]"
      ++ part "clash" s!"({n'}.defs.all fun q => untouched? {i} {n'} q.2.2.binders && untouched? {i} {n'} q.2.1 && (allNames q.2.2).all fun z => !mentions? z q.2.2 || ({decl} ++ {dn}).contains z || ({decl} ++ {dn}).all fun y => instInner {i} {n'} y != z)"
      ++ part "inner" s!"(instNames mods {k} {i} N{j} {n'}).all bad.contains"
      ++ part "args" s!"(declared mods {k} N{j}).all (fun c => avoids? bad (instEs {i} c))"
      ++ part "drop" s!"dropOk? {D} (earlier m {i}) (instanceDefs {i} {n'}) [] (instanceDefs {i} {n'})"
      ++ s!"theorem I{j}_unit : unitOk? mods {k} (nestOk? mods {k}) bad m {D} cnames onames (.inr I{j}) = true :=
  unitOk?_inst (N := N{j}) (by rfl) F{j}_flat
    (instOk?_parts (by kdecide) I{j}_plain I{j}_twin I{j}_scoped I{j}_enabled I{j}_nodup I{j}_names I{j}_apart
      I{j}_kept I{j}_subs I{j}_later I{j}_free I{j}_untouched I{j}_clash) I{j}_inner I{j}_args I{j}_drop
"
    shape := shape ++ s!"{seg start p} ++ .inr I{j} :: ("
    proof := proof ++ s!"unitsOk?_split (by kdecide) I{j}_unit ("
    before := s!"({D} ++ unitDefs mods {k} m (.inr I{j}))"
    start := p + 1
  let close := String.ofList (List.replicate cuts.length ')')
  return out ++ s!"
theorem units_ok : unitsOk? mods {k} (nestOk? mods {k}) bad m cnames onames (extFlat mods {k} m) (units m) = true := by
  rw [show units m = {shape}((units m).drop {start}){close} from by kernel_rfl]
  exact {proof}(by kdecide){close}

theorem flat_ok : flatOk? mods {k} m fm D cnames onames (.name \"TRUE\") = true :=
  flatOk?_parts bad_eq W_eq fm_defs (by kdecide) units_ok D_nodup D_later_0 (by kdecide) (by kdecide)
"

/-- The modules `once?` reaches below depth `n` of `m`, each with its depth, after the module that
extends it: `once?` of each, one kernel check at a time. -/
def onceLedger (mods : List Module) : Nat → Module → List (Nat × String) → List (Nat × String)
  | 0, _, acc => acc
  | n + 1, m, acc => m.extends_.foldl (fun acc y => match mods.find? (·.name == y) with
      | some e => if acc.contains (n, y) then acc else (n, y) :: onceLedger mods n e acc
      | none => acc) acc

/-- `once?` of a module, from `once?` of what it extends: of each module a theorem of its own, of
each of its definitions one more, as one check of every definition of a module takes some gigabytes. -/
def onceLean (mods : List Module) (m : Module) : String :=
  let L := onceLedger mods (mods.length + 1) m []
  let chain := fun (k : Nat) (nm : String) (stmt : Nat → String) (step : String) (len : Nat) =>
    s!"theorem {nm}_{k}_{len} : {stmt len} := by decide +kernel\n" ++
    "".intercalate ((List.range len).reverse.map fun i => s!"theorem {nm}_{k}_{i} : {stmt i} := {step} (by decide +kernel) {nm}_{k}_{i+1}\n")
  let node := fun (k : Nat) (dx : Nat × String) =>
    let (d, x) := dx
    let len := ((mods.find? (·.name == x)).map (·.defs.length)).getD 0
    let next := if k + 1 == L.length then s!"(onceIn_drop (by decide +kernel))" else s!"O_{k+1}"
    chain k "OA" (fun i => s!"laterUses? ((modDefs mods {x.quote}).drop {i}) = true") "laterUses?_at" len ++
    chain k "OB" (fun i => s!"((modDefs mods {x.quote}).drop {i}).all (onceB? D) = true") "all_at" len ++
    chain k "OC" (fun i => s!"((modDefs mods {x.quote}).drop {i}).all (onceC? D (modOwn mods {d} {x.quote})) = true") "all_at" len ++
    s!"theorem O_{k} : OnceIn mods D (onceL.drop {k}) :=\n  onceIn_at (n := {d - 1}) (x := {x.quote}) (by decide +kernel) OA_{k}_0 OB_{k}_0 OC_{k}_0 (by decide +kernel) {next}\n"
  s!"/-- The modules `m` extends, each with the depth `once?` reaches it at. -/
def onceL : List (_root_.Nat × _root_.String) := [{", ".intercalate (L.map fun (n, x) => s!"({n}, {x.quote})")}]

" ++ (if L.isEmpty then "theorem O_0 : OnceIn mods D (onceL.drop 0) := onceIn_drop (by decide +kernel)\n" else
    "".intercalate ((L.zipIdx.map fun (dx, k) => (k, dx)).reverse.map fun (k, dx) => node k dx)) ++
  "\ntheorem once_ok : once? mods D (mods.length + 1) m = true :=\n  once?_of_kids (L := onceL) (by decide +kernel) (by decide +kernel) O_0\n"
/-- The kernel's cost of a check, as the length of a definition's text times the names it is
checked against; one theorem holds this much at most (about a gigabyte). -/
def checkBudget : Nat := 600000

/-- `P` of each of `n` names `size` costs, each chunk of them a theorem `{nm}_{j}` of its own
(`all_take`), from the name `j`: `stmt j` is its statement; `none` where one check will do. -/
def chunkChain (nm : String) (size n : Nat) (stmt : Nat → String) : Option String :=
  let c := max 1 (checkBudget / max 1 size)
  if n ≤ c then none else
  let starts := (List.range ((n + c - 1) / c)).map (· * c)
  some (s!"theorem {nm}_{starts.length * c} : {stmt (starts.length * c)} := by decide +kernel\n" ++
    "".intercalate (starts.reverse.map fun j => s!"theorem {nm}_{j} : {stmt j} := all_take (c := {c}) (by decide +kernel) {nm}_{j + c}\n"))

/-- `D_later_i` for each definition `i` of `D`, a definition at a time, its names after it a chunk at a time
where one check of them takes some gigabytes. -/
def laterLean (D : List (String × List String × Expr)) : String :=
  s!"theorem D_later_{D.length} : laterUses? (D.drop {D.length}) = true := by decide +kernel\n" ++
  "".intercalate ((D.zipIdx.map fun ((_, _, d), i) => (i, d)).reverse.map fun (i, d) =>
    match chunkChain s!"DL_{i}" (exprLit d).length (D.length - i - 1)
        fun j => s!"((laterNames D {i}).drop {j}).all (laterName? D {i}) = true" with
    | some chain => chain ++ s!"theorem D_later_{i} : laterUses? (D.drop {i}) = true :=
  laterUses?_at (laterAt?_of (by decide +kernel) (by simpa only [List.drop_zero] using DL_{i}_0)) D_later_{i+1}\n"
    | none => s!"theorem D_later_{i} : laterUses? (D.drop {i}) = true := laterUses?_at (by decide +kernel) D_later_{i+1}\n")

/-- `scopedFast?` of `m`, from that of what it extends: of each module `once?` reaches, as `once?` has it
(`onceLean`), its definitions one at a time, each against the names of `N` the module lacks a chunk at a time
where one check takes some gigabytes. -/
def scopedLean (mods : List Module) (m : Module) : String :=
  let L := onceLedger mods (mods.length + 1) m []
  let N := ((flatPlain mods (mods.length + 1) m).map (·.1))
  let NS := "((flatPlain mods (mods.length + 1) m).map (·.1))"
  let node := fun (k : Nat) (dx : Nat × String) =>
    let (d, x) := dx
    let defs := ((mods.find? (·.name == x)).map (·.defs)).getD []
    let F := Spec.Model.scopedFresh N (Spec.Model.modOwn mods d x)
    let next := if k + 1 == L.length then s!"(scopedIn_drop (by decide +kernel))" else s!"SN_{k+1}"
    let defsOf := s!"(modDefs mods {x.quote})"
    let cost := (defs.map fun q => (exprLit q.2.2).length).foldl (· + ·) 0 * F.length
    let defsOk :=
      if cost ≤ checkBudget then s!"theorem SB_{k}_0 : {defsOf}.all (scopedDef? SF_{k}) = true := by decide +kernel\n" else
      s!"theorem SB_{k}_{defs.length} : ({defsOf}.drop {defs.length}).all (scopedDef? SF_{k}) = true := by decide +kernel\n" ++
      "".intercalate ((defs.zipIdx.map fun (q, i) => (i, q)).reverse.map fun (i, q) =>
        let size := (exprLit q.2.2).length
        let at_ := s!"{defsOf}[{i}]?"
        let one := match chunkChain s!"SC_{k}_{i}" size F.length
            fun j => s!"(SF_{k}.drop {j}).all (fun y => ({at_}).all fun q => !mentions? y q.2.2) = true" with
          | some chain => chain ++ s!"theorem SA_{k}_{i} : ({at_}).all (scopedDef? SF_{k}) = true :=
  scopedDef?_of (by simpa only [List.drop_zero] using SC_{k}_{i}_0)\n"
          | none => s!"theorem SA_{k}_{i} : ({at_}).all (scopedDef? SF_{k}) = true := by decide +kernel\n"
        one ++ s!"theorem SB_{k}_{i} : ({defsOf}.drop {i}).all (scopedDef? SF_{k}) = true := all_at SA_{k}_{i} SB_{k}_{i+1}\n")
    s!"def SF_{k} : List _root_.String := {strsLit F}

theorem SF_{k}_eq : scopedFresh {NS} (modOwn mods {d} {x.quote}) = SF_{k} := by decide +kernel
" ++ defsOk ++ s!"theorem SN_{k} : ScopedIn mods {NS} (scopedL.drop {k}) :=
  scopedIn_at (n := {d - 1}) (x := {x.quote}) (by decide +kernel) SF_{k}_eq SB_{k}_0 (by decide +kernel) {next}
"
  s!"/-- The modules `m` extends, each with the depth `scopedFast?` reaches it at. -/
def scopedL : List (_root_.Nat × _root_.String) := [{", ".intercalate (L.map fun (n, x) => s!"({n}, {x.quote})")}]

" ++ (if L.isEmpty then s!"theorem SN_0 : ScopedIn mods {NS} (scopedL.drop 0) := scopedIn_drop (by decide +kernel)\n" else
    "".intercalate ((L.zipIdx.map fun (dx, k) => (k, dx)).reverse.map fun (k, dx) => node k dx)) ++
  s!"\ntheorem scoped_ok : scopedFast? mods {NS} (mods.length + 1) m = true :=
  scopedFast?_of_kids (L := scopedL) (by decide +kernel) (by decide +kernel) SN_0
"

/-- The proof of the goal `n` from those of its facts: of an earlier theorem's
QED (`earlier`), its `_steps`; else of `stmts`, its lemma applied to those of
the facts it takes as hypotheses. -/
def closedTerm (earlier : List (String × String × List String))
    (stmts : List (String × String × List String × String × List String)) : Nat → String → Option String
  | 0, _ => none
  | fuel + 1, n => do
    if let some (b, _) := earlier.find? (·.2.1 == n) then return s!"({b}_steps M c h hA)"
    let (_, _, fs, _) ← stmts.find? (·.1 == n)
    let args ← fs.mapM (closedTerm earlier stmts fuel)
    pure s!"({n} M c h hA{String.join (args.map (" " ++ ·))})"

/-- Whether `body` names the hypothesis of the fact `f`. -/
def namesFact (body f : String) : Bool :=
  (body.splitOn s!"h_{f}").tail.any fun r => !(r.front.isAlphanum || r.front == '_')

/-- The operators of `D` that read their arguments only where they are applied
(`Spec.pw?`, `names` those of the module, its constants and the prelude), each
with the ones before it that do, the latest first; and, of those that also read no
variable, the ones before it that do. A name listed twice (a module extended along two paths) is its first
definition, as `lookup` finds it. -/
def pointwiseOps (names : List String) (D : List (String × List String × Expr)) :
    List (String × List String × List String × Option (List String)) :=
  ((D.foldl (fun acc d => if acc.any (·.1 == d.1) then acc else acc ++ [d]) []).foldl (fun (PA, PB, out) (x, ps, d) =>
    if !ps.isEmpty && Spec.pw? names none (ps ++ PA) d then
      if Spec.pw? names (some Spec.stdNames) (ps ++ PB) d then (x :: PA, x :: PB, out ++ [(x, ps, PA, some PB)])
      else (x :: PA, PB, out ++ [(x, ps, PA, none)])
    else (PA, PB, out))
    (([] : List String), ([] : List String), ([] : List (String × List String × List String × Option (List String))))).2.2

/-- Of each, a proof that it is one, and what `tla_opaque` keeps: of arguments that mean the same at a moment,
it means the same there (`agree_`); of expressions, it means that of their values (`norm_`), or, where it reads no
variable, a function of their values at any moment (`val_`). -/
def pointwiseLean (ops : List (String × List String × List String × Option (List String))) : String :=
  if ops.isEmpty then "" else
  "\n/-- The names a definition may mean: the module's, its constants' and the prelude's. -/\n" ++
  "def defNames : List _root_.String := D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)\n" ++
  "".intercalate (ops.map fun (x, ps, PA, PB) =>
    let chain (fr : String) (pre : String) (P : List String) :=
      match P.head? with
      | some y => s!"(«{pre}_{y}» M c)"
      | none => s!"(PwScope.nil (fr := {fr}) fun x hx => S_none M c x hx)"
    let es := (List.range ps.length).map fun i => s!"e{i + 1}"
    let binders := s!"({" ".intercalate es} : Exp U) (m : Moment U)"
    let look := s!"∀ f, (S M c).lookup {x.quote} = some (.op f) →"
    s!"\n/-- {x} reads each argument only where it is applied, as each operator it applies does. -/
theorem «pw_{x}» \{U : Type} (M : Model U) (c : Consts U) : PwScope M none defNames {strsLit (x :: PA)} (S M c) :=
  PwScope.op {chain "none" "pw" PA} («lookup_{x}» M c) (by kdecide)

/-- {x} of arguments that mean the same at a moment means the same there. -/
theorem «agree_{x}» \{U : Type} (M : Model U) (c : Consts U) :
    {look} ∀ as as' m, ArgsAt m m as as' → f as m = f as' m :=
  fun f hf as as' m => PwScope.agree («pw_{x}» M c) (by decide +kernel) hf (Model.FreeAgree.refl _ m) as as'
" ++ match PB with
    | none => s!"
/-- {x} of expressions means that of their values. -/
theorem «norm_{x}» \{U : Type} (M : Model U) (c : Consts U) :
    {look} ∀ {binders}, f [{", ".intercalate (es.map (s!".exp {·}"))}] m = f [{", ".intercalate (es.map (s!".const ({·} m)"))}] m :=
  fun f hf {" ".intercalate es} m => «agree_{x}» M c f hf _ _ m ⟨{", ".intercalate (es.map fun _ => "rfl")}, trivial⟩
"
    | some PB => s!"
/-- {x} reads no variable: it reads each argument only where it is applied, at any moment. -/
theorem «rigid_{x}» \{U : Type} (M : Model U) (c : Consts U) : PwScope M (some stdNames) defNames {strsLit (x :: PB)} (S M c) :=
  PwScope.op {chain "(some stdNames)" "rigid" PB} («lookup_{x}» M c) (by kdecide)

/-- {x} of expressions means a function of their values, at any moment. -/
theorem «val_{x}» \{U : Type} (M : Model U) (c : Consts U) :
    {look} ∃ g : List U → U, (∀ {binders}, f [{", ".intercalate (es.map (s!".exp {·}"))}] m = g [{", ".intercalate (es.map (s!"{·} m"))}]) ∧
      ∀ ({" ".intercalate (es.map (s!"a{·}"))} : U) (m : Moment U), f [{", ".intercalate (es.map (s!".const a{·}"))}] m = g [{", ".intercalate (es.map (s!"a{·}"))}] :=
  fun f hf => (PwScope.val («rigid_{x}» M c) (by decide +kernel) hf).imp fun g hg =>
    ⟨fun {" ".intercalate es} m => hg [{", ".intercalate es}] m, fun {" ".intercalate (es.map (s!"a{·}"))} m => hg [{", ".intercalate (es.map (s!"fun _ => a{·}"))}] m⟩
")

/-- The Lean file of the goals of module `m`'s theorems, `mods` the
modules it uses, as `modSem` reads them. -/
def goalsLean (mods : List Module) (m : Module) (ts : List Theorem) (nExt : Nat := 0) : Except String String := do
  let (m0, mods0) := (m, mods)
  -- an instance twins the `ENABLED`s of its module's own definitions (`twinOf`):
  -- one reached only through its `EXTENDS` would be read as substituted, not as §17.8 has it
  if let some i := (m.instances ++ mods.flatMap (·.instances)).find? fun i =>
      (mods.find? (·.name == i.module)).any fun N => Spec.Model.noEnabled? N &&
        !Spec.Model.noEnabled? { N with defs := flatPlain mods mods.length N } then
    throw s!"{m.name}: INSTANCE {i.module}, which extends a module with ENABLED: not yet"
  -- where it leaves the module plain, the modules it extends drop the `LOCAL
  -- INSTANCE`s none of their definitions uses (`modSem_prune`); SANY's checks
  -- are of them as written
  let dropped := (mods.filter fun k => k.name != m.name && !k.instances.isEmpty &&
    Spec.Model.droppable? mods mods.length k).map (·.name)
  let pruned := !Spec.Model.plain? mods (mods.length + 1) m &&
    Spec.Model.prunes? mods dropped (mods.length + 1) m &&
    Spec.Model.plain? (mods.map (Spec.Model.prune dropped)) (mods.length + 1) m
  if pruned then
    if let .error e := flattenParts mods m [] (mods.length + 1) then throw s!"{m.name}: {repr e}"
  let mods := if pruned then mods.map (Spec.Model.prune dropped) else mods
  -- an instantiated module with `ENABLED` is replaced by its twin (§17.8,
  -- `modSem_twin`): the flattening then renames no prime under one
  let twinning := ((mods.flatMap (·.instances) ++ m.instances).map (·.module)).eraseDups.filter fun x =>
    (mods.find? (·.name == x)).any (!Spec.Model.noEnabled? ·)
  let twinned := !twinning.isEmpty && Spec.Model.twins? twinning mods (mods.length + 1) m
  let mods1 := mods
  let mods := if twinned then mods.map (Spec.Model.twinNamed twinning mods) else mods
  -- a module with instances that is extended first is written in the place of
  -- its `EXTENDS` (`modSem_splice`): flattening takes only plain ones there
  let spliced :=
    (m.extends_.head?.bind fun x => mods.find? (·.name == x)).any (!·.instances.isEmpty) &&
    Spec.Model.splices? mods (mods.length - 1) m
  let m := if spliced then Spec.Model.splice mods m else m
  -- a module with instances that lists a definition twice: what it and each it
  -- instantiates extend is written in place of their `EXTENDS` (`modSem_inline`)
  let twice := !Spec.Model.plain? mods (mods.length + 1) m &&
    (match flattenParts mods m [] (mods.length + 1) with
      | .ok fm => (fm.defs.map (·.1)).eraseDups.length != fm.defs.length
      | .error _ => false) &&
    Spec.Model.inlines? mods mods.length (mods.length + 1) m
  let unwritten := mods
  let (m, mods) := if twice then
      (Spec.Model.inline mods mods.length m, mods.map (Spec.Model.inline mods mods.length))
    else (m, mods)
  -- SANY's checks run on the modules as written
  if twinned then
    if let .error e := flattenParts (if twice then mods1.map (Spec.Model.inline mods1 mods1.length) else mods1)
        m [] (mods.length + 1) then throw s!"{m.name}: {repr e}"
  -- `m` as the file names the modules before the last step, and how `sem_eq` gets
  -- from the module as written to the one flattened
  let m1 := if spliced then "(Spec.Model.splice mods0 m0)" else "m0"
  let rewritten := if twice && spliced then
      "show mods.length + 1 = mods0.length - 1 + 2 from rfl, M.modSem_splice spliced,\n    show mods0.length - 1 + 2 = mods.length + 1 from rfl, M.modSem_inline inlined, mods_eq, m_eq"
    else if twice then "M.modSem_inline inlined, mods_eq, m_eq" else
    "show mods.length + 1 = mods.length - 1 + 2 from rfl, M.modSem_splice spliced, m_eq,\n    show mods.length - 1 + 2 = mods.length + 1 from rfl"
  let unpruned := (if pruned then
      "← M.modSem_prune dropped mods0 (mods.length + 1) m prunable (by rfl), mods_eq, " else "") ++
    (if twinned then s!"← M.modSem_twin twinned mods1 (mods.length + 1) {if twice || spliced then "m0" else "m"} twins_ok, tmods_eq, " else "")
  -- as written: a module written in another's place leaves its assumptions
  let (allc, arities, assumes) := allConsts mods0 (mods0.length + 1) m0
  let allc := allc.eraseDups.filter fun x => !arities.any (·.1 == x)
  let plain := Spec.Model.plain? mods (mods.length + 1) m
  -- SANY's static checks run on every module, as `flattenParts` runs them on one with instances:
  -- on the module as written, not as `inline` leaves it, which has the definitions of a module
  -- it extends as its own
  if let .error e := flattenParts mods0 m0 [] (mods0.length + 1) then throw s!"{m.name}: {repr e}"
  let fm ← match flattenParts mods m [] (mods.length + 1) false with
    | .ok fm => pure fm
    | .error e => throw s!"{m.name}: {repr e}"
  let D := if plain then flatPlain mods (mods.length + 1) m else fm.defs
  -- `flatOk?` a part at a time, where the lemmas for that apply
  let split := !plain && m.instances.all (fun i => i.params.isEmpty &&
      (mods.find? (·.name == i.module)).any (Spec.Model.plain? mods mods.length)) &&
    Spec.Model.sameDefs? (Spec.Model.extFlat mods mods.length m ++
      (Spec.Model.units m).flatMap (Spec.Model.unitDefs mods mods.length m)) D
  let bad := m.instances.flatMap (Spec.Model.instSubsts mods mods.length) ++ Spec.Model.hidExt mods mods.length m
  -- a module reached twice lists its definitions twice: `D` keeps each once
  let once := plain && (D.map (·.1)).eraseDups.length != D.length
  -- a big module has its plain and scoped checks as theorems of their own
  let bigPlain := plain && !twice && !spliced && !once && D.length > 100
  let D := if once then (D.foldl (fun (seen, out) q =>
      if seen.contains q.1 then (seen, out) else (seen.insert q.1, q :: out)) (({} : Std.HashSet String), [])).2.reverse
    else D
  let substituted := substitutedNames D
  -- which SANY's checks must still pass: they refuse a parameter named as a
  -- definition in scope, though not one defined later or out of sight
  if once && !pruned then
    if let .error e := flattenParts mods0 m0 [] (mods0.length + 1) then throw s!"{m.name}: {repr e}"
  let onames := (arities.map (·.1)).eraseDups
  -- `sem_eq` asks the kernel for `flatOk?` only where it holds: where it does not, the kernel's
  -- saying so has taken more memory than all else in the file (PConProof), for the same `sorry`
  let flatOk := split || Spec.Model.flatOk? mods mods.length m fm D allc onames (.name "TRUE")
  let decided := (if split then "flat_ok" else if flatOk then "(by kdecide)" else "(by sorry)") ++
    " (by rw [bad_eq]; exact he))"
  let ns := leanName m.name
  -- a `NEW VARIABLE` of a name defined or declared, which SANY rejects, would read as it
  if let some x := (ts.flatMap (·.vars)).find? (D.map (·.1) ++ allc ++ Spec.prelude.map (·.1)).contains then
    throw s!"{m.name}: NEW VARIABLE {x}, a name already defined"
  let mut out := s!"import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
{if once || bigPlain then "import Manyanlib.Ref.Spec.Diamond\n" else ""}{if pruned then "import Manyanlib.Ref.Spec.Prune\n" else ""}{if twinned then "import Manyanlib.Ref.Spec.TwinMod\n" else ""}{if twice then "import Manyanlib.Ref.Spec.Inline\n" else ""}{if spliced then "import Manyanlib.Ref.Spec.Splice\n" else ""}
/-! Goals of the theorems of module {m.name}, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false
{if once then "-- one theorem is checked at a time: those checked together share a machine's memory\nset_option Elab.async false\n" else ""}
{if D.length > 100 then s!"set_option maxRecDepth {32 * D.length}\n" else ""}
namespace {ns}
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  {moduleLit m}

def mods : List Module := [
  {",\n  ".intercalate (mods.map moduleLit)}]
{if twice then s!"
/-- The module as written, and the modules it uses: `m` and `mods` are these
with what each extends written in place of its `EXTENDS`, as flattening them
would list a definition twice. -/
def m0 : Module :=
  {moduleLit m0}

def mods0 : List Module := [
  {",\n  ".intercalate (unwritten.map moduleLit)}]

theorem m_eq : Spec.Model.inline mods0 mods0.length {m1} = m := by kernel_rfl

theorem mods_eq : mods0.map (Spec.Model.inline mods0 mods0.length) = mods := by kernel_rfl

theorem inlined_core : Spec.Model.inlinesCore? mods0 mods0.length (mods.length + 1) {m1} = true := by decide +kernel
theorem inlined_tw : Spec.Model.inlinesTw? mods0 mods0.length (mods.length + 1) {m1} = true := by decide +kernel
theorem inlined : Spec.Model.inlines? mods0 mods0.length (mods.length + 1) {m1} = true :=
  Spec.Model.inlines?_parts _ _ _ _ inlined_core inlined_tw
{if spliced then "\ntheorem spliced : Spec.Model.splices? mods0 (mods0.length - 1) m0 = true := by decide +kernel\n" else ""}" else ""}{if spliced && !twice then s!"
/-- The module as written: `m` is it with the module it extends first written
in its place, as flattening takes no module with instances extended. -/
def m0 : Module :=
  {moduleLit m0}

theorem m_eq : Spec.Model.splice mods m0 = m := by kernel_rfl

theorem spliced : Spec.Model.splices? mods (mods.length - 1) m0 = true := by decide +kernel
" else ""}{if twinned then s!"
/-- The modules as written, or pruned: `mods` is them with each of those
`twinned` names, which has `ENABLED`, replaced by its twin (§17.8). -/
def mods1 : List Module := [
  {",\n  ".intercalate (mods1.map moduleLit)}]

def twinned : List _root_.String := {strsLit twinning}

theorem tmods_eq : mods1.map (Spec.Model.twinNamed twinned mods1) = {if twice then "mods0" else "mods"} := by kernel_rfl

theorem twins_ok : Spec.Model.twins? twinned mods1 (mods.length + 1) {if twice || spliced then "m0" else "m"} = true := by decide +kernel
" else ""}{if pruned then s!"
/-- The modules as written: `mods` is them without the `LOCAL INSTANCE`s of
those `dropped` names, which no definition of theirs uses. -/
def mods0 : List Module := [
  {",\n  ".intercalate (mods0.map moduleLit)}]

def dropped : List _root_.String := {strsLit dropped}

theorem mods_eq : mods0.map (Spec.Model.prune dropped) = {if twinned then "mods1" else "mods"} := by rfl

theorem prunable : Spec.Model.prunes? mods0 dropped (mods.length + 1) m = true := by decide +kernel
" else ""}
/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := {strsLit allc}

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := {strsLit onames}

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ \{U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem \{U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem {if pruned then "mods0" else if twinned then "mods1" else if twice then "mods0" else "mods"} (mods.length + 1) {if twice || spliced then "m0" else "m"} (κ M c) e

{if once then s!"/-- The definitions of the module and of those it extends, in order, each
once: some module is reached twice. -/
def D : List (_root_.String × List _root_.String × Expr) := [
  {",\n  ".intercalate (D.map fun (x, ps, d) => s!"({x.quote}, {strsLit ps}, {exprLit d})")}]

def ok (e : Expr) : Bool := true
" else if plain then "/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true
" else s!"/-- The module flattened, as `ref` flattens its instances (its static
checks left out: they reject a module and change no definition). -/
def fm : Module := okOr (flattenParts mods m [] (mods.length + 1) false) m

theorem hfl : flattenParts mods m [] (mods.length + 1) false = .ok fm :=
  eq_ok_of_isOk (x := flattenParts mods m [] (mods.length + 1) false) m (by decide +kernel)

/-- Its definitions, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := [
  {",\n  ".intercalate (D.map fun (x, ps, d) => s!"({x.quote}, {strsLit ps}, {exprLit d})")}]

/-- An expression that names none of the names the flattening makes. -/
def bad : List _root_.String := {strsLit bad}

-- listed once: a `sem_eq` whose `ok` rebuilt the list would cost it each time (PConProof)
set_option maxHeartbeats 4000000 in
theorem bad_eq : m.instances.flatMap (instSubsts mods mods.length) ++ hidExt mods mods.length m = bad := by kdecide

def ok (e : Expr) : Bool := avoids? bad e
"}
/-- The scope they make. -/
noncomputable def S \{U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
{laterLean D}
theorem D_later : Later D := laterUses?_sound D_later_0

theorem D_nodup : (D.map (·.1)).Nodup := nodup_of_keys (by decide +kernel)
{if once then onceLean mods m else ""}{if split then flatOkLean m else ""}{if bigPlain then "
-- each check a theorem of its own, so the kernel's cache of one is not the next's
theorem plain_ok : plain? mods (mods.length + 1) m = true := by kdecide

" ++ scopedLean mods m else ""}
set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq \{U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  {if twice || spliced then "rw [sem, " ++ unpruned ++ rewritten ++ ", M.modSem_flatOk (κ := κ M c) (D := D)\n    (valScope_constsScope cnames onames c) hfl\n    (flatOk?_avoids (e := .name \"TRUE\") " ++ decided else if once then "rw [sem, " ++ unpruned ++ "M.modSem_once (plain?_sound (by kdecide)) D_later D_nodup once_ok (by kdecide)" else if plain then "rw [sem, " ++ unpruned ++ "M.modSem_flat (plain?_sound " ++ (if bigPlain then "plain_ok" else "(by kdecide)") ++ ") D_nodup (scoped?_sound (by rw [scoped?_fast]; " ++ (if bigPlain then "exact scoped_ok" else "kdecide") ++ "))
    D_later, show flatPlain mods (mods.length + 1) m = D from rfl" else "rw [sem, " ++ unpruned ++ "M.modSem_flatOk (κ := κ M c) (D := D)
    (valScope_constsScope cnames onames c) hfl
    (flatOk?_avoids (e := .name \"TRUE\") " ++ decided}, Model.sem, scopeRec_flat D_later]
  rfl

{"".intercalate ((D.zipIdx.filter fun (q, i) => D.findIdx (·.1 == q.1) == i).map fun ((x, ps, d), i) =>
  -- a name `D` lists twice (`D_nodup` is then open) has one lemma
  let mean := if ps.isEmpty then s!".exp (M.den (S M c) ({exprLit d}))"
    else s!".op fun as => M.den (M.bindParams {strsLit ps} as ++ S M c) ({exprLit d})"
  s!"/-- {x}{if ps.isEmpty then "" else "(" ++ ", ".intercalate ps ++ ")"} == {(print d).getD "?"} -/
theorem {lookupName x} \{U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup {x.quote} = some ({mean}) :=
  lookup_flat (D := D) (ps := {strsLit ps}) D_later D_nodup (List.mem_of_getElem? (i := {i}) rfl)
    (by decide +kernel)

")}
/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none \{U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid \{U : Type} (M : Model U) (c : Consts U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed \{U : Type} (M : Model U) (c : Consts U) : Prop :=
  {if assumes.isEmpty then "True" else " ∧ ".intercalate (assumes.map fun a => s!"Valid M c ({exprLit a})")}

/-- INV1: `Init /\\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 \{U : Type} (M : Model U) (c : Consts U) \{i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op \"=>\" [i, Inv]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"'\" [Inv]]))
    (h3 : Valid M c (.op \"=>\" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"'\", \"[A]_\"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

/-- Refinement: `Init /\\\\ [][N]_v => AInit /\\\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine \{U : Type} (M : Model U) (c : Consts U) \{i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op \"=>\" [i, ai])) (h2 : Valid M c (.op \"=>\" [i, Inv]))
    (h3 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"'\" [Inv]]))
    (h4 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"[A]_\" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"'\", \"[A]_\"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress \{U : Type} (M : Model U) (c : Consts U) \{n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim \"<<A>>_\" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hP)
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hQ) h1 h2 b hb hfair

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled \{U : Type} (M : Model U) (c : Consts U) (a v : Expr) :
    M.den (S M c) (.op \"ENABLED\" [.op \"<<A>>_\" [a, v]]) =
      M.prim \"ENABLED\" [M.prim \"<<A>>_\" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

/-- WF1: `[][N]_v /\\\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 \{U : Type} (M : Model U) (c : Consts U) \{n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (h3 : Valid M c (.op \"=>\" [p, .op \"ENABLED\" [.op \"<<A>>_\" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hwf : M.WF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_wf (fun s t hp => by
    rw [← den_enabled]
    have h3 := h3 s t
    rw [den_prim2 (S_none M c \"=>\" (by decide +kernel))] at h3
    exact holds_imp.1 h3 hp) hwf)

/-- SF1, of `P => ENABLED <<A>>_v`. -/
theorem sf1 \{U : Type} (M : Model U) (c : Consts U) \{n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (h3 : Valid M c (.op \"=>\" [p, .op \"ENABLED\" [.op \"<<A>>_\" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  wf1 M c hP hQ h1 h2 h3 b hb (sf_wf hsf)

/-- SF1: `[][N]_v /\\\\ SF_v(A) => (P ~> Q)`, its third premise
`P ~> ENABLED <<A>>_v`. -/
theorem sf1lt \{U : Type} (M : Model U) (c : Consts U) \{n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b)
    (h3 : ∀ k, M.holds (M.den (S M c) p (stepAt b k)) →
      ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op \"ENABLED\" [.op \"<<A>>_\" [a, v]]) (stepAt b j))) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_sf (by rw [← den_enabled]; exact h3) hsf)

/-- WF1 of each `x \\in s`: its premises of each, and a fairness condition of each. -/
theorem wf1a \{U : Type} (M : Model U) (c : Consts U) \{x : _root_.String} \{s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\", \"ENABLED\"])
    (hNv : x ∉ allNames (.op \"[A]_\" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]])))
    (h3 : Valid M c (.bind .all x s (.op \"=>\" [p, .op \"ENABLED\" [.op \"<<A>>_\" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hwf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.WF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b := by
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\", \"ENABLED\"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hP x u)
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hQ x u) hNv h1 h2 h3 b hb hwf

/-- SF1 of each `x \\in s`. -/
theorem sf1a \{U : Type} (M : Model U) (c : Consts U) \{x : _root_.String} \{s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\", \"ENABLED\"])
    (hNv : x ∉ allNames (.op \"[A]_\" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]])))
    (h3 : Valid M c (.bind .all x s (.op \"=>\" [p, .op \"ENABLED\" [.op \"<<A>>_\" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hsf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.SF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b :=
  wf1a M c hP hQ hx hNv h1 h2 h3 b hb fun u hu => sf_wf (hsf u hu)

/-- `a => a`, of a context `hs`. -/
theorem self_imp \{U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true) : Valid M c (closeE hs (.op \"=>\" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

/-- `PICK xs : p`, of a context `hs`. -/
theorem pick \{U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (xs : List (_root_.String × Expr)) (p g : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true)
    (hxs : (xs.all fun q => q.1 != \"=>\" && !(allNames g).contains q.1) = true)
    (h1 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .ex q.1 q.2 e) p)))
    (h2 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .all q.1 q.2 e) (.op \"=>\" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (fun q hq => by
    simpa using List.all_eq_true.1 hxs q hq) _ (h1 s' t) (h2 s' t)

/-- Modus ponens, of a context `hs`. -/
theorem mp \{U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op \"=>\" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt \{U : Type} (M : Model U) (c : Consts U) \{p q : Expr}
    (h : Valid M c (.op \"=>\" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c \"=>\" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\\\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt \{U : Type} (M : Model U) (c : Consts U) \{p q : Expr}
    (hs : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains \"\\\\/\" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op \"\\\\/\" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h
"
  -- names unfold to their definitions in the modules extended too
  let fm := { m with defs := D }
  -- the checker's world of the definitions, for `toLtl`'s formula
  let vars := (allVars mods (mods.length + 1) m).eraseDups
  -- the constants' values do not matter to what is temporal or folded
  let γ := tie Oracle.exec (Spec.Model.modWorld (allc.map (·, .bool true)) D vars) 0
  -- the kernel decides a closed fact; one of the constants' values, variables, is by unfolding
  let closed := if allc.isEmpty then "decide +kernel" else "with_unfolding_all rfl"
  let T := D.filterMap fun (x, _, _) => if temporal γ [] 64 (.name x) then some x else none
  let bridged := arities.isEmpty && D.all fun (x, _, e) => T.contains x || calm T e
  -- what ref checks of the module without its temporal definitions, for a set it defines
  let D' := Spec.Model.timeless T D
  let θ := Spec.Model.kindsOf D'
  let θ : Spec.Model.Kinds := { θ with
    params := fun x => if D'.any (·.1 == x) then θ.params x else []
    sets := fun x => D'.any (·.1 == x) && θ.sets x, recursive := fun x => D'.any (·.1 == x) && θ.recursive x }
  let (fS, fRs) := Spec.Model.setsOf θ D'
  let fragOk := bridged && Spec.Model.laterUses? D' && D'.all (fun q => T.all fun y => !mentions? y q.2.2)
  -- values to try the constants at: each a set or a number
  let two : List Val := [.set [.int 1, .int 2], .int 2]
  let samples : List (List (String × Val)) := if allc.length > 6 then two.map fun v => allc.map (·, v)
    else allc.foldl (fun γs x => γs.flatMap fun γ => two.map fun v => γ ++ [(x, v)]) [[]]
  -- a set the module defines that ref's soundness reads, and whose premises
  -- hold of a sample: no `<Thm>_spec` rests on premises none meet (a set ref
  -- keeps unevaluated, as `Nat`, or one of the state)
  let meets (e : Expr) : Bool := fragOk && (T.all fun y => !mentions? y e) &&
    samples.any fun γ =>
      let isSet (w : World) (σ : St) := match (tie Oracle.exec w 100).ev σ [] e with
        | .ok (.set _) => true
        | _ => false
      Spec.Model.modOk? θ γ D' vars fS fRs && isSet (Spec.Model.modWorld γ D vars) .empty &&
        isSet (Spec.Model.modWorld γ D' vars) (.mk [] none true)
  let defined (x : String) : Bool := !allc.contains x && D'.any (fun q => q.1 == x && q.2.1.isEmpty) &&
    !(Spec.Model.reserved ++ ["Nat", "Int", "STRING", "$any", "TRUE", "FALSE"] ++ fRs).contains x && meets (.name x)
  let usable (e : Expr) : Bool := calm T e && Spec.Model.setE? θ (Spec.Model.opsOf D' fS) fRs e && meets e
  let names (p : String → Bool) := strsLit ((D'.map (·.1)).filter p)
  let θLit := s!"\{ params := fun x => (([{", ".intercalate ((D'.filter fun q => !(θ.params q.1).isEmpty).map fun q =>
      s!"({q.1.quote}, {(θ.params q.1).toString})")}] : List (_root_.String × List Bool)).lookup x).getD []\n    " ++
    s!"sets := fun x => ({names θ.sets} : List _root_.String).contains x\n    " ++
    s!"recursive := fun x => ({names θ.recursive} : List _root_.String).contains x }"
  let mut fragment := false
  let mut world := false
  let mut claims := ""
  let mut thms := ""
  let mut claimNames : List String := []
  let mut reads : List String := D.flatMap fun (_, ps, d) => d.uses.filter (!ps.contains ·)
  -- the names a goal can unfold: of its claim, its facts and its `DEF`s, and what an instance substitutes
  let mut seeds : List String := substituted ++ assumes.flatMap Spec.Model.allNames ++
    ["CardinalityAxiom", "IsFiniteSet", "IsBijection"]
  let mut k := 0
  -- the statements and claims of the earlier theorems' QEDs, for a theorem's
  -- own to follow: not of all their steps, which every goal would search
  let mut tops : List (String × String × List String × String × List String) := []
  let mut topClaims : List (String × Expr) := []
  -- each theorem assembled of its steps, by its name, a fact of those after
  -- it; the goal that proves it; and the definitions its proof unfolds
  let mut earlier : List (String × String × List String) := []
  for t in ts do
    k := k + 1
    -- the first `nExt` theorems are an extended module's: the module's own are numbered from 1
    let base := t.name.getD s!"thm{k - nExt}"
    let mut stmts := tops
    let mut claimOf := topClaims
    -- an assumption `ASSUME A == e` is a fact by its name
    let named := assumes.filterMap fun | Expr.name x => some (x, x) | _ => none
    -- of Sets.tla's axiom, the facts its theorems state (`Spec/CardAxiom.lean`): by a name, as an assumption is
    let axiomAt := assumes.findIdx? (sameE · (.name "CardinalityAxiom"))
    let libs : List (String × String) := if axiomAt.isSome && arities.contains ("Cardinality", 1) &&
        ["IsFiniteSet", "IsBijection"].all (fun x => D.any (·.1 == x)) then
      [("CardinalityZero", "card_zero"), ("CardinalityOne", "card_one")].filter fun (x, _) => !earlier.any (·.1 == x)
      else []
    -- an extended module's CardinalityZero and CardinalityOne are those facts, which need no goal of their own
    if k ≤ nExt && libs.any (·.1 == base) then continue
    let known := named ++ earlier.map (fun (x, top, _) => (x, top)) ++ libs.map fun (x, _) => (x, x)
    let mut unfolded : List String := []
    for g in proofGoals base known (factNames known t.uses) t.defs t.hyps t.goal s!"THEOREM {(print t.stmt).getD "?"}" t.pf do
      -- the late facts, of an earlier theorem or a step of no label: no step
      -- takes one as a hypothesis unless it is proved of it, so that one that
      -- needs none rests on none, and unfolds none
      let unlabelled := g.facts.filterMap fun f => if f.startsWith "~" then some (f.drop 1).toString else none
      let g := { g with facts := (g.facts.map fun f => if f.startsWith "~" then (f.drop 1).toString else f).eraseDups }
      let late := g.facts.filter fun f => unlabelled.contains f || earlier.any (·.2.1 == f)
      let base_facts := g.facts.filter (!late.contains ·)
      reads := reads ++ g.claim.uses
      seeds := seeds ++ Spec.Model.allNames g.claim ++ g.facts ++ g.defs
      unfolded := unfolded ++ g.defs.filter (!unfolded.contains ·)
      -- a cited step: of its statement, a temporal one's too
      -- the steps cited; an assumption is of `hA`, no hypothesis of its own
      let cites := g.facts.filter fun f => !named.any (·.1 == f) && !libs.any (·.1 == f)
      -- the goal, `SEM` each expression's meaning; and the expressions
      let box (n v : Expr) := s!"(.op \"[A]_\" [{exprLit n}, {exprLit v}])"
      -- INV1's statement: `p` at each step of a behavior of `i` and `[n]_v`
      let invText (i n v p : Expr) := s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      ∀ k, M.holds (SEM({exprLit p}) (stepAt b k))"
      -- and the theorem's statement, of `Ltl.Sat` as the checker reads a temporal formula
      let sat (f : String) := s!"({f}).Sat (stepI M) b"
      let atom (e : String) := sat s!"Ltl.atom (SEM{e}) true"
      let bx (e : String) := sat s!"ltlBox (SEM{e})"
      let shape : Option (String × List String × String) := match invShape fm g.claim with
        | some (i, n, v, p) => some (invText i n v p, [s!"({exprLit i})", box n v, s!"({exprLit p})"],
          s!"∀ b, {atom s!"({exprLit i})"} →\n      {bx (box n v)} →\n      {bx s!"({exprLit p})"}")
        | none => match (liveShape fm g.claim).map (fun l => (l.stmt, l.exprs, l.satStmt)) <|>
              (evShape fm g.claim).map (fun l => (l.stmt, l.exprs, l.satStmt)) with
          | some l => some l
          | none => match refShape fm g.claim with
            | some (i, n, v, ai, an, w) => some (s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      M.holds (SEM({exprLit ai}) (stepAt b 0)) ∧
        ∀ k, M.holds (SEM{box an w} (stepAt b k))", [s!"({exprLit i})", box n v, s!"({exprLit ai})", box an w],
              s!"∀ b, {atom s!"({exprLit i})"} →\n      {bx (box n v)} →\n      " ++
                sat s!"Ltl.and (.atom (SEM({exprLit ai})) true) (ltlBox (SEM{box an w}))")
            | none => if hasTemporal g.claim then none else
              let st := s!"∀ s t, M.holds (SEMclaim_{g.name} \{ cur := s, nxt := t })"
              some (st, [s!"claim_{g.name}"], st)
      let stmt := shape.map fun (st, _) => st.replace "SEM" "M.den (S M c) "
      claims := claims ++ s!"\n/-- {g.text} -/\ndef claim_{g.name} : Expr :=\n  {exprLit g.claim}\n"
      claimNames := claimNames ++ [s!"claim_{g.name}"]
      claimOf := claimOf ++ [(g.name, g.claim)]
      -- INV1, of the cited steps that are its three premises; else `tla`
      -- under `UNCHANGED`, a constant the unfolded definitions mention (`ProcSet`) is
      -- unfolded too: folded, it stands at the primed state as at the unprimed, two
      -- terms, and the primed invariant is not the unprimed one
      let rigids : List String :=
        if !(Spec.Model.allNames g.claim).contains "UNCHANGED" then [] else
        let reach := fun (seed : List String) (ok : String → Bool) =>
          Spec.Model.fixpoint (fun (ns : List String) => (ns ++ ns.flatMap fun x =>
            if ok x then ((D.find? (·.1 == x)).map fun q => Spec.Model.allNames q.2.2).getD [] else []).eraseDups)
            (D.length + 1) seed
        (reach (Spec.Model.allNames g.claim).eraseDups (unfolds g)).filter fun x =>
          !unfolds g x && D.any (fun q => q.1 == x && q.2.1.isEmpty) &&
          (reach [x] fun _ => true).all fun y => !vars.contains y && y != "'"
      let lookups := ", ".intercalate ((D.map (·.1)).filter (fun x => unfolds g x || substituted.contains x || rigids.contains x) |>.map lookupName)
      let meant (w v : Expr) : Option (List String) :=
        let (xs, e) := defChain fm w
        let (ys, e') := defChain fm v
        if sameE e e' then some (xs ++ ys) else none
      let formOf (facts_ : List String) : Option String := match invShape fm g.claim (unfolds g) with
        | some (i, n, v, p) =>
          let facts := facts_.filterMap fun f => (claimOf.lookup f).map (f, ·)
          -- the cited invariants of `i /\\ [][n]_v`, each as the statement `invText` writes it
          let js := facts.filterMap fun (f, c) => match invShape fm c (unfolds g) with
            | some (i', n', v', J) =>
              if sameE i' i && sameE n' n && sameE v' v && (stmts.find? (·.1 == f)).any (fun (_, st, _, _) =>
                st == (invText i n v J).replace "SEM" "M.den (S M c) ") then some (f, J) else none
            | none => none
          let stateOk (e : Expr) := Spec.Model.stateOkR? D.reverse e
          match inv1Of meant facts i n v p with
          | some (inv, h1, h2, h3) =>
            -- else the file would not build, the premise false
            if stateOk inv then some <| s!" :=\n  inv1 M c ({exprLit inv}) (by decide +kernel) {h1} {h2} {h3}\n"
            else some " := by\n  sorry\n"
          | none => match invCiteOf meant js facts i n v p, boxCiteOf meant js facts n v p with
            | some (j, h1, h2), _ =>
              if stateOk p then some <| s!" :=\n  inv_cite {noOps ["=>", "/\\", "'", "[A]_"]} h_{j} (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by decide +kernel)) {h1} {h2}\n"
              else some " := by\n  sorry\n"
            | none, some (j, h2, hA) => some <| s!" :=\n  box_of_inv {noOps ["=>", "/\\"]} {hA} h_{j} {h2}\n"
            | none, none => some " := by\n  sorry\n"
        | none => match (liveShape fm g.claim (unfolds g)).bind fun _ => liveShape fm g.claim with
          | some l =>
            let facts := facts_.filterMap fun f => (claimOf.lookup f).map (f, ·)
            let lives := facts.filterMap fun (f, c) => (liveShape fm c).map ((f, ·) : Live → String × Live)
            let evs := facts.filterMap fun (f, c) => (evShape fm c).map ((f, ·) : Ev → String × Ev)
            match liveProof l facts lives evs allc with
            | some pf => some s!" := by\n  {pf}\n"
            | none => some " := by\n  sorry\n"
          | none => match (evShape fm g.claim (unfolds g)).bind fun _ => evShape fm g.claim with
          | some l =>
            let facts := facts_.filterMap fun f => (claimOf.lookup f).map (f, ·)
            let lives := facts.filterMap fun (f, c) => (liveShape fm c).map ((f, ·) : Live → String × Live)
            match evProof l facts lives with
            | some pf => some s!" := by\n  {pf}\n"
            | none => some " := by\n  sorry\n"
          | none => match refShape fm g.claim (unfolds g) with
            | some (i, n, v, ai, an, w) => match refOf (facts_.filterMap fun f => (claimOf.lookup f).map (f, ·)) i n v ai an w with
              | some (inv, f1, f2, f3, f4) =>
                some <| s!" :=\n  refine M c ({exprLit inv}) (by decide +kernel) h_{f1} h_{f2} h_{f3} h_{f4}\n"
              | none => some " := by\n  sorry\n"
            | none =>
              -- modus ponens, of cited `e => claim` and `e`; else `tla`
              let facts : List (String × Expr) := facts_.filterMap fun f => (claimOf.lookup f).map (f, ·)
              let mp : Option (String × String × List Hyp × Expr × Expr) :=
                if hasTemporal g.claim then none else facts.findSome? fun (f1 : String × Expr) =>
                  facts.findSome? fun (f2 : String × Expr) => (mpOf g.claim f1.2 f2.2).map fun r => (f1.1, f2.1, r)
              let hyps (hs : List Hyp) := reprStr hs |>.replace "Manyanlib.Ref.Hyp." "Hyp." |>.replace "Manyanlib.Ref.Expr." "." |>.replace "Manyanlib.Ref.Binder." "."
              let pk : Option (String × String × List Hyp × List (String × Expr) × Expr × Expr) :=
                if hasTemporal g.claim then none else facts.findSome? fun (f1 : String × Expr) =>
                  facts.findSome? fun (f2 : String × Expr) => (pickOf g.claim f1.2 f2.2).map fun r => (f1.1, f2.1, r)
              let wit : Option (String × List Hyp × String × Expr × Expr × Expr) :=
                if hasTemporal g.claim then none else facts.findSome? fun (f2 : String × Expr) =>
                  ((witnessOf g.claim none f2.2).map fun r => (s!"(h_{f2.1} s t)", r)) <|>
                  facts.findSome? fun (f1 : String × Expr) =>
                    (witnessOf g.claim (some f1.2) f2.2).map fun r => (s!"(h_{f1.1} s t) (h_{f2.1} s t)", r)
              if let some (args, hs, x, s, d, p) := wit then
                let thm := if sameE s (.name "$any") then "closeE_witness_any" else "closeE_witness"
                let ex := if sameE s (.name "$any") then "" else s!"({exprLit s}) "
                some <| s!" :=\n  fun s t => {thm} (M := M) h (ρ := S M c) (hs := {hyps hs}) (x := {x.quote}) (d := {exprLit d}) (p := {exprLit p}) " ++
                  (if sameE s (.name "$any") then "" else s!"(a := {ex}) ") ++
                  s!"(fun o ho => S_none M c o ((by decide +kernel : ∀ o ∈ [\"=>\", \"\\\\in\", \"\{}\"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false) o ho)) (by decide +kernel) _ {args}\n"
              else match mp, selfOf g.claim, pk with
              | _, _, some (f1, f2, hs, xs, p, g') =>
                let xs := ", ".intercalate (xs.map fun ((x, s) : String × Expr) => s!"({x.quote}, {exprLit s})")
                some <| s!" :=\n  pick M c {hyps hs} [{xs}] ({exprLit p}) ({exprLit g'}) (by decide +kernel) " ++
                  s!"(by decide +kernel) h_{f1} h_{f2}\n"
              | _, some (hs, a), none => some <| s!" :=\n  self_imp M c {hyps hs} ({exprLit a}) (by decide +kernel)\n"
              | some (f1, f2, hs, a, g'), none, none =>
                some <| s!" :=\n  mp M c {hyps hs} ({exprLit a}) ({exprLit g'}) (by decide +kernel) h_{f1} h_{f2}\n"
              | none, none, none => none
      -- a form of the facts, of the late ones only where the others give none
      let proved (b : Option String) := b.filter (!·.endsWith "  sorry\n")
      let form := formOf base_facts
      let body := match proved form <|> (if late.isEmpty then none else proved (formOf g.facts)) <|> form with
        | some b => b
        | none =>
          -- else of the facts at the goal's two states, for `grind` instantiates no `∀ s t`
          let inst := String.join (base_facts.filter (claimOf.lookup · |>.any (!hasTemporal ·)) |>.map fun f =>
            s!"have := h_{f} s t; ")
          -- and of each assumption `ASSUME A == e` cited by its name: its part of `hA`, `A` unfolded
          let cited := (List.range assumes.length).filter fun i =>
            assumes[i]? |>.any fun | Expr.name x => base_facts.contains x && D.any (fun (d : String × List String × Expr) => d.1 == x) | _ => false
          let inst := inst ++ String.join (cited.map fun i =>
            s!"have := hA{String.join (List.replicate i ".2")}{if i + 1 < assumes.length then ".1" else ""} s t; ")
          -- and of each cited fact of the axiom, the axiom unfolded: its fact, and the goal's, are of the unfolded operators
          let hcs := libs.filter (base_facts.contains ·.1)
          let libLookups := if hcs.isEmpty then [] else
            (["CardinalityAxiom", "IsFiniteSet", "IsBijection"].map lookupName ++ ["opc_Cardinality", "Model.opConst"])
          let inst := if hcs.isEmpty then inst else
            let i := axiomAt.getD 0
            inst ++ s!"have hc := hA{String.join (List.replicate i ".2")}{if i + 1 < assumes.length then ".1" else ""} s t; " ++
              s!"unfold_defs [{", ".intercalate (libLookups)}] at hc; " ++
              (String.join (hcs.map fun (_, l) => s!"have := Spec.Model.{l} h (K := fun x => c.op \"Cardinality\" [x]) hc; ")) ++ "clear hc; "
          let lookups := ", ".intercalate ((if lookups.isEmpty then [] else [lookups]) ++
            cited.filterMap (fun i => match assumes[i]? with | some (Expr.name x) => some (lookupName x) | _ => none) ++ libLookups)
          -- a cited theorem's fact of an operator applies to an expression
          -- only with the operator unfolded, as its proof had it
          let lates := String.join ((late.filterMap fun f =>
            if claimOf.lookup f |>.any (!hasTemporal ·) then
              (closedTerm earlier stmts (stmts.length + 1) f)
            else none).zipIdx.map fun (t, i) => s!"have late_{i} := {t} s t; ")
          let cited_defs := (earlier.filter (late.contains ·.2.1)).flatMap (·.2.2)
          let theirs : List String := if cited_defs.isEmpty then [] else
            (D.map Prod.fst).filter fun x => cited_defs.contains x && !unfolds g x
          let unfolding := ", ".intercalate ((if lookups.isEmpty then [] else [lookups]) ++ theirs.map lookupName)
          -- bounded: running out of heartbeats leaves the step open, no error of the file
          let tla := s!"tla_bounded 2000000 (tla [{lookups}])"
          -- else with the constants it names, `ProcSet == 0..N-1`, one value at both states
          let wide := if (rigidUses D vars g).isEmpty then "" else
            let ls := ", ".intercalate (if lookups.isEmpty then [] else [lookups])
            let go := s!"tla_bounded 2000000 (unfold_defs [{ls}] at *; tla_rigid; tla_close h)"
            s!" | {go}" ++ (if inst.isEmpty then "" else s!" | (intro s t; {inst}{go})")
          let again := if inst.isEmpty then "" else s!" | (intro s t; {inst}{tla})"
          -- last, so that only a step none of the others closes rests on them, and
      -- capped, for it mostly tries steps that stay open
          let later := if lates.isEmpty then "" else s!" | tla_capped (intro s t; {inst}{lates}tla [{unfolding}])"
          -- a cited theorem's fact as it stands, an operator not unfolded in it: bounded at 1.3 times the
          -- most one that closed a step cost in `tests/prove` (301105 thousand heartbeats, EuclidEx)
          let folded := if lates.isEmpty then "" else s!" | (intro s t; {inst}{lates}tla_bounded 400000 (tla [{lookups}]))"
          s!" := by\n  first | {tla}{wide}{again}{folded}{later} | sorry\n"
      let cites := cites.filter fun f => !late.contains f || namesFact body f
      let hyps := cites.map fun f => match stmts.find? (·.1 == f) with
        | some (_, st, _, _) => s!"\n    (h_{f} : {st})"
        | none => s!"\n    (h_{f} : Valid M c claim_{f})"
      match stmt with
      | some st =>
        thms := thms ++
          s!"\n{if body.endsWith "| sorry\n" then "set_option maxHeartbeats 9000000 in\n" else ""}theorem {g.name} \{U : Type} (M : Model U) (c : Consts U)\n    (h : M.Axioms) (hA : Assumed M c){String.join hyps} :\n    {st}{body}"
        stmts := stmts ++ [(g.name, st, cites, (shape.map fun (_, es, h) => (h, es)).getD ("", []))]
      | none => thms := thms ++ s!"\n-- {g.name}: a temporal claim of none of the forms read, left open\n"
    -- the theorem, of its steps: its goal, or its proof's QED's
    let top := provedBy base t.pf
    if let some entry@(_, st, _, (tmpl, es)) := stmts.find? (·.1 == top) then
      if let some pf := closedTerm earlier stmts (stmts.length + 1) top then
        if let some x := t.name then
          earlier := earlier ++ [(x, top, unfolded)]
          tops := tops ++ [entry]
          topClaims := topClaims ++ (claimOf.filter (·.1 == top))
        let rws := ", ".intercalate (es.eraseDups.map (s!"sem_eq M c {·} (by decide +kernel)"))
        thms := thms ++ s!"\n/-- {base}, of its steps, in the module's definitions. -/\ntheorem {base}_steps \{U : Type} (M : Model U) (c : Consts U)\n    (h : M.Axioms) (hA : Assumed M c) :\n    {st} :=\n  {pf}\n"
        thms := thms ++ s!"\n/-- {base}, in the module as written. -/\ntheorem {base}_holds \{U : Type} (M : Model U) (c : Consts U)\n    (h : M.Axioms) (hA : Assumed M c) :\n    {tmpl.replace "SEM" "sem M c "} := by\n  rw [{rws}]\n  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat{if (evShape fm t.stmt).isSome then ", ev_sat" else ""}] using {base}_steps M c h hA\n"
        -- a liveness, INV1 or refinement theorem, of the formula `toLtl` writes
        let inv := invShape fm t.stmt
        -- INV1 as a `Live` of no fairness, its `[]P`'s `P` for `Q`
        let safe (i n v p : Expr) : Live := { p, q := p, init := some i, n, v, bound := none, fair := [] }
        let ref := (refShape fm t.stmt).map fun (_, _, _, ai, an, w) => (ai, an, w)
        let shaped : Option Live := match inv, liveShape fm t.stmt with
          | some (i, n, v, p), _ => some (safe i n v p)
          | none, some l => some l
          | none, none => ((refShape fm t.stmt).map fun (i, n, v, ai, _, _) => safe i n v ai) <|>
            (evShape fm t.stmt).map fun l =>
              let (n, v) := l.box.getD (.name "", .name "")
              { p := l.p, q := l.q, init := none, n, v, bound := none, fair := l.fair, ev := true, noBox := l.box.isNone }
        -- the sets a `\A x \in s` is over: constants, and ranges `a..b` of
        -- numbers and constants, by name
        let bounds := (shaped.map fun l => l.bound.toList ++ l.fair.filterMap (·.bound)).getD []
        let end_ : Expr → Bool
          | .int _ => true
          | .name c => allc.contains c
          | _ => false
        let range (x : String) : Option (Expr × Expr) := match D.find? (·.1 == x) with
          | some (_, [], .op ".." [a, b]) => if end_ a && end_ b then some (a, b) else none
          | _ => none
        -- a set written in place, by the theorem and a number, as no name is
        let inPlace := (bounds.map (·.2)).foldl (init := ([] : List (Expr × String))) fun ks s =>
          match s with
          | .name _ => ks
          | _ => if ks.any (sameE s ·.1) || !usable s then ks else ks ++ [(s, s!"{leanName base}At{ks.length + 1}")]
        let sets := (bounds.filterMap fun (_, s) => match s with
          | .name x => if allc.contains x || (range x).isSome || defined x then some x else none
          | _ => none).eraseDups ++ inPlace.map (·.2)
        let setExpr (x : String) : Expr := match inPlace.find? (·.2 == x) with
          | some (e, _) => e
          | none => .name x
        -- the constants a range ends at: integers
        let ints := (sets.filterMap range |>.flatMap fun (a, b) => [a, b].filterMap fun
          | .name c => some c
          | _ => none).eraseDups.filter (!sets.contains ·)
        let num : Expr → String
          | .name c => s!"k_{leanName c}"
          | .int n => s!"({n})"
          | _ => ""
        -- the values ref computes for a set, `vs` or a range's numbers
        let elems (x : String) : String := match range x with
          | some (a, b) => s!"((List.range ({num b} - {num a} + 1).toNat).map fun (i : _root_.Nat) => Val.int ({num a} + i))"
          | none => s!"vs_{leanName x}"
        let live := if !bridged || bounds.any (fun (_, s) => !sets.any (sameE s <| setExpr ·)) then none else shaped.bind fun l =>
          specProof γ T closed { l with keys := inPlace } s!"{base}_steps M c h hA"
            (if inv.isNone && (liveShape fm t.stmt).isNone then ref else none) (inlineSubsts fm)
            -- the substitutions, and the definitions they name
            (", ".intercalate (substituted.map lookupName)) 64 t.stmt
        -- INV1 has a `<Thm>_spec` of `specSys` too
        let named := if inv.isSome then s!"{base}_toLtl" else s!"{base}_spec"
        if let some (w, pf) := live then
          -- the values the constants have in the checker's context
          -- (a set a `\A` is over is one, of any values `vs`)
          let vals := (allc.zip (List.range allc.length)).filterMap fun (x, i) =>
            if sets.contains x || ints.contains x then none else some s!"v{i}"
          let Γ := "[" ++ ", ".intercalate ((allc.zip (List.range allc.length)).map fun (x, i) =>
            let v := if sets.contains x then s!".set vs_{leanName x}"
              else if ints.contains x then s!".int k_{leanName x}" else s!"v{i}"
            s!"({x.quote}, {v})") ++ "]"
          let setVals := String.join ((sets.filter (range · |>.isNone)).map fun x => s!"(vs_{leanName x} : List Val) ") ++
            String.join (ints.map fun c => s!"(k_{leanName c} : _root_.Int) ")
          let evals := String.join (sets.map fun x =>
            s!"\n    (h_v_{leanName x} : (toLtlWorld {Γ} n states enabled).ev .empty [] ({" ".intercalate ((exprLit (setExpr x)).splitOn "\n")}) = .ok (.set {elems x}))")
          let others := sets.filter fun x => inPlace.any (·.2 == x) || defined x && (range x).isNone
          let frag := if others.isEmpty then "" else
            "\n    (hι : M.Fresh ι)" ++
            s!"\n    (h_ok : modOk? fragKinds {Γ} (timeless temporals D) {strsLit vars} {strsLit fS} {strsLit fRs} = true)" ++
            String.join ((inPlace.map (·.2)).map fun x =>
              s!"\n    (h_set_{x} : setE? fragKinds (opsOf (timeless temporals D) {strsLit fS}) {strsLit fRs} ({" ".intercalate ((exprLit (setExpr x)).splitOn "\n")}) = true)") ++
            String.join (others.map fun x =>
              s!"\n    (h_ev_{leanName x} : (tie Oracle.exec (modWorld {Γ} (timeless temporals D) {strsLit vars}) n).ev (.mk [] none true) [] ({" ".intercalate ((exprLit (setExpr x)).splitOn "\n")}) = .ok (.set {elems x}))")
          let members := String.join (sets.map fun x =>
            let head := s!"  have hA_{leanName x} : ∀ m, M.den (S M c) ({" ".intercalate ((exprLit (setExpr x)).splitOn "\n")}) m = M.ofVal ι (.set {elems x}) :=\n"
            if others.contains x then
              let cs := if inPlace.any (·.2 == x) then s!"(setE?_sound h_set_{x})"
                else "(.name (by decide) (by decide) (by decide))"
              head ++
              s!"    fun m => by\n      unfold S; rw [← hκ]\n" ++
              s!"      exact den_set_of_ev (T := temporals) h hι h_ok {cs} (by decide +kernel) (by decide +kernel) (by decide +kernel) h_ev_{leanName x} m\n"
            else match range x with
            | none => head ++ s!"    fun m => by simp only [Model.den, const_{leanName x}]; rfl\n"
            | some (a, b) =>
              let ends := [a, b].filterMap fun
                | .name c => some s!"const_{leanName c}"
                | _ => none
              head ++ s!"    fun m => by\n" ++
              s!"      have e : M.den (S M c) (.name {x.quote}) m = M.intvl (M.ofInt {num a}) (M.ofInt {num b}) := by\n" ++
              s!"        simp only [Model.den, Model.denList, «lookup_{x}», S_none M c \"..\" (by decide +kernel){String.join (ends.eraseDups.map (", " ++ ·))}]\n" ++
              s!"        rw [prim_other (o := \"..\") (by decide +kernel)]\n" ++
              s!"        show M.op \"..\" [_, _] = _\n" ++
              s!"        rw [tla_intvl]\n" ++
              (if ends.isEmpty then "" else
                s!"        simp only [c, cOf, List.lookup, String.reduceBEq, Option.map_some, Option.getD_some, ofVal_int]\n") ++
              s!"      rw [e, ofVal_set, List.map_map, ← enum_range h]\n" ++
              s!"      exact congrArg _ (List.map_congr_left fun i _ => by simp [ofVal_int])\n")
          if !world then
            world := true
            thms := thms ++ s!"
/-- The checker's context of the module's definitions, its constants
given `Γ`'s values, evaluating `n` deep, `states` and `enabled` what it has
found. -/
def toLtlWorld (Γ : List (_root_.String × Val)) (n : _root_.Nat) (states : Option (List State))
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)) : Ctx :=
  tie Oracle.exec \{ modWorld Γ D {strsLit vars} with states, enabled } n

theorem toLtlWorld_w (Γ n states enabled) :
    (toLtlWorld Γ n states enabled).w = \{ modWorld Γ D {strsLit vars} with states, enabled } := by
  cases n <;> rfl

/-- Its temporal definitions. -/
def temporals : List _root_.String := {strsLit T}

theorem calm_world (Γ n states enabled) : CalmWorld (toLtlWorld Γ n states enabled) temporals :=
  calmWorld_of (D := D) (vars := {strsLit vars}) (by rw [toLtlWorld_w]) (by decide +kernel)

/-- The scope `atomIn` reads an expression in, of this module, is `S`. -/
theorem sem_D \{U : Type} (M : Model U) (c : Consts U) (e : Expr) : M.sem (κ M c) D e = M.den (S M c) e := by
  rw [Model.sem, scopeRec_flat D_later]
  rfl
"
          if !others.isEmpty && !fragment then
            fragment := true
            thms := thms ++ s!"
/-- The operators' parameters and sets, as ref's `kindsOf` guesses them of
the module without its temporal definitions: `modOk?` checks them. -/
def fragKinds : Kinds :=
  {θLit}
"
          thms := thms ++ s!"
set_option maxRecDepth 8192 in
/-- {base}, of the formula `toLtl` writes of it in a context of the module's
definitions, its constants of any values `v`: each behavior satisfies it,
its atoms read as the checker's `atomIn` has them, the constants the same
values' (`constScope`, as `specSys`'s). -/
theorem {named} \{U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    {if vals.isEmpty then "" else s!"({" ".intercalate vals} : Val) "}{setVals}(n : _root_.Nat) (states : Option (List State)){
    if assumes.isEmpty then "" else s!"\n    (hA : Assumed M ⟨cOf M ι {Γ}, fun _ _ => M.default⟩)"}
    (enabled : Option (State → Env → Expr → Manyanlib.Ref.M Bool)){evals}{frag} :
    ∃ f, toLtl (toLtlWorld {Γ} n states enabled) [] true ({exprLit t.stmt}) 0 = .ok f ∧
      ∀ b : _root_.Nat → _root_.String → U, f.Sat (fun a => stepI M (M.atomIn ι (M.constScope ι {Γ}) D a.2 a.1)) b := by
  let c : Consts U := ⟨cOf M ι {Γ}, fun _ _ => M.default⟩
  have hκ : M.constScope ι {Γ} = κ M c := by rw [constScope_eq (by simp)]; rfl
  rw [hκ]
  have calm_world := calm_world {Γ} n states enabled
  have hd : (toLtlWorld {Γ} n states enabled).w.defs = (modWorld {Γ} D {strsLit vars}).defs := by rw [toLtlWorld_w]
  have lk : ∀ x v, (modWorld {Γ} D {strsLit vars}).defs.lookup x = some v → (toLtlWorld {Γ} n states enabled).lookup [] x = some v :=
    fun x v h => by simp [Ctx.lookup, hd, h]
  have lk_none : ∀ x, (modWorld {Γ} D {strsLit vars}).defs.lookup x = none → (toLtlWorld {Γ} n states enabled).lookup [] x = none :=
    fun x h => by simp [Ctx.lookup, hd, h]
  have nf : ∀ ρ e, (toLtlWorld {Γ} 0 none none).constLevel 100 ρ e = false → constBool (toLtlWorld {Γ} n states enabled) ρ e = none :=
    fun ρ e h => constBool_none (by rw [toLtlWorld_w, toLtlWorld_w]) (by rw [toLtlWorld_w, toLtlWorld_w]) h
  {if assumes.isEmpty then "have hA : Assumed M c := trivial\n  " else ""}have hr : ∀ e, (∀ y, e = .op \"ENABLED\" [y] → enabledMarks y = none) → M.atomIn ι (κ M c) D [] e = M.den (S M c) e :=
    fun e he => (atomIn_reads e he).trans (sem_D M c e)
{if sets.isEmpty then "" else s!"  have hS : M.scopeRec (κ M c ++ M.preludeScope) D = S M c := by
    rw [scopeRec_flat D_later]; rfl
  have hr_in : ∀ ρ e, (∀ y, e = .op \"ENABLED\" [y] → enabledMarks y = none) →
      M.atomIn ι (κ M c) D ρ e = M.den (M.constScope ι (vals ρ) ++ S M c) e :=
    fun ρ e he => by rw [atomIn_of_none he, semIn, hS]
  have lk_in : ∀ x w y, (y == x) = false → (modWorld {Γ} D {strsLit vars}).defs.lookup y = none →
      (toLtlWorld {Γ} n states enabled).lookup [(x, .val w)] y = none :=
    fun x w y hy h => by simp [Ctx.lookup, List.lookup, hy, hd, h]
{members}"}  exact sat_of_writes (r := fun a => M.atomIn ι (κ M c) D a.2 a.1) (ρ := []) (k := 64)
    {w}
    (by decide) ({pf})
"
        -- and of the specification's behaviors, as `specSys` has them
        if let some (i, n, v, p) := (if arities.isEmpty then invShape fm t.stmt else none).filter
            fun (i, _, v, p) => [i, v, p].all (Spec.Model.stateOkR? D.reverse) then
          thms := thms ++ s!"
set_option maxRecDepth 8192 in
/-- {base}: `{(print p).getD "?"}` holds at each state of each behavior of
`specSys` where the constants have `Γ`'s values and the model `md` has
`{(print i).getD "?"}` as an atom of the first state and `[{(print n).getD "?"}]_{(print v).getD "?"}` as an action of each step. -/
theorem {base}_spec \{U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (Γ : List (_root_.String × Val)) (hΓ : Γ.map (·.1) = cnames) (hA : Assumed M (⟨cOf M ι Γ, fun _ _ => M.default⟩)) (md : Manyanlib.Ref.Model)
    (hi : Ltl.atom (({exprLit i} : Expr), ([] : Env)) true ∈ md.init)
    (hb : ((.op \"[A]_\" [{exprLit n}, {exprLit v}] : Expr), ([] : Env)) ∈ md.box) :
    ∀ b, (specSys M ι Γ D md).Behaves b →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) D ({exprLit p}) (M.moment ι (b k) (b k))) :=
  spec_of_steps (ρ := S M (⟨cOf M ι Γ, fun _ _ => M.default⟩))
    (by rw [constScope_eq (by rw [hΓ]; decide +kernel), hΓ]; rfl)
    D_later (S_none M _ _ (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) (by kdecide))
    ({base}_steps M (⟨cOf M ι Γ, fun _ _ => M.default⟩) h hA) hi hb
"
  -- what the definitions and claims read that is not defined: a constant, else a variable or an operator of TLAPS
  let defined := D.map (·.1) ++ (Spec.prelude.map (·.1)).filter fun x => !allc.contains x && !arities.any (·.1 == x)
  let free := (reads.filter (!defined.contains ·)).eraseDups
  let consts := free.filter allc.contains
  let opcs := free.filter fun x => arities.any (·.1 == x)
  let others := free.filter fun x => !allc.contains x && !opcs.contains x
  for x in opcs do
    out := out ++ s!"\ntheorem opc_{leanName x} \{U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup {x.quote} = some (M.opConst c {x.quote}) :=
  constsScope_op (by decide +kernel) (by decide +kernel) (by decide +kernel)\n"
  for x in consts do
    out := out ++ s!"\ntheorem const_{leanName x} \{U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup {x.quote} = some (.exp fun _ => c.val {x.quote}) :=
  constsScope_const (by decide +kernel) (by decide +kernel)\n"
  let mut j := 0
  for x in others do
    j := j + 1
    out := out ++ s!"\n/-- {x} -/\ntheorem none_{j} \{U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup {x.quote} = none := S_none M c _ (by decide +kernel)\n"
  -- the prelude's sequence operators the module reads, of no definition or constant of its own
  let pres := reads.eraseDups.filter fun x => ["Head", "Tail", "\\o", "Append", "SubSeq"].contains x
    && !(D.map (·.1)).contains x && !allc.contains x && !arities.any (·.1 == x)
  let mut np := 0
  for x in pres do
    np := np + 1
    out := out ++ s!"\ntheorem pre_{np} \{U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup {x.quote} = some (.op (M.preFun {x.quote})) :=
  lookup_prelude_op (k := {((Spec.Model.preOps.lookup x).getD 0)}) (by decide) (by decide +kernel)
    (by simp [κ, Model.constsScope, cnames, onames, Function.comp_def])\n"
  -- only an operator a goal can reach has its lemmas: each is a check of the kernel over the module's names
  let reachable := reachedFrom D seeds
  out := out ++ pointwiseLean (pointwiseOps (D.map (·.1) ++ (allc ++ (arities.map (·.1)).eraseDups) ++ Spec.prelude.map (·.1))
    (D.filter (reachable.contains ·.1)))
  out := out ++ claims
  let opcs' := opcs.filter fun x => !(Spec.prelude.map (·.1)).contains x
  let lemmas := ["Valid", "Model.den", "Model.denList", "Model.denArgs", "List.lookup", "List.map",
    "String.reduceBEq", "ite_true", "ite_false", "prim_other", "actOps", "free_var", "free_Nat", "free_Int", "free_BOOLEAN", "free_STRING", "prim_prime", "prim_unchanged", "prim_box", "prim_angle", "prim_enabled", "prime_step",
    "Model.bindParams", "List.zip", "List.zipWith_cons_cons", "List.zipWith_nil_left", "List.zipWith_nil_right",
    "List.length_cons", "List.length_nil", "List.replicate_zero", "List.cons_append", "List.nil_append", "List.append_nil",
    "List.map_cons", "List.map_nil", "Nat.reduceAdd", "Nat.reduceSub", "Model.Arg.toExp",
    "Model.denUpdates", "List.foldl_cons", "List.foldl_nil"] ++ claimNames ++
    (consts.map (s!"const_{leanName ·}")) ++
    -- not that of a prelude operator it names: a step unfolds it where it cites the axiom's facts
    (opcs'.map (s!"opc_{leanName ·}")) ++ (if opcs'.isEmpty then [] else ["Model.opConst"]) ++
    ((List.range j).map (s!"none_{· + 1}")) ++ ((List.range np).map (s!"pre_{· + 1}")) ++
    (if np == 0 then [] else ["preFun_head", "preFun_tail", "preFun_concat", "preFun_append", "preFun_subseq"]) ++
    ["tla_enum", "tla_tuple", "tla_product", "tla_if", "tla_not", "tla_conj", "tla_disj", "tla_imp", "tla_iff", "tla_eq", "tla_neq", "tla_mem", "tla_notin", "tla_subseteq", "tla_subset", "tla_supseteq", "tla_supset", "tla_cup", "tla_cap", "tla_setminus", "tla_SUBSET", "tla_UNION", "tla_DOMAIN", "tla_app", "tla_funcSet", "tla_oneArg", "tla_extend", "tla_Seq", "tla_Len", "tla_add", "tla_sub", "tla_mul", "tla_div", "tla_mod", "tla_neg", "tla_le", "tla_ge", "tla_lt", "tla_gt", "tla_intvl"]
  out := out ++ s!"
/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) \"unfold_defs\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as one string: an array literal nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← (\"{" ".intercalate lemmas}\".splitOn \" \").toArray.mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n.toName):ident)
    `(tactic| simp (config := \{ decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, $ds,*, $ls,*] $[$loc]?)
#require_macro unfoldDefs

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax \"tla\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))
" ++ thms
  if world then
    out := out.replace "import Manyanlib.Ref.Spec.Liveness\n"
      "import Manyanlib.Ref.Spec.Liveness\nimport Manyanlib.Ref.Spec.ToLtl\n"
  if fragment then
    out := out.replace "import Manyanlib.Ref.Spec.ToLtl\n" "import Manyanlib.Ref.Spec.ToLtl\nimport Manyanlib.Ref.Spec.ToLtlSet\n"
  return out ++ s!"\nend {ns}\n"

end Manyanlib.Ref
