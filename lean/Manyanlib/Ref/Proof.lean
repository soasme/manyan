import Manyanlib.Ref.Check
import Manyanlib.Ref.Print
import Manyanlib.Ref.Spec.FlatCheck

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
states. Each other step TLAPS allows (`SUFFICES`, `ASSUME`/`PROVE`,
`CASE`, `PICK`, ...) is read, and left open.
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
  /-- A step of a kind not read: its keyword. -/
  | other (label : String) (kind : String)
  deriving Repr, Inhabited
end

structure Theorem where
  name : Option String
  stmt : Expr
  pf : Proof
  deriving Repr, Inhabited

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

/-- Facts, separated by commas, up to `DEF`, `DEFS` or the end. -/
partial def factsP : P (List Fact) := do
  let mut out := []
  repeat
    match ← peek with
    | .id "DEF" | .id "DEFS" => break
    | t =>
      if let some _ := stepLevel t then
        let .id x ← next | throw "a step"
        out := out ++ [.step x]
      else if let .id x := t then
        let _ ← next
        out := out ++ [.name (← qualP x)]
      else break
    if !(← isSym ",") then break
    let _ ← next
  pure out

/-- `DEF` names. -/
def defsP : P (List String) := do
  if (← isId "DEF") || (← isId "DEFS") then
    let _ ← next
    let mut out := []
    repeat
      out := out ++ [← qualP (← ident)]
      if !(← isSym ",") then break
      let _ ← next
    pure out
  else pure []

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

/-- The steps of level `k`, up to their `QED`. -/
partial def stepsP (k : Nat) : P (List ProofStep) := do
  let mut out := []
  repeat
    let t ← peek
    if stepLevel t != some k then break
    let .id label ← next | throw "a step"
    match ← peek with
    | .id "QED" =>
      let _ ← next
      out := out ++ [.qed label (← proofP k)]
      break
    | .id "USE" => let _ ← next; out := out ++ [.use label (← factsP) (← defsP)]
    | .id "HIDE" =>
      let _ ← next
      out := out ++ [.hide label (← factsP) (← defsP)]
    | .id w =>
      if ["SUFFICES", "ASSUME", "CASE", "PICK", "HAVE", "TAKE", "WITNESS", "DEFINE"].contains w then
        let _ ← next
        -- skipped up to the next step of this level or less
        repeat
          let u ← peek
          if u == .sym "end" || u == .sym "====" || (stepLevel u).any (· ≤ k) then break
          skip
        out := out ++ [.other label w]
      else
        let e := lower (← expr)
        out := out ++ [.claim label e (← proofP k)]
    | _ =>
      let e := lower (← expr)
      out := out ++ [.claim label e (← proofP k)]
  pure out
end

/-- The `THEOREM`s of the tokens of a file, in order. -/
partial def theoremsP : P (List Theorem) := do
  let mut out := []
  repeat
    match ← peek with
    | .sym "end" => break
    | .id "THEOREM" | .id "LEMMA" | .id "PROPOSITION" | .id "COROLLARY" =>
      let _ ← next
      let name ← if (← peek 1) == .sym "==" then do
          let x ← ident; let _ ← next; pure (some x)
        else pure none
      let stmt := lower (← expr)
      out := out ++ [{ name, stmt, pf := ← proofP 0 }]
    | _ => skip
  pure out

/-- The theorems of a file's text. -/
def theoremsOf (s : String) : Except String (List Theorem) := do
  let toks ← tokenize s
  let (ts, _) ← theoremsP.run { toks := stepTokens toks }
  pure ts

/-! ## Goals -/

/-- `e` as a Lean term. -/
def exprLit (e : Expr) : String :=
  (((repr e).pretty 100).replace "Manyanlib.Ref.Expr." ".").replace "Manyanlib.Ref.Binder." "."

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

/-- `Init /\ [][N]_v /\ WF_v(A) => (P ~> Q)` of the claim, its names
unfolded where they must be: `(Init, N, v, A, P, Q)`. -/
def wfShape (m : Module) (e : Expr) (ok : String → Bool := fun _ => true) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  match unfoldTop m ok e with
  | .op "=>" [s, g] => match unfoldTop m ok g with
    | .op "~>" [p, q] => do
      let cs := conjuncts m ok s
      let (n, v) ← cs.findSome? fun | .op "[]" [.op "[A]_" [n, v]] => some (n, v) | _ => none
      let a ← cs.findSome? fun
        | .op "WF_" [v', a] => if print v' == print v then some a else none
        | _ => none
      let i ← match cs.filter (!hasTemporal ·) with | [i] => some i | _ => none
      if cs.length != 3 || hasTemporal n || hasTemporal v || hasTemporal a || hasTemporal p || hasTemporal q then none
      else some (i, n, v, a, p, q)
    | _ => none
  | _ => none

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
  let find (c : Expr) := (facts.find? fun (_, c') => print c' == print c).map (·.1)
  let f1 ← find (.op "=>" [i, ai])
  facts.findSome? fun (f2, c2) => match c2 with
    | .op "=>" [i', I] => if print i' != print i then none else do
      let f3 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "'" [I]])
      let f4 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "[A]_" [an, w]])
      pure (I, f1, f2, f3, f4)
    | _ => none

/-- Of the cited steps, the three WF1 needs for `[][n]_v /\ WF_v(a) => (p ~> q)`. -/
def wf1Of (facts : List (String × Expr)) (n v a p q : Expr) : Option (String × String × String) := do
  let find (c : Expr) := (facts.find? fun (_, c') => print c' == print c).map (·.1)
  let f1 ← find (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])
  let f2 ← find (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])
  let f3 ← find (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])
  pure (f1, f2, f3)

/-- Of the cited steps `(name, claim)`, the three INV1 needs for
`i /\\ [][n]_v => []p`: `i => I`, `I /\\ [n]_v => I'`, `I => p`. -/
def inv1Of (facts : List (String × Expr)) (i n v p : Expr) : Option (Expr × String × String × String) :=
  let same (a b : Expr) := print a == print b
  facts.findSome? fun (f1, c1) => match c1 with
    | .op "=>" [i', I] => if !same i' i then none else do
      let (f2, _) ← facts.find? fun (_, c) => same c (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "'" [I]])
      let (f3, _) ← facts.find? fun (_, c) => same c (.op "=>" [I, p])
      pure (I, f1, f2, f3)
    | _ => none

/-- A goal: its Lean name, the TLA⁺ step, the facts it may use (the Lean
names of the goals they are), the definitions it may unfold, and its
claim. -/
structure Goal where
  name : String
  text : String
  facts : List String
  defs : List String
  claim : Expr

def leanName (label : String) : String :=
  String.ofList (label.toList.filter fun c => c.isAlphanum)

/-- The Lean names of the goals of the facts `fs`. -/
def factNames (known : List (String × String)) (fs : List Fact) : List String :=
  fs.filterMap fun
    | .step l => known.lookup l
    | .name x => known.lookup x

mutual
/-- The goals of a proof of `claim`, its Lean name `base`, the facts known
being `known` (a label or name, and its goal's Lean name), and `USE`d
being the facts `uf` and the definitions `ud`. -/
partial def proofGoals (base : String) (known : List (String × String)) (uf ud : List String) (claim : Expr)
    (text : String) : Proof → List Goal
  | .steps ss => stepsGoals base known uf ud claim text ss
  | .by_ fs ds =>
    let facts := (uf ++ factNames known fs).eraseDups
    [{ name := base, text, claim, facts, defs := (ud ++ ds).eraseDups }]
  | _ => [{ name := base, text, claim, facts := uf, defs := ud }]

partial def stepsGoals (base : String) (known : List (String × String)) (uf ud : List String) (claim : Expr)
    (text : String) : List ProofStep → List Goal
  | [] => []
  | .claim l e pf :: ss =>
    let n := s!"{base}_{leanName l}"
    -- a step with steps of its own is proved by their QED
    let proved := match pf with
      | .steps _ => s!"{n}_qed"
      | _ => n
    proofGoals n known uf ud e s!"{l}. {(print e).getD "?"}" pf ++
      stepsGoals base ((l, proved) :: known) uf ud claim text ss
  | .qed l pf :: _ => proofGoals s!"{base}_qed" known uf ud claim s!"{l} QED of {text}" pf
  | .use _ fs ds :: ss => stepsGoals base known (uf ++ factNames known fs) (ud ++ ds) claim text ss
  | .hide _ fs ds :: ss =>
    let hid := factNames known fs
    stepsGoals base known (uf.filter (!hid.contains ·)) (ud.filter (!ds.contains ·)) claim text ss
  | _ :: ss => stepsGoals base known uf ud claim text ss
end

/-- The name of the lemma that unfolds `x`. -/
def lookupName (x : String) : String := s!"«lookup_{x}»"

/-- Whether goal `g` unfolds `x`: one of its `DEF`s, or what an instance
substitutes for a constant or variable (`I!$c`), no definition. -/
def unfolds (g : Goal) (x : String) : Bool := g.defs.contains x || x.contains '$'

/-- The constants of `m` and of the modules it extends, as `flatPlain`
orders their definitions; their operator constants; their assumptions. -/
def allConsts (mods : List Module) : Nat → Module → List String × List (String × Nat) × List Expr
  | 0, _ => ([], [], [])
  | n + 1, m =>
    let ext := m.extends_.map fun x => match mods.find? (·.name == x) with
      | some e => allConsts mods n e
      | none => ([], [], [])
    (ext.flatMap (·.1) ++ m.consts, ext.flatMap (·.2.1) ++ m.arities, ext.flatMap (·.2.2) ++ m.assumes)

/-- The Lean file of the goals of module `m`'s theorems, `mods` the
modules it uses, as `modSem` reads them. -/
def goalsLean (mods : List Module) (m : Module) (ts : List Theorem) : Except String String := do
  let (allc, arities, assumes) := allConsts mods (mods.length + 1) m
  let allc := allc.eraseDups
  if !arities.isEmpty then throw "operator constants: not yet"
  let plain := Spec.Model.plain? mods (mods.length + 1) m
  let D ← if plain then pure (flatPlain mods (mods.length + 1) m) else
    match flattenParts mods m [] (mods.length + 1) with
    | .ok fm => pure fm.defs
    | .error e => throw s!"{m.name}: {repr e}"
  let ns := leanName m.name
  let mut out := s!"import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness

/-! Goals of the theorems of module {m.name}, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false

namespace {ns}
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model

def m : Module :=
  {moduleLit m}

def mods : List Module := [
  {",\n  ".intercalate (mods.map moduleLit)}]

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := {strsLit allc}

/-- The constants, each `c`'s value of it. -/
noncomputable def κ \{U : Type} (c : _root_.String → U) : Scope U :=
  cnames.map fun y => (y, .exp fun _ => c y)

/-- What `e` means in the module as written. -/
noncomputable def sem \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ c) e

{if plain then "/-- The definitions of the module and of those it extends, in order. -/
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
def ok (e : Expr) : Bool := avoids? (m.instances.flatMap (instSubsts mods mods.length) ++ hidExt mods mods.length m) e
"}
/-- The scope they make. -/
noncomputable def S \{U : Type} (M : Model U) (c : _root_.String → U) : Scope U :=
  M.scopeOf (κ c ++ M.preludeScope) D

/-- The module as written means what its definitions do. -/
theorem sem_eq \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  {if plain then "rw [sem, M.modSem_flat (plain?_sound (by decide +kernel)) (by decide +kernel) (scoped?_sound (by decide +kernel))
    (laterUses?_sound (by decide +kernel))" else "rw [sem, M.modSem_flatOk (κ := κ c) (D := D) (valScope_consts cnames c) hfl
    (flatOk?_avoids (e := .name \"TRUE\") (by decide +kernel) he)"}, Model.sem, scopeRec_flat (laterUses?_sound (by decide +kernel))]
  rfl

{"".intercalate (D.map fun (x, ps, d) =>
  let mean := if ps.isEmpty then s!".exp (M.den (S M c) ({exprLit d}))"
    else s!".op fun as => M.den (M.bindParams {strsLit ps} as ++ S M c) ({exprLit d})"
  s!"/-- {x}{if ps.isEmpty then "" else "(" ++ ", ".intercalate ps ++ ")"} == {(print d).getD "?"} -/
theorem {lookupName x} \{U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup {x.quote} = some ({mean}) :=
  lookup_flat (D := D) (ps := {strsLit ps}) (laterUses?_sound (by decide +kernel)) (by decide +kernel) (hasDef?_sound (by decide +kernel))
    (by decide +kernel)

")}
/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none \{U : Type} (M : Model U) (c : _root_.String → U) (x : _root_.String)
    (h : (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  scope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed \{U : Type} (M : Model U) (c : _root_.String → U) : Prop :=
  {if assumes.isEmpty then "True" else " ∧ ".intercalate (assumes.map fun a => s!"Valid M c ({exprLit a})")}

/-- INV1: `Init /\\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 \{U : Type} (M : Model U) (c : _root_.String → U) \{i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op \"=>\" [i, Inv]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"'\" [Inv]]))
    (h3 : Valid M c (.op \"=>\" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"'\", \"[A]_\"], (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

/-- Refinement: `Init /\\\\ [][N]_v => AInit /\\\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine \{U : Type} (M : Model U) (c : _root_.String → U) \{i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op \"=>\" [i, ai])) (h2 : Valid M c (.op \"=>\" [i, Inv]))
    (h3 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"'\" [Inv]]))
    (h4 : Valid M c (.op \"=>\" [.op \"/\\\\\" [Inv, .op \"[A]_\" [n, v]], .op \"[A]_\" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"'\", \"[A]_\"], (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

/-- WF1: `Init /\\\\ [][N]_v /\\\\ WF_v(A) => (P ~> Q)` of its three
premises, `P` and `Q` state predicates. -/
theorem wf1 \{U : Type} (M : Model U) (c : _root_.String → U) \{i n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (h3 : Valid M c (.op \"=>\" [p, .op \"ENABLED\" [.op \"<<A>>_\" [a, v]]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k))) →
      M.WF (M.den (S M c) a) (M.den (S M c) v) b →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) := by
  intro b h0 hb hwf k hk
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e \{ cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\", \"ENABLED\"],
      (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hP)
    (by unfold S κ; exact statePred_of_check hQ) (hv _ h1) (hv _ h2) (hv _ h3) b hb hwf k hk
"
  -- names unfold to their definitions in the modules extended too
  let fm := { m with defs := D }
  let mut claims := ""
  let mut thms := ""
  let mut claimNames : List String := []
  let mut reads : List String := D.flatMap fun (_, ps, d) => d.uses.filter (!ps.contains ·)
  let mut k := 0
  for t in ts do
    k := k + 1
    let base := t.name.getD s!"thm{k}"
    let mut stmts : List (String × String × List String × String × List String) := []
    let mut claimOf : List (String × Expr) := []
    for g in proofGoals base [] [] [] t.stmt s!"THEOREM {(print t.stmt).getD "?"}" t.pf do
      reads := reads ++ g.claim.uses
      let hyps := g.facts.map fun f => s!"\n    (h_{f} : Valid M c claim_{f})"
      -- the goal, `SEM` each expression's meaning; and the expressions
      let box (n v : Expr) := s!"(.op \"[A]_\" [{exprLit n}, {exprLit v}])"
      let shape : Option (String × List String) := match invShape fm g.claim with
        | some (i, n, v, p) => some (s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      ∀ k, M.holds (SEM({exprLit p}) (stepAt b k))", [s!"({exprLit i})", box n v, s!"({exprLit p})"])
        | none => match wfShape fm g.claim with
          | some (i, n, v, a, p, q) => some (s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      M.WF (SEM({exprLit a})) (SEM({exprLit v})) b →
      ∀ k, M.holds (SEM({exprLit p}) (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (SEM({exprLit q}) (stepAt b j))",
            [s!"({exprLit i})", box n v, s!"({exprLit a})", s!"({exprLit v})", s!"({exprLit p})", s!"({exprLit q})"])
          | none => match refShape fm g.claim with
            | some (i, n, v, ai, an, w) => some (s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      M.holds (SEM({exprLit ai}) (stepAt b 0)) ∧
        ∀ k, M.holds (SEM{box an w} (stepAt b k))", [s!"({exprLit i})", box n v, s!"({exprLit ai})", box an w])
            | none => if hasTemporal g.claim then none else
              some (s!"∀ s t, M.holds (SEMclaim_{g.name} \{ cur := s, nxt := t })", [s!"claim_{g.name}"])
      let stmt := shape.map fun (st, _) => st.replace "SEM" "M.den (S M c) "
      claims := claims ++ s!"\n/-- {g.text} -/\ndef claim_{g.name} : Expr :=\n  {exprLit g.claim}\n"
      claimNames := claimNames ++ [s!"claim_{g.name}"]
      claimOf := claimOf ++ [(g.name, g.claim)]
      -- INV1, of the cited steps that are its three premises; else `tla`
      let lookups := ", ".intercalate ((D.map (·.1)).filter (unfolds g) |>.map lookupName)
      let body := match invShape fm g.claim (unfolds g) with
        | some (i, n, v, p) => match inv1Of (g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)) i n v p with
          | some (inv, f1, f2, f3) => s!" :=\n  inv1 M c ({exprLit inv}) (by decide +kernel) h_{f1} h_{f2} h_{f3}\n"
          | none => " := by\n  sorry\n"
        | none => match wfShape fm g.claim (unfolds g) with
          | some (_, n, v, a, p, q) => match wf1Of (g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)) n v a p q with
            | some (f1, f2, f3) => s!" :=\n  wf1 M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2} h_{f3}\n"
            | none => " := by\n  sorry\n"
          | none => match refShape fm g.claim (unfolds g) with
            | some (i, n, v, ai, an, w) => match refOf (g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)) i n v ai an w with
              | some (inv, f1, f2, f3, f4) =>
                s!" :=\n  refine M c ({exprLit inv}) (by decide +kernel) h_{f1} h_{f2} h_{f3} h_{f4}\n"
              | none => " := by\n  sorry\n"
            | none => s!" := by\n  first | tla [{lookups}] | sorry\n"
      match stmt with
      | some st =>
        thms := thms ++
          s!"\n{if body.endsWith "| sorry\n" then "set_option maxHeartbeats 4000000 in\n" else ""}theorem {g.name} \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c){String.join hyps} :\n    {st}{body}"
        stmts := stmts ++ [(g.name, st, g.facts, shape.getD ("", []))]
      | none => thms := thms ++ s!"\n-- {g.name}: a temporal claim not of the form Init /\\ [][Next]_v => []P, left open\n"
    -- the theorem, of its steps: its goal, or its proof's QED's
    let top := match t.pf with
      | .steps _ => s!"{base}_qed"
      | _ => base
    if let some (_, st, _, (tmpl, es)) := stmts.find? (·.1 == top) then
      let rec term (fuel : Nat) (n : String) : Option String := match fuel with
        | 0 => none
        | fuel + 1 => do
          let (_, _, fs, _) ← stmts.find? (·.1 == n)
          let args ← fs.mapM (term fuel)
          pure s!"({n} M c h hA{String.join (args.map (" " ++ ·))})"
      if let some pf := term (stmts.length + 1) top then
        let rws := ", ".intercalate (es.eraseDups.map (s!"sem_eq M c {·} (by decide +kernel)"))
        thms := thms ++ s!"\n/-- {base}, of its steps, in the module's definitions. -/\ntheorem {base}_steps \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c) :\n    {st} :=\n  {pf}\n"
        thms := thms ++ s!"\n/-- {base}, in the module as written. -/\ntheorem {base}_holds \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c) :\n    {tmpl.replace "SEM" "sem M c "} := by\n  rw [{rws}]\n  exact {base}_steps M c h hA\n"
        -- and of the specification's behaviors, as `specSys` has them
        if let some (i, n, v, p) := invShape fm t.stmt then
          thms := thms ++ s!"
/-- {base}: `{(print p).getD "?"}` holds at each state of each behavior of
`specSys` where the constants have `Γ`'s values and the model `md` has
`{(print i).getD "?"}` as an atom of the first state and `[{(print n).getD "?"}]_{(print v).getD "?"}` as an action of each step. -/
theorem {base}_spec \{U : Type} (M : Model U) (h : M.Axioms) (ι : _root_.String → U)
    (Γ : List (_root_.String × Val)) (hΓ : Γ.map (·.1) = cnames) (hA : Assumed M (cOf M ι Γ)) (md : Manyanlib.Ref.Model)
    (hi : Ltl.atom (({exprLit i} : Expr), ([] : Env)) true ∈ md.init)
    (hb : ((.op \"[A]_\" [{exprLit n}, {exprLit v}] : Expr), ([] : Env)) ∈ md.box) :
    ∀ b, (specSys M ι Γ D md).Behaves b →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) D ({exprLit p}) (M.moment ι (b k) (b k))) :=
  spec_of_steps (ρ := S M (cOf M ι Γ))
    (by rw [constScope_eq (by rw [hΓ]; decide +kernel), hΓ]; rfl)
    (laterUses?_sound (by decide +kernel)) (S_none M _ _ (by decide +kernel))
    (by unfold S κ; exact statePred_of_check (by decide +kernel))
    (by unfold S κ; exact statePred_of_check (by decide +kernel))
    (by unfold S κ; exact statePred_of_check (by decide +kernel))
    ({base}_steps M (cOf M ι Γ) h hA) hi hb
"
  -- what the definitions and claims read that is not defined: a constant, else a variable or an operator of TLAPS
  let defined := D.map (·.1) ++ Spec.prelude.map (·.1)
  let free := (reads.filter (!defined.contains ·)).eraseDups
  let consts := free.filter allc.contains
  let others := free.filter (!allc.contains ·)
  for x in consts do
    out := out ++ s!"\ntheorem const_{leanName x} \{U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup {x.quote} = some (.exp fun _ => c {x.quote}) :=
  scope_const (by decide +kernel) (by decide +kernel)\n"
  let mut j := 0
  for x in others do
    j := j + 1
    out := out ++ s!"\n/-- {x} -/\ntheorem none_{j} \{U : Type} (M : Model U) (c : _root_.String → U) :
    (S M c).lookup {x.quote} = none := S_none M c _ (by decide +kernel)\n"
  out := out ++ claims
  let lemmas := ["↓ Model.den_record", "↓ Model.den_recordSet", "Valid", "Model.den", "Model.denList", "Model.denArgs", "List.lookup", "List.map",
    "String.reduceBEq", "ite_true", "ite_false", "prim_other", "actOps", "free_var", "prim_prime", "prim_unchanged", "prim_box", "prim_angle", "prim_enabled", "prime_step",
    "Model.bindParams", "List.zip", "List.zipWith_cons_cons", "List.zipWith_nil_left", "List.zipWith_nil_right",
    "List.length_cons", "List.length_nil", "List.replicate_zero", "List.cons_append", "List.nil_append", "List.append_nil",
    "List.map_cons", "List.map_nil", "Nat.reduceAdd", "Nat.reduceSub", "Model.Arg.toExp",
    "Model.denUpdates", "List.foldl_cons", "List.foldl_nil"] ++ claimNames ++
    (consts.map (s!"const_{leanName ·}")) ++
    ((List.range j).map (s!"none_{· + 1}")) ++
    ["tla_enum", "tla_tuple", "tla_product", "tla_if", "tla_not", "tla_conj", "tla_disj", "tla_imp", "tla_iff", "tla_eq", "tla_neq", "tla_mem", "tla_notin", "tla_subseteq", "tla_subset", "tla_supseteq", "tla_supset", "tla_cup", "tla_cap", "tla_setminus", "tla_SUBSET", "tla_UNION", "tla_DOMAIN", "tla_app", "tla_funcSet", "tla_oneArg", "tla_extend", "tla_Seq", "tla_Len", "tla_add", "tla_sub", "tla_mul", "tla_div", "tla_mod", "tla_neg", "tla_le", "tla_ge", "tla_lt", "tla_gt", "tla_intvl"]
  out := out ++ s!"
/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax \"unfold_defs\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) =>
    `(tactic| simp (config := \{ decide := true }) only [{", ".intercalate lemmas}, $ls,*] $[$loc]?)

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax \"tla\" \" [\" Lean.Parser.Tactic.simpLemma,* \"]\" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))
" ++ thms
  return out ++ s!"\nend {ns}\n"

end Manyanlib.Ref
