import Manyanlib.Ref.Check
import Manyanlib.Ref.Print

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
  | hide (label : String)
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
        out := out ++ [.name x]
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
      out := out ++ [← ident]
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
      let _ ← factsP; let _ ← defsP
      out := out ++ [.hide label]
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

/-- `e` with the name of a definition of no parameters at its top
replaced by its body, again until it is not one. -/
partial def unfoldTop (m : Module) : Expr → Expr
  | .name x => match m.defs.find? (·.1 == x) with
    | some (_, [], d) => unfoldTop m d
    | _ => .name x
  | e => e

/-- `Init /\ [][Next]_v => []P` of the claim, its names unfolded where
they must be: `(Init, Next, v, P)`. -/
def invShape (m : Module) (e : Expr) : Option (Expr × Expr × Expr × Expr) :=
  match unfoldTop m e with
  | .op "=>" [a, g] => match unfoldTop m a, unfoldTop m g with
    | .op "/\\" [i, b], .op "[]" [p] => match unfoldTop m b with
      | .op "[]" [.op "[A]_" [n, v]] =>
        if hasTemporal i || hasTemporal n || hasTemporal v || hasTemporal p then none else some (i, n, v, p)
      | _ => none
    | _, _ => none
  | _ => none

/-- A goal: its Lean name, the TLA⁺ step, the facts it may use (the Lean
names of the goals they are), and its claim. -/
structure Goal where
  name : String
  text : String
  facts : List String
  claim : Expr

def leanName (label : String) : String :=
  String.ofList (label.toList.filter fun c => c.isAlphanum)

mutual
/-- The goals of a proof of `claim`, its Lean name `base`, the facts known
being `known` (a label or name, and its goal's Lean name). -/
partial def proofGoals (base : String) (known : List (String × String)) (claim : Expr) (text : String) :
    Proof → List Goal
  | .steps ss => stepsGoals base known claim text ss
  | .by_ fs _ => [{ name := base, text, claim, facts := fs.filterMap fun
      | .step l => known.lookup l
      | .name x => known.lookup x }]
  | _ => [{ name := base, text, claim, facts := [] }]

partial def stepsGoals (base : String) (known : List (String × String)) (claim : Expr) (text : String) :
    List ProofStep → List Goal
  | [] => []
  | .claim l e pf :: ss =>
    let n := s!"{base}_{leanName l}"
    proofGoals n known e s!"{l}. {(print e).getD "?"}" pf ++ stepsGoals base ((l, n) :: known) claim text ss
  | .qed l pf :: _ => proofGoals s!"{base}_qed" known claim s!"{l} QED of {text}" pf
  | .use _ fs _ :: ss =>
    let used := fs.filterMap fun
      | .step l => known.lookup l
      | .name x => known.lookup x
    (stepsGoals base known claim text ss).map fun g => { g with facts := (g.facts ++ used).eraseDups }
  | _ :: ss => stepsGoals base known claim text ss
end

/-- The Lean file of the goals of module `m`'s theorems, `mods` the
modules it uses, as `modSem` reads them. -/
def goalsLean (mods : List Module) (m : Module) (ts : List Theorem) : Except String String := do
  if !m.arities.isEmpty then throw "operator constants: not yet"
  let ns := leanName m.name
  let mut out := s!"import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Induction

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

/-- The constants, each `c`'s value of it. -/
noncomputable def κ \{U : Type} (c : _root_.String → U) : Scope U :=
  m.consts.map fun y => (y, .exp fun _ => c y)

/-- What `e` means in the module as written. -/
noncomputable def sem \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ c) e

/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- The scope they make. -/
noncomputable def S \{U : Type} (M : Model U) (c : _root_.String → U) : Scope U :=
  M.scopeOf (κ c ++ M.preludeScope) D

/-- The module as written means what its definitions do. -/
theorem sem_eq \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flat (plain?_sound (by decide +kernel)) (by decide +kernel) (scoped?_sound (by decide +kernel))
    (laterUses?_sound (by decide +kernel)), Model.sem, scopeRec_flat (laterUses?_sound (by decide +kernel))]
  rfl

/-- `e` holds of every two states. -/
def Valid \{U : Type} (M : Model U) (c : _root_.String → U) (e : Expr) : Prop :=
  ∀ s t, M.holds (sem M c e \{ cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed \{U : Type} (M : Model U) (c : _root_.String → U) : Prop :=
  {if m.assumes.isEmpty then "True" else " ∧ ".intercalate (m.assumes.map fun a => s!"Valid M c ({exprLit a})")}
"
  let mut k := 0
  for t in ts do
    k := k + 1
    let base := t.name.getD s!"thm{k}"
    for g in proofGoals base [] t.stmt s!"THEOREM {(print t.stmt).getD "?"}" t.pf do
      let hyps := g.facts.map fun f => s!"\n    (h_{f} : Valid M c claim_{f})"
      let stmt := match invShape m g.claim with
        | some (i, n, v, p) => some s!"∀ b, M.holds (sem M c ({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (sem M c (.op \"[A]_\" [{exprLit n}, {exprLit v}]) (stepAt b k))) →
      ∀ k, M.holds (sem M c ({exprLit p}) (stepAt b k))"
        | none => if hasTemporal g.claim then none else some s!"Valid M c claim_{g.name}"
      out := out ++ s!"\n/-- {g.text} -/\ndef claim_{g.name} : Expr :=\n  {exprLit g.claim}\n"
      match stmt with
      | some st => out := out ++
          s!"\ntheorem {g.name} \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c){String.join hyps} :\n    {st} := by\n  sorry\n"
      | none => out := out ++ s!"\n-- {g.name}: a temporal claim not of the form Init /\\ [][Next]_v => []P, left open\n"
  return out ++ s!"\nend {ns}\n"

end Manyanlib.Ref
