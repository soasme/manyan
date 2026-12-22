import Manyanlib.Ref.Check
import Manyanlib.Ref.Context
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
  /-- `ASSUME hs PROVE g`. -/
  | assume (label : String) (hs : List Hyp) (g : Expr) (pf : Proof)
  /-- `SUFFICES ASSUME hs PROVE e` (`SUFFICES e`, `hs` none): what the steps
  after it prove, of its context, in place of the goal. -/
  | suffices (label : String) (hs : List Hyp) (e : Expr) (pf : Proof)
  /-- `PICK x \in s : p`: the steps after it of such an `x`. -/
  | pick (label x : String) (s p : Expr) (pf : Proof)
  /-- `TAKE x1 \in s1, ...`, of a goal `\A x1 \in s1 : ...`. -/
  | take (label : String) (xs : List (String × Expr))
  /-- `HAVE e`, of a goal `e' => g`: `e` of `e'`. -/
  | have_ (label : String) (e : Expr) (pf : Proof)
  /-- `DEFINE x(ps) == d`: written out in the steps after it. -/
  | define (label x : String) (ps : List String) (d : Expr)
  /-- `CASE p`: the goal, `p` assumed. -/
  | case_ (label : String) (p : Expr) (pf : Proof)
  /-- A step of a kind not read: its keyword. -/
  | other (label : String) (kind : String)
  deriving Repr, Inhabited
end

/-- A theorem: `ASSUME hyps PROVE goal`, or `goal` (`hyps` none). -/
structure Theorem where
  name : Option String
  hyps : List Hyp := []
  goal : Expr
  pf : Proof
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
  | .pick l x s p pf => .pick l x (f s) (f p) (pf.mapE f)
  | .take l xs => .take l (xs.map fun (x, s) => (x, f s))
  | .have_ l e pf => .have_ l (f e) (pf.mapE f)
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

/-- A definition `x == d` or `x(p1, ..., pn) == d` of a step. -/
partial def defP : P (String × List String × Expr) := do
  let x ← ident
  let mut ps := []
  if ← isSym "(" then
    let _ ← next
    repeat
      ps := ps ++ [← ident]
      if !(← isSym ",") then break
      let _ ← next
    if !(← isSym ")") then throw "a definition"
    let _ ← next
  if !(← isSym "==") then throw "a definition"
  let _ ← next
  pure (x, ps, lower (← expr))

/-- `ASSUME h1, ..., hn PROVE g` after its `ASSUME`: what it assumes, and
`g`. `NEW x \in S`, `NEW x` and `NEW CONSTANT x` are `\A x`. None of a
`NEW` of another kind (`VARIABLE`, `ACTION`, an operator). -/
partial def assumeP : P (Option (List Hyp × Expr)) := do
  let mut hs : List (Option Hyp) := []
  repeat
    if ← isId "NEW" then
      let _ ← next
      -- `NEW CONSTANT x`; of another kind, or an operator `NEW F(_)`, not read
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
      else hs := hs ++ [if kind == "CONSTANT" then some (.new x (.name "$any")) else none]
    else hs := hs ++ [some (.fact (lower (← expr)))]
    if !(← isSym ",") then break
    let _ ← next
  if !(← isId "PROVE") then throw "PROVE"
  let _ ← next
  let g := lower (← expr)
  pure ((hs.mapM id).map (·, g))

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
    match ← try some <$> stepP label k lost catch _ => pure none with
    | some (.define _ x ps d, l) =>
      let f := σ
      σ := fun e => f (e.unfoldDef x ps d); lost := l
    | some (st, l) => out := out ++ [st.mapE σ]; lost := l
    | none =>
      repeat
        let u ← peek
        if u == .sym "end" || u == .sym "====" || (stepLevel u).any (· ≤ k) then break
        skip
      out := out ++ [if qed then .qed label .none else .other label "unread"]
    if qed then break
  pure out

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
    -- `x, y \in S, z \in T`, or `x, y` of no set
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
    xs := xs ++ names.map (·, Expr.name "$any")
    pure (if lost then .other label "TAKE" else .take label xs, lost)
  | .id "HAVE" =>
    let _ ← next
    let e := lower (← expr)
    let pf ← proofP k
    pure (if lost then .other label "HAVE" else .have_ label e pf, lost)
  | .id "DEFINE" => let _ ← next; let (x, ps, d) ← defP; pure (.define label x ps d, lost)
  | .id "PICK" =>
    let _ ← next
    let x ← ident
    let s ← if ← isSym "\\in" then do let _ ← next; pure (lower (← expr)) else pure (.name "$any")
    if !(← isSym ":") then throw "PICK of several"
    let _ ← next
    let p := lower (← expr)
    let pf ← proofP k
    pure (if lost then .other label "PICK" else .pick label x s p pf, lost)
  | .id w =>
    if w == "WITNESS" then throw w
    -- `x == d`, a definition without `DEFINE`
    else match ← try some <$> defP catch _ => pure none with
      | some (x, ps, d) => pure (.define label x ps d, lost)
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
  repeat
    match ← peek with
    | .sym "end" => break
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
        catch _ => pure none
      match t with
      | some (some t) => out := out ++ [t]
      | some none => pure ()
      | none => skip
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

/-- `a` and `b` are the same expression (`print` gives none of some). -/
def sameE (a b : Expr) : Bool := reprStr a == reprStr b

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
      let box (c : Expr) := match c with | .op "[]" [.op "[A]_" [n, v]] => some (n, v) | _ => none
      let (n, v) ← match cs.filterMap box with | [b] => some b | _ => none
      let fair ← (cs.filter fun c => hasTemporal c && (box c).isNone).mapM fun
        | .op "WF_" [v, a] => some ⟨false, v, a, none⟩
        | .op "SF_" [v, a] => some ⟨true, v, a, none⟩
        | .bind .all x s (.op "WF_" [v, a]) => some ⟨false, v, a, some (x, s)⟩
        | .bind .all x s (.op "SF_" [v, a]) => some ⟨true, v, a, some (x, s)⟩
        | _ => none
      let init ← match cs.filter (!hasTemporal ·) with | [] => some none | [i] => some (some i) | _ => none
      let sets := (bound :: fair.map (·.bound)).filterMap (·.map (·.2))
      if ([n, v, p, q] ++ sets ++ fair.flatMap (fun f => [f.v, f.a])).any hasTemporal then none
      else some { init, n, v, fair, p, q, bound }
    | _ => none
  | _ => none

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

/-- The proof of a liveness step from the cited steps: implication, WF1,
SF1, transitivity or disjunction; else none. A cited leads-to step may
assume less than the goal does: an `Init` or fairness fewer. -/
def liveProof (l : Live) (facts : List (String × Expr)) (lives : List (String × Live)) : Option String := do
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
  -- of each `x \in s`: WF1 or SF1 of a fairness condition of each, premises of each
  if let some (x, s) := l.bound then
    let all (e : Expr) := find (.bind .all x s e)
    let progress := l.fair.zipIdx.findSome? fun (f, k) => if !same f.v l.v || !sameB f.bound l.bound then none else do
      let f1 ← all (.op "=>" [.op "/\\" [l.p, .op "[A]_" [l.n, l.v]], .op "\\/" [.op "'" [l.p], .op "'" [l.q]]])
      let f2 ← all (.op "=>" [.op "/\\" [l.p, .op "<<A>>_" [.op "/\\" [l.n, f.a], l.v]], .op "'" [l.q]])
      let f3 ← all (.op "=>" [l.p, .op "ENABLED" [.op "<<A>>_" [f.a, l.v]]])
      some (s!"intro b {hs}\n  exact {if f.strong then "sf1a" else "wf1a"} M c (by decide +kernel) (by decide +kernel) " ++
        s!"(by decide +kernel) (by decide +kernel) h_{f1} h_{f2} h_{f3} b Hb F{k}")
    if let some pf := progress then return pf
  -- P => Q
  if let some f := (if l.bound.isSome then none else find (.op "=>" [l.p, l.q])) then
    return s!"{intro}exact imp_lt M c h_{f} b k hk"
  -- WF1 or SF1, of a fairness condition on `<<A>>_v`
  let progress := l.fair.zipIdx.findSome? fun (f, k) =>
    let (st, v', a) := (f.strong, f.v, f.a)
    if !same v' l.v || f.bound.isSome || l.bound.isSome then none else do
    let f1 ← find (.op "=>" [.op "/\\" [l.p, .op "[A]_" [l.n, l.v]], .op "\\/" [.op "'" [l.p], .op "'" [l.q]]])
    let f2 ← find (.op "=>" [.op "/\\" [l.p, .op "<<A>>_" [.op "/\\" [l.n, a], l.v]], .op "'" [l.q]])
    let en := Expr.op "ENABLED" [.op "<<A>>_" [a, l.v]]
    let pre := s!"{intro}exact {if st then "sf1" else "wf1"} M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2}"
    match find (.op "=>" [l.p, en]) with
    | some f3 => some s!"{pre} h_{f3} b Hb F{k} k hk"
    | none => if !st then none else do
      let f3 ← lt l.p en
      some s!"{intro}exact sf1lt M c (by decide +kernel) (by decide +kernel) h_{f1} h_{f2} b Hb F{k} (h_{f3}) k hk"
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
    | .op "=>" [i', I] => if print i' != print i then none else do
      let f3 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "'" [I]])
      let f4 ← find (.op "=>" [.op "/\\" [I, .op "[A]_" [n, v]], .op "[A]_" [an, w]])
      pure (I, f1, f2, f3, f4)
    | _ => none

/-- Of the cited steps `(name, claim)`, the three INV1 needs for
`i /\\ [][n]_v => []p`: `i => I`, `I /\\ [n]_v => I'`, `I => p`. -/
def inv1Of (facts : List (String × Expr)) (i n v p : Expr) : Option (Expr × String × String × String) :=
  let same := sameE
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

/-- The Lean name of the goal that proves a claim, its own `n`, of the proof `pf`:
of steps, their QED's. -/
partial def provedBy (n : String) : Proof → String
  | .steps ss => match ss.findSome? fun | .qed _ pf => some pf | _ => none with
    | some pf => provedBy s!"{n}_qed" pf
    | none => s!"{n}_qed"
  | _ => n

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
    let goals (l : String) (hs' : List Hyp) (e : Expr) (t : String) (pf : Proof) :=
      let n := s!"{base}_{leanName l}"
      proofGoals n known uf ud hs' e s!"{l}. {t}" pf ++
        stepsGoals base qed ((l, provedBy n pf) :: known) uf ud hs claim text ss
    let after (l : String) (c : Expr) (t : String) (pf : Proof) (hs' : List Hyp) (e : Expr) :=
      let n := s!"{base}_{leanName l}"
      let sq := s!"{n}_qed"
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
    | .pick l x s p pf => after l (.bind .ex x s p) s!"PICK {x}" pf [.new x s, .fact p] claim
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
        let n := s!"{base}_{leanName l}"
        proofGoals n known uf ud (hs ++ [.fact e']) e s!"{l}. HAVE {(print e).getD "?"}" pf ++
          stepsGoals base qed ((l, provedBy n pf) :: known) uf ud (hs ++ [.fact e']) g text ss
      | _ => stepsGoals base qed known uf ud hs claim text ss
    | .other .. | .define .. => stepsGoals base qed known uf ud hs claim text ss
end

/-- `c = closeE hs g`, `c1 = closeE hs (\E x \in s : p)` and
`c2 = closeE hs (\A x \in s : p => g)`, `g` not of `x`: `(hs, x, s, p, g)`. -/
partial def pickOf (c c1 c2 : Expr) : Option (List Hyp × String × Expr × Expr × Expr) :=
  match c1, c2 with
  | .bind .ex x s p, .bind .all x' s' (.op "=>" [p', g]) =>
    if x == x' && sameE s s' && sameE p p' && sameE g c && !(Spec.Model.allNames c).contains x then
      some ([], x, s, p, c) else peel
  | _, _ => peel
where
  peel := match c, c1, c2 with
    | .op "=>" [h, c], .op "=>" [h1, c1], .op "=>" [h2, c2] =>
      if sameE h h1 && sameE h h2 then (pickOf c c1 c2).map fun (hs, r) => (.fact h :: hs, r) else none
    | .bind .all y s c, .bind .all y1 s1 c1, .bind .all y2 s2 c2 =>
      if y == y1 && y == y2 && sameE s s1 && sameE s s2 then
        (pickOf c c1 c2).map fun (hs, r) => (.new y s :: hs, r) else none
    | _, _, _ => none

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
set_option autoImplicit false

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

/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress \{U : Type} (M : Model U) (c : _root_.String → U) \{n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"[A]_\" [n, v]], .op \"\\\\/\" [.op \"'\" [p], .op \"'\" [q]]]))
    (h2 : Valid M c (.op \"=>\" [.op \"/\\\\\" [p, .op \"<<A>>_\" [.op \"/\\\\\" [n, a], v]], .op \"'\" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op \"[A]_\" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim \"<<A>>_\" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ [\"=>\", \"/\\\\\", \"\\\\/\", \"'\", \"[A]_\", \"<<A>>_\"],
      (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S κ; exact statePred_of_check hP)
    (by unfold S κ; exact statePred_of_check hQ) h1 h2 b hb hfair

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled \{U : Type} (M : Model U) (c : _root_.String → U) (a v : Expr) :
    M.den (S M c) (.op \"ENABLED\" [.op \"<<A>>_\" [a, v]]) =
      M.prim \"ENABLED\" [M.prim \"<<A>>_\" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

/-- WF1: `[][N]_v /\\\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 \{U : Type} (M : Model U) (c : _root_.String → U) \{n v a p q : Expr}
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
theorem sf1 \{U : Type} (M : Model U) (c : _root_.String → U) \{n v a p q : Expr}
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
theorem sf1lt \{U : Type} (M : Model U) (c : _root_.String → U) \{n v a p q : Expr}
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
theorem wf1a \{U : Type} (M : Model U) (c : _root_.String → U) \{x : _root_.String} \{s n v a p q : Expr}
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
      (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S κ; exact statePred_cons_of_check hP x u)
    (fun u => by unfold S κ; exact statePred_cons_of_check hQ x u) hNv h1 h2 h3 b hb hwf

/-- SF1 of each `x \\in s`. -/
theorem sf1a \{U : Type} (M : Model U) (c : _root_.String → U) \{x : _root_.String} \{s n v a p q : Expr}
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
theorem self_imp \{U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true) : Valid M c (closeE hs (.op \"=>\" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

/-- `PICK x \\in s : p`, of a context `hs`. -/
theorem pick \{U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (x : _root_.String) (s p g : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true) (hxx : (x != \"=>\") = true)
    (hg : (allNames g).contains x = false)
    (h1 : Valid M c (closeE hs (.bind .ex x s p))) (h2 : Valid M c (closeE hs (.bind .all x s (.op \"=>\" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (by simpa using hxx) (by simpa using hg) _ (h1 s' t) (h2 s' t)

/-- Modus ponens, of a context `hs`. -/
theorem mp \{U : Type} (M : Model U) (c : _root_.String → U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != \"=>\" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op \"=>\" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c \"=>\" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt \{U : Type} (M : Model U) (c : _root_.String → U) \{p q : Expr}
    (h : Valid M c (.op \"=>\" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c \"=>\" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\\\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt \{U : Type} (M : Model U) (c : _root_.String → U) \{p q : Expr}
    (hs : (D.map (·.1) ++ cnames ++ prelude.map (·.1)).contains \"\\\\/\" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op \"\\\\/\" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h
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
    for g in proofGoals base [] [] [] t.hyps t.goal s!"THEOREM {(print t.stmt).getD "?"}" t.pf do
      reads := reads ++ g.claim.uses
      -- a cited step: of its statement, a temporal one's too
      let hyps := g.facts.map fun f => match stmts.find? (·.1 == f) with
        | some (_, st, _, _) => s!"\n    (h_{f} : {st})"
        | none => s!"\n    (h_{f} : Valid M c claim_{f})"
      -- the goal, `SEM` each expression's meaning; and the expressions
      let box (n v : Expr) := s!"(.op \"[A]_\" [{exprLit n}, {exprLit v}])"
      -- and the theorem's statement, of `Ltl.Sat` as the checker reads a temporal formula
      let sat (f : String) := s!"({f}).Sat (stepI M) b"
      let atom (e : String) := sat s!"Ltl.atom (SEM{e}) true"
      let bx (e : String) := sat s!"ltlBox (SEM{e})"
      let shape : Option (String × List String × String) := match invShape fm g.claim with
        | some (i, n, v, p) => some (s!"∀ b, M.holds (SEM({exprLit i}) (stepAt b 0)) →
      (∀ k, M.holds (SEM{box n v} (stepAt b k))) →
      ∀ k, M.holds (SEM({exprLit p}) (stepAt b k))", [s!"({exprLit i})", box n v, s!"({exprLit p})"],
          s!"∀ b, {atom s!"({exprLit i})"} →\n      {bx (box n v)} →\n      {bx s!"({exprLit p})"}")
        | none => match liveShape fm g.claim with
          | some l => some (l.stmt, l.exprs, l.satStmt)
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
      let lookups := ", ".intercalate ((D.map (·.1)).filter (unfolds g) |>.map lookupName)
      let body := match invShape fm g.claim (unfolds g) with
        | some (i, n, v, p) => match inv1Of (g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)) i n v p with
          | some (inv, f1, f2, f3) => s!" :=\n  inv1 M c ({exprLit inv}) (by decide +kernel) h_{f1} h_{f2} h_{f3}\n"
          | none => " := by\n  sorry\n"
        | none => match (liveShape fm g.claim (unfolds g)).bind fun _ => liveShape fm g.claim with
          | some l =>
            let facts := g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)
            let lives := facts.filterMap fun (f, c) => (liveShape fm c).map ((f, ·) : Live → String × Live)
            match liveProof l facts lives with
            | some pf => s!" := by\n  {pf}\n"
            | none => " := by\n  sorry\n"
          | none => match refShape fm g.claim (unfolds g) with
            | some (i, n, v, ai, an, w) => match refOf (g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)) i n v ai an w with
              | some (inv, f1, f2, f3, f4) =>
                s!" :=\n  refine M c ({exprLit inv}) (by decide +kernel) h_{f1} h_{f2} h_{f3} h_{f4}\n"
              | none => " := by\n  sorry\n"
            | none =>
              -- modus ponens, of cited `e => claim` and `e`; else `tla`
              let facts : List (String × Expr) := g.facts.filterMap fun f => (claimOf.lookup f).map (f, ·)
              let mp : Option (String × String × List Hyp × Expr × Expr) :=
                if hasTemporal g.claim then none else facts.findSome? fun (f1 : String × Expr) =>
                  facts.findSome? fun (f2 : String × Expr) => (mpOf g.claim f1.2 f2.2).map fun r => (f1.1, f2.1, r)
              let hyps (hs : List Hyp) := reprStr hs |>.replace "Manyanlib.Ref.Hyp." "Hyp." |>.replace "Manyanlib.Ref.Expr." "." |>.replace "Manyanlib.Ref.Binder." "."
              let pk : Option (String × String × List Hyp × String × Expr × Expr × Expr) :=
                if hasTemporal g.claim then none else facts.findSome? fun (f1 : String × Expr) =>
                  facts.findSome? fun (f2 : String × Expr) => (pickOf g.claim f1.2 f2.2).map fun r => (f1.1, f2.1, r)
              match mp, selfOf g.claim, pk with
              | _, _, some (f1, f2, hs, x, s, p, g') =>
                s!" :=\n  pick M c {hyps hs} {x.quote} ({exprLit s}) ({exprLit p}) ({exprLit g'}) (by decide +kernel) " ++
                  s!"(by decide +kernel) (by decide +kernel) h_{f1} h_{f2}\n"
              | _, some (hs, a), none => s!" :=\n  self_imp M c {hyps hs} ({exprLit a}) (by decide +kernel)\n"
              | some (f1, f2, hs, a, g'), none, none =>
                s!" :=\n  mp M c {hyps hs} ({exprLit a}) ({exprLit g'}) (by decide +kernel) h_{f1} h_{f2}\n"
              | none, none, none =>
                -- else of the facts at the goal's two states, for `grind` instantiates no `∀ s t`
                let inst := String.join (g.facts.filter (claimOf.lookup · |>.any (!hasTemporal ·)) |>.map fun f =>
                  s!"have := h_{f} s t; ")
                let again := if inst.isEmpty then "" else s!" | (intro s t; {inst}tla [{lookups}])"
                s!" := by\n  first | tla [{lookups}]{again} | sorry\n"
      match stmt with
      | some st =>
        thms := thms ++
          s!"\n{if body.endsWith "| sorry\n" then "set_option maxHeartbeats 4000000 in\n" else ""}theorem {g.name} \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c){String.join hyps} :\n    {st}{body}"
        stmts := stmts ++ [(g.name, st, g.facts, (shape.map fun (_, es, h) => (h, es)).getD ("", []))]
      | none => thms := thms ++ s!"\n-- {g.name}: a temporal claim of none of the forms read, left open\n"
    -- the theorem, of its steps: its goal, or its proof's QED's
    let top := provedBy base t.pf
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
        thms := thms ++ s!"\n/-- {base}, in the module as written. -/\ntheorem {base}_holds \{U : Type} (M : Model U) (c : _root_.String → U)\n    (h : M.Axioms) (hA : Assumed M c) :\n    {tmpl.replace "SEM" "sem M c "} := by\n  rw [{rws}]\n  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using {base}_steps M c h hA\n"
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
