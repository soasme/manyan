import Manyanlib.Ref.Syntax

/-!
# Reading TLA⁺

Expressions, modules and model configurations. Operators bind as in the
table of precedence in *Specifying Systems* (section 15.2.1); a binder's
body reaches as far right as it can; a junction list (`/\` or `\/` items
aligned in a column) ends at a token in or left of its column.
-/
namespace Manyanlib.Ref

inductive Tok where
  | num (n : Nat)
  | str (s : String)
  | id (s : String)
  | sym (s : String)
  /-- What is wrong with a string: an error where a module reads it. -/
  | bad (why : String)
  deriving BEq, Repr, Inhabited

/-- The token as a module writes it. -/
def Tok.text : Tok → String
  | .num n => toString n
  | .str s => s.quote
  | .id s | .sym s | .bad s => s

structure Token where
  tok : Tok
  col : Nat
  deriving Inhabited

/-- Symbols longest first, each with the name the parser knows it by. -/
def symbols : List (String × String) :=
  [("-+->", "-+->"), ("...", "..."), ("<=>", "<=>"), ("|->", "|->"), ("<<", "<<"), (">>", ">>"), ("==", "=="), ("/\\", "/\\"),
   ("\\/", "\\/"), ("=>", "=>"), ("->", "->"), ("<-", "<-"), ("<=", "<="), ("=<", "<="), (">=", ">="),
   ("/=", "#"), ("..", ".."), (":>", ":>"), ("@@", "@@"), ("[]", "[]"), ("<>", "<>"), ("~>", "~>"),
   -- operators a module may define
   ("(\\X)", "\\otimes"), ("(+)", "\\oplus"), ("(-)", "\\ominus"), ("(.)", "\\odot"), ("(/)", "\\oslash"),
   ("::=", "::="), (":=", ":="),
   ("++", "++"), ("**", "**"), ("//", "//"), ("%%", "%%"), ("##", "##"), ("$$", "$$"), ("??", "??"),
   ("&&", "&&"), ("||", "||"), ("^^", "^^"), ("<:", "<:"), ("--", "--"), ("-|", "-|"), ("|-", "|-"),
   ("|=", "|="), ("=|", "=|"), ("!!", "!!"), ("^+", "^+"), ("^*", "^*"), ("^#", "^#")]

/-- Postfix operators a module may define. -/
def postfixes : List String := ["^+", "^*", "^#"]

/-- An operator of one argument the token is, prefix or postfix. -/
def unary : Tok → Option String
  | .sym o => if postfixes.contains o || ["[]", "<>", "~", "'"].contains o then some o else none
  | .id o => if ["SUBSET", "UNION", "DOMAIN", "ENABLED", "UNCHANGED"].contains o then some o else none
  | _ => none

def words : List (String × String) :=
  [("lnot", "~"), ("neg", "~"), ("leq", "<="), ("geq", ">="),
   ("union", "\\cup"), ("intersect", "\\cap"), ("circ", "\\o"), ("times", "\\X"), ("equiv", "<=>"),
   ("neq", "#"), ("exists", "\\E"), ("forall", "\\A")]

/-- `\land` and `\lor` are the infix operators `/\` and `\/` but never bullets:
the token keeps its own name, and an operator is read by this one. -/
def infixName : String → String
  | "\\land" => "/\\"
  | "\\lor" => "\\/"
  | o => o

partial def tokenize (s : String) : Except String (Array Token) :=
  go s.toList 1 #[]
where
  push (out : Array Token) (t : Tok) (col : Nat) := out.push { tok := t, col }
  go : List Char → Nat → Array Token → Except String (Array Token)
  | [], _, out => pure out
  | '\n' :: cs, _, out => go cs 1 out
  -- a carriage return ends it too, as SANY's
  | '\\' :: '*' :: cs, col, out => go (cs.dropWhile fun d => d != '\n' && d != '\r') col out
  | '(' :: '*' :: cs, col, out => comment cs 1 (col + 2) out
  | c :: cs, col, out =>
    let all := c :: cs
    if c.isWhitespace then go cs (col + 1) out
    -- a word of letters, digits and _ is a name unless it is all digits: 1a is a name
    else if c.isAlphanum || c == '_' then
      let w := all.takeWhile fun d => d.isAlphanum || d == '_'
      -- the `00` of a step label `<2>00` is kept as written, a name
      let label := w.head? == some '0' && w.length > 1 && (out.back?.any fun u => u.tok == .sym ">" && u.col + 1 == col) &&
        (out[out.size - 3]?.any (·.tok == .sym "<"))
      let t := if w.all Char.isDigit && !label then .num (String.ofList w).toNat! else .id (String.ofList w)
      -- a decimal, 3.14 (16.1.11): a real number, which `ref` does not have
      match all.drop w.length with
      | '.' :: d :: _ =>
        if w.all Char.isDigit && d.isDigit then
          let f := (all.drop (w.length + 1)).takeWhile Char.isDigit
          let x := String.ofList (w ++ '.' :: f)
          go (all.drop (w.length + 1 + f.length)) (col + x.length) (push out (.id s!"the real number {x}") col)
        else go (all.drop w.length) (col + w.length) (push out t col)
      | _ => go (all.drop w.length) (col + w.length) (push out t col)
    else if c == '"' then str cs [] (col + 1) col out
    else if c == '-' && all.take 4 == ['-', '-', '-', '-'] then
      let n := (all.takeWhile (· == '-')).length
      go (all.drop n) (col + n) (push out (.sym "----") col)
    else if c == '=' && all.take 4 == ['=', '=', '=', '='] then
      let n := (all.takeWhile (· == '=')).length
      go (all.drop n) (col + n) (push out (.sym "====") col)
    -- \b101, \o17, \h1F: a number in base 2, 8 or 16, as SANY reads it
    else if let some (base, ds) := (if c == '\\' then radix cs else none) then
      let n := ds.foldl (fun n d => n * base + digit d) 0
      go (cs.drop (ds.length + 1)) (col + 2 + ds.length) (push out (.num n) col)
    else if c == '\\' && (cs.head?.map Char.isAlpha).getD false then
      let w := String.ofList (cs.takeWhile Char.isAlpha)
      let name := (words.lookup w).getD ("\\" ++ w)
      go (cs.drop w.length) (col + 1 + w.length) (push out (.sym name) col)
    else
      let rest := String.ofList all
      match symbols.find? (fun (t, _) => rest.startsWith t) with
      | some (t, name) => go (all.drop t.length) (col + t.length) (push out (.sym name) col)
      | none => go cs (col + 1) (push out (.sym (String.singleton c)) col)
  digit (d : Char) : Nat :=
    if d.isDigit then d.toNat - '0'.toNat else d.toLower.toNat - 'a'.toNat + 10
  /-- After a backslash, a base and its digits. -/
  radix : List Char → Option (Nat × List Char)
    | k :: rest =>
      let base := match k.toLower with | 'b' => 2 | 'o' => 8 | 'h' => 16 | _ => 0
      let ds := rest.takeWhile fun d => (d.isDigit || (base == 16 && d.toLower ≥ 'a' && d.toLower ≤ 'f')) &&
        digit d < base
      if base == 0 || ds.isEmpty then none else some (base, ds)
    | [] => none
  str : List Char → List Char → Nat → Nat → Array Token → Except String (Array Token)
  | '"' :: cs, acc, col, start, out => go cs (col + 1) (push out (.str (String.ofList acc.reverse)) start)
  | '\\' :: e :: cs, acc, col, start, out => do
    -- the only escapes (Specifying Systems 16.1.10)
    match e with
      | 'n' => str cs ('\n' :: acc) (col + 2) start out
      | 't' => str cs ('\t' :: acc) (col + 2) start out
      | 'r' => str cs ('\r' :: acc) (col + 2) start out
      | 'f' => str cs ('\x0c' :: acc) (col + 2) start out
      | '"' | '\\' => str cs (e :: acc) (col + 2) start out
      | c => bad cs (col + 2) start out s!"\\{c} in a string, which is none of \\\" \\\\ \\t \\n \\f \\r"
  | c :: cs, acc, col, start, out => str cs (c :: acc) (col + 1) start out
  | [], _, _, _, _ => throw "a string without its closing quote"
  bad : List Char → Nat → Nat → Array Token → String → Except String (Array Token)
  | '"' :: cs, col, start, out, why => go cs (col + 1) (push out (.bad why) start)
  | '\\' :: _ :: cs, col, start, out, why => bad cs (col + 2) start out why
  | _ :: cs, col, start, out, why => bad cs (col + 1) start out why
  | [], _, _, _, _ => throw "a string without its closing quote"
  comment : List Char → Nat → Nat → Array Token → Except String (Array Token)
  | '*' :: ')' :: cs, 1, col, out => go cs (col + 2) out
  | '*' :: ')' :: cs, n, col, out => comment cs (n - 1) (col + 2) out
  | '(' :: '*' :: cs, n, col, out => comment cs (n + 1) (col + 2) out
  | '\n' :: cs, n, _, out => comment cs n 1 out
  | _ :: cs, n, col, out => comment cs n (col + 1) out
  | [], _, _, _ => throw "a comment without its closing *)"

/-- Infix operators, each with its precedence range and whether it
associates to the left (*Specifying Systems* Table 6): two whose ranges
overlap are not written next to each other without parentheses, unless
they are one operator that associates. -/
def infixRanges : List (String × Nat × Nat × Bool) :=
  [("=>", 1, 1, false), ("<=>", 2, 2, false), ("~>", 2, 2, false), ("-+->", 2, 2, false),
   ("/\\", 3, 3, true), ("\\/", 3, 3, true),
   ("=", 5, 5, false), ("#", 5, 5, false), ("<", 5, 5, false), (">", 5, 5, false), ("<=", 5, 5, false),
   (">=", 5, 5, false), ("\\in", 5, 5, false), ("\\notin", 5, 5, false), ("\\subseteq", 5, 5, false),
   ("\\subset", 5, 5, false), ("\\supseteq", 5, 5, false), ("\\supset", 5, 5, false),
   (":=", 5, 5, false), ("::=", 5, 5, false), ("\\prec", 5, 5, false), ("\\succ", 5, 5, false),
   ("\\preceq", 5, 5, false), ("\\succeq", 5, 5, false), ("\\sim", 5, 5, false), ("\\simeq", 5, 5, false),
   ("\\approx", 5, 5, false), ("\\cong", 5, 5, false), ("\\asymp", 5, 5, false), ("\\doteq", 5, 5, false),
   ("\\propto", 5, 5, false), ("\\sqsubseteq", 5, 5, false), ("\\sqsupseteq", 5, 5, false),
   ("\\sqsubset", 5, 5, false), ("\\sqsupset", 5, 5, false), ("\\ll", 5, 5, false), ("\\gg", 5, 5, false),
   ("-|", 5, 5, false), ("|-", 5, 5, false), ("|=", 5, 5, false), ("=|", 5, 5, false), ("\\cdot", 5, 14, true),
   ("@@", 6, 6, true), (":>", 7, 7, false), ("<:", 7, 7, false),
   ("\\cup", 8, 8, true), ("\\cap", 8, 8, true), ("\\", 8, 8, false),
   ("..", 9, 9, false), ("...", 9, 9, false), ("!!", 9, 13, false), ("##", 9, 13, true), ("$", 9, 13, true),
   ("$$", 9, 13, true), ("??", 9, 13, true), ("\\sqcap", 9, 13, true), ("\\sqcup", 9, 13, true),
   ("\\uplus", 9, 13, true), ("\\wr", 9, 14, false),
   ("+", 10, 10, true), ("++", 10, 10, true), ("\\oplus", 10, 10, true), ("%", 10, 11, false),
   ("%%", 10, 11, true), ("|", 10, 11, true), ("||", 10, 11, true), ("\\X", 10, 13, true),
   ("-", 11, 11, true), ("--", 11, 11, true), ("\\ominus", 11, 11, true),
   ("*", 13, 13, true), ("**", 13, 13, true), ("/", 13, 13, false), ("//", 13, 13, false),
   ("\\div", 13, 13, false), ("\\o", 13, 13, true), ("&", 13, 13, true), ("&&", 13, 13, true),
   ("\\otimes", 13, 13, true), ("\\oslash", 13, 13, false), ("\\odot", 13, 13, true),
   ("\\star", 13, 13, true), ("\\bullet", 13, 13, true), ("\\bigcirc", 13, 13, true),
   ("^", 14, 14, false), ("^^", 14, 14, false)]

/-- Infix operators and the bottom of their precedence range, which
orders two whose ranges do not overlap. -/
def infixes : List (String × Nat) := infixRanges.map fun (o, lo, _) => (o, lo)

/-- The top of `o`'s precedence range, and whether it associates. -/
def infixTop (o : String) : Nat × Bool :=
  match infixRanges.lookup o with
  | some (_, hi, a) => (hi, a)
  | none => (0, false)

/-- Prefix operators and their precedence ranges (Table 6): an infix
operator whose range is above `-.`'s applies first, as in `-a^b`; one
whose range overlaps it is not written after its operand without
parentheses. -/
def prefixRanges : List (String × Nat × Nat) :=
  [("-.", 12, 12), ("~", 4, 4), ("[]", 4, 15), ("<>", 4, 15), ("DOMAIN", 9, 9), ("SUBSET", 8, 8),
   ("UNION", 8, 8), ("ENABLED", 4, 15), ("UNCHANGED", 4, 15)]

/-- Whether `a o b o' c` needs parentheses to say which applies first. -/
def conflicts (o o' : String) : Bool :=
  match infixRanges.lookup o, infixRanges.lookup o' with
  | some (l, h, a), some (l', h', _) => l ≤ h' && l' ≤ h && !(o == o' && a)
  | _, _ => false

/-- `name(params) == INSTANCE module WITH x <- e, ...`, `name` empty for
an unnamed one. -/
structure Instance where
  name : String
  params : List String := []
  module : String
  substs : List (String × Expr)
  /-- `LOCAL INSTANCE`: seen in its module only. -/
  isLocal : Bool := false
  /-- How many of its module's definitions are before it. -/
  after : Nat := 0

structure Parser where
  toks : Array Token
  pos : Nat := 0
  /-- The column of the junction list being read: a token in or left of it ends an item. -/
  fence : Nat := 0
  /-- The instances `LET I == INSTANCE M IN e` read, lifted to the module,
  each under a name of its own, `I$N$k` in the module `N`. -/
  lifted : Array Instance := #[]
  /-- The definitions `LET RECURSIVE` declares, lifted to the module as the
  instances are, each passed the names bound around it first. -/
  liftedDefs : Array (String × List String × Expr) := #[]
  /-- Each of those, and how many names it is passed before its parameters. -/
  liftedRecs : Array (String × Nat) := #[]
  lets : Nat := 0
  /-- The module being read. -/
  module : String := ""
  /-- The names bound where the parser is, each a value (not an operator
  parameter): what a LET's instance may use and is passed. -/
  scope : List String := []

abbrev P := StateT Parser (Except String)

/-- `p` read with the names `xs` bound too. -/
def binding {α} (xs : List String) (p : P α) : P α := do
  let saved := (← get).scope
  modify fun s => { s with scope := xs ++ saved }
  let r ← p
  modify fun s => { s with scope := saved }
  pure r

/-- The names the bounds of a quantifier, set or function bind. -/
def boundNames (gs : List (List Expr × Expr)) : List String :=
  gs.flatMap fun (ps, _) => ps.flatMap fun
    | .name x => [x]
    | .op _ xs => xs.flatMap Expr.uses
    | _ => []

def peekToken (k : Nat := 0) : P (Option Token) := do
  let s ← get
  pure s.toks[s.pos + k]?

def peek (k : Nat := 0) : P Tok := do
  let s ← get
  match s.toks[s.pos + k]? with
  | some t => pure (if t.col ≤ s.fence then .sym "end" else t.tok)
  | none => pure (.sym "end")

def next : P Tok := do
  let t ← peek
  if let .bad why := t then throw why
  modify fun s => { s with pos := s.pos + 1 }
  pure t

/-- `next`, of text between modules, which nothing reads. -/
def skip : P Unit := modify fun s => { s with pos := s.pos + 1 }

def isSym (t : String) : P Bool := return (← peek) == .sym t
def isId (t : String) : P Bool := return (← peek) == .id t

def expect (t : String) : P Unit := do
  let got ← next
  if got != .sym t && got != .id t then throw s!"expected {t}, not {got.text}"

def ident : P String := do
  match ← next with
  | .id x => pure x
  | t => throw s!"expected a name, not {t.text}"

/-- A name declared, or an operator: `_++_` infix, `-._` prefix minus. -/
def declName : P String := do
  match ← peek, ← peek 1 with
  | .id "_", .sym o =>
    let _ ← next; let _ ← next
    if !postfixes.contains o then let _ ← ident   -- _++_; _^+ has no second _
    pure o
  | .sym "-", .sym "." => let _ ← next; let _ ← next; let _ ← ident; pure "-."
  | _, _ => ident

/-- `e` with `@` the name `@e`, except where an `EXCEPT` inside binds `@`. -/
partial def atExpr : Expr → Expr
  | .name "@" => .name "@e"
  | .op o args => .op o (args.map atExpr)
  | .bind b x s body => .bind b x (atExpr s) (atExpr body)
  | .lambda ps body => .lambda ps (atExpr body)
  | .record fs => .record (fs.map fun (f, e) => (f, atExpr e))
  | .recordSet fs => .recordSet (fs.map fun (f, e) => (f, atExpr e))
  | .except f us => .except (atExpr f) (us.map fun (ks, v) => (ks.map atExpr, v))
  | .letIn x ps d body => .letIn x ps (atExpr d) (atExpr body)
  | .case arms other => .case (arms.map fun (p, a) => (atExpr p, atExpr a)) (other.map atExpr)
  | e => e

/-- `x \in S` or `<<x, y>> \in S`, the bound of a binder: what it binds,
`x` or `<<x, y>>`, and the set. -/
def bound? : Expr → Option (Expr × Expr)
  | .op "\\in" [p@(.name _), s] => some (p, s)
  | .op "\\in" [p@(.op "<<>>" xs), s] => if xs.all (· matches .name _) then some (p, s) else none
  | _ => none

/-- `body` with what a bound binds given its parts of `v`. -/
def letPat (p v body : Expr) : Expr :=
  match p with
  | .op "<<>>" xs => xs.zipIdx.foldr (fun (x, i) e => match x with
      | .name x => .letIn x [] (.op "app" [v, .int (i + 1)]) e
      | _ => e) body
  | .name x => .letIn x [] v body
  | _ => body

/-- `v` is a tuple of `k` parts: `v = <<x1, .., xk>>` for some `x1`, ..,
`xk`. The domain first, so a tuple of other length is not one at once;
written `{1, .., k}`, which needs no module (`..` is Naturals'). -/
def isTuple (v : Expr) (k : Nat) : Expr :=
  let dom := Expr.op "{}" ((List.range k).map fun i => .int (i + 1 : Nat))
  .op "/\\" [.op "=" [.op "DOMAIN" [v], dom], .op "=" [v, .bind .fcn "#i" dom (.op "app" [v, .name "#i"])]]

/-- `body` with what a bound `p` binds of `v`, as Specifying Systems
(§16.1) defines tuple binders. Under a quantifier, `CHOOSE` or a set
filter (`b`), `<<x1, .., xk>> \in S` ranges over the `k`-tuples of `S`
only: `\E <<x1, .., xk>> \in S : P` is `\E x1, .., xk : <<x1, .., xk>> \in S
/\ P`. In a set map or a function, `xi` is `z[i]`, `z` the tuple
`CHOOSE <<x1, .., xk>> : v = <<x1, .., xk>>`: `v` if it is one, else
`CHOOSE w : FALSE`, which TLA⁺ leaves open (written `CHOOSE w \in {} :
TRUE`, the same choice: of no value). -/
def bindPat (b : Binder) (p v body : Expr) : Expr :=
  match p with
  | .op "<<>>" xs => match b with
    | .all => .op "=>" [isTuple v xs.length, letPat p v body]
    | .ex | .choose | .filter => .op "/\\" [isTuple v xs.length, letPat p v body]
    | _ => letPat p (.op "IF" [isTuple v xs.length, v, .bind .choose "#w" (.op "{}" []) (.bool true)]) body
  | _ => letPat p v body

/-- A quantifier over each bound in turn; `<<x, y>> \in S` binds a tuple
of `S` and gives `x` and `y` its parts (`bindPat`). -/
def nest (b : Binder) (bounds : List (Expr × Expr)) (body : Expr) : Expr :=
  bounds.foldr (fun (p, s) e => match p with
    | .name x => .bind b x s e
    | _ => .bind b "#t" s (bindPat b p (.name "#t") e)) body

/-- One name over the bounds' product, and the body that names their
parts: `{e : x \in S, y \in T}` is `{e : #t \in S \X T}`. -/
def product (b : Binder) : List (Expr × Expr) → Expr → String × Expr × Expr
  | [(.name x, s)], body => (x, s, body)
  | [(p, s)], body => ("#t", s, bindPat b p (.name "#t") body)
  | bounds, body => ("#t", .op "\\X" (bounds.map (·.2)),
      bounds.zipIdx.foldr (fun ((p, _), i) e => bindPat b p (.op "app" [.name "#t", .int (i + 1)]) e) body)

/-! ### Subexpressions

The parser reads an expression as written, its *surface*: a label, a
junction list, a binder and a LET each marked as an operator of the
parser's own (`$label`, `$junction`, `$bind`, `$let`); `lower` makes it
what the reference evaluates. The surface of a definition `D` gives what
`D!p` names, as TLA⁺ names the parts of an expression (*TLA⁺ 2*, section
"Subexpression names"): `D!1` its first operand, `D!lab` its label, ... -/

/-- `{e : x, y \in S, z \in T}` and the like, as read: `k` the binder
(`all`, `ex`, `choose`, `filter`, `map`, `fcn`, `recfcn`, `EE`, `AA`), the bounds in
groups, the body; a recursive function's name last. -/
def bindE (k : String) (gs : List (List Expr × Expr)) (body : Expr) (rest : List Expr := []) : Expr :=
  .op "$bind" (.str k :: .op "$groups" (gs.map fun (ps, s) => .op "$group" (s :: ps)) :: body :: rest)


def groupsOf : List Expr → List (List Expr × Expr)
  | [] => []
  | .op "$group" (s :: ps) :: gs => (ps, s) :: groupsOf gs
  | _ :: gs => groupsOf gs

/-- An expression as the reference reads it: a label its expression, a
junction list its items nested, a binder over each bound in turn (`nest`)
or over their product (`product`). -/
partial def lower : Expr → Expr
  | .op "$label" [_, _, e] | .op "$let" [e] => lower e
  | .op "$junction" (.str o :: e :: es) => es.foldl (fun a b => .op o [a, lower b]) (lower e)
  | .op "$bind" (.str k :: .op "$groups" gs :: body :: rest) =>
    let bs := (groupsOf gs).flatMap fun (ps, s) => ps.map (·, lower s)
    let body := lower body
    let over (b : Binder) (body : Expr) := let (x, s, e) := product b bs body; Expr.bind b x s e
    match k, rest with
    | "all", _ => nest .all bs body
    | "ex", _ => nest .ex bs body
    | "choose", _ => nest .choose bs body
    | "filter", _ => over .filter body
    | "map", _ => over .map body
    | "recfcn", [.name f] => let (x, s, e) := product .recfcn bs body; .bind .recfcn x s (.letIn f [] (.name "$self") e)
    | "fcn", _ => over .fcn body
    | _, _ => .op ("\\" ++ k) [.lambda (boundNames (groupsOf gs)) body]   -- \EE x : F, \AA x : F
  | .op o args => .op o (args.map lower)
  | .bind b x s body => .bind b x (lower s) (lower body)
  | .lambda ps body => .lambda ps (lower body)
  | .record fs => .record (fs.map fun (f, e) => (f, lower e))
  | .recordSet fs => .recordSet (fs.map fun (f, e) => (f, lower e))
  | .except f us => .except (lower f) (us.map fun (ks, v) => (ks.map lower, lower v))
  | .letIn x ps d body => .letIn x ps (lower d) (lower body)
  | .case arms other => .case (arms.map fun (p, a) => (lower p, lower a)) (other.map lower)
  | e => e

/-- How an error begins that rejects the module, and is not only of a form
not read: a reader that skips what does not parse keeps it. -/
def rejected : String := "SANY rejects: "

/-- `bindE`, of bounds none of whose names is `@`, which names only an
`EXCEPT`'s old value, or is in one of their sets: a set is outside the
bounds, as SANY has it, so `\E x \in S, y \in {x}` has no `x` to name. -/
def bindP (k : String) (gs : List (List Expr × Expr)) (body : Expr) (rest : List Expr := []) : P Expr := do
  let names (p : Expr) := match p with | .op "<<>>" xs => xs | p => [p]
  if gs.any (·.1.any fun p => (names p).any (· matches .name "@")) then
    throw "@ bound, which names only an EXCEPT's old value"
  if let some x := gs.findSome? fun g => (lower g.2).uses.find? (boundNames gs).contains then
    throw s!"{rejected}{x}, named in a set of the bounds that bind it"
  pure (bindE k gs body rest)

/-- The operator symbols the semantics gives a meaning of its own (`coreOps`, the prefix minus, `\o`, `^`):
a `LET` that defines one reads, in its scope, as the user's definition. -/
def builtinSyms : List String :=
  ["~", "/\\", "\\/", "=>", "<=>", "=", "#", "\\in", "\\notin", "+", "-", "*", "<", "<=", ">", ">=", "-.", "..",
   "\\subseteq", "\\cup", "\\cap", "\\", "\\div", "%", "\\supseteq", "\\subset", "\\supset", ":>", "@@",
   "\\o", "^"]

/-- The suffix a definition of a built-in symbol is written under, in its scope. -/
def userSuffix : String := "$user"

/-- The name `x`, a built-in symbol, a `LET` defines, as its definition and each use in its scope are written. -/
def userName (x : String) : String := x ++ userSuffix

/-- `x` as the source has it. -/
def sourceName (x : String) : String :=
  if x.endsWith userSuffix then (x.dropEnd userSuffix.length).toString else x

/-- The first `n` definitions of a `LET`, those of a built-in symbol written under `userName`, as its uses in
the later definitions and the body: the scope of the user's definition is the user's, never the built-in's
(a `LET` that defines it again, or a `LAMBDA` or binder of its name, shadows it in turn). -/
def userLets : Nat → Expr → Expr
  | n + 1, .letIn x ps d e =>
    if !ps.isEmpty && builtinSyms.contains x then
      let f (z : String) : Option (Option (List Expr) → Expr) :=
        if z == x then some fun | some args => .op (userName x) args | none => .name (userName x) else none
      .letIn (userName x) ps d (userLets n (e.rename f))
    else .letIn x ps d (userLets n e)
  | _, e => e

/-- `e` with each name `userName` made back as the source has it. -/
def Expr.unuser : Expr → Expr
  | .name x => .name (sourceName x)
  | .op o args => .op (sourceName o) (args.map (·.unuser))
  | .bind b x s body => .bind b x s.unuser body.unuser
  | .lambda ps body => .lambda ps body.unuser
  | .record fs => .record (fs.map fun ke => (ke.1, ke.2.unuser))
  | .recordSet fs => .recordSet (fs.map fun ke => (ke.1, ke.2.unuser))
  | .except g us => .except g.unuser (us.map fun u => (u.1.map (·.unuser), u.2.unuser))
  | .letIn x ps d body => .letIn (sourceName x) ps d.unuser body.unuser
  | .case arms o => .case (arms.map fun pe => (pe.1.unuser, pe.2.unuser)) (o.attach.map fun ⟨e, _⟩ => e.unuser)
  | e => e
termination_by e => sizeOf e
decreasing_by expr_dec

/-- A LET's definitions, in order, and its body. -/
partial def peel : Expr → List (String × List String × Expr) × Expr
  | .letIn x ps d e => let (ds, b) := peel e; ((x, ps, d) :: ds, b)
  | e => ([], e)

partial def unlabel : Expr → Expr
  | .op "$label" [_, _, e] => unlabel e
  | e => e

/-- The parts `!1`, `!2`, ... of an expression: of a binder, the sets of
its groups; of a CASE, its arms, each its guard and value. -/
def operands : Expr → List Expr
  | .op "$junction" (_ :: es) => es
  | .op "$bind" (_ :: .op "$groups" gs :: _) => (groupsOf gs).map (·.2)
  | .op _ args => args
  | .case arms other => arms.map (fun (p, a) => .op "$arm" [p, a]) ++ (other.map fun o => .op "$arm" [.op "$none" [], o]).toList
  | .record fs | .recordSet fs => fs.map (·.2)
  | .except f _ => [f]
  | _ => []

/-- The label `l` in `e`, not inside another label or a LET's definition:
the names the binders around it bind, the LET definitions around it, the
label's parameters, and its expression. -/
partial def findLabel (l : String) (vars : List String) (ctx : List (String × List String × Expr)) :
    Expr → Option (List String × List (String × List String × Expr) × List String × Expr)
  | .op "$label" [.str m, .op _ qs, e] => if m == l then some (vars, ctx, qs.flatMap Expr.uses, e) else none
  | .op "$let" [e] => let (ds, b) := peel e; findLabel l vars (ctx ++ ds) b
  | .op "$bind" (_ :: .op "$groups" gs :: body :: _) =>
    let gs := groupsOf gs
    (gs.findSome? fun (_, s) => findLabel l vars ctx s).orElse fun _ => findLabel l (vars ++ boundNames gs) ctx body
  | .op _ args => args.findSome? (findLabel l vars ctx)
  | .case arms other => ((arms.flatMap fun (p, a) => [p, a]) ++ other.toList).findSome? (findLabel l vars ctx)
  | .record fs | .recordSet fs => fs.findSome? (findLabel l vars ctx ·.2)
  | .except f us => (f :: us.flatMap fun (ks, v) => ks ++ [v]).findSome? (findLabel l vars ctx)
  | _ => none

/-- What `D!c!…` names, of `D(ps) == e`, `e` as read: the parameters it
takes, `D`'s first, then the names each step binds, and the expression. A
step `c` is a number (`<<` is 1, `>>` 2), the part it counts; `:`, the
expression itself; `@` or `()`, a binder's body, its names bound; a name,
a LET's definition or a label. -/
partial def select (ps : List String) (e : Expr) (path : List String) : Except String (List String × Expr) :=
  go ps [] e path
where
  go (ps : List String) (ctx : List (String × List String × Expr)) (e : Expr) :
      List String → Except String (List String × Expr)
    | [] => pure (ps, lower (ctx.foldr (fun (x, qs, d) b => .letIn x qs d b) e))
    | c :: cs => do
      let n := if c == "<<" then some 1 else if c == ">>" then some 2 else c.toNat?
      -- a label is its expression, except to its own name
      let e := if n.isSome || ["@", "()", ":"].contains c then unlabel e else e
      match c, n, e with
      | ":", _, _ => go ps ctx e cs
      | _, some n, .op "$let" [x] =>
        if n != 1 then throw s!"!{c} of a LET"
        let (ds, b) := peel x
        go ps (ctx ++ ds) b cs
      | _, some n, _ => match n, (operands e)[n - 1]? with
        | n + 1, some p => go ps ctx p cs
        | _, _ => throw s!"!{c} of an expression without that part"
      | "@", _, .op "$bind" (_ :: .op "$groups" gs :: body :: _)
      | "()", _, .op "$bind" (_ :: .op "$groups" gs :: body :: _) => go (ps ++ boundNames (groupsOf gs)) ctx body cs
      | "@", _, _ | "()", _, _ => throw s!"!{c} of an expression that binds no names"
      | _, none, _ =>
        if let .op "$let" [x] := unlabel e then
          let (ds, _) := peel x
          if let some i := ds.findIdx? (·.1 == c) then
            let (_, qs, d) := ds[i]!
            return ← go (ps ++ qs) (ctx ++ ds.take i) d cs
        let some (vars, ctx', qs, x) := findLabel c [] [] e | throw s!"!{c}, no such label"
        -- the label's parameters are the names bound around it: those a step bound already, and the binders' between
        if !(vars.all qs.contains && qs.all fun q => vars.contains q || ps.contains q) then
          throw s!"!{c}, a label whose parameters are not the names bound around it"
        go (ps ++ qs.filter (!ps.contains ·)) (ctx ++ ctx') x cs

def isSubscript : Tok → Bool
  | .id s => s.startsWith "_"
  | _ => false

/-- After a name `l`, whether `l ::` or `l(x, y) ::` comes next, a label:
its parameters, read with the `::`. -/
def labelAhead : P (Option (List String)) := do
  let mut k := 0
  let mut xs := #[]
  if ← isSym "(" then
    k := 1
    repeat
      let .id x ← peek k | return none
      xs := xs.push x
      match ← peek (k + 1) with
      | .sym "," => k := k + 2
      | .sym ")" => k := k + 2; break
      | _ => return none
  if (← peek k) != .sym ":" || (← peek (k + 1)) != .sym ":" then return none
  for _ in [0:k + 2] do let _ ← next
  pure (some xs.toList)

/-- After a name, `!c`, a step of a subexpression's name or of an
instance's: a name, an operator, a number, `<<`, `>>`, `:`, `@`, or `()`
for `!(a, b)`, its `(` left to read with the arguments. -/
def selector : P (Option String) := do
  if !(← isSym "!") then return none
  let c := match ← peek 1 with
    | .id x => some x
    | .num n => some (toString n)
    | .sym "(" => some "()"
    | .sym s =>
      let s := infixName s
      if ["<<", ">>", ":", "@"].contains s || (infixes.lookup s).isSome || postfixes.contains s then some s else none
    | _ => none
  let some c := c | return none
  let _ ← next
  if c != "()" then let _ ← next
  if c == "-" && (← isSym ".") then let _ ← next; return some "-."   -- I!-.(a), prefix minus
  pure (some c)

/-- The infix operator next, if it applies here: not `-` of a
definition `-. a == e` after this one, nor `<` of a proof's step `<1>2`
or `<*>` after a theorem's statement (no expression has `<` then `>`). -/
def infixAhead : P (Option (String × Nat)) := do
  let .sym t ← peek | return none
  let o := infixName t
  let some p := infixes.lookup o | return none
  if o == "-" && (← peek 1) == .sym "." then return none
  if o == "<" && (← peek 2) == .sym ">" &&
      ((← peek 1) matches .num _ || (← peek 1) == .sym "*" || (← peek 1) == .sym "+") then return none
  pure (some (o, p))

/-- Whether `I(p, ...) == INSTANCE` comes next. -/
def instanceAhead : P Bool := do
  if (← peek 1) != .sym "(" then return false
  let mut k := 2
  let mut depth := 1
  while depth > 0 do
    match ← peek k with
    | .sym "(" => depth := depth + 1
    | .sym ")" => depth := depth - 1
    | .sym "end" => return false
    | _ => pure ()
    k := k + 1
  pure ((← peek k) == .sym "==" && (← peek (k + 1)) == .id "INSTANCE")

/-- A subscript written as a name, `_v` or `WF_v`: `TRUE` and `FALSE`
are the Booleans, as anywhere else. -/
def subName : String → Expr
  | "TRUE" => .bool true
  | "FALSE" => .bool false
  | x => .name x

mutual
partial def expr (min : Nat := 0) (left : Option String := none) : P Expr := do
  let mut lhs ← primary
  let mut product := false   -- lhs is a \X this loop made, not (A \X B)
  let mut left := left       -- the infix operator just before lhs's last operand
  repeat
    let some (o, prec) ← infixAhead | break
    if prec < min then break
    if let some l := left then
      if conflicts l o then throw s!"{l} and {o} without parentheses, whose precedence ranges overlap"
    let _ ← next
    let rhs ← expr (prec + 1) o
    left := some o
    lhs := match o, lhs, product with
      | "\\X", .op "\\X" fs, true => .op "\\X" (fs ++ [rhs])  -- A \X B \X C has three factors
      | _, _, _ => .op o [lhs, rhs]
    product := o == "\\X"
  pure lhs

partial def list (close : String) : P (List Expr) := do
  if ← isSym close then let _ ← next; return []
  let mut out := #[← expr]
  while ← isSym "," do
    let _ ← next
    out := out.push (← expr)
  expect close
  pure out.toList

/-- `x, y \in S, <<z, w>> \in T`, the bounds of a quantifier, set map or
function, without a set where `unbounded` allows: each group (`x, y \in S`
one) the names or tuples it binds, and its set. -/
partial def bounds (unbounded : Bool) : P (List (List Expr × Expr)) := do
  let mut out := #[]
  repeat
    let mut ps := #[]
    repeat
      if ← isSym "<<" then
        let _ ← next
        ps := ps.push (.op "<<>>" ((← list ">>").map id))
      else
        ps := ps.push (.name (← ident))
      if !(← isSym ",") then break
      let _ ← next
    if ← isSym "\\in" then
      let _ ← next
      let s ← expr 6
      out := out.push (ps.toList, s)
    else if unbounded then out := out.push (ps.toList, Expr.name "$any")
    else throw "a bound without its set"
    if !(← isSym ",") then break
    let _ ← next
  pure out.toList

/-- A quantifier: its bounds and its body. -/
partial def binder (k : String) : P Expr := do
  let gs ← bounds true
  expect ":"
  bindP k gs (← binding (boundNames gs) expr)

/-- The subscript of `[A]_v`, `<<A>>_v`, `WF_v(A)`. -/
partial def subscript : P Expr := do
  match ← next with
  | .id "_" => primary
  | .id s => do   -- _v, _I!v
    let mut x := (s.drop 1).toString
    while (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) do
      let _ ← next
      x := x ++ "!" ++ (← ident)
    pure (subName x)
  | t => throw s!"expected a subscript, not {t.text}"

/-- An aligned list of `/\` or `\/` items, starting at its first bullet. -/
partial def junction (bullet : String) (col : Nat) : P Expr := do
  let saved := (← get).fence
  modify fun s => { s with fence := col }
  let mut items := #[← expr]
  repeat
    let some t ← peekToken | break
    if t.tok != .sym bullet || t.col != col then break
    modify fun s => { s with pos := s.pos + 1 }
    items := items.push (← expr)
  modify fun s => { s with fence := saved }
  pure (.op "$junction" (.str bullet :: items.toList))

/-- A prefix operator `o`'s operand: what follows, with the infix
operators whose ranges are above `o`'s. -/
partial def prefixed (o : String) : P Expr := do
  let (lo, hi) := (prefixRanges.lookup o).getD (16, 16)
  let a ← expr (hi + 1)
  -- a postfix operator (15-15) its operand ends with, as ENABLED A'
  let s ← get
  if let some { tok := .sym p, .. } := s.toks[s.pos - 1]? then
    if ["'", "^+", "^*", "^#"].contains p && lo ≤ 15 && 15 ≤ hi then
      throw s!"{o} and {p} without parentheses, whose precedence ranges overlap"
  if let some (o', _) ← infixAhead then
    if let some (l, h, _) := infixRanges.lookup o' then
      if l ≤ hi && lo ≤ h then
        throw s!"{if o == "-." then "-" else o} and {o'} without parentheses, whose precedence ranges overlap"
  pure (.op o [a])

partial def primary : P Expr := do
  let col := ((← peekToken).map (·.col)).getD 0
  -- An operator of one argument as an argument, as in F(SUBSET) or F(^+): LAMBDA a : SUBSET a;
  -- a postfix one applied as a prefix one, as in ^+(4)
  if let some o := unary (← peek) then
    if (← peek 1) == .sym "," || (← peek 1) == .sym ")" then
      let _ ← next
      return .lambda ["$a"] (.op o [.name "$a"])
    if postfixes.contains o && (← peek 1) == .sym "(" then
      let _ ← next; let _ ← next
      let [a] ← list ")" | throw s!"{o} applied to other than one argument"
      return ← suffix (.op o [a])
  if let .sym t := ← peek then
    let o := infixName t
    if (infixes.lookup o).isSome then
      -- An infix operator as an argument, as in F(+, 1): LAMBDA a, b : a + b; not \X,
      -- which is a construct, not an operator (15.2.1)
      if o != "\\X" && ((← peek 1) == .sym "," || (← peek 1) == .sym ")") then
        let _ ← next
        return .lambda ["$a", "$b"] (.op o [.name "$a", .name "$b"])
      -- applied as a prefix one, as in (+)(1, 2); -(1) negates, /\ (A) is a conjunction
      if !["-", "/\\", "\\/"].contains o && (← peek 1) == .sym "(" then
        let _ ← next; let _ ← next
        let [a, b] ← list ")" | throw s!"{o} applied to other than two arguments"
        return ← suffix (.op o [a, b])
  match ← next with
  | .num n => suffix (.int n)
  | .str s => suffix (.str s)
  | .sym "(" => do let e ← expr; expect ")"; suffix e
  | .sym "/\\" => junction "/\\" col
  | .sym "\\/" => junction "\\/" col
  | .sym "-" =>
    -- -. as an argument, as in F(-.): LAMBDA a : -a; or applied, as in -.(4)
    if (← peek) == .sym "." && ((← peek 1) == .sym "," || (← peek 1) == .sym ")") then
      let _ ← next
      return .lambda ["$a"] (.op "-." [.name "$a"])
    if (← peek) == .sym "." && (← peek 1) == .sym "(" then
      let _ ← next; let _ ← next
      let [a] ← list ")" | throw "-. applied to other than one argument"
      return ← suffix (.op "-." [a])
    prefixed "-."
  | .sym "--" => pure (.op "-." [← prefixed "-."])   -- --2, not the infix --
  | .sym "~" => prefixed "~"
  | .sym "[]" => prefixed "[]"
  | .sym "<>" => prefixed "<>"
  | .sym "\\A" => binder "all"
  | .sym "\\E" => binder "ex"
  | .sym "\\EE" => binder "EE"
  | .sym "\\AA" => binder "AA"
  | .sym "<<" => do
    let es ← list ">>"
    if isSubscript (← peek) then
      match es with
      | [a] => return .op "<<A>>_" [a, ← subscript]
      | _ => throw "<<A>>_v with more than one action"
    suffix (.op "<<>>" es)
  | .sym "{" => suffix (← braces)
  | .sym "[" => suffix (← brackets)
  | .id "TRUE" => suffix (.bool true)
  | .id "FALSE" => suffix (.bool false)
  | .id "CHOOSE" => binder "choose"
  | .id "DOMAIN" => prefixed "DOMAIN"
  | .id "SUBSET" => prefixed "SUBSET"
  | .id "UNION" => prefixed "UNION"
  | .id "ENABLED" => prefixed "ENABLED"
  | .id "UNCHANGED" => prefixed "UNCHANGED"
  | .id "IF" => do
    let p ← expr
    expect "THEN"
    let a ← expr
    expect "ELSE"
    pure (.op "IF" [p, a, ← expr])
  | .id "CASE" => do
    let mut arms := #[]
    let mut other := none
    repeat
      if ← isId "OTHER" then
        let _ ← next
        expect "->"
        other := some (← expr)
        break
      let p ← expr
      expect "->"
      arms := arms.push (p, ← expr)
      if !(← isSym "[]") then break
      let _ ← next
    pure (.case arms.toList other)
  | .id "LET" => do
    let mut defs := #[]
    -- I, the name it is lifted under, and the names bound here, passed to it first: a
    -- substitution may use them, and one by name, of a constant or variable of N, is one
    let mut named : Array (String × String × List String) := #[]
    let mut values : List String := []   -- the LET's definitions so far
    let mut recs : List String := []   -- of them, those RECURSIVE declares
    -- each lifted: its name, the name it is lifted under, the names passed to it first
    let mut lifts : Array (String × String × List String) := #[]
    let start := (← get).liftedDefs.size
    while !(← isId "IN") do
      if (← peek 1) == .sym "==" && (← peek 2) == .id "INSTANCE" || (← instanceAhead) then
        let x ← ident
        let ps ← if ← isSym "(" then params else pure []
        expect "=="
        let i ← binding values (instanceP x ps)
        let y := s!"{x}${(← get).module}${(← get).lets}"
        let sc := values ++ (← get).scope
        let caps := (sc.filter (!ps.contains ·)).eraseDups
        named := named.push (x, y, caps)
        modify fun s => { s with lifted := s.lifted.push { i with name := y, params := caps ++ ps },
                                 lets := s.lets + 1 }
      else if ← isId "RECURSIVE" then   -- LET RECURSIVE s(_): each definition is in scope in its body
        let _ ← next
        repeat
          recs := (← declName) :: recs
          if ← isSym "(" then
            while !(← isSym ")") do let _ ← next
            let _ ← next
          if !(← isSym ",") then break
          let _ ← next
      else
        let (x, ps, d) ← binding values definition
        if recs.contains x then   -- a recursive definition: lifted, so that it is in scope in itself
          let y := s!"{x}${(← get).module}${(← get).lets}"
          -- not those RECURSIVE declares here: each is the lifted one
          let caps := ((values ++ (← get).scope).filter fun z => !ps.contains z && !recs.contains z).eraseDups
          lifts := lifts.push (x, y, caps)
          modify fun s => { s with liftedDefs := s.liftedDefs.push (y, caps ++ ps, d),
                                   liftedRecs := s.liftedRecs.push (y, caps.length), lets := s.lets + 1 }
        else defs := defs.push (x, ps, d)
        values := x :: values
    expect "IN"
    let body ← binding values expr
    -- `D!p` of a definition `D` here, named where `D` is seen: a definition after `D`
    let used := ((body :: defs.toList.map (·.2.2)).flatMap Expr.uses).eraseDups
    let withParts ← defs.toList.flatMapM fun (x, ps, d) => do
      let parts ← used.filterMapM fun u => do
        if !u.startsWith (x ++ "!") then return none
        match select ps d ((u.drop (x.length + 1)).toString.splitOn "!") with
        | .ok (qs, e) => pure (some (u, qs, e))
        | .error why => throw s!"{u}: {why}"
      pure ((x, ps, d) :: parts)
    let lifted (z : String) := named.findSome? fun (x, y, caps) =>
      if z.startsWith (x ++ "!") then some (y ++ (z.drop x.length).toString, caps) else none
    -- `M!D` alone, of a LET's instance passed names: `$capture`, which flatten
    -- applies to them, as an operator if `D` has parameters
    let ren (z : String) := ((lifted z).orElse fun _ => (lifts.find? (·.1 == z)).map (·.2)).map fun (z', caps) => fun
      | some args => .op z' (caps.map .name ++ args)
      | none => if caps.isEmpty then .name z' else .op "$capture" (.name z' :: caps.map .name)
    modify fun s => { s with liftedDefs := s.liftedDefs.extract 0 start ++
      (s.liftedDefs.extract start s.liftedDefs.size).map fun (y, ps, d) => (y, ps, d.rename ren ps) }
    pure <| .op "$let" [(userLets withParts.length (withParts.foldr (fun (x, ps, d) e => .letIn x ps d e) body)).rename ren]
  | .id "LAMBDA" => do
    let mut ps := #[← ident]
    while ← isSym "," do
      let _ ← next
      ps := ps.push (← ident)
    expect ":"
    pure (.lambda ps.toList (← binding ps.toList expr))
  | .id "SelectSeq" => do
    expect "("
    let s ← expr
    expect ","
    let t ← expr   -- LAMBDA x : p, or an operator's name
    expect ")"
    match t with
    | .lambda [x] p => suffix (.bind .select x s p)
    | .name g => suffix (.bind .select "$a" s (.op g [.name "$a"]))
    | _ => throw "SelectSeq with a test other than a LAMBDA or an operator's name"
  | .id "SortSeq" => do
    expect "("
    let s ← expr
    expect ","
    let t ← expr   -- LAMBDA x, y : p, or an operator's name
    expect ")"
    -- TLC's: LET Perm == CHOOSE p \in Permutations(1..Len(s)) : \A i, j \in 1..Len(s) :
    -- i < j => Op(s[p[i]], s[p[j]]) \/ s[p[i]] = s[p[j]] IN [i \in 1..Len(s) |-> s[Perm[i]]],
    -- chosen among the sequences: where each such p gives one, it is that one.
    let ord (a b : Expr) : Expr := match t with
      | .name g => .op g [a, b]
      | _ => .op "$Op" [a, b]
    let at_ (i : String) : Expr := .op "app" [.name "$s", .op "app" [.name "$p", .name i]]
    let dom := Expr.op ".." [.int 1, .op "Len" [.name "$s"]]
    let sorted := .bind .all "$i" dom (.bind .all "$j" dom (.op "=>" [.op "<" [.name "$i", .name "$j"],
      .op "\\/" [ord (at_ "$i") (at_ "$j"), .op "=" [at_ "$i", at_ "$j"]]]))
    let seqs := .bind .map "$p" (.bind .filter "$p" (.op "Permutations" [dom]) sorted) (.bind .fcn "$i" dom (at_ "$i"))
    let e := Expr.letIn "$s" [] s (.bind .choose "$t" seqs (.bool true))
    match t with
    | .lambda [x, y] p => suffix (.letIn "$Op" [x, y] p e)
    | .name _ => suffix e
    | _ => throw "SortSeq with an order other than a LAMBDA or an operator's name"
  | .id l =>
    if let some qs ← labelAhead then   -- l(x, y) :: e, which D!l(a, b) names
      return .op "$label" [.str l, .op "<<>>" (qs.map .name), ← expr]
    let mut f := l
    while (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) do   -- I!D
      let _ ← next
      f := f ++ "!" ++ (← ident)
    if f.startsWith "WF_" || f.startsWith "SF_" then do
      let v ← if f.length > 3 then pure (subName (f.drop 3).toString) else primary
      expect "("
      let a ← list ")"
      -- WF_Op(x)(A): the subscript an operator applied, its arguments first
      if ← isSym "(" then
        let _ ← next
        let act ← expr
        expect ")"
        let .name g := v | throw "a fairness subscript applied that is not an operator"
        return .op (f.take 3).toString [.op g a, act]
      let [act] := a | throw "a fairness condition of more than one action"
      return .op (f.take 3).toString [v, act]
    -- I(p)!D(q): D of the instance I(p), whose parameters come first; D(p)!lab(q)!1, a
    -- part of D (`select`), the parameters of each step in turn
    let mut args := #[]
    repeat
      if ← isSym "(" then let _ ← next; args := args ++ (← list ")")
      let some c ← selector | break
      f := f ++ "!" ++ c
    suffix (if args.isEmpty then .name f else .op f args.toList)
  | .sym "@" => suffix (.name "@")
  | t => throw s!"unexpected {t.text}"

partial def suffix (e : Expr) : P Expr := do
  if ← isSym "[" then
    let _ ← next
    let args ← list "]"
    suffix (.op "app" [e, match args with | [a] => a | _ => .op "<<>>" args])
  else if ← isSym "." then
    let _ ← next
    suffix (.op "app" [e, .str (← ident)])
  else if ← isSym "'" then
    let _ ← next
    suffix (.op "'" [e])
  else if let .sym o := ← peek then
    if postfixes.contains o then let _ ← next; suffix (.op o [e]) else pure e
  else pure e

/-- `{a, b}`, `{x \in S : P}` or `{e : x \in S}`. -/
partial def braces : P Expr := do
  if ← isSym "}" then let _ ← next; return .op "{}" []
  let e ← expr
  if ← isSym ":" then
    let _ ← next
    match bound? e with
    | some (x, s) => let p ← expr; expect "}"; bindP "filter" [([x], s)] p
    | none =>
      let gs ← bounds false
      expect "}"
      bindP "map" gs e
  else
    let mut out := #[e]
    while ← isSym "," do
      let _ ← next
      out := out.push (← expr)
    expect "}"
    pure (.op "{}" out.toList)

/-- `[a |-> e]`, `[a : S]`, `[x \in S |-> e]`, `[S -> T]`, `[f EXCEPT ...]`
or `[A]_v`. -/
partial def brackets : P Expr := do
  if let .id _ := ← peek then
    if (← peek 1) == .sym "|->" then return .record (← fields "|->")
    if (← peek 1) == .sym ":" then return .recordSet (← fields ":")
  let e ← expr
  if ← isId "EXCEPT" then
    let _ ← next
    let mut updates := #[]
    repeat
      expect "!"
      let mut path := #[]
      repeat
        if ← isSym "." then
          let _ ← next
          path := path.push (.str (← ident))
        else if ← isSym "[" then
          let _ ← next
          let args ← list "]"
          path := path.push (match args with | [a] => a | _ => .op "<<>>" args)
        else break
      expect "="
      let mut v ← expr
      -- In `![d] = e`, `@` is `f[d]`, so `@'` is `(f[d])'`: where `e` primes,
      -- `@` is that expression, `@e`, not its value (an `@` in `f[d]` is
      -- the `@` of an `EXCEPT` around, whose `e` primes too).
      if v.uses.any (· ∈ ["'", "UNCHANGED", "ENABLED", "[A]_", "<<A>>_"]) then
        v := .letIn "@e" [] (atExpr (path.foldl (fun g k => .op "app" [g, k]) (.except e updates.toList))) (atExpr v)
      updates := updates.push (path.toList, v)
      if !(← isSym ",") then break
      let _ ← next
    expect "]"
    return .except e updates.toList
  -- [x, y \in S, z \in T |-> e]: a function on S \X S \X T, each name the
  -- tuple's part
  let mut bounds := #[e]
  while ← isSym "," do
    let _ ← next
    bounds := bounds.push (← expr)
  if ← isSym "|->" then
    let _ ← next
    let body ← expr
    expect "]"
    let mut gs := #[]
    let mut waiting := #[]
    for b in bounds do
      match b, bound? b with
      | .name _, _ => waiting := waiting.push b
      | _, some (p, s) => gs := gs.push ((waiting.push p).toList, s); waiting := #[]
      | _, none => throw "[x, y \\in S |-> e] with a part not a bound name"
    if !waiting.isEmpty then throw "[x, y |-> e] without the set of x, y"
    return ← bindP "fcn" gs.toList body
  if ← isSym "]" then
    let _ ← next
    return .op "[A]_" [e, ← subscript]
  expect "->"
  let t ← expr
  expect "]"
  pure (.op "->" [e, t])

partial def fields (sep : String) : P (List (String × Expr)) := do
  let mut out := #[]
  repeat
    let f ← ident
    expect sep
    out := out.push (f, ← expr)
    if !(← isSym ",") then break
    let _ ← next
  expect "]"
  pure out.toList

/-- `(p, Op(_))`, the parameters of a definition, each with whether it is an operator. -/
partial def paramList : P (List (String × Bool)) := do
  expect "("
  let mut ps := #[]
  repeat
    let x ← declName
    let op ← isSym "("
    if op then   -- Op(_, _): an operator parameter
      while !(← isSym ")") do let _ ← next
      let _ ← next
    ps := ps.push (x, op)
    if !(← isSym ",") then break
    let _ ← next
  expect ")"
  pure ps.toList

/-- `(p, Op(_))`, the parameters of a definition. -/
partial def params : P (List String) := return (← paramList).map (·.1)

/-- `F == e`, `F(p, Op(_)) == e`, `a ++ b == e`, `-. a == e` or `f[x \in S] == e`. -/
partial def definition : P (String × List String × Expr) := do
  if (← peek) == .sym "-" && (← peek 1) == .sym "." then
    let _ ← next; let _ ← next
    let a ← ident
    expect "=="
    return ("-.", [a], ← binding [a] expr)
  let f ← ident
  if let .sym t := ← peek then
    let o := infixName t
    if postfixes.contains o && (← peek 1) == .sym "==" then   -- a ^+ == e
      let _ ← next; let _ ← next
      return (o, [f], ← binding [f] expr)
    if (infixes.lookup o).isSome && (← peek 2) == .sym "==" then
      let _ ← next
      let b ← ident
      expect "=="
      return (o, [f, b], ← binding [f, b] expr)
  if ← isSym "(" then
    let ps ← paramList
    expect "=="
    return (f, ps.map (·.1), ← binding (ps.filterMap fun (x, op) => if op then none else some x) expr)
  if ← isSym "[" then
    let _ ← next
    let gs ← bounds false
    expect "]"
    expect "=="
    -- The function, `$self` in its body, is recursive; where the body does not
    -- apply it, it is `[x \in S |-> e]`, as TLA⁺ defines it.
    let e ← binding (boundNames gs) expr
    return (f, [], ← if e.uses.contains f then bindP "recfcn" gs e [.name f] else bindP "fcn" gs e)
  expect "=="
  pure (f, [], ← expr)

partial def instanceP (name : String) (params : List String := []) : P Instance := do
  expect "INSTANCE"
  let module ← ident
  let mut substs := []
  if ← isId "WITH" then
    let _ ← next
    repeat
      let x ← match ← peek with   -- `<= <- G`: an operator constant, by its symbol
        | .sym o => do let _ ← next; pure o
        | _ => ident
      expect "<-"
      substs := substs ++ [(x, lower (← expr))]
      if !(← isSym ",") then break
      let _ ← next
  pure { name, params, module, substs }
end

def runP {α} (p : P α) (s : String) : Except String α := do
  let toks ← tokenize s
  let (a, st) ← p.run { toks }
  if st.pos < toks.size then throw s!"unexpected {toks[st.pos]!.tok.text}"
  pure a

def parse (s : String) : Except String Expr := lower <$> runP (expr 0) s

/-! ## Modules and models -/

structure Module where
  name : String := ""
  extends_ : List String := []
  instances : List Instance := []
  consts : List String := []
  vars : List String := []
  defs : List (String × List String × Expr) := []
  assumes : List Expr := []
  /-- Of each assumption, how many definitions, and which constants and variables, are before it
  (none, where a module has been joined to others: all of them). -/
  assumeAt : List (Nat × List String) := []
  arities : List (String × Nat) := []   -- of the constants declared Op(_, _)
  /-- The names of its `LOCAL` definitions. -/
  locals : List String := []
  /-- Of each constant and variable, how many definitions are before it. -/
  declAt : List (String × Nat) := []
  /-- Its definitions as read (`lower`), whose parts `D!p` names (`select`). -/
  surface : List (String × List String × Expr) := []
  /-- The operators `RECURSIVE` declares, a `LET`'s too, each with how many
  names it is passed before its parameters. -/
  recursive : List (String × Nat) := []
  /-- The names of its theorems and assumptions. -/
  theorems : List String := []
  /-- What its `USE`s and `HIDE`s, outside proofs, name, each with what as:
  a fact of a `USE` (`u`) or a `HIDE` (`h`), after `DEF` (`d`), a `MODULE`
  (`m`), or an operator in a fact (`o`). -/
  refs : List (Char × String) := []

/-- `m` with the definition `x(ps) == e`, `e` as read. -/
def Module.define (m : Module) (x : String) (ps : List String) (e : Expr) : Module :=
  { m with defs := m.defs ++ [(x, ps, lower e)], surface := m.surface ++ [(x, ps, e)] }

/-- The arity a declaration gives, as `Op(_, _)`: 0 for a name alone. -/
def arity : P Nat := do
  if !(← isSym "(") then return 0
  let _ ← next
  let mut k := 1
  while !(← isSym ")") do
    if (← next) == .sym "," then k := k + 1
  let _ ← next
  pure k

/-- A declared name and how many arguments it takes: `_ <= _` two, `_ ^+` and `-. _` one. -/
def decl : P (String × Nat) := do
  let anon ← isId "_"
  let x ← declName
  if anon then pure (x, if postfixes.contains x then 1 else 2)
  else if x == "-." then pure (x, 1) else pure (x, ← arity)

def decls : P (List (String × Nat)) := do
  let mut out := #[← decl]
  while ← isSym "," do
    let _ ← next
    out := out.push (← decl)
  pure out.toList

def names : P (List String) := return (← decls).map (·.1)

/-- The standard module that defines a built-in operator, if it is one
that a module has to extend. -/
def builtinModule : String → Option String
  | "+" | "-" | "*" | "^" | "<" | ">" | "<=" | ">=" | "\\div" | "%" | ".." | "Nat" => some "Naturals"
  | "-." | "Int" => some "Integers"
  | "Seq" | "Len" | "\\o" | "Append" | "Head" | "Tail" | "SubSeq" => some "Sequences"
  | "IsFiniteSet" | "Cardinality" => some "FiniteSets"
  | ":>" | "@@" | "Print" | "PrintT" | "Assert" | "TLCEval" | "Permutations" => some "TLC"
  | _ => none

/-- The items of a list, at its commas outside brackets. -/
def commaItems (ts : List Tok) : List (List Tok) :=
  let (out, item, _) := ts.foldl (init := (([] : List (List Tok)), ([] : List Tok), 0)) fun (out, item, depth) t =>
    match t with
    | .sym "," => if depth == 0 then (out ++ [item], [], 0) else (out, item ++ [t], depth)
    | .sym "(" | .sym "[" | .sym "{" | .sym "<<" => (out, item ++ [t], depth + 1)
    | .sym ")" | .sym "]" | .sym "}" | .sym ">>" => (out, item ++ [t], depth - 1)
    | _ => (out, item ++ [t], depth)
  (out ++ [item]).filter (!·.isEmpty)

/-- `Module.refs` of a `USE` (`hide` not) or `HIDE` of the tokens `ts`; an
error if a `HIDE` has a fact that is no name. -/
def useHideRefs (hide : Bool) (ts : List Tok) : Except String (List (Char × String)) := do
  let facts := ts.takeWhile fun t => t != .id "DEF" && t != .id "DEFS"
  let defs := (ts.drop facts.length).drop 1
  let mut out := []
  for item in commaItems facts do
    match item with
    | [.id "MODULE", .id x] => out := out ++ [('m', x)]
    | .id "ASSUME" :: _ => pure ()
    | _ =>
      -- a step's name, or a part of a fact's: not checked
      if item.any fun t => t == .sym "!" || t == .sym "<" then continue
      match item with
      | [.id x] =>
        if hide && (x == "TRUE" || x == "FALSE") then throw "a HIDE of a fact that no theorem or assumption names"
        out := out ++ [(if hide then 'h' else 'u', x)]
      | _ =>
        if hide then throw "a HIDE of a fact that no theorem or assumption names"
        out := out ++ item.filterMap fun | .sym o => some ('o', o) | _ => none
  for item in commaItems defs do
    match item with
    | [.id "MODULE", .id x] => out := out ++ [('m', x)]
    | [.id x] | [.sym x] => out := out ++ [('d', x)]
    | _ => pure ()
  pure out

/-- Why SANY rejects `m` for what a `USE` or `HIDE` of it names, if it
does: the names `known`, those of them theorems and assumptions `facts`,
the standard modules `std` in scope. -/
def refsError (m : Module) (known facts std : List String) : Option String :=
  m.refs.findSome? fun (k, x) =>
    let missing : Bool := match builtinModule x with
      | some b => !std.contains b && !known.contains x
      | none => x.all (fun c => c.isAlphanum || c == '_') && !known.contains x &&
          !["TRUE", "FALSE", "BOOLEAN", "STRING"].contains x
    if k == 'm' then
      if (m.extends_ ++ m.instances.map (·.module)).contains x then none else some s!"the module {x}, which {m.name} uses and neither extends nor instantiates"
    else if missing then some s!"{x}, which a USE or HIDE of {m.name} names and it does not have"
    else if k == 'h' && !facts.contains x then some s!"a HIDE of {x}, which no theorem or assumption names"
    else none

/-- An error if a name `RECURSIVE` declares has no definition in `m` yet:
SANY allows only definitions and the like until it has. -/
def outsideRecursion (recursive : List String) (m : Module) (what : String) : P Unit := do
  if recursive.any fun x => !m.defs.any (·.1 == x) then
    throw s!"{rejected}{what} between a RECURSIVE declaration and its definition"

/-- A module, and the modules inside it. A module inside another is
named by the path to it, `A/B`, and seen, as SANY sees it, only from
where it ends on, in the module around it and the modules inside that:
`scope` maps the names seen so to the paths. -/
partial def moduleP (scope : List (String × String) := []) (path := "") : P (Module × List Module) := do
  while !(← isId "MODULE") do let _ ← next
  let _ ← next
  let name ← ident
  let mut m : Module := { name := path ++ name }
  modify fun s => { s with module := m.name }
  let mut recursive : List String := []   -- the operators RECURSIVE declares
  let mut assumed : List (Nat × Expr) := []   -- each assumption, after how many definitions
  let mut inner := []
  let mut scope := scope
  let mut begun := false   -- a unit read: EXTENDS is no longer first (17.5.1)
  repeat
    let t ← peek
    if t == .id "EXTENDS" && begun then throw s!"EXTENDS in {m.name} after its first statement"
    begun := begun || !(t == .id "EXTENDS" || t == .sym "----" && (← peek 1) != .id "MODULE")
    match t with
    | .sym "====" => break
    | .sym "end" => throw s!"{m.name} without its closing ===="
    | .sym "----" =>
      if (← peek 1) == .id "MODULE" then
        let (n, ns) ← moduleP scope (m.name ++ "/")
        let short := (n.name.splitOn "/").getLast!
        if inner.any (·.name == n.name) then throw s!"two modules {short} in {m.name}"
        modify fun s => { s with module := m.name }
        if ← isSym "====" then let _ ← next
        -- it, and those inside it, have what this module has before it
        let within (n : Module) : Module :=
          { n with extends_ := m.extends_ ++ n.extends_, consts := m.consts ++ n.consts, vars := m.vars ++ n.vars,
                   declAt := m.declAt ++ n.declAt.map fun (x, k) => (x, m.defs.length + k),
                   defs := m.defs ++ n.defs, surface := m.surface ++ n.surface,
                   assumeAt := n.assumeAt.map fun (k, ds) => (m.defs.length + k, m.consts ++ m.vars ++ ds),
                   instances := m.instances ++ n.instances.map fun i => { i with after := m.defs.length + i.after } }
        let n := within n
        inner := inner ++ n :: ns.map within
        scope := ((n.name.splitOn "/").getLast!, n.name) :: scope
      else let _ ← next
    | .id "EXTENDS" => let _ ← next; m := { m with extends_ := (← names).map fun x => (scope.lookup x).getD x }
    | .id "CONSTANT" | .id "CONSTANTS" =>
      outsideRecursion recursive m "a CONSTANT declaration"
      let _ ← next
      let ds ← decls
      m := { m with consts := m.consts ++ ds.map (·.1), arities := m.arities ++ ds.filter (·.2 > 0),
                    declAt := m.declAt ++ ds.map (·.1, m.defs.length) }
    | .id "VARIABLE" | .id "VARIABLES" =>
      outsideRecursion recursive m "a VARIABLE declaration"
      let _ ← next
      let xs ← names
      m := { m with vars := m.vars ++ xs, declAt := m.declAt ++ xs.map (·, m.defs.length) }
    | .id "ASSUME" | .id "ASSUMPTION" | .id "AXIOM" =>
      let _ ← next
      if (← peek 1) == .sym "==" then   -- ASSUME A == e defines A, as THEOREM does
        let x ← ident
        let _ ← next
        m := { m with theorems := m.theorems ++ [x] }
        m := { m.define x [] (← expr) with assumes := m.assumes ++ [.name x],
                                           assumeAt := m.assumeAt ++ [(m.defs.length + 1, m.consts ++ m.vars)] }
      else
        let e := lower (← expr)
        assumed := assumed ++ [(m.defs.length, e)]
        m := { m with assumes := m.assumes ++ [e], assumeAt := m.assumeAt ++ [(m.defs.length, m.consts ++ m.vars)] }
    | .id "THEOREM" | .id "LEMMA" | .id "PROPOSITION" | .id "COROLLARY" =>
      outsideRecursion recursive m "a THEOREM"
      -- ref checks no proofs: the statement and its proof are skipped, up to a token
      -- no further in than the theorem that is not a step (<1>2) or of a proof
      let c0 := ((← peekToken).map (·.col)).getD 0
      let _ ← next
      if (← peek 1) == .sym "==" then
        if let .id x ← peek then m := { m with theorems := m.theorems ++ [x] }
      if (← peek 1) == .sym "==" && (← peek 2) != .id "ASSUME" then
        try   -- THEOREM T == e defines T, as ASSUME A == e does
          let x ← ident
          let _ ← next
          m := m.define x [] (← expr)
        catch _ => pure ()
      repeat
        let some t ← peekToken | break
        let after ← peek 1
        let proof := match t.tok with
          | .sym "<" => true
          | .id k => ["PROOF", "BY", "OBVIOUS", "OMITTED", "QED", "PROVE", "NEW"].contains k ||
                     k == "ASSUME" && after == .id "NEW"
          | _ => false
        if [.sym "====", .sym "----", .sym "end"].contains (← peek) || t.col ≤ c0 && !proof then break
        let _ ← next
    | .id "USE" | .id "HIDE" =>
      -- a proof's statement, of no meaning to the module: its names kept, to be
      -- checked, up to a token no further in than it
      let c0 := ((← peekToken).map (·.col)).getD 0
      let hide := (← next) == .id "HIDE"
      outsideRecursion recursive m "a USE or HIDE"
      let mut ts := #[]
      repeat
        let some t ← peekToken | break
        if [.sym "====", .sym "----", .sym "end"].contains (← peek) || t.col ≤ c0 then break
        ts := ts.push (← next)
      match useHideRefs hide ts.toList with
      | .ok rs => m := { m with refs := m.refs ++ rs }
      | .error why => throw s!"{rejected}{why}"
    | .id "LOCAL" =>
      let _ ← next
      if let .id k ← peek then   -- only a definition or instance is LOCAL (11.1.1)
        if ["CONSTANT", "CONSTANTS", "VARIABLE", "VARIABLES", "EXTENDS", "ASSUME", "ASSUMPTION", "AXIOM",
            "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "RECURSIVE", "LOCAL", "USE", "HIDE"].contains k then
          throw s!"LOCAL {k}: only a definition or an instance is local"
      if ← isId "INSTANCE" then   -- seen in this module only
        m := { m with instances := m.instances ++ [{ ← instanceP "" with isLocal := true, after := m.defs.length }] }
      -- a RECURSIVE declaration lets an operator be used before its
      -- definition, nothing more: one defined LOCAL is local. SANY exports
      -- it, which Manyan follows but under -strict
      else if let .id x ← peek then m := { m with locals := m.locals ++ [x] }
    | .id "RECURSIVE" => let _ ← next; recursive := recursive ++ (← names)
    | .id "INSTANCE" => m := { m with instances := m.instances ++ [{ ← instanceP "" with after := m.defs.length }] }
    | _ =>
      if (← peek 1) == .sym "==" && (← peek 2) == .id "INSTANCE" then
        let x ← ident
        expect "=="
        m := { m with instances := m.instances ++ [{ ← instanceP x with after := m.defs.length }] }
      else if ← instanceAhead then
        let x ← ident
        let ps ← params
        expect "=="
        m := { m with instances := m.instances ++ [{ ← instanceP x ps with after := m.defs.length }] }
      else
        let (f, ps, d) ← definition
        m := m.define f ps d
    m := (← get).liftedDefs.foldl (fun m (x, ps, e) => m.define x ps e)
      { m with instances := m.instances ++ (← get).lifted.toList.map ({ · with after := m.defs.length }) }
    m := { m with recursive := m.recursive ++ (← get).liftedRecs.toList }
    modify fun s => { s with lifted := #[], liftedDefs := #[], liftedRecs := #[] }
  -- as SANY: each definition, assumption and substitution uses only what is
  -- defined before it, or what RECURSIVE declares (each name lifted from a LET,
  -- with a `$`, is defined after the definition it is in, and is its own)
  let defined (u : String) : Option Nat :=   -- after how many definitions `u` may be used
    let h := (u.splitOn "!").head!
    if h.contains '$' || recursive.contains h then none
    else match m.defs.findIdx? (·.1 == h) with
      | some j => some (j + 1)
      | none => (m.instances.find? (·.name == h)).map (·.after)
  let uses := (m.defs.zipIdx.map fun ((_, ps, e), j) => (j, e.uses.filter (!ps.contains ·))) ++
    assumed.map (fun (k, e) => (k, e.uses)) ++
    m.instances.map fun i => (i.after, (i.substs.flatMap (·.2.uses)).filter (!i.params.contains ·))
  for (k, us) in uses do
    if let some u := us.find? fun u => ((defined u).getD 0) > k then
      throw s!"{u} used before it is defined"
  -- of a module that extends and instantiates none, and is inside none, the
  -- names a USE or HIDE may name are all here
  if scope.isEmpty && m.extends_.isEmpty && m.instances.isEmpty then
    let known := m.consts ++ m.vars ++ m.defs.map (·.1) ++ m.theorems
    if let some why := refsError m known m.theorems [] then throw s!"{rejected}{why}"
  let seen (i : Instance) := { i with module := (scope.lookup i.module).getD i.module }
  pure ({ m with instances := m.instances.map seen, recursive := recursive.map (·, 0) ++ m.recursive }, inner)

/-- The modules of a file: the first, those inside it, and those after
it, the text between them not read. -/
partial def modulesP : P (List Module) := do
  let mut out := []
  repeat
    -- a module starts at ---- MODULE; a MODULE in the text between modules is text
    while !((← peek) == .sym "----" && (← peek 1) == .id "MODULE") && (← peek) != .sym "end" do skip
    if (← peek) == .sym "end" then break
    let (m, inner) ← moduleP
    out := out ++ m :: inner
  pure out

/-- The modules of a file, its first module first. -/
def parseModules (s : String) : Except String (List Module) := do
  let toks ← tokenize s
  let (ms, _) ← modulesP.run { toks }
  if ms.isEmpty then throw "no module" else pure ms

def parseModule (s : String) : Except String Module := do
  let ms ← parseModules s
  match ms with
  | m :: _ => pure m
  | [] => throw "no module"

/-- A model configuration: what TLC's `.cfg` file says. -/
structure Config where
  init : Option String := none
  next : Option String := none
  spec : Option String := none
  invariants : List String := []
  properties : List String := []
  constraints : List String := []
  actionConstraints : List String := []
  /-- `C = e`, a value whose other names are model values; `C <- D`. -/
  consts : List (String × Expr) := []
  /-- `F(a, b) = e`: a constant operator, row by row. -/
  rows : List (String × List Expr × Expr) := []
  substs : List (String × String) := []
  /-- `C <- [N] D` and `C = [N] e`: as `C <- D` and `C = e`, for the
  definition `C` of the module `N` alone. -/
  modSubsts : List (String × String × String) := []
  modConsts : List (String × String × Expr) := []
  deadlock : Bool := true
  /-- The ALIAS, which TLC prints in place of a state. -/
  alias : Option String := none
  /-- What the reference does not model: SYMMETRY, VIEW, ... -/
  other : List String := []

def sections : List String :=
  ["INIT", "NEXT", "SPECIFICATION", "INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES",
   "CONSTANT", "CONSTANTS", "CONSTRAINT", "CONSTRAINTS", "ACTION_CONSTRAINT", "ACTION_CONSTRAINTS",
   "CHECK_DEADLOCK", "SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION", "POSTCONDITIONS", "_POSSIBLE", "_PERIODIC"]

/-- What `C <- D` gives `C`: a definition, or an operator, as in `Plus <- +`. -/
def substTarget : P String := do
  match ← next with
  | .id y | .sym y => pure y
  | t => throw s!"expected a name, not {t.text}"

/-- `[N]`, the module a configuration line is for, if any. -/
def inModule : P (Option String) := do
  if !(← isSym "[") then return none
  let _ ← next
  let n ← ident
  expect "]"
  pure (some n)

partial def configP : P Config := do
  let mut c : Config := {}
  let mut part := ""
  repeat
    match ← peek with
    | .sym "end" => break
    | .id w =>
      let _ ← next
      if sections.contains w then
        part := w
        if w == "CHECK_DEADLOCK" then c := { c with deadlock := (← ident) == "TRUE" }
        if ["SYMMETRY", "VIEW", "ALIAS", "POSTCONDITION", "POSTCONDITIONS"].contains w then
          c := { c with other := c.other ++ [w] }
        continue
      match part with
      | "INIT" | "NEXT" | "SPECIFICATION" =>
        if (match part with | "INIT" => c.init | "NEXT" => c.next | _ => c.spec).isSome then
          throw s!"{w}, a second name for {part}"
        c := match part with
          | "INIT" => { c with init := some w }
          | "NEXT" => { c with next := some w }
          | _ => { c with spec := some w }
      | "_POSSIBLE" | "_PERIODIC" => c := { c with other := c.other ++ [part] }
      | "ALIAS" => c := { c with alias := some w }
      | "SYMMETRY" | "VIEW" | "POSTCONDITION" | "POSTCONDITIONS" => pure ()
      | "INVARIANT" | "INVARIANTS" => c := { c with invariants := c.invariants ++ [w] }
      | "PROPERTY" | "PROPERTIES" => c := { c with properties := c.properties ++ [w] }
      | "CONSTRAINT" | "CONSTRAINTS" => c := { c with constraints := c.constraints ++ [w] }
      | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" =>
        c := { c with actionConstraints := c.actionConstraints ++ [w] }
      | "CONSTANT" | "CONSTANTS" =>
        if ← isSym "<-" then
          let _ ← next
          match ← inModule with
          | some n => c := { c with modSubsts := c.modSubsts ++ [(n, w, ← substTarget)] }
          | none => c := { c with substs := c.substs ++ [(w, ← substTarget)] }
        else if ← isSym "(" then
          let _ ← next
          let args ← list ")"
          expect "="
          c := { c with rows := c.rows ++ [(w, args, lower (← expr 6))] }
        else
          expect "="
          match ← inModule with
          | some n => c := { c with modConsts := c.modConsts ++ [(n, w, lower (← expr 6))] }
          | none => c := { c with consts := c.consts ++ [(w, lower (← expr 6))] }
      | _ => throw s!"{w} outside a section of the configuration"
    -- ++ <- Plus: an operator a constant declares
    | .sym o =>
      if (part == "CONSTANT" || part == "CONSTANTS") && (← peek 1) == .sym "<-" then
        let _ ← next; let _ ← next
        c := { c with substs := c.substs ++ [(o, ← substTarget)] }
      else throw s!"unexpected {repr (Tok.sym o)} in the configuration"
    | t => throw s!"unexpected {t.text} in the configuration"
  pure c

def parseConfig (s : String) : Except String Config := runP configP s

end Manyanlib.Ref
