import Ref.Syntax

/-!
# Reading TLA⁺

Expressions, modules and model configurations. Operators bind as in the
table of precedence in *Specifying Systems* (section 15.2.1); a binder's
body reaches as far right as it can; a junction list (`/\` or `\/` items
aligned in a column) ends at a token in or left of its column.
-/
namespace Ref

inductive Tok where
  | num (n : Nat)
  | str (s : String)
  | id (s : String)
  | sym (s : String)
  deriving BEq, Repr, Inhabited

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
  [("lnot", "~"), ("neg", "~"), ("land", "/\\"), ("lor", "\\/"), ("leq", "<="), ("geq", ">="),
   ("union", "\\cup"), ("intersect", "\\cap"), ("circ", "\\o"), ("times", "\\X"), ("equiv", "<=>"),
   ("neq", "#"), ("exists", "\\E"), ("forall", "\\A")]

partial def tokenize (s : String) : Except String (Array Token) :=
  go s.toList 1 #[]
where
  push (out : Array Token) (t : Tok) (col : Nat) := out.push { tok := t, col }
  go : List Char → Nat → Array Token → Except String (Array Token)
  | [], _, out => pure out
  | '\n' :: cs, _, out => go cs 1 out
  | '\\' :: '*' :: cs, col, out => go (cs.dropWhile (· != '\n')) col out
  | '(' :: '*' :: cs, col, out => comment cs 1 (col + 2) out
  | c :: cs, col, out =>
    let all := c :: cs
    if c.isWhitespace then go cs (col + 1) out
    -- a word of letters, digits and _ is a name unless it is all digits: 1a is a name
    else if c.isAlphanum || c == '_' then
      let w := all.takeWhile fun d => d.isAlphanum || d == '_'
      let t := if w.all Char.isDigit then .num (String.ofList w).toNat! else .id (String.ofList w)
      go (all.drop w.length) (col + w.length) (push out t col)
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
  | '\\' :: e :: cs, acc, col, start, out =>
    let d := match e with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | c => c
    str cs (d :: acc) (col + 2) start out
  | c :: cs, acc, col, start, out => str cs (c :: acc) (col + 1) start out
  | [], _, _, _, _ => throw "a string without its closing quote"
  comment : List Char → Nat → Nat → Array Token → Except String (Array Token)
  | '*' :: ')' :: cs, 1, col, out => go cs (col + 2) out
  | '*' :: ')' :: cs, n, col, out => comment cs (n - 1) (col + 2) out
  | '(' :: '*' :: cs, n, col, out => comment cs (n + 1) (col + 2) out
  | '\n' :: cs, n, _, out => comment cs n 1 out
  | _ :: cs, n, col, out => comment cs n (col + 1) out
  | [], _, _, _ => throw "a comment without its closing *)"

/-- Infix operators and their precedence; all associate to the left. -/
def infixes : List (String × Nat) :=
  [("=>", 1), ("<=>", 2), ("~>", 2), ("/\\", 3), ("\\/", 3),
   ("=", 5), ("#", 5), ("<", 5), (">", 5), ("<=", 5), (">=", 5),
   ("\\in", 5), ("\\notin", 5), ("\\subseteq", 5), ("\\subset", 5), ("\\supseteq", 5), ("\\supset", 5),
   ("@@", 6), (":>", 7), ("\\cup", 8), ("\\cap", 8), ("\\", 8), ("..", 9),
   ("+", 10), ("-", 10), ("%", 10), ("\\X", 10), ("*", 13), ("\\div", 13), ("\\o", 13), ("^", 14),
   -- operators a module may define, at TLA⁺'s precedence
   (":=", 5), ("::=", 5), ("\\prec", 5), ("\\succ", 5), ("\\preceq", 5), ("\\succeq", 5), ("\\sim", 5),
   ("\\simeq", 5), ("\\approx", 5), ("\\cong", 5), ("\\asymp", 5), ("\\doteq", 5), ("\\propto", 5),
   ("\\sqsubseteq", 5), ("\\sqsupseteq", 5), ("\\sqsubset", 5), ("\\sqsupset", 5), ("\\ll", 5), ("\\gg", 5),
   ("<:", 7), ("$$", 9), ("??", 9), ("##", 9), ("\\sqcup", 9), ("\\sqcap", 9), ("\\uplus", 9), ("\\wr", 9),
   ("++", 10), ("%%", 10), ("||", 10), ("\\oplus", 10), ("\\ominus", 11),
   ("**", 13), ("//", 13), ("&&", 13), ("\\otimes", 13), ("\\oslash", 13),
   ("\\odot", 13), ("\\star", 13), ("\\bullet", 13), ("\\bigcirc", 13), ("\\cdot", 5), ("^^", 14),
   ("-+->", 2), ("-|", 5), ("|-", 5), ("|=", 5), ("=|", 5), ("...", 9), ("!!", 9), ("$", 9), ("|", 10),
   ("--", 11), ("/", 13), ("&", 13)]

/-- `name(params) == INSTANCE module WITH x <- e, ...`, `name` empty for
an unnamed one. -/
structure Instance where
  name : String
  params : List String := []
  module : String
  substs : List (String × Expr)
  /-- `LOCAL INSTANCE`: seen in its module only. -/
  isLocal : Bool := false

structure Parser where
  toks : Array Token
  pos : Nat := 0
  /-- The column of the junction list being read: a token in or left of it ends an item. -/
  fence : Nat := 0
  /-- The labels `L :: e` read in the definition being read. -/
  labels : Array (String × Expr) := #[]
  /-- The instances `LET I == INSTANCE M IN e` read, lifted to the module,
  each under a name of its own, `I$N$k` in the module `N`. -/
  lifted : Array Instance := #[]
  /-- The definitions `LET RECURSIVE` declares, lifted to the module as the
  instances are, each passed the names bound around it first. -/
  liftedDefs : Array (String × List String × Expr) := #[]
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
def boundNames (bs : List (Expr × Expr)) : List String :=
  bs.flatMap fun (x, _) => x.uses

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
  modify fun s => { s with pos := s.pos + 1 }
  pure t

def isSym (t : String) : P Bool := return (← peek) == .sym t
def isId (t : String) : P Bool := return (← peek) == .id t

def expect (t : String) : P Unit := do
  let got ← next
  if got != .sym t && got != .id t then throw s!"expected {t}, not {repr got}"

def ident : P String := do
  match ← next with
  | .id x => pure x
  | t => throw s!"expected a name, not {repr t}"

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

/-- A quantifier over each bound in turn; `<<x, y>> \in S` binds a tuple
of `S` and gives `x` and `y` its parts. -/
def nest (b : Binder) (bounds : List (Expr × Expr)) (body : Expr) : Expr :=
  bounds.foldr (fun (p, s) e => match p with
    | .name x => .bind b x s e
    | _ => .bind b "#t" s (letPat p (.name "#t") e)) body

/-- One name over the bounds' product, and the body that names their
parts: `{e : x \in S, y \in T}` is `{e : #t \in S \X T}`. -/
def product : List (Expr × Expr) → Expr → String × Expr × Expr
  | [(.name x, s)], body => (x, s, body)
  | [(p, s)], body => ("#t", s, letPat p (.name "#t") body)
  | bounds, body => ("#t", .op "\\X" (bounds.map (·.2)),
      bounds.zipIdx.foldr (fun ((p, _), i) e => letPat p (.op "app" [.name "#t", .int (i + 1)]) e) body)

def isSubscript : Tok → Bool
  | .id s => s.startsWith "_"
  | _ => false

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

mutual
partial def expr (min : Nat := 0) : P Expr := do
  let mut lhs ← primary
  let mut product := false   -- lhs is a \X this loop made, not (A \X B)
  repeat
    let found := match ← peek with
      | .sym o => (infixes.lookup o).map (o, ·)
      | _ => none
    let some (o, prec) := found | break
    if prec < min then break
    if o == "-" && (← peek 1) == .sym "." then break   -- -. a == e, a definition after this one
    let _ ← next
    let rhs ← expr (prec + 1)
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
function, without a set where `unbounded` allows. -/
partial def bounds (unbounded : Bool) : P (List (Expr × Expr)) := do
  let mut out := #[]
  repeat
    let mut ps := #[]
    repeat
      if ← isSym "<<" then
        let _ ← next
        ps := ps.push (.op "<<>>" ((← list ">>").map id))
      else ps := ps.push (.name (← ident))
      if !(← isSym ",") then break
      let _ ← next
    if ← isSym "\\in" then
      let _ ← next
      let s ← expr 6
      out := out ++ ps.map (·, s)
    else if unbounded then out := out ++ ps.map (·, Expr.name "$any")
    else throw "a bound without its set"
    if !(← isSym ",") then break
    let _ ← next
  pure out.toList

/-- A quantifier: its bounds and its body. -/
partial def binder (b : Binder) : P Expr := do
  let bs ← bounds true
  expect ":"
  pure (nest b bs (← binding (boundNames bs) expr))

/-- The subscript of `[A]_v`, `<<A>>_v`, `WF_v(A)`. -/
partial def subscript : P Expr := do
  match ← next with
  | .id "_" => primary
  | .id s => do   -- _v, _I!v
    let mut x := (s.drop 1).toString
    while (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) do
      let _ ← next
      x := x ++ "!" ++ (← ident)
    pure (.name x)
  | t => throw s!"expected a subscript, not {repr t}"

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
  pure (items.toList.tail.foldl (fun a b => .op bullet [a, b]) items[0]!)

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
  if let .sym o := ← peek then
    if (infixes.lookup o).isSome then
      -- An infix operator as an argument, as in F(+, 1): LAMBDA a, b : a + b
      if (← peek 1) == .sym "," || (← peek 1) == .sym ")" then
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
    pure (.op "-." [← expr 12])
  | .sym "--" => pure (.op "-." [.op "-." [← expr 12]])   -- --2, not the infix --
  | .sym "~" => pure (.op "~" [← expr 4])
  | .sym "[]" => pure (.op "[]" [← expr 4])
  | .sym "<>" => pure (.op "<>" [← expr 4])
  | .sym "\\A" => binder .all
  | .sym "\\E" => binder .ex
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
  | .id "CHOOSE" => binder .choose
  | .id "DOMAIN" => pure (.op "DOMAIN" [← expr 9])
  | .id "SUBSET" => pure (.op "SUBSET" [← expr 8])
  | .id "UNION" => pure (.op "UNION" [← expr 8])
  | .id "ENABLED" => pure (.op "ENABLED" [← expr 16])
  | .id "UNCHANGED" => pure (.op "UNCHANGED" [← expr 16])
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
          modify fun s => { s with liftedDefs := s.liftedDefs.push (y, caps ++ ps, d), lets := s.lets + 1 }
        else defs := defs.push (x, ps, d)
        values := x :: values
    expect "IN"
    let body ← binding values expr
    let lifted (z : String) := named.findSome? fun (x, y, caps) =>
      if z.startsWith (x ++ "!") then some (y ++ (z.drop x.length).toString, caps) else none
    -- `M!D` alone, of a LET's instance passed names: `$capture`, which flatten
    -- applies to them, as an operator if `D` has parameters
    let ren (z : String) := ((lifted z).orElse fun _ => (lifts.find? (·.1 == z)).map (·.2)).map fun (z', caps) => fun
      | some args => .op z' (caps.map .name ++ args)
      | none => if caps.isEmpty then .name z' else .op "$capture" (.name z' :: caps.map .name)
    modify fun s => { s with liftedDefs := s.liftedDefs.extract 0 start ++
      (s.liftedDefs.extract start s.liftedDefs.size).map fun (y, ps, d) => (y, ps, d.rename ren ps) }
    pure <| (defs.foldr (fun (x, ps, d) e => .letIn x ps d e) body).rename ren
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
    if (← isSym ":") && (← peek 1) == .sym ":" then   -- L :: e, e named D!L
      let _ ← next; let _ ← next
      let e ← expr
      modify fun s => { s with labels := s.labels.push (l, e) }
      return e
    let mut f := l
    while (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) do   -- I!D
      let _ ← next
      f := f ++ "!" ++ (← ident)
    if f.startsWith "WF_" || f.startsWith "SF_" then do
      let v ← if f.length > 3 then pure (.name (f.drop 3).toString) else primary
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
    if !(← isSym "(") then return ← suffix (.name f)
    let _ ← next
    let mut args ← list ")"
    -- I(p)!D(q): D of the instance I(p), whose parameters come first.
    while (← isSym "!") && (match ← peek 1 with | .id _ => true | _ => false) do
      let _ ← next
      f := f ++ "!" ++ (← ident)
      if ← isSym "(" then let _ ← next; args := args ++ (← list ")")
    suffix (.op f args)
  | .sym "@" => suffix (.name "@")
  | t => throw s!"unexpected {repr t}"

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
    | some b => let p ← expr; expect "}"; let (x, s, p) := product [b] p; pure (.bind .filter x s p)
    | none =>
      let bs ← bounds false
      expect "}"
      let (x, s, e) := product bs e
      pure (.bind .map x s e)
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
    let mut bs := #[]
    let mut waiting := #[]
    for b in bounds do
      match b, bound? b with
      | .name _, _ => waiting := waiting.push b
      | _, some (p, s) => bs := bs ++ (waiting.push p).map (·, s); waiting := #[]
      | _, none => throw "[x, y \\in S |-> e] with a part not a bound name"
    if !waiting.isEmpty then throw "[x, y |-> e] without the set of x, y"
    let (x, s, body) := product bs.toList body
    return .bind .fcn x s body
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
  if let .sym o := ← peek then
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
    let bs ← bounds false
    expect "]"
    expect "=="
    -- The function, `$self` in its body, is recursive; where the body does not
    -- apply it, it is `[x \in S |-> e]`, as TLA⁺ defines it.
    let e ← binding (boundNames bs) expr
    if !e.uses.contains f then
      let (x, s, body) := product bs e
      return (f, [], .bind .fcn x s body)
    let (x, s, body) := product bs (.letIn f [] (.name "$self") e)
    return (f, [], .bind .recfcn x s body)
  expect "=="
  pure (f, [], ← expr)

partial def instanceP (name : String) (params : List String := []) : P Instance := do
  expect "INSTANCE"
  let module ← ident
  let mut substs := []
  if ← isId "WITH" then
    let _ ← next
    repeat
      let x ← ident
      expect "<-"
      substs := substs ++ [(x, ← expr)]
      if !(← isSym ",") then break
      let _ ← next
  pure { name, params, module, substs }
end

def runP {α} (p : P α) (s : String) : Except String α := do
  let toks ← tokenize s
  let (a, st) ← p.run { toks }
  if st.pos < toks.size then throw s!"unexpected {repr toks[st.pos]!.tok}"
  pure a

def parse (s : String) : Except String Expr := runP (expr 0) s

/-! ## Modules and models -/

structure Module where
  name : String := ""
  extends_ : List String := []
  instances : List Instance := []
  consts : List String := []
  vars : List String := []
  defs : List (String × List String × Expr) := []
  assumes : List Expr := []
  arities : List (String × Nat) := []   -- of the constants declared Op(_, _)
  /-- The names of its `LOCAL` definitions. -/
  locals : List String := []

/-- The arity a declaration gives, as `Op(_, _)`: 0 for a name alone. -/
def arity : P Nat := do
  if !(← isSym "(") then return 0
  let _ ← next
  let mut k := 1
  while !(← isSym ")") do
    if (← next) == .sym "," then k := k + 1
  let _ ← next
  pure k

def decls : P (List (String × Nat)) := do
  let mut out := #[(← declName, ← arity)]
  while ← isSym "," do
    let _ ← next
    out := out.push (← declName, ← arity)
  pure out.toList

def names : P (List String) := return (← decls).map (·.1)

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
  let mut inner := []
  let mut scope := scope
  repeat
    match ← peek with
    | .sym "====" | .sym "end" => break
    | .sym "----" =>
      if (← peek 1) == .id "MODULE" then
        let (n, ns) ← moduleP scope (m.name ++ "/")
        modify fun s => { s with module := m.name }
        if ← isSym "====" then let _ ← next
        -- it, and those inside it, have what this module has before it
        let within (n : Module) : Module :=
          { n with extends_ := m.extends_ ++ n.extends_, consts := m.consts ++ n.consts, vars := m.vars ++ n.vars,
                   defs := m.defs ++ n.defs, instances := m.instances ++ n.instances }
        let n := within n
        inner := inner ++ n :: ns.map within
        scope := ((n.name.splitOn "/").getLast!, n.name) :: scope
      else let _ ← next
    | .id "EXTENDS" => let _ ← next; m := { m with extends_ := (← names).map fun x => (scope.lookup x).getD x }
    | .id "CONSTANT" | .id "CONSTANTS" =>
      let _ ← next
      let ds ← decls
      m := { m with consts := m.consts ++ ds.map (·.1), arities := m.arities ++ ds.filter (·.2 > 0) }
    | .id "VARIABLE" | .id "VARIABLES" => let _ ← next; m := { m with vars := m.vars ++ (← names) }
    | .id "ASSUME" | .id "ASSUMPTION" | .id "AXIOM" =>
      let _ ← next
      if (← peek 1) == .sym "==" then   -- ASSUME A == e defines A, as THEOREM does
        let x ← ident
        let _ ← next
        m := { m with defs := m.defs ++ [(x, [], ← expr)], assumes := m.assumes ++ [.name x] }
      else m := { m with assumes := m.assumes ++ [← expr] }
    | .id "THEOREM" | .id "LEMMA" | .id "PROPOSITION" | .id "COROLLARY" =>
      -- ref checks no proofs: the statement and its proof are skipped, up to a token
      -- no further in than the theorem that is not a step (<1>2) or of a proof
      let c0 := ((← peekToken).map (·.col)).getD 0
      let _ ← next
      if (← peek 1) == .sym "==" && (← peek 2) != .id "ASSUME" then
        try   -- THEOREM T == e defines T, as ASSUME A == e does
          let x ← ident
          let _ ← next
          m := { m with defs := m.defs ++ [(x, [], ← expr)] }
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
    | .id "LOCAL" =>
      let _ ← next
      if ← isId "INSTANCE" then   -- seen in this module only
        m := { m with instances := m.instances ++ [{ ← instanceP "" with isLocal := true }] }
      -- as SANY: an operator a RECURSIVE that is not LOCAL declares is not LOCAL
      else if let .id x ← peek then
        if !recursive.contains x then m := { m with locals := m.locals ++ [x] }
    | .id "RECURSIVE" => let _ ← next; recursive := recursive ++ (← names)
    | .id "INSTANCE" => m := { m with instances := m.instances ++ [← instanceP ""] }
    | _ =>
      if (← peek 1) == .sym "==" && (← peek 2) == .id "INSTANCE" then
        let x ← ident
        expect "=="
        m := { m with instances := m.instances ++ [← instanceP x] }
      else if ← instanceAhead then
        let x ← ident
        let ps ← params
        expect "=="
        m := { m with instances := m.instances ++ [← instanceP x ps] }
      else
        modify fun s => { s with labels := #[] }
        let (f, ps, d) ← definition
        let st ← get
        m := { m with defs := m.defs ++ (f, ps, d) :: st.labels.toList.map fun (l, e) => (f ++ "!" ++ l, ps, e) }
        modify fun s => { s with labels := #[] }
    m := { m with instances := m.instances ++ (← get).lifted.toList, defs := m.defs ++ (← get).liftedDefs.toList }
    modify fun s => { s with lifted := #[], liftedDefs := #[] }
  let seen (i : Instance) := { i with module := (scope.lookup i.module).getD i.module }
  pure ({ m with instances := m.instances.map seen }, inner)

/-- The modules of a file: the first, those inside it, and those after
it, the text between them not read. -/
partial def modulesP : P (List Module) := do
  let mut out := []
  repeat
    -- a module starts at ---- MODULE; a MODULE in the text between modules is text
    while !((← peek) == .sym "----" && (← peek 1) == .id "MODULE") && (← peek) != .sym "end" do let _ ← next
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
  | t => throw s!"expected a name, not {repr t}"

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
          c := { c with rows := c.rows ++ [(w, args, ← expr 6)] }
        else
          expect "="
          match ← inModule with
          | some n => c := { c with modConsts := c.modConsts ++ [(n, w, ← expr 6)] }
          | none => c := { c with consts := c.consts ++ [(w, ← expr 6)] }
      | _ => throw s!"{w} outside a section of the configuration"
    -- ++ <- Plus: an operator a constant declares
    | .sym o =>
      if (part == "CONSTANT" || part == "CONSTANTS") && (← peek 1) == .sym "<-" then
        let _ ← next; let _ ← next
        c := { c with substs := c.substs ++ [(o, ← substTarget)] }
      else throw s!"unexpected {repr (Tok.sym o)} in the configuration"
    | t => throw s!"unexpected {repr t} in the configuration"
  pure c

def parseConfig (s : String) : Except String Config := runP configP s

end Ref
