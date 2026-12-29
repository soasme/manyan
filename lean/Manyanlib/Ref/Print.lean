import Manyanlib.Ref.Parse

/-!
# Writing TLA⁺

`print e` writes the expression `e` so that `parse` reads it back as `e`,
with only the parentheses the table of precedence needs (`infixes`). An
expression with a name the parser makes for itself (`#t`, `$a`, `@e`, a
recursive function's `$self`) has no writing: `print` gives `none`.

`Main.lean`'s `print` checks it on every expression of the specs:
`parse (print e) = e`.
-/
namespace Manyanlib.Ref

/-- An expression written: `top` is the precedence of the operator at its
top, 100 where there is none (99 where a suffix `[a]`, `.f` or `'` would
be read into its last part); `absorb` is the least precedence of an
infix operator its last part would read in if one followed, 100 where
none would be. -/
structure Shown where
  s : String
  top : Nat := 100
  absorb : Nat := 100

namespace Shown
def paren (x : Shown) : String := "(" ++ x.s ++ ")"
/-- As an operand of a suffix: closed. -/
def atom (x : Shown) : String := if x.top == 100 && x.absorb == 100 then x.s else x.paren
/-- Followed by a keyword or a closing bracket: anything but an expression
that would read on. -/
def shut (x : Shown) : String := if x.absorb == 100 then x.s else x.paren
end Shown

/-- A name as TLA⁺ writes it, `I!D` for an instance's or a part's, as `D!lab!1`. -/
def surface (x : String) : Bool :=
  x.any Char.isAlpha && x.all (fun c => c.isAlphanum || c == '_' || c == '!') && !(x.splitOn "!").any (·.isEmpty)

def strLit (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun
    | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r" | c => c.toString) ++ "\""

/-- The operand of a suffix, a subscript or a fairness condition: an
expression the suffix or the subscript is read into is not one. -/
def open_ (s : String) : Shown := { s, absorb := 0 }

mutual
partial def show_ : Expr → Option Shown
  | .bool b => some { s := if b then "TRUE" else "FALSE" }
  | .int n => if n ≥ 0 then some { s := toString n } else none
  | .str s => some { s := strLit s }
  | .name x => if x == "@" || surface x then some { s := x } else none
  | .lambda ["$a"] (.op o [.name "$a"]) =>
    if o == "-." || (prefixRanges.lookup o).isSome || postfixes.contains o then some { s := o } else none
  | .lambda ["$a", "$b"] (.op o [.name "$a", .name "$b"]) =>
    if (infixes.lookup o).isSome then some { s := o } else none
  | .lambda ps body => do
    if !ps.all surface then none
    pure (open_ s!"LAMBDA {", ".intercalate ps} : {(← show_ body).s}")
  | .op o args => op o args
  | .bind b x s body => do
    if b == .select then
      let s' ← show_ s
      if x == "$a" then
        match body with
        | .op g [.name "$a"] => if surface g then return { s := s!"SelectSeq({s'.s}, {g})" } else none
        | _ => none
      if !surface x then none
      return { s := s!"SelectSeq({s'.s}, LAMBDA {x} : {(← show_ body).s})" }
    let (bnd, body) ← bound b x s body
    let body ← show_ body
    let unbounded := s matches .name "$any"
    match b with
    | .all => pure (open_ s!"\\A {bnd} : {body.s}")
    | .ex => pure (open_ s!"\\E {bnd} : {body.s}")
    | .choose => pure (open_ s!"CHOOSE {bnd} : {body.s}")
    | .filter => if unbounded then none else pure { s := s!"\{{bnd} : {body.s}}" }
    | .map => if unbounded then none else pure { s := s!"\{{body.s} : {bnd}}" }
    | .fcn => if unbounded then none else pure { s := s!"[{bnd} |-> {body.s}]" }
    | _ => none
  | .record fs => do
    if fs.isEmpty || !fs.all (surface ·.1) then none
    pure { s := s!"[{", ".intercalate (← fs.mapM fun (f, e) => do pure s!"{f} |-> {(← show_ e).s}")}]" }
  | .recordSet fs => do
    if fs.isEmpty || !fs.all (surface ·.1) then none
    pure { s := s!"[{", ".intercalate (← fs.mapM fun (f, e) => do pure s!"{f} : {(← show_ e).s}")}]" }
  | .except f us => do
    let us ← us.mapM fun (path, v) => do
      let keys ← path.mapM fun k => do pure s!"[{(← show_ k).s}]"
      pure s!"!{String.join keys} = {(← show_ v).s}"
    pure { s := s!"[{(← show_ f).s} EXCEPT {", ".intercalate us}]" }
  | .letIn x ps d body => do
    if x.contains '!' then none   -- a definition of a part the parser makes, `D!1`
    let d ← show_ d
    let defn ← match ps with
      | [] => if surface x then pure x else none
      | [a, b] => if (infixes.lookup x).isSome then pure s!"{a} {x} {b}" else call x (← ps.mapM param)
      | [a] => if x == "-." then pure s!"-. {a}" else if postfixes.contains x then pure s!"{a} {x}"
               else call x (← ps.mapM param)
      | _ => call x (← ps.mapM param)
    pure (open_ s!"LET {defn} == {d.s} IN {(← show_ body).s}")
  | .case arms other => do
    let arms ← arms.mapM fun (p, a) => do pure ((← show_ p).shut, ← show_ a)
    let other ← other.mapM show_
    let n := arms.length
    let armText := arms.zipIdx.map fun ((p, a), i) =>
      s!"{p} -> {if i + 1 == n && other.isNone then a.s else a.shut}"
    let all := armText ++ (other.map fun o => s!"OTHER -> {o.s}").toList
    pure (open_ s!"CASE {" [] ".intercalate all}")

/-- The names a tuple bound `<<y1, .., yk>>` of `v` gives in `body`
(`bindPat b`), and what is left: read off its `LET yi == _[i] IN`s, then
checked by writing them back. -/
partial def pat (b : Binder) (v body : Expr) : Option (List String × Expr) :=
  let rec names (j : Nat) : Expr → List String × Expr
    | e@(.letIn y [] (.op "app" [_, .int k]) rest) =>
      if k == j then let (ys, r) := names (j + 1) rest; (y :: ys, r) else ([], e)
    | e => ([], e)
  let inner := match b, body with
    | .all, .op "=>" [_, e] | .ex, .op "/\\" [_, e] | .choose, .op "/\\" [_, e]
    | .filter, .op "/\\" [_, e] => e
    | _, e => e
  match names 1 inner with
  | ([], _) => none
  | (ys, rest) =>
    if (bindPat b (.op "<<>>" (ys.map .name)) v rest).same body then some (ys, rest) else none

/-- A bound and its set, `x \in S`, `<<x, y>> \in S` or, for the parser's
`#t` over a product, `x \in S, <<y, z>> \in T`; and the body. -/
partial def bound (b : Binder) (x : String) (s body : Expr) : Option (String × Expr) := do
  let set (s : Expr) : Option String := do
    let s ← show_ s
    pure (if s.top < 6 then s.paren else s.shut)
  if x != "#t" then
    if !surface x then none
    if s matches .name "$any" then return (x, body)
    return (s!"{x} \\in {← set s}", body)
  let tuple (ys : List String) := s!"<<{", ".intercalate ys}>>"
  -- the parts of `#t` each a name or a tuple's, of a product's factors
  let rec factors (i : Nat) : List Expr → Expr → Option (List String × Expr)
    | [], e => some ([], e)
    | f :: fs, e => do
      let (p, rest) ← match e with
        | .letIn y [] (.op "app" [.name "#t", .int k]) rest => if k == i then pure (y, rest) else none
        | e => do let (ys, rest) ← pat b (.op "app" [.name "#t", .int i]) e; pure (tuple ys, rest)
      let (ps, rest) ← factors (i + 1) fs rest
      pure (s!"{p} \\in {← set f}" :: ps, rest)
  if let (true, .op "\\X" fs) := (b == .map || b == .fcn, s) then
    if let some (ps, rest) := factors 1 fs body then
      return (", ".intercalate ps, rest)
  let (ys, rest) ← pat b (.name "#t") body
  pure (s!"{tuple ys} \\in {← set s}", rest)

partial def call (f : String) (args : List String) : Option String :=
  -- `F( +)`: `(*` would open a comment, `(+)` is `\oplus`, as `(-)`, `(/)`, `(.)`, `(\X)` are others
  let a := ", ".intercalate args
  let gap := if ['*', '+', '-', '/', '.', '\\'].any (a.startsWith ·.toString) then " " else ""
  if surface f then some s!"{f}({gap}{a})" else none

/-- A definition's parameter: a name, or an operator's, as `_++_`. -/
partial def param (x : String) : Option String :=
  if surface x then some x
  else if (infixes.lookup x).isSome then some s!"_{x}_"
  else if postfixes.contains x then some s!"_{x}"
  else if x == "-." then some "-._"
  else none

partial def items (es : List Expr) : Option String := do
  pure (", ".intercalate ((← es.mapM show_).map (·.s)))

/-- A subscript: `_v`, or `_` and an operand. -/
partial def sub (v : Expr) : Option (String × Bool) := do
  match v with
  | .name x => if surface x then pure ("_" ++ x, true) else none
  | .bool b => pure ("_" ++ if b then "TRUE" else "FALSE", true)
  | v => pure ("_ " ++ (← show_ v).atom, false)

partial def op (o : String) (args : List Expr) : Option Shown := do
  match o, args with
  | "app", [f, a] => pure { s := s!"{(← show_ f).atom}[{(← show_ a).s}]" }
  | "'", [e] => pure { s := s!"{(← show_ e).atom}'" }
  | "<<>>", es => pure { s := s!"<<{← items es}>>" }
  | "{}", es => pure { s := s!"\{{← items es}}" }
  | "->", [a, b] => pure { s := s!"[{(← show_ a).shut} -> {(← show_ b).shut}]" }
  | "IF", [p, a, b] => pure (open_ s!"IF {(← show_ p).s} THEN {(← show_ a).s} ELSE {(← show_ b).s}")
  | "[A]_", [a, v] => do
    let (t, named) ← sub v
    pure { s := s!"[{(← show_ a).s}]{t}", top := if named then 100 else 99 }
  | "<<A>>_", [a, v] => do
    let (t, _) ← sub v
    pure { s := s!"<<{(← show_ a).s}>>{t}", top := 99 }
  | "WF_", [v, a] | "SF_", [v, a] => do
    let v ← match v with
      | .name x => if surface x then pure x else none
      | .bool b => pure (if b then "TRUE" else "FALSE")
      | v => pure (" " ++ (← show_ v).atom)
    pure { s := s!"{o}{v}({(← show_ a).s})", top := 99 }
  | "\\X", fs@(_ :: _ :: _) => do
    let fs ← fs.zipIdx.mapM fun (f, i) => do
      let x ← show_ f
      -- the first factor a product of its own, else as the right operand
      let wrap := if i == 0 then (f matches .op "\\X" _) || x.top ≤ 13 || x.absorb ≤ 13 else x.top ≤ 13
      pure (if wrap then { s := x.paren } else x)
    pure { s := " \\X ".intercalate (fs.map (·.s)), top := 10, absorb := (fs.getLast?.map (·.absorb)).getD 100 }
  | o, [a] =>
    if let some (lo, hi) := prefixRanges.lookup o then do
      -- its operand bare where its operator's range is above o's; an infix
      -- operator after it whose range reaches lo needs the whole parenthesized
      let x ← show_ a
      -- or a postfix one (15-15) where o's range reaches 15, as ENABLED (A')
      let post := match a with | .op p [_] => (p == "'" || postfixes.contains p) && hi ≥ 15 | _ => false
      let x : Shown := if x.top ≤ hi || post then { s := x.paren } else x
      pure { s := s!"{if o == "-." then "-" else o} {x.s}", absorb := min lo x.absorb }
    else if postfixes.contains o then pure { s := s!"{(← show_ a).atom}{o}" }
    else pure { s := ← call o [← items [a]] }
  | o, [a, b] =>
    if let some p := infixes.lookup o then do
      let x ← show_ a
      let y ← show_ b
      -- an operand bare where its operator's range is above all of o's, or it is o and o associates
      let (hi, assoc) := infixTop o
      let same := assoc && match a with | .op o' [_, _] => o' == o | _ => false
      let x : Shown := if (x.top ≤ hi && !same) || x.absorb ≤ hi then { s := x.paren } else x
      let y : Shown := if y.top ≤ hi then { s := y.paren } else y
      pure { s := s!"{x.s} {o} {y.s}", top := p, absorb := y.absorb }
    else pure { s := ← call o [← items [a, b]] }
  | o, args => pure { s := ← call o [← items args] }
end

/-- `e` written as TLA⁺, if it can be. -/
def print (e : Expr) : Option String := (show_ e.unuser).map (·.s)

/-- Whether `parse` reads `print e` back as `e`: `none` where `e` has no
writing, else the error. -/
def readsBack (e : Expr) : Option (Except String Unit) := do
  let s ← print e
  pure <| match parse s with
    | .ok e' => if e'.same e then .ok () else .error s!"{s} reads back as {(print e').getD (reprStr e')}"
    | .error why => .error s!"{s} does not read: {why}"

end Manyanlib.Ref
