import Manyanlib.Ref.Parse

/-!
# The standard modules' definitions

Lamport's standard modules define `Len`, `Head`, `Tail`, `Append`, `\o`, `Seq`, `..`, `\div`, `%`, `\geq`, `<`, `>`,
`-.` and `IsFiniteSet` in TLA⁺. Each is written here as syntax, the text the module has (`#guard`: what manyan-sem's
parser reads of it; `tests/ref_modules.py` finds it in the TLC jar's module). `Manyanlib/Ref/Spec/StdModules.lean`
proves `Spec.Model.den` of each is that of the operator it defines.
-/
namespace Manyanlib.Ref

/-! ## Sequences -/

/-- Sequences.tla: `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n`. -/
def lenDef (s : Expr) : Expr :=
  .bind .choose "n" (.name "Nat") (.op "=" [.op "DOMAIN" [s], .op ".." [.int 1, .name "n"]])

/-- `e` is what ref's parser reads of `text`. -/
def reads (text : String) (e : Expr) : Bool := match parse text with
  | .ok e' => e'.same e
  | .error _ => false

#guard reads "CHOOSE n \\in Nat : DOMAIN s = 1..n" (lenDef (.name "s"))

/-- Sequences.tla: `Head(s) == s[1]`. -/
def headDef (s : Expr) : Expr := .op "app" [s, .int 1]

#guard reads "s[1]" (headDef (.name "s"))

/-- Sequences.tla: `s \o t == [i \in 1..(Len(s) + Len(t)) |-> IF i \leq Len(s) THEN s[i] ELSE t[i-Len(s)]]`. -/
def concatDef (s t : Expr) : Expr :=
  .bind .fcn "i" (.op ".." [.int 1, .op "+" [.op "Len" [s], .op "Len" [t]]])
    (.op "IF" [.op "<=" [.name "i", .op "Len" [s]], .op "app" [s, .name "i"],
      .op "app" [t, .op "-" [.name "i", .op "Len" [s]]]])

#guard reads "[i \\in 1..(Len(s) + Len(t)) |-> IF i \\leq Len(s) THEN s[i] ELSE t[i-Len(s)]]"
  (concatDef (.name "s") (.name "t"))

/-- Sequences.tla: `Append(s, e) == s \o <<e>>`. -/
def appendDef (s e : Expr) : Expr := .op "\\o" [s, .op "<<>>" [e]]

#guard reads "s \\o <<e>>" (appendDef (.name "s") (.name "e"))

/-- Sequences.tla: `Tail(s) == CASE s # << >> -> [i \in 1..(Len(s)-1) |-> s[i+1]]`. -/
def tailDef (s : Expr) : Expr :=
  .case [(.op "#" [s, .op "<<>>" []],
    .bind .fcn "i" (.op ".." [.int 1, .op "-" [.op "Len" [s], .int 1]]) (.op "app" [s, .op "+" [.name "i", .int 1]]))] none

#guard reads "CASE s # << >> -> [i \\in 1..(Len(s)-1) |-> s[i+1]]" (tailDef (.name "s"))

/-- Sequences.tla: `Seq(S) == UNION {[1..n -> S] : n \in Nat}`. -/
def seqDef (S : Expr) : Expr :=
  .op "UNION" [.bind .map "n" (.name "Nat") (.op "->" [.op ".." [.int 1, .name "n"], S])]

#guard reads "UNION {[1..n -> S] : n \\in Nat}" (seqDef (.name "S"))

/-! ## Naturals, as *Specifying Systems* defines it

The TLC jar's Naturals is a stub, TLC building arithmetic in. The book's
(`SpecifyingSystems/Standard/Naturals.tla` in tlaplus/Examples, copied
to `tests/ref/SpecifyingSystems`) defines `..`, `\div` and `%` over
ProtoReals' integers, `R!Int`. -/

/-- Naturals.tla: `a .. b == {i \in R!Int : (a \leq i) /\ (i \leq b)}`. -/
def rangeDef (a b : Expr) : Expr :=
  .bind .filter "i" (.name "R!Int") (.op "/\\" [.op "<=" [a, .name "i"], .op "<=" [.name "i", b]])

#guard reads "{i \\in R!Int : (a \\leq i) /\\ (i \\leq b)}" (rangeDef (.name "a") (.name "b"))

/-- Naturals.tla: `a \div b == CHOOSE n \in R!Int : \E r \in 0 .. (b-1) : a =  b * n + r`. -/
def divDef (a b : Expr) : Expr :=
  .bind .choose "n" (.name "R!Int") (.bind .ex "r" (.op ".." [.int 0, .op "-" [b, .int 1]])
    (.op "=" [a, .op "+" [.op "*" [b, .name "n"], .name "r"]]))

#guard reads "CHOOSE n \\in R!Int : \\E r \\in 0 .. (b-1) : a =  b * n + r" (divDef (.name "a") (.name "b"))

/-- Naturals.tla: `a % b == a  -  b * (a \div b)`. -/
def modDef (a b : Expr) : Expr := .op "-" [a, .op "*" [b, .op "\\div" [a, b]]]

#guard reads "a  -  b * (a \\div b)" (modDef (.name "a") (.name "b"))

/-- Naturals.tla: `a \geq b == b \leq a`, `a < b == (a \leq b) /\ (a # b)`,
`a > b == b < a`. -/
def geqDef (a b : Expr) : Expr := .op "<=" [b, a]
def ltDef (a b : Expr) : Expr := .op "/\\" [.op "<=" [a, b], .op "#" [a, b]]
def gtDef (a b : Expr) : Expr := .op "<" [b, a]

#guard reads "b \\leq a" (geqDef (.name "a") (.name "b"))
#guard reads "(a \\leq b) /\\ (a # b)" (ltDef (.name "a") (.name "b"))
#guard reads "b < a" (gtDef (.name "a") (.name "b"))

/-- Integers.tla: `-. a == 0 - a`. -/
def negDef (a : Expr) : Expr := .op "-" [.int 0, a]

#guard reads "0 - a" (negDef (.name "a"))

/-! ## FiniteSets -/

/-- FiniteSets.tla: `IsFiniteSet(S) == \E seq \in Seq(S) : \A s \in S : \E n \in 1..Len(seq) : seq[n] = s`. -/
def isFiniteSetDef (S : Expr) : Expr :=
  .bind .ex "seq" (.op "Seq" [S]) (.bind .all "s" S (.bind .ex "n" (.op ".." [.int 1, .op "Len" [.name "seq"]])
    (.op "=" [.op "app" [.name "seq", .name "n"], .name "s"])))

#guard reads "\\E seq \\in Seq(S) : \\A s \\in S : \\E n \\in 1..Len(seq) : seq[n] = s" (isFiniteSetDef (.name "S"))

end Manyanlib.Ref
