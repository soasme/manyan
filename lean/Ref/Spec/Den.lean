import Ref.Spec.Logic
import Ref.Parse

/-!
# What an expression means

`den` gives each expression of ref's syntax its value in a model of
TLAPS's object logic, as tlapm translates TLA⁺ into it: each operator TLAPS
has (Isabelle/TLA+'s constants and definitions, `Ref/Spec/Logic.lean`) is
that operator; the standard modules' other operators (Sequences,
FiniteSets, TLC, and `^`) are their definitions as the modules write them
(`preludeSrc`, `prelude`). This file and `Logic.lean` are what a
reader trusts: what ref answers is proved of every model, by `den`.

An expression means a value at a moment: a state, the next one, and
whether under a prime. A name means an expression, or an operator whose
arguments are expressions or operators (`Arg`, TLA⁺ has no others). A
binder binds its name to a value, an operator's parameters to its
arguments: so an argument means at the moment it is used, as TLA⁺
substitutes it.
-/
namespace Ref.Spec
universe u

/-- Where an expression is evaluated: the state, the next state, and
whether under a prime (where the state is the next one). -/
structure Moment (U : Type u) where
  cur : _root_.String → U
  nxt : _root_.String → U
  primed : Bool := false

abbrev Exp (U : Type u) := Moment U → U

/-- An operator's argument: an expression, or an operator (a `LAMBDA`, or
an operator's name) whose arguments are expressions. -/
inductive Arg (U : Type u) where
  | exp (e : Exp U)
  | op (f : List (Exp U) → Exp U)

/-- What a name means: an expression, or an operator. -/
inductive Meaning (U : Type u) where
  | exp (e : Exp U)
  | op (f : List (Arg U) → Exp U)

abbrev Scope (U : Type u) := List (_root_.String × Meaning U)

namespace Model
variable {U : Type u} (M : Model U)

/-- PredicateLogic.thy: `default ≡ CHOOSE x : FALSE`, what is left open. -/
def default : U := M.Choice fun _ => M.FALSE

open Classical in
noncomputable def ofProp (p : Prop) : U := if p then M.TRUE else M.FALSE

def Arg.toExp : Arg U → Exp U
  | .exp e => e
  | .op _ => fun _ => M.default

/-- An operator's parameters bound to its arguments. -/
def bindParams (ps : List _root_.String) (as : List (Arg U)) : Scope U :=
  ps.zip (as.map fun
    | .exp e => .exp e
    | .op f => .op fun bs => f (bs.map (Arg.toExp M)))

/-- The operators TLAPS has, of their arguments' values. -/
def op : _root_.String → List U → U
  | "{}", l => M.enum l
  | "<<>>", l => M.tuple l
  | "\\X", l => M.Product (M.tuple l)
  | "IF", [p, a, b] => M.cond p a b
  | "~", [a] => M.not a
  | "/\\", [a, b] => M.conj a b
  | "\\/", [a, b] => M.disj a b
  | "=>", [a, b] => M.imp a b
  | "<=>", [a, b] => M.iff a b
  | "=", [a, b] => M.eq a b
  | "#", [a, b] => M.not (M.eq a b)
  | "\\in", [a, b] => M.mem a b
  | "\\notin", [a, b] => M.notin a b
  | "\\subseteq", [a, b] => M.subset a b
  | "\\subset", [a, b] => M.conj (M.subset a b) (M.not (M.eq a b))
  | "\\supseteq", [a, b] => M.subset b a
  | "\\supset", [a, b] => M.conj (M.subset b a) (M.not (M.eq b a))
  | "\\cup", [a, b] => M.union a b
  | "\\cap", [a, b] => M.inter a b
  | "\\", [a, b] => M.setminus a b
  | "SUBSET", [a] => M.SUBSET a
  | "UNION", [a] => M.UNION a
  | "DOMAIN", [f] => M.DOMAIN f
  | "app", [f, a] => M.fapply f a
  | "->", [a, b] => M.FuncSet a b
  | ":>", [a, b] => M.oneArg a b
  | "@@", [f, g] => M.extend f g
  | "Seq", [a] => M.Seq a
  | "Len", [s] => M.Len s
  | "+", [a, b] => M.addint a b
  | "-", [a, b] => M.subint a b
  | "*", [a, b] => M.multint a b
  | "\\div", [a, b] => M.div a b
  | "%", [a, b] => M.mod a b
  | "-.", [a] => M.uminus a
  | "<=", [a, b] => M.leq a b
  | ">=", [a, b] => M.leq b a
  | "<", [a, b] => M.less a b
  | ">", [a, b] => M.less b a
  | "..", [a, b] => M.intvl a b
  | _, _ => M.default

/-- `e'`: `e` in the next state. -/
def prime (e : Exp U) : Exp U := fun m =>
  if m.primed then M.default else e { m with cur := m.nxt, primed := true }

/-- The operators of TLAPS, of their arguments' meanings: those of actions
move to the next state. -/
noncomputable def prim : _root_.String → List (Exp U) → Exp U
  | "'", [a] => M.prime a
  | "UNCHANGED", [a] => fun m => M.eq (M.prime a m) (a m)
  | "[A]_", [a, v] => fun m => M.disj (a m) (M.eq (M.prime v m) (v m))
  | "<<A>>_", [a, v] => fun m => M.conj (a m) (M.not (M.eq (M.prime v m) (v m)))
  | "ENABLED", [a] => fun m => M.ofProp (∃ t, M.holds (a { cur := m.cur, nxt := t }))
  | o, es => fun m => M.op o (es.map (· m))

/-- A name no scope binds: a constant of TLA⁺, else a variable. -/
def free (x : _root_.String) : Exp U := fun m => match x with
  | "Nat" => M.Nat
  | "Int" => M.Int
  | "BOOLEAN" => M.enum [M.TRUE, M.FALSE]
  | "STRING" => M.String
  | _ => m.cur x

/-- `[f EXCEPT ![k1]...[kn] = e]`, `e` of `@`: `[f EXCEPT ![k1] = [@ EXCEPT ![k2]... = e]]`. -/
def update (f : U) : List U → (U → U) → U
  | [], e => e f
  | k :: p, e => M.except f k (update (M.fapply f k) p e)

mutual
noncomputable def den (ρ : Scope U) : Expr → Exp U
  | .bool b => fun _ => if b then M.TRUE else M.FALSE
  | .int n => fun _ => M.ofInt n
  | .str s => fun _ => M.str s
  | .name x => match ρ.lookup x with
    | some (.exp e) => e
    | some (.op _) => fun _ => M.default
    | none => M.free x
  | .op o args => match ρ.lookup o with
    | some (.op f) => f (denArgs ρ args)
    | some (.exp e) => if args.isEmpty then e else fun _ => M.default
    | none => M.prim o (denList ρ args)
  | .bind b x s body =>
    let S := den ρ s
    let B (m : Moment U) (u : U) : U := den ((x, .exp fun _ => u) :: ρ) body m
    let all := s matches .name "$any"
    match b with
    | .all => fun m => if all then M.All (B m) else M.bAll (S m) (B m)
    | .ex => fun m => if all then M.Ex (B m) else M.bEx (S m) (B m)
    | .choose => fun m => if all then M.Choice (B m) else M.bChoose (S m) (B m)
    | .filter => fun m => M.subsetOf (S m) (B m)
    | .map => fun m => M.setOfAll (S m) (B m)
    | .fcn => fun m => M.Fcn (S m) (B m)
    -- `f[x \in S] == e` is `CHOOSE f : f = [x \in S |-> e]`.
    | .recfcn => fun m => M.Choice fun f =>
        M.eq f (M.Fcn (S m) fun u => den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => f) :: ρ) body m)
    | .select => match ρ.lookup "SelectSeq" with
      | some (.op f) => f [.exp S, .op fun es m => B m (((es.headD fun _ => M.default)) m)]
      | _ => fun _ => M.default
  | .lambda .. => fun _ => M.default
  -- `[h1 |-> e1, ...]` is `[y \in {"h1", ...} |-> CASE y = "h1" -> e1 [] ...]`.
  | .record fs => fun m =>
    let ks := fs.map fun (k, _) => M.str k
    M.Fcn (M.enum ks) fun y => M.Case (M.tuple (ks.map (M.eq y))) (M.tuple ((denFields ρ fs).map (· m)))
  | .recordSet fs => fun m =>
    M.EnumFuncSet (M.tuple (fs.map fun (k, _) => M.str k)) (M.tuple ((denFields ρ fs).map (· m)))
  | .except f us => fun m =>
    (denUpdates ρ us).foldl (fun v (p, e) => M.update v (p.map (· m)) (e · m)) (den ρ f m)
  | .letIn x ps d body =>
    if ps.isEmpty then den ((x, .exp (den ρ d)) :: ρ) body
    else den ((x, .op fun as => den (M.bindParams ps as ++ ρ) d) :: ρ) body
  | .case arms none => fun m =>
    let a := denArms ρ arms
    M.Case (M.tuple (a.map (·.1 m))) (M.tuple (a.map (·.2 m)))
  | .case arms (some o) => fun m =>
    let a := denArms ρ arms
    M.CaseOther (M.tuple (a.map (·.1 m))) (M.tuple (a.map (·.2 m))) (den ρ o m)
  termination_by structural e => e

noncomputable def denList (ρ : Scope U) : List Expr → List (Exp U)
  | [] => []
  | e :: es => den ρ e :: denList ρ es
  termination_by structural l => l

/-- Arguments: a `LAMBDA` or an operator's name is an operator. -/
noncomputable def denArgs (ρ : Scope U) : List Expr → List (Arg U)
  | [] => []
  | e :: es =>
    let d := den ρ e
    (match e with
      | .lambda ps body => .op fun as => den (ps.zip (as.map .exp) ++ ρ) body
      | .name g => match ρ.lookup g with
        | some (.op f) => .op fun as => f (as.map .exp)
        | _ => .exp d
      | _ => .exp d) :: denArgs ρ es
  termination_by structural l => l

noncomputable def denFields (ρ : Scope U) : List (_root_.String × Expr) → List (Exp U)
  | [] => []
  | (_, e) :: fs => den ρ e :: denFields ρ fs
  termination_by structural l => l

/-- Each update: its path, and its value of `@`. -/
noncomputable def denUpdates (ρ : Scope U) : List (List Expr × Expr) → List (List (Exp U) × (U → Exp U))
  | [] => []
  | (p, e) :: us => (denList ρ p, fun old => den (("@", .exp fun _ => old) :: ρ) e) :: denUpdates ρ us
  termination_by structural l => l

noncomputable def denArms (ρ : Scope U) : List (Expr × Expr) → List (Exp U × Exp U)
  | [] => []
  | (p, e) :: as => (den ρ p, den ρ e) :: denArms ρ as
  termination_by structural l => l
end

end Model

/-- The standard modules' operators TLAPS does not have, as the modules
define them (Sequences.tla, FiniteSets.tla, TLC.tla, as in the TLA⁺
tools); and `^` of integers, after Specifying Systems' ProtoReals: a
natural power of an integer, and a negative one of `1` or `-1`; `0 ^ 0`
and other negative powers, not integers, left open. -/
def preludeSrc : List (_root_.String × List _root_.String × _root_.String) := [
  ("\\o", ["s", "t"], "[i \\in 1..(Len(s) + Len(t)) |-> IF i \\leq Len(s) THEN s[i] ELSE t[i-Len(s)]]"),
  ("Append", ["s", "e"], "s \\o <<e>>"),
  ("Head", ["s"], "s[1]"),
  ("Tail", ["s"], "CASE s # << >> -> [i \\in 1..(Len(s)-1) |-> s[i+1]]"),
  ("SubSeq", ["s", "m", "n"], "[i \\in 1..(1+n-m) |-> s[i+m-1]]"),
  ("SelectSeq", ["s", "Test"], "LET F[i \\in 0..Len(s)] == IF i = 0 THEN << >> ELSE IF Test(s[i]) THEN Append(F[i-1], s[i]) ELSE F[i-1] IN F[Len(s)]"),
  ("IsFiniteSet", ["S"], "\\E seq \\in Seq(S) : \\A s \\in S : \\E n \\in 1..Len(seq) : seq[n] = s"),
  ("Cardinality", ["S"], "LET CS[T \\in SUBSET S] == IF T = {} THEN 0 ELSE 1 + CS[T \\ {CHOOSE x : x \\in T}] IN CS[S]"),
  ("Print", ["out", "val"], "val"),
  ("PrintT", ["out"], "TRUE"),
  ("Assert", ["val", "out"], "IF val = TRUE THEN TRUE ELSE CHOOSE v : TRUE"),
  ("TLCEval", ["v"], "v"),
  ("Permutations", ["S"], "{f \\in [S -> S] : \\A w \\in S : \\E v \\in S : f[v]=w}"),
  ("^", ["a", "b"], "LET E[n \\in Nat] == IF n = 0 THEN 1 ELSE a * E[n-1] IN IF b \\in Nat /\\ (a # 0 \\/ b # 0) THEN E[b] ELSE IF b \\in Int /\\ (a = 1 \\/ a = -1) THEN E[-b] ELSE CHOOSE c : FALSE")]

/-- `preludeSrc` as ref's parser reads it, written out so that Lean's
kernel reads it too. -/
def prelude : List (_root_.String × List _root_.String × Expr) := [
  ("\\o", ["s", "t"], .bind .fcn "i" (.op ".." [.int 1, .op "+" [.op "Len" [.name "s"], .op "Len" [.name "t"]]])
    (.op "IF" [.op "<=" [.name "i", .op "Len" [.name "s"]], .op "app" [.name "s", .name "i"],
      .op "app" [.name "t", .op "-" [.name "i", .op "Len" [.name "s"]]]])),
  ("Append", ["s", "e"], .op "\\o" [.name "s", .op "<<>>" [.name "e"]]),
  ("Head", ["s"], .op "app" [.name "s", .int 1]),
  ("Tail", ["s"], .case [(.op "#" [.name "s", .op "<<>>" []],
    .bind .fcn "i" (.op ".." [.int 1, .op "-" [.op "Len" [.name "s"], .int 1]])
      (.op "app" [.name "s", .op "+" [.name "i", .int 1]]))] none),
  ("SubSeq", ["s", "m", "n"], .bind .fcn "i" (.op ".." [.int 1, .op "-" [.op "+" [.int 1, .name "n"], .name "m"]])
    (.op "app" [.name "s", .op "-" [.op "+" [.name "i", .name "m"], .int 1]])),
  ("SelectSeq", ["s", "Test"], .letIn "F" []
    (.bind .recfcn "i" (.op ".." [.int 0, .op "Len" [.name "s"]]) (.letIn "F" [] (.name "$self")
      (.op "IF" [.op "=" [.name "i", .int 0], .op "<<>>" [],
        .op "IF" [.op "Test" [.op "app" [.name "s", .name "i"]],
          .op "Append" [.op "app" [.name "F", .op "-" [.name "i", .int 1]], .op "app" [.name "s", .name "i"]],
          .op "app" [.name "F", .op "-" [.name "i", .int 1]]]])))
    (.op "app" [.name "F", .op "Len" [.name "s"]])),
  ("IsFiniteSet", ["S"], .bind .ex "seq" (.op "Seq" [.name "S"]) (.bind .all "s" (.name "S")
    (.bind .ex "n" (.op ".." [.int 1, .op "Len" [.name "seq"]]) (.op "=" [.op "app" [.name "seq", .name "n"], .name "s"])))),
  ("Cardinality", ["S"], .letIn "CS" []
    (.bind .recfcn "T" (.op "SUBSET" [.name "S"]) (.letIn "CS" [] (.name "$self")
      (.op "IF" [.op "=" [.name "T", .op "{}" []], .int 0,
        .op "+" [.int 1, .op "app" [.name "CS",
          .op "\\" [.name "T", .op "{}" [.bind .choose "x" (.name "$any") (.op "\\in" [.name "x", .name "T"])]]]]])))
    (.op "app" [.name "CS", .name "S"])),
  ("Print", ["out", "val"], .name "val"),
  ("PrintT", ["out"], .bool true),
  ("Assert", ["val", "out"], .op "IF" [.op "=" [.name "val", .bool true], .bool true,
    .bind .choose "v" (.name "$any") (.bool true)]),
  ("TLCEval", ["v"], .name "v"),
  ("Permutations", ["S"], .bind .filter "f" (.op "->" [.name "S", .name "S"])
    (.bind .all "w" (.name "S") (.bind .ex "v" (.name "S") (.op "=" [.op "app" [.name "f", .name "v"], .name "w"])))),
  ("^", ["a", "b"], .letIn "E" []
    (.bind .recfcn "n" (.name "Nat") (.letIn "E" [] (.name "$self")
      (.op "IF" [.op "=" [.name "n", .int 0], .int 1, .op "*" [.name "a", .op "app" [.name "E", .op "-" [.name "n", .int 1]]]])))
    (.op "IF" [.op "/\\" [.op "\\in" [.name "b", .name "Nat"], .op "\\/" [.op "#" [.name "a", .int 0], .op "#" [.name "b", .int 0]]],
      .op "app" [.name "E", .name "b"],
      .op "IF" [.op "/\\" [.op "\\in" [.name "b", .name "Int"], .op "\\/" [.op "=" [.name "a", .int 1], .op "=" [.name "a", .op "-." [.int 1]]]],
        .op "app" [.name "E", .op "-." [.name "b"]], .bind .choose "c" (.name "$any") (.bool false)]]))]

#guard preludeSrc.length == prelude.length && (preludeSrc.zip prelude).all fun ((o, ps, src), (o', ps', e)) =>
  o == o' && ps == ps' && (parse src).toOption.map reprStr == some (reprStr e)

namespace Model
variable {U : Type u} (M : Model U)

/-- The operator `x(ps) == d` defines above the scope `ρ`: one that
satisfies the definition, where `d` may apply `x` itself, as `RECURSIVE`
lets it (TLA⁺ 2; TLAPS has no recursive operators). Among several, any
one; where none does, the one `d` gives with `x` as `ρ` has it. A `d`
that does not apply `x` has one, that one. -/
noncomputable def opOf (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr) :
    List (Arg U) → Exp U :=
  open Classical in
  if h : ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: ρ) d then
    Classical.choose h
  else fun as => M.den (M.bindParams ps as ++ ρ) d

/-- Definitions `x(ps) == d` above scope `ρ`, each in the scope of those
before it: an expression if it has no parameters, else an operator. -/
noncomputable def scopeOf (ρ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) : Scope U :=
  defs.foldl (fun ρ (x, ps, d) => (x, if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)) :: ρ) ρ

/-- Each operator `defs` defines above `κ` has one that satisfies its
definition: of a definition that does not apply itself, so it is. -/
def Solvable (κ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) : Prop :=
  ∀ pre x ps d post, defs = pre ++ (x, ps, d) :: post → ps ≠ [] →
    ∃ G : List (Arg U) → Exp U, ∀ as, G as = M.den (M.bindParams ps as ++ (x, .op G) :: M.scopeOf κ pre) d

/-- The prelude's operators, none recursive. -/
noncomputable def preludeScope : Scope U :=
  prelude.foldl (fun ρ (x, ps, d) =>
    (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) []

/-- What `e` means in a module whose definitions are `defs`, in the order
it makes them, its constants' values `κ` (as a model gives them) and the
prelude's operators beneath them. -/
noncomputable def sem (κ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Exp U :=
  M.den (M.scopeOf (κ ++ M.preludeScope) defs) e

end Model
end Ref.Spec
