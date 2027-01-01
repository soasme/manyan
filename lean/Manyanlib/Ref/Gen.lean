import Manyanlib.Ref.Sem

/-!
# The states an action allows, enumerated

`genStates` lists the states a predicate allows, as TLC enumerates them: the
initial states of an initial predicate, or the next states of an action
from a state. It goes through `/\` in order, `\/`, `\E x \in S`, `IF`,
`CASE`, `LET`, definitions and `[A]_v`, and gives a variable its value at
`x = e` or `x \in S` (primed, for an action) where nothing has given it
one yet. Anything else is a condition `sem` evaluates. A condition it
cannot decide yet, as one on a variable not given yet, keeps every state
it might; a value it cannot compute yet, or a variable left with no
value, is `unknown`, never a shorter list: so every state the predicate
allows is listed. Each state listed is checked against the predicate by
`sem` after, so only those it allows are kept.
-/
namespace Manyanlib.Ref

/-- The sublists of `l`, each the elements of a subset of a set `l`. -/
def sublists (l : List Val) : List (List Val) := l.foldr (fun v acc => acc ++ acc.map (v :: ·)) [[]]

/-- An action's state, or the initial state: the variables given so far. -/
structure Gen where
  c : Ctx
  /-- The current state, for an action; `none` for an initial predicate. -/
  cur : Option State

/-- A state `Gen` enumerates, each variable given its value: as in `s`
with `any`, where `t` leaves it open. -/
def fillState (c : Ctx) (s : Option State) (any : Bool) (t : State) : M State :=
  c.w.vars.mapM fun x => match t.lookup x, s.bind (·.lookup x) with
    | some v, _ => pure (x, v)
    | none, some v => if any then pure (x, v) else unknown s!"a state that leaves {x} with no value"
    | none, none => unknown s!"a state that leaves {x} with no value"

/-- `genStates`, from the states `Gen` enumerates. -/
def fillStates (c : Ctx) (s : Option State) (any : Bool) (ts : List State) : M (List State) :=
  ts.mapM (fillState c s any)

namespace Gen
variable (g : Gen)

/-- `e` evaluated where the variables given so far are `t`. -/
def eval (t : State) (ρ : Env) (e : Expr) : M Val :=
  -- the initial state as a next state from none, which `sem` knows may be unfinished
  g.c.ev (.mk (g.cur.getD []) (some t) g.cur.isNone) ρ e

/-- `e` as a condition: `none` where it cannot be decided yet, as where
it needs a variable not given yet (`Sem.var`). The states it would keep
are all kept then, and `sem` checks each. -/
def cond (t : State) (ρ : Env) (e : Expr) : M (Option Bool) :=
  match g.eval t ρ e >>= asBool with
  | .ok b => pure (some b)
  | .error (.unknown _) => pure none
  | .error err => throw err

/-- `t` with `x` given `v`, in the order of the variables, as each
state `sem` checks has them. -/
def put (t : State) (x : String) (v : Val) : State :=
  g.c.w.vars.filterMap fun y => if y == x then some (y, v) else (t.lookup y).map (y, ·)

/-- The variable `e` names, through the parameters and definitions
that stand for it, `fuel` bounding the definitions expanded. -/
def var : (fuel : Nat) → Env → Expr → Option String
  | 0, _, _ => none
  | n + 1, ρ, .name x => match g.c.lookup ρ x with
    | none => if g.c.w.vars.contains x then some x else none
    | some (.expr d ρ') | some (.op [] d ρ') => var n ρ' d
    | _ => none
  | n + 1, ρ, .op f args => match g.c.lookup ρ f with
    | some (.op ps d ρ') => if ps.length == args.length then var n (ps.zip (args.map (g.c.arg ρ)) ++ ρ') d else none
    | _ => none
  | _ + 1, _, _ => none

/-- The variable `x = e` or `x \in S` gives a value: `x'` for an action,
`x` for an initial predicate, through the parameters and definitions
that stand for `x` or `x'`. -/
def target : (fuel : Nat) → Env → Expr → Option String
  | 0, _, _ => none
  | n + 1, ρ, .op "'" [e] => if g.cur.isSome && (g.c.lookup ρ "'").isNone then g.var n ρ e else none
  | n + 1, ρ, .letIn x ps d body => target n ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | n + 1, ρ, e@(.name x) => match g.c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => match d with
      | .op "'" _ | .name _ | .letIn .. => target n ρ' d   -- `x'`, through the names standing for it
      | _ => if g.cur.isNone then g.var n ρ e else none
    | _ => if g.cur.isNone then g.var n ρ e else none
  | n + 1, ρ, e@(.op _ _) => if g.cur.isNone then g.var n ρ e else none   -- I!x(p), x substituted
  | _ + 1, _, _ => none

/-- The variables `UNCHANGED v` keeps: `v` a variable, a definition
of one, or a tuple of those. -/
def leaves : (fuel : Nat) → Env → Expr → Option (List String)
  | 0, _, _ => none
  | n + 1, ρ, .name x => match g.c.lookup ρ x with
    | none => if g.c.w.vars.contains x then some [x] else none
    | some (.expr d ρ') | some (.op [] d ρ') => leaves n ρ' d
    | _ => none
  | n + 1, ρ, .op "<<>>" vs =>
    if (g.c.lookup ρ "<<>>").isNone then List.flatten <$> vs.mapM (leaves n ρ) else none
  | n + 1, ρ, .op f args => match g.c.lookup ρ f with   -- I!vars(p)
    | some (.op ps d ρ') => if ps.length == args.length then leaves n (ps.zip (args.map (g.c.arg ρ)) ++ ρ') d else none
    | _ => none
  | _ + 1, _, _ => none

/-- `t` with each variable in `xs` it does not give the value it has in
the current state. -/
def keep (s t : State) (xs : List String) : Option State :=
  xs.foldlM (fun t x => if (t.lookup x).isSome then some t else
    (s.lookup x).bind fun u => if u.canon.ground then some (g.put t x u.canon) else none) t

/-- The states extending `t` that `A \cdot B` allows from `s`: those `B` allows from each state `A` allows
from `s`, which gives every variable a value; `states` is `go`, from the state it is given. -/
def cdotStates (go : Option State → State → Env → Expr → M (List State)) (s t : State) (ρ : Env) (a b : Expr) :
    M (List State) := do
  (← fillStates g.c (some s) false (← go (some s) [] ρ a)).flatMapM fun m => go (some m) t ρ b

/-- The states extending `t` that `e` allows, `fuel` bounding the
definitions expanded. -/
def states : Gen → (fuel : Nat) → State → Env → Expr → M (List State)
  | _, 0, _, _, _ => unknown "definitions nested too deep to enumerate"
  | g, fuel + 1, t, ρ, e =>
  let go := states g fuel
  let keeps (t : State) : M (List State) := do pure (if (← g.cond t ρ e) == some false then [] else [t])
  -- a function, so a branch that needs no condition does not evaluate one
  let guard (_ : Unit) := keeps t
  -- what `UNCHANGED v` keeps, then `e` checked at that state
  let unchanged (v : Expr) : M (List State) := match g.cur, g.leaves fuel ρ v with
    | some s, some xs => keeps ((g.keep s t xs).getD t)
    | _, _ => guard ()
  match e with
  -- a definition first, as `sem` (`Ctx.op`): a module may name one as a built-in
  | .op f args => match g.c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length == args.length then go t (ps.zip (args.map (g.c.arg ρ)) ++ ρ') body else guard ()
    | some _ => guard ()
    | none => match f, args with
      | "/\\", [a, b] => do (← go t ρ a).flatMapM (go · ρ b)
      | "\\/", [a, b] => do pure ((← go t ρ a) ++ (← go t ρ b))
      | "[A]_", [a, v] => do pure ((← go t ρ a) ++ (← unchanged v))
      | "<<A>>_", [a, _] => go t ρ a
      | "IF", [p, a, b] => do match ← g.cond t ρ p with
        | some true => go t ρ a
        | some false => go t ρ b
        | none => pure ((← go t ρ a) ++ (← go t ρ b))
      | "=", [l, r] => match g.target fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let v ← g.eval t ρ r
          if v.ground then pure [g.put t x v] else unknown s!"{x} given a value kept unevaluated"
        | none => guard ()
      | "\\subseteq", [l, S] => match g.target fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let SV ← g.eval t ρ S
          match SV with
          | .set vs =>
            if (Val.set vs).ground && vs.length ≤ 16 then pure ((sublists vs).map fun m => g.put t x (Val.set m).canon)
            else unknown s!"{x} given a subset of a set kept unevaluated or too large"
          | _ => unknown s!"{x} given a subset of a value kept unevaluated"
        | none => guard ()
      | "\\in", [l, S] => match g.target fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let vs ← asSet (← g.eval t ρ S)
          if vs.all Val.ground then pure (vs.map (g.put t x)) else unknown s!"{x} given a value kept unevaluated"
        | none => guard ()
      | "UNCHANGED", [v] => unchanged v
      | "\\cdot", [a, b] => match g.cur with
        | some s => g.cdotStates (fun cur => states (Gen.mk g.c cur) fuel) s t ρ a b
        | none => guard ()
      | _, _ => guard ()
  | .bind .ex x S body => do
    (← asSet (← g.eval t ρ S)).flatMapM fun v => go t ((x, .val v) :: ρ) body
  -- the arms whose guard may hold, and OTHER unless one surely does
  | .case arms other => do
    let guards ← arms.mapM fun (p, _) => g.cond t ρ p
    let taken := (arms.zip guards).filterMap fun ((_, a), b) => if b == some false then none else some a
    let rest ← (if guards.contains (some true) then pure [] else match other with
      | some o => go t ρ o
      | none => guard () : M (List State))
    pure ((← taken.flatMapM (go t ρ ·)) ++ rest)
  | .letIn x ps d body => go t ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .name x => match g.c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' d
    | _ => guard ()
  | _ => guard ()

end Gen

/-- The states `e` allows: the next states from `s`, or with no `s` the
initial states, each giving every variable a value. With `any`, a
variable `e` leaves alone, which no condition read, takes its value in
`s`, as any value would do: for `ENABLED`. -/
def genStates (c : Ctx) (s : Option State) (ρ : Env) (e : Expr) (any := false) : M (List State) := do
  fillStates c s any (← (Gen.mk c s).states 1000 [] ρ e)

end Manyanlib.Ref
