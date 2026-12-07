import Ref.Sem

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
namespace Ref

/-- An action's state, or the initial state: the variables given so far. -/
structure Gen where
  c : Ctx
  /-- The current state, for an action; `none` for an initial predicate. -/
  cur : Option State

namespace Gen
variable (g : Gen)

/-- `e` evaluated where the variables given so far are `t`. -/
def eval (t : State) (ρ : Env) (e : Expr) : M Val :=
  match g.cur with
  | some s => g.c.ev (.mk s (some t) false) ρ e
  -- the initial state as a next state, which `sem` knows may be unfinished
  | none => g.c.ev (.mk [] (some t) true) ρ e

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
      | .op "'" _ => target n ρ' d
      | _ => if g.cur.isNone then g.var n ρ e else none
    | _ => if g.cur.isNone then g.var n ρ e else none
  | _ + 1, _, _ => none

/-- The states extending `t` that `e` allows, `fuel` bounding the
definitions expanded. -/
def states : (fuel : Nat) → State → Env → Expr → M (List State)
  | 0, _, _, _ => unknown "definitions nested too deep to enumerate"
  | fuel + 1, t, ρ, e =>
  let go := states fuel
  let guard : M (List State) := do pure (if (← g.cond t ρ e) == some false then [] else [t])
  match e with
  -- a definition first, as `sem` (`Ctx.op`): a module may name one as a built-in
  | .op f args => match g.c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length == args.length then go t (ps.zip (args.map (g.c.arg ρ)) ++ ρ') body else guard
    | some _ => guard
    | none => match f, args with
      | "/\\", [a, b] => do (← go t ρ a).flatMapM (go · ρ b)
      | "\\/", [a, b] => do pure ((← go t ρ a) ++ (← go t ρ b))
      | "[A]_", [a, v] => do pure ((← go t ρ a) ++ (← go t ρ (.op "UNCHANGED" [v])))
      | "<<A>>_", [a, _] => go t ρ a
      | "IF", [p, a, b] => do match ← g.cond t ρ p with
        | some true => go t ρ a
        | some false => go t ρ b
        | none => pure ((← go t ρ a) ++ (← go t ρ b))
      | "=", [l, r] => match g.target fuel ρ l with
        | some x => if (t.lookup x).isSome then guard else do
          let v ← g.eval t ρ r
          if v.ground then pure [g.put t x v] else unknown s!"{x} given a value kept unevaluated"
        | none => guard
      | "\\subseteq", [l, S] => if (g.target fuel ρ l).isSome then go t ρ (.op "\\in" [l, .op "SUBSET" [S]]) else guard
      | "\\in", [l, S] => match g.target fuel ρ l with
        | some x => if (t.lookup x).isSome then guard else do
          let vs ← asSet (← g.eval t ρ S)
          if vs.all Val.ground then pure (vs.map (g.put t x)) else unknown s!"{x} given a value kept unevaluated"
        | none => guard
      | "UNCHANGED", [v] => match v with
        | .op "<<>>" vs => go t ρ (vs.foldr (fun v e => .op "/\\" [.op "UNCHANGED" [v], e]) (.bool true))
        | .name x => match g.c.lookup ρ x with
          | none => if g.cur.isSome && g.c.w.vars.contains x then go t ρ (.op "=" [.op "'" [.name x], .name x]) else guard
          | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' (.op "UNCHANGED" [d])
          | _ => guard
        | _ => guard
      | _, _ => guard
  | .bind .ex x S body => do
    (← asSet (← g.eval t ρ S)).flatMapM fun v => go t ((x, .val v) :: ρ) body
  -- the arms whose guard may hold, and OTHER unless one surely does
  | .case arms other => do
    let guards ← arms.mapM fun (p, _) => g.cond t ρ p
    let taken := (arms.zip guards).filterMap fun ((_, a), b) => if b == some false then none else some a
    let rest ← (if guards.contains (some true) then pure [] else match other with
      | some o => go t ρ o
      | none => guard : M (List State))
    pure ((← taken.flatMapM (go t ρ ·)) ++ rest)
  | .letIn x ps d body => go t ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .name x => match g.c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' d
    | _ => guard
  | _ => guard

end Gen

/-- The states `e` allows: the next states from `s`, or with no `s` the
initial states, each giving every variable a value. With `any`, a
variable `e` leaves alone, which no condition read, takes its value in
`s`, as any value would do: for `ENABLED`. -/
def genStates (c : Ctx) (s : Option State) (ρ : Env) (e : Expr) (any := false) : M (List State) := do
  let ts ← (Gen.mk c s).states 1000 [] ρ e
  ts.mapM fun t => c.w.vars.mapM fun x => match t.lookup x, s.bind (·.lookup x) with
    | some v, _ => pure (x, v)
    | none, some v => if any then pure (x, v) else unknown s!"a state that leaves {x} with no value"
    | none, none => unknown s!"a state that leaves {x} with no value"

end Ref
