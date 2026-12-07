import Ref.Sem

/-!
# The states an action allows, enumerated

`genStates` lists the states a predicate allows, as TLC enumerates them: the
initial states of an initial predicate, or the next states of an action
from a state. It goes through `/\` in order, `\/`, `\E x \in S`, `IF`,
`CASE`, `LET`, definitions and `[A]_v`, and gives a variable its value at
`x = e` or `x \in S` (primed, for an action) where nothing has given it
one yet. Anything else is a condition `sem` evaluates. Where a condition
needs a variable not yet given, or a variable is left with no value, the
answer is `unknown`, never a shorter list: so every state the predicate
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
  | none => g.c.ev (.mk t none false) ρ e

/-- `e` as a condition: where a variable is not given yet and it has no
answer, `unknown`. -/
def cond (t : State) (ρ : Env) (e : Expr) : M Bool :=
  match g.eval t ρ e >>= asBool with
  | .ok b => pure b
  | .error err => if t.length < g.c.w.vars.length then
      let why := match err with | .undef w | .unknown w => w
      unknown s!"a condition on a variable not given a value yet ({why})" else throw err

/-- The variable `e` names, through the parameters and definitions
that stand for it. -/
partial def var (ρ : Env) : Expr → Option String
  | .name x => match g.c.lookup ρ x with
    | none => if g.c.w.vars.contains x then some x else none
    | some (.expr d ρ') | some (.op [] d ρ') => var ρ' d
    | _ => none
  | .op f args => match g.c.lookup ρ f with
    | some (.op ps d ρ') => if ps.length == args.length then var (ps.zip (args.map (g.c.arg ρ)) ++ ρ') d else none
    | _ => none
  | _ => none

/-- The variable `x = e` or `x \in S` gives a value: `x'` for an action,
`x` for an initial predicate, through the parameters and definitions
that stand for `x` or `x'`. -/
partial def target (ρ : Env) : Expr → Option String
  | .op "'" [e] => if g.cur.isSome then g.var ρ e else none
  | .letIn x ps d body => target ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | e@(.name x) => match g.c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => match d with
      | .op "'" _ => target ρ' d
      | _ => if g.cur.isNone then g.var ρ e else none
    | _ => if g.cur.isNone then g.var ρ e else none
  | _ => none

/-- The states extending `t` that `e` allows, `fuel` bounding the
definitions expanded. -/
partial def states (fuel : Nat) (t : State) (ρ : Env) (e : Expr) : M (List State) := do
  if fuel == 0 then return ← unknown "definitions nested too deep to enumerate"
  let go := states (fuel - 1)
  let guard : M (List State) := do pure (if ← g.cond t ρ e then [t] else [])
  match e with
  | .op "/\\" [a, b] => do (← go t ρ a).flatMapM (go · ρ b)
  | .op "\\/" [a, b] => do pure ((← go t ρ a) ++ (← go t ρ b))
  | .op "[A]_" [a, v] => do pure ((← go t ρ a) ++ (← go t ρ (.op "UNCHANGED" [v])))
  | .op "<<A>>_" [a, _] => go t ρ a
  | .op "IF" [p, a, b] => do if ← g.cond t ρ p then go t ρ a else go t ρ b
  | .op "=" [l, r] => match g.target ρ l with
    | some x => if (t.lookup x).isSome then guard else do pure [t ++ [(x, Val.canon (← g.eval t ρ r))]]
    | none => guard
  | .op "\\subseteq" [l, S] => if (g.target ρ l).isSome then go t ρ (.op "\\in" [l, .op "SUBSET" [S]]) else guard
  | .op "\\in" [l, S] => match g.target ρ l with
    | some x => if (t.lookup x).isSome then guard else do
      pure ((← asSet (← g.eval t ρ S)).map fun v => t ++ [(x, v)])
    | none => guard
  | .op "UNCHANGED" [v] => match v with
    | .op "<<>>" vs => go t ρ (vs.foldr (fun v e => .op "/\\" [.op "UNCHANGED" [v], e]) (.bool true))
    | .name x => match g.c.lookup ρ x with
      | none => if g.cur.isSome && g.c.w.vars.contains x then go t ρ (.op "=" [.op "'" [.name x], .name x]) else guard
      | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' (.op "UNCHANGED" [d])
      | _ => guard
    | _ => guard
  | .bind .ex x S body => do
    (← asSet (← g.eval t ρ S)).flatMapM fun v => go t ((x, .val v) :: ρ) body
  -- the arms whose guard holds, else OTHER: the states any may allow
  | .case arms other => do
    let taken ← arms.filterM fun (p, _) => g.cond t ρ p
    match taken, other with
    | [], some o => go t ρ o
    | [], none => guard
    | _, _ => taken.flatMapM fun (_, a) => go t ρ a
  | .letIn x ps d body => go t ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .name x => match g.c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' d
    | _ => guard
  | .op f args => match g.c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length == args.length then go t (ps.zip (args.map (g.c.arg ρ)) ++ ρ') body else guard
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
