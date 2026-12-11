/-!
# The expressions of TLA⁺, and their values

An expression is a literal, a name, an operator applied to its arguments,
or one of the forms that bind a name or name fields. Built-in operators are
named as in TLA⁺ (`"\\cup"`, `"Len"`, `"'"`, `"ENABLED"`, `"[]"`), with
`"<<>>"` for a tuple, `"{}"` for an enumerated set, `"app"` for function
application, `"[A]_"` and `"<<A>>_"` for `[A]_v` and `<<A>>_v`, `"WF_"` and
`"SF_"` (subscript first) for fairness.

A value is a Boolean, an integer, a string, a model value, a finite set, a
function with a finite domain (tuples, sequences and records are
functions), or a set or function the reference keeps unevaluated, as `Nat`
or `[x \in Nat |-> x]`.
-/
namespace Ref

inductive Binder where
  | all | ex | choose  -- \A x \in S : P, \E x \in S : P, CHOOSE x \in S : P
  | filter | map       -- {x \in S : P}, {e : x \in S}
  | fcn                -- [x \in S |-> e]
  | recfcn             -- f[x \in S] == e, which may apply f
  | select             -- SelectSeq(S, LAMBDA x : P)
  deriving Repr, BEq, Inhabited

inductive Expr where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | name (x : String)
  | op (o : String) (args : List Expr)
  | bind (b : Binder) (x : String) (s body : Expr)
  | lambda (params : List String) (body : Expr)
  | record (fields : List (String × Expr))     -- [a |-> e, ...]
  | recordSet (fields : List (String × Expr))  -- [a : S, ...]
  | except (f : Expr) (updates : List (List Expr × Expr))  -- !.a is !["a"]
  | letIn (x : String) (params : List String) (d body : Expr)  -- LET x(params) == d IN body
  | case (arms : List (Expr × Expr)) (other : Option Expr)
  deriving Repr, Inhabited

mutual
/-- Whether two expressions are written alike. -/
def Expr.same : Expr → Expr → Bool
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .name a, .name b => a == b
  | .op o as, .op p bs => o == p && Expr.sameList as bs
  | .bind b x s e, .bind c y t f => b == c && x == y && s.same t && e.same f
  | .lambda ps e, .lambda qs f => ps == qs && e.same f
  | .record as, .record bs => Expr.sameFields as bs
  | .recordSet as, .recordSet bs => Expr.sameFields as bs
  | .except e as, .except f bs => e.same f && Expr.sameUpdates as bs
  | .letIn x ps d e, .letIn y qs g f => x == y && ps == qs && d.same g && e.same f
  | .case as (some e), .case bs (some f) => Expr.sameArms as bs && e.same f
  | .case as none, .case bs none => Expr.sameArms as bs
  | _, _ => false
  termination_by structural a _ => a
def Expr.sameList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.same b && Expr.sameList as bs
  | _, _ => false
  termination_by structural a _ => a
def Expr.sameFields : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (x, a) :: as, (y, b) :: bs => x == y && a.same b && Expr.sameFields as bs
  | _, _ => false
  termination_by structural a _ => a
def Expr.sameUpdates : List (List Expr × Expr) → List (List Expr × Expr) → Bool
  | [], [] => true
  | (p, a) :: as, (q, b) :: bs => Expr.sameList p q && a.same b && Expr.sameUpdates as bs
  | _, _ => false
  termination_by structural a _ => a
def Expr.sameArms : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (p, a) :: as, (q, b) :: bs => p.same q && a.same b && Expr.sameArms as bs
  | _, _ => false
  termination_by structural a _ => a
end

mutual
theorem Expr.same_refl : ∀ e : Expr, e.same e = true
  | .bool _ | .int _ | .str _ | .name _ => by simp [Expr.same]
  | .op _ as => by simp [Expr.same, Expr.sameList_refl as]
  | .bind b _ s e => by cases b <;> simp [Expr.same, Expr.same_refl s, Expr.same_refl e] <;> rfl
  | .lambda _ e => by simp [Expr.same, Expr.same_refl e]
  | .record as | .recordSet as => by simp [Expr.same, Expr.sameFields_refl as]
  | .except e as => by simp [Expr.same, Expr.same_refl e, Expr.sameUpdates_refl as]
  | .letIn _ _ d e => by simp [Expr.same, Expr.same_refl d, Expr.same_refl e]
  | .case as (some e) => by simp [Expr.same, Expr.sameArms_refl as, Expr.same_refl e]
  | .case as none => by simp [Expr.same, Expr.sameArms_refl as]
theorem Expr.sameList_refl : ∀ l : List Expr, Expr.sameList l l = true
  | [] => rfl
  | a :: l => by simp [Expr.sameList, Expr.same_refl a, Expr.sameList_refl l]
theorem Expr.sameFields_refl : ∀ l : List (String × Expr), Expr.sameFields l l = true
  | [] => rfl
  | (_, a) :: l => by simp [Expr.sameFields, Expr.same_refl a, Expr.sameFields_refl l]
theorem Expr.sameUpdates_refl : ∀ l : List (List Expr × Expr), Expr.sameUpdates l l = true
  | [] => rfl
  | (p, a) :: l => by simp [Expr.sameUpdates, Expr.sameList_refl p, Expr.same_refl a, Expr.sameUpdates_refl l]
theorem Expr.sameArms_refl : ∀ l : List (Expr × Expr), Expr.sameArms l l = true
  | [] => rfl
  | (p, a) :: l => by simp [Expr.sameArms, Expr.same_refl p, Expr.same_refl a, Expr.sameArms_refl l]
end

mutual
inductive Val where
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | model (name : String)           -- a model value of the configuration
  | set (elems : List Val)          -- finite, without duplicates
  | fcn (graph : List (Val × Val))  -- finite domain, without duplicate keys
  | lazy (s : Lazy)
inductive Lazy where
  | nat | int | string
  | filter (s : Val) (x : String) (p : Expr) (ρ : List (String × Def)) (σ : St)
  | cup (a b : Val)
  | diff (a b : Val)
  | union (sets : List Val)
  | product (factors : List Val)
  | funSet (dom cod : Val)
  | recordSet (fields : List (String × Val))
  | seq (s : Val)
  | subset (s : Val)
  | fcn (dom : Val) (x : String) (e : Expr) (ρ : List (String × Def)) (σ : St)
/-- What a name stands for: a value, an expression evaluated where it is
used (a definition, or an operator's argument: TLA⁺ substitutes them), or
an operator with parameters. -/
inductive Def where
  | val (v : Val)
  | expr (e : Expr) (ρ : List (String × Def))
  | op (params : List String) (body : Expr) (ρ : List (String × Def))
/-- The states an expression is evaluated in: the variables' values now,
and in the next state for an action, and whether it is under a prime. A
value that keeps an expression to evaluate later keeps its states too. -/
inductive St where
  | mk (cur : List (String × Val)) (nxt : Option (List (String × Val))) (primed : Bool)
end

instance : Inhabited Val := ⟨.bool false⟩

abbrev Env := List (String × Def)
abbrev State := List (String × Val)

def St.empty : St := .mk [] Option.none false
def St.cur : St → State | .mk c _ _ => c
def St.nxt : St → Option State | .mk _ n _ => n
def St.primed : St → Bool | .mk _ _ p => p

/-- Why an expression has no value here. `undef`: TLA⁺ does not say what
the value is (as `<<>>[1]`), so any value is right. `unknown`: TLA⁺ says,
but this reference cannot compute it (as `\A x \in Nat : x >= 0`). -/
inductive Err where
  | undef (why : String)
  | unknown (why : String)
  /-- `undef`, of a value TLA⁺ says is a Boolean (as `1 = "a"` is): which
  Boolean it leaves open. -/
  | undefBool (why : String)
  deriving Repr

abbrev M := Except Err

/-- The names `e` uses as operators or values, those it binds left out. -/
partial def Expr.uses : Expr → List String
  | .name x => [x]
  | .op o args => o :: args.flatMap Expr.uses
  | .bind _ x S body => S.uses ++ (body.uses.filter (· != x))
  | .lambda ps body => body.uses.filter (!ps.contains ·)
  | .record fs | .recordSet fs => fs.flatMap (·.2.uses)
  | .except f us => f.uses ++ us.flatMap fun (ks, v) => ks.flatMap Expr.uses ++ v.uses
  | .letIn x ps d body => (d.uses.filter (!ps.contains ·)) ++ (body.uses.filter (· != x))
  | .case arms other => arms.flatMap (fun (p, a) => p.uses ++ a.uses) ++ (other.map Expr.uses).getD []
  | _ => []

def undef {α} (why : String) : M α := throw (.undef why)
def unknown {α} (why : String) : M α := throw (.unknown why)

/-- `e` with each free name `x` that `f` renames written as `f x` says,
alone (`none`) or applied to arguments. -/
partial def Expr.rename (f : String → Option (Option (List Expr) → Expr)) (bound : List String := []) :
    Expr → Expr
  | .name x => match if bound.contains x then none else f x with
    | some g => g none
    | none => .name x
  | .op o args =>
    let args := args.map (·.rename f bound)
    match if bound.contains o then none else f o with
    | some g => g (some args)
    | none => .op o args
  | .bind b x s body => .bind b x (s.rename f bound) (body.rename f (x :: bound))
  | .lambda ps body => .lambda ps (body.rename f (ps ++ bound))
  | .record fs => .record (fs.map fun (k, e) => (k, e.rename f bound))
  | .recordSet fs => .recordSet (fs.map fun (k, e) => (k, e.rename f bound))
  | .except g us => .except (g.rename f bound) (us.map fun (p, e) => (p.map (·.rename f bound), e.rename f bound))
  | .letIn x ps d body => .letIn x ps (d.rename f (ps ++ bound)) (body.rename f (x :: bound))
  | .case arms o => .case (arms.map fun (p, e) => (p.rename f bound, e.rename f bound)) (o.map (·.rename f bound))
  | e => e

/-- The actions of each `ENABLED A`, `WF_v(A)` and `SF_v(A)` of `e`. -/
partial def Expr.enabledActs (e : Expr) : List Expr :=
  match e with
  | .op "ENABLED" [a] => [a]
  | .op "WF_" [v, a] | .op "SF_" [v, a] => [a, v]
  | .op _ args => args.flatMap Expr.enabledActs
  | .bind _ _ S body => S.enabledActs ++ body.enabledActs
  | .lambda _ body => body.enabledActs
  | .record fs | .recordSet fs => fs.flatMap (·.2.enabledActs)
  | .except f us => f.enabledActs ++ us.flatMap fun (ks, v) => ks.flatMap Expr.enabledActs ++ v.enabledActs
  | .letIn _ _ d body => d.enabledActs ++ body.enabledActs
  | .case arms other => arms.flatMap (fun (p, a) => p.enabledActs ++ a.enabledActs) ++ (other.map Expr.enabledActs).getD []
  | _ => []

/-- Whether `e` is an instance's marked action (`markEnabled`). -/
def Expr.marked : Expr → Bool
  | .op "$in" _ | .op "<<A>>_" [.op "$in" _, _] => true
  | _ => false

/-- `e` with an instance's mark (`markEnabled`) taken off: the action. -/
def Expr.unmark : Expr → Expr
  | .op "$in" (a :: _) => a
  | e => e

/-- `e`'s twin, where an instance's `ENABLED` reads it (`markEnabled`):
each name of `xs`, which stands for a variable of the instance's module,
and of `ds`, its definitions, written with `^`. -/
def Expr.twin (xs ds : List String) (e : Expr) : Expr :=
  e.rename fun x => if xs.contains x || ds.contains x then some fun
    | some args => .op (x ++ "^") args
    | none => .name (x ++ "^")
  else none

/-- `e`, a definition of an instance, with each `ENABLED A`, `WF_v(A)` and
`SF_v(A)` marked `$in(A, <<<<x^, x>>, ...>>, T)`, `T` the twin of `A` (of
`<<A>>_v`). `xs` are the names the instance gives its module's variables
and `ds` its definitions. As Specifying Systems has `I!(ENABLED A)`
(§17.8), the variables `A` names, through the definitions it uses, are
`ENABLED`'s own: in `T` each `x` is `x^`, which `ENABLED` takes as a
variable valued `x` (`enabledAt`); an expression passed in as an argument
is not `A`'s and keeps `x`. One an inner instance marked keeps its marks. -/
def Expr.markEnabled (xs ds : List String) (e : Expr) : Expr :=
  let tup := Expr.op "<<>>" (xs.map fun x => .op "<<>>" [.name (x ++ "^"), .name x])
  let mark (a t : Expr) : Expr := match a with
    | .op "$in" _ => a
    | a => .op "$in" [a, tup, t.twin xs ds]
  if xs.isEmpty then e else e.rename fun
    | "ENABLED" => some fun | some [a] => .op "ENABLED" [mark a a] | args => .op "ENABLED" (args.getD [])
    | "WF_" => some fun | some [v, a] => .op "WF_" [v, mark a (.op "<<A>>_" [a, v])] | args => .op "WF_" (args.getD [])
    | "SF_" => some fun | some [v, a] => .op "SF_" [v, mark a (.op "<<A>>_" [a, v])] | args => .op "SF_" (args.getD [])
    | _ => none

end Ref
