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
namespace Manyanlib.Ref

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

theorem sizeOf_mem_fst {α β} [SizeOf α] [SizeOf β] {l : List (α × β)} {p : α × β} (h : p ∈ l) :
    sizeOf p.1 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; obtain ⟨_, _⟩ := p; simp at this ⊢; omega

theorem sizeOf_mem_snd {α β} [SizeOf α] [SizeOf β] {l : List (α × β)} {p : α × β} (h : p ∈ l) :
    sizeOf p.2 < sizeOf l := by
  have := List.sizeOf_lt_of_mem h; obtain ⟨_, _⟩ := p; simp at this ⊢; omega

theorem sizeOf_of_some {α} [SizeOf α] {o : Option α} {a : α} (h : o = some a) : sizeOf a < sizeOf o := by
  subst h; simp

/-- Recursion into an expression's parts: each is smaller. -/
macro "expr_dec" : tactic => `(tactic| all_goals (
  (try simp_wf)
  (try have := List.sizeOf_lt_of_mem ‹(_ : Expr) ∈ (_ : List Expr)›)
  (try have := sizeOf_mem_snd ‹(_ : String × Expr) ∈ _›)
  (try have := sizeOf_mem_fst ‹(_ : List Expr × Expr) ∈ _›)
  (try have := sizeOf_mem_snd ‹(_ : List Expr × Expr) ∈ _›)
  (try have := sizeOf_mem_fst ‹(_ : Expr × Expr) ∈ _›)
  (try have := sizeOf_mem_snd ‹(_ : Expr × Expr) ∈ _›)
  (try have := sizeOf_of_some ‹(_ : Option Expr) = some _›)
  (try simp only [Expr.op.sizeOf_spec, Expr.bind.sizeOf_spec, Expr.lambda.sizeOf_spec, Expr.record.sizeOf_spec,
    Expr.recordSet.sizeOf_spec, Expr.except.sizeOf_spec, Expr.letIn.sizeOf_spec, Expr.case.sizeOf_spec] at *)
  omega))

/-- The names `e` uses as operators or values, those it binds left out. -/
def Expr.uses : Expr → List String
  | .name x => [x]
  | .op o args => o :: args.flatMap fun a => a.uses
  | .bind _ x S body => S.uses ++ (body.uses.filter (· != x))
  | .lambda ps body => body.uses.filter (!ps.contains ·)
  | .record fs | .recordSet fs => fs.flatMap (·.2.uses)
  | .except f us => f.uses ++ us.flatMap fun u => u.1.flatMap (fun k => k.uses) ++ u.2.uses
  | .letIn x ps d body => (d.uses.filter (!ps.contains ·)) ++ (body.uses.filter (· != x))
  | .case arms other => arms.flatMap (fun pa => pa.1.uses ++ pa.2.uses) ++ (other.attach.map fun ⟨o, _⟩ => o.uses).getD []
  | _ => []
termination_by e => sizeOf e
decreasing_by expr_dec

def undef {α} (why : String) : M α := throw (.undef why)
def unknown {α} (why : String) : M α := throw (.unknown why)

/-- `e` with each free name `x` that `f` renames written as `f x` says,
alone (`none`) or applied to arguments. -/
def Expr.rename (f : String → Option (Option (List Expr) → Expr)) (bound : List String := []) :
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
  | .record fs => .record (fs.map fun ke => (ke.1, ke.2.rename f bound))
  | .recordSet fs => .recordSet (fs.map fun ke => (ke.1, ke.2.rename f bound))
  | .except g us => .except (g.rename f bound) (us.map fun u => (u.1.map (·.rename f bound), u.2.rename f bound))
  | .letIn x ps d body => .letIn x ps (d.rename f (ps ++ bound)) (body.rename f (x :: bound))
  | .case arms o => .case (arms.map fun pe => (pe.1.rename f bound, pe.2.rename f bound))
      (o.attach.map fun ⟨e, _⟩ => e.rename f bound)
  | e => e
termination_by e => sizeOf e
decreasing_by expr_dec

/-- The actions of each `ENABLED A`, `WF_v(A)` and `SF_v(A)` of `e`. -/
def Expr.enabledActs (e : Expr) : List Expr :=
  match e with
  | .op "ENABLED" [a] => [a]
  | .op "WF_" [v, a] | .op "SF_" [v, a] => [a, v]
  | .op _ args => args.flatMap fun a => a.enabledActs
  | .bind _ _ S body => S.enabledActs ++ body.enabledActs
  | .lambda _ body => body.enabledActs
  | .record fs | .recordSet fs => fs.flatMap (·.2.enabledActs)
  | .except f us => f.enabledActs ++ us.flatMap fun u => u.1.flatMap (fun k => k.enabledActs) ++ u.2.enabledActs
  | .letIn _ _ d body => d.enabledActs ++ body.enabledActs
  | .case arms other => arms.flatMap (fun pa => pa.1.enabledActs ++ pa.2.enabledActs) ++
      (other.attach.map fun ⟨o, _⟩ => o.enabledActs).getD []
  | _ => []
termination_by sizeOf e
decreasing_by expr_dec

/-- Whether `e` is an instance's marked action (`markEnabled`). -/
def Expr.marked : Expr → Bool
  | .op "$in" _ | .op "<<A>>_" [.op "$in" _, _] => true
  | _ => false

/-- `e` with an instance's mark (`markEnabled`) taken off: the action. -/
def Expr.unmark : Expr → Expr
  | .op "$in" (a :: _) => a
  | e => e

/-- Where an instance marks `ENABLED A` (`markEnabled`), the variables it
takes as its own, each with the name whose value it has in the current
state, and what it reads: `$in(A, <<<<x^, x>>, ...>>, T)`, or
`<<$in(A, ..., T)>>_e` of `WF_e(A)` and `SF_e(A)`, reads `T`. -/
def enabledMarks : Expr → Option (List (String × String) × Expr)
  | .op "$in" [_, .op "<<>>" xs, t] | .op "<<A>>_" [.op "$in" [_, .op "<<>>" xs, t], _] =>
    some (xs.filterMap (fun | .op "<<>>" [.name x, .name y] => some (x, y) | _ => none), t)
  | _ => none

/-! ### An instance's `ENABLED`

*Specifying Systems* (§17.5.3, §17.5.5, §17.8) defines `I!D` from `D`
with `N`'s definitions expanded, β-reduced: in each `ENABLED A`, `WF_v(A)`
and `SF_v(A)` of it, innermost first, each *primed* occurrence of a
variable `x` of `N` becomes a new symbol `$x` that `ENABLED` binds; then
each other occurrence becomes what the instance substitutes. A prime an
operator argument from outside the instance adds is not `N`'s: `A(x)` with
`A` a parameter keeps `x` the substitution, as `I!B == LAMBDA d : ENABLED d`
keeps `d` (§17.8's examples). The functions below compute that after
flattening has renamed `N`'s names (`instanceDefs`); a `$x` is a variable
`x^j`, `j` this `ENABLED`'s, valued the substitution in the current state. -/

/-- `e` with each child expression `g` gives. -/
def Expr.mapKids {m : Type → Type} [Monad m] (g : Expr → m Expr) : Expr → m Expr
  | .op o args => .op o <$> args.mapM g
  | .bind b x s body => do pure (.bind b x (← g s) (← g body))
  | .lambda ps body => .lambda ps <$> g body
  | .record fs => .record <$> fs.mapM fun (k, v) => do pure (k, ← g v)
  | .recordSet fs => .recordSet <$> fs.mapM fun (k, v) => do pure (k, ← g v)
  | .except f us => do
    pure (.except (← g f) (← us.mapM fun (ks, v) => do pure (← ks.mapM g, ← g v)))
  | .letIn x ps d body => do pure (.letIn x ps (← g d) (← g body))
  | .case arms o => do
    pure (.case (← arms.mapM fun (p, v) => do pure (← g p, ← g v)) (← o.mapM g))
  | e => pure e

/-- `e` with `x` renamed `y` where it is free. -/
def Expr.renameTo (x y : String) (e : Expr) : Expr :=
  e.rename fun z => if z == x then some fun | none => .name y | some args => .op y args else none

/-- `x` written `x#t`. -/
def Expr.apartName (t x : String) : String := x ++ "#" ++ t

/-- `e` with each name it binds `x` written `x#t`, so an expression
substituted into it, which has no such name free, is captured by none. -/
def Expr.apart (t : String) : Expr → Expr
  | .op o args => .op o (args.map (·.apart t))
  | .bind b x s body => .bind b (apartName t x) (s.apart t) ((body.apart t).renameTo x (apartName t x))
  | .lambda ps body => .lambda (ps.map (apartName t)) (ps.foldl (fun b p => b.renameTo p (apartName t p)) (body.apart t))
  | .record fs => .record (fs.map fun ke => (ke.1, ke.2.apart t))
  | .recordSet fs => .recordSet (fs.map fun ke => (ke.1, ke.2.apart t))
  | .except g us => .except (g.apart t) (us.map fun u => (u.1.map (·.apart t), u.2.apart t))
  | .letIn x ps d body =>
    .letIn (apartName t x) (ps.map (apartName t)) (ps.foldl (fun b p => b.renameTo p (apartName t p)) ((d.apart t).renameTo x (apartName t x)))
      ((body.apart t).renameTo x (apartName t x))
  | .case arms o => .case (arms.map fun pe => (pe.1.apart t, pe.2.apart t)) (o.attach.map fun ⟨e, _⟩ => e.apart t)
  | e => e
termination_by e => sizeOf e
decreasing_by expr_dec

/-- `e` with each name of `σ` replaced by its expression: an operator
parameter applied, `(LAMBDA q : b)(a)`, β-reduced, the lambda's names put
apart as `t`. -/
def Expr.substAll (σ : List (String × Expr)) (t : String) (e : Expr) : Expr :=
  e.rename fun x => (σ.lookup x).map fun v => fun
    | none => v
    | some args => match v with
      | .lambda qs b => if qs.length != args.length then .op "an operator argument of the wrong arity" []
        else (b.apart (t ++ "l")).rename fun y => ((qs.zip args).lookup y).map
          fun a => fun | none => a | some _ => .op "an operator argument of the wrong arity" []
      | .name d => .op d args
      | _ => .op "an operator argument of the wrong arity" []

/-- The names `e` applies to arguments. -/
def Expr.applies (e : Expr) : List String :=
  match e with
  | .op o args => (if args.isEmpty then [] else [o]) ++ args.flatMap fun a => a.applies
  | .bind _ _ S body => S.applies ++ body.applies
  | .lambda _ body => body.applies
  | .record fs | .recordSet fs => fs.flatMap (·.2.applies)
  | .except f us => f.applies ++ us.flatMap fun u => u.1.flatMap (fun k => k.applies) ++ u.2.applies
  | .letIn _ _ d body => d.applies ++ body.applies
  | .case arms other => arms.flatMap (fun pa => pa.1.applies ++ pa.2.applies) ++
      (other.attach.map fun ⟨o, _⟩ => o.applies).getD []
  | _ => []
termination_by sizeOf e
decreasing_by expr_dec

/-- The operators that prime what they are applied to, or bind a primed
variable, or are temporal. -/
def primingOps : List String :=
  ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "WF_", "SF_", "\\cdot", "$in", "[]", "<>", "~>", "-+->",
   "\\EE", "\\AA"]

/-- Of a definition with parameters `ps`, whether its body `e` alone may
make what it is passed or `xs` primed: it names a variable of `xs`, an
operator of `primingOps`, or applies an operator parameter. -/
def primesHere (xs ps : List String) (e : Expr) : Bool :=
  e.uses.any (fun x => xs.contains x || primingOps.contains x) || e.applies.any ps.contains

/-- The definitions of `defs` that reach, through those they use, one
`pick` picks. -/
def reaching (defs : List (String × List String × Expr)) (pick : List String → Expr → Bool) : List String :=
  (List.range (defs.length + 1)).foldl (fun acc _ =>
    defs.filterMap fun (d, ps, e) => if pick ps e || e.uses.any acc.contains then some d else none) []

/-- A pass of `reaching`, each definition a row of its name, whether it is
picked, and its uses. -/
def reachingStep (rows : List (String × Bool × List String)) (acc : List String) : List String :=
  rows.filterMap fun (d, p, us) => if p || us.any acc.contains then some d else none

/-- Passes until one adds none, at most `n`. -/
def reachingLoop (rows : List (String × Bool × List String)) : Nat → List String → List String
  | 0, acc => acc
  | n + 1, acc =>
    let next := reachingStep rows acc
    if next.length == acc.length then acc else reachingLoop rows n next

/-- As `reaching`, each definition's uses read once, and no pass after one
that adds none. -/
def reachingFast (defs : List (String × List String × Expr)) (pick : List String → Expr → Bool) : List String :=
  reachingLoop (defs.map fun (d, ps, e) => (d, pick ps e, e.uses.eraseDups)) (defs.length + 1) []

/-- A pass keeps what the last one found, so one that adds none changes
nothing. -/
theorem reachingStep_sub (rows : List (String × Bool × List String)) {a b : List String} (h : ∀ x ∈ a, x ∈ b) :
    (reachingStep rows a).Sublist (reachingStep rows b) := by
  induction rows with
  | nil => exact .slnil
  | cons r rows ih =>
    have mono : (r.2.1 || r.2.2.any a.contains) = true → (r.2.1 || r.2.2.any b.contains) = true := by
      simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
      exact Or.imp_right fun ⟨u, hu, hm⟩ => ⟨u, hu, h u hm⟩
    unfold reachingStep at ih ⊢
    simp only [List.filterMap_cons]
    by_cases ha : (r.2.1 || r.2.2.any a.contains) = true
    · simp only [ha, mono ha, ite_true]; exact ih.cons_cons _
    · by_cases hb : (r.2.1 || r.2.2.any b.contains) = true
      · simp only [ha, hb, ite_true]; exact ih.cons _
      · simp only [ha, hb]; exact ih

theorem reachingLoop_eq (rows : List (String × Bool × List String)) (n : Nat) (acc : List String)
    (h : acc.Sublist (reachingStep rows acc)) :
    reachingLoop rows n acc = (List.range n).foldl (fun a _ => reachingStep rows a) acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    unfold reachingLoop
    dsimp only
    split
    · rename_i hl
      have e : acc = reachingStep rows acc := h.eq_of_length (by simpa using Eq.symm (by simpa using hl))
      rw [← e]
      clear ih hl
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.foldl_append, ← ih]; exact e
    · exact ih _ (reachingStep_sub rows fun x hx => h.subset hx)

@[csimp] theorem reaching_fast : @reaching = @reachingFast := by
  funext defs pick
  unfold reaching reachingFast
  rw [reachingLoop_eq _ _ _ (List.nil_sublist _)]
  congr 1
  funext acc _
  unfold reachingStep
  rw [List.filterMap_map]
  congr 1
  funext ⟨d, ps, e⟩
  simp [List.any_eq]

/-- The marker an expansion leaves where it cannot go on: `ref` answers
`unknown` where it is evaluated. -/
def cannotExpand (why : String) : Expr := .op s!"an instance's ENABLED over {why}" []

/-- One pass: each call `want` picks of a definition of `defs` replaced
by its body, the arguments substituted, its names put apart as `t`. -/
def Expr.expandOnce (defs : List (String × List String × Expr)) (want : String → List Expr → Bool)
    (t : String) (e : Expr) : Expr :=
  e.rename fun x => match defs.find? (·.1 == x) with
    | none => none
    | some (_, ps, body) => some fun
      | none => if ps.isEmpty && want x [] then body.apart t else .name x
      | some args =>
        if !want x args || ps.length != args.length then .op x args
        else (body.apart t).substAll (ps.zip args) t

/-- `e` with each LET `letWant` picks written in where it is used. -/
def Expr.unlet (letWant : List String → Expr → Expr → Bool) (t : String) : Expr → Expr
  | .op o args => .op o (args.map (·.unlet letWant t))
  | .bind b x s body => .bind b x (s.unlet letWant t) (body.unlet letWant t)
  | .lambda ps body => .lambda ps (body.unlet letWant t)
  | .record fs => .record (fs.map fun ke => (ke.1, ke.2.unlet letWant t))
  | .recordSet fs => .recordSet (fs.map fun ke => (ke.1, ke.2.unlet letWant t))
  | .except g us => .except (g.unlet letWant t) (us.map fun u => (u.1.map (·.unlet letWant t), u.2.unlet letWant t))
  | .letIn x ps d body =>
    let d := d.unlet letWant t
    let body := body.unlet letWant t
    if !letWant ps d body then .letIn x ps d body
    else if d.uses.contains x then cannotExpand "a recursive LET"
    else (body.apart t).substAll [(x, if ps.isEmpty then d else .lambda ps d)] t
  | .case arms o => .case (arms.map fun pe => (pe.1.unlet letWant t, pe.2.unlet letWant t))
      (o.attach.map fun ⟨e, _⟩ => e.unlet letWant t)
  | e => e
termination_by e => sizeOf e
decreasing_by expr_dec

/-- `e` expanded until no call `want` picks is left: `cannotExpand` where
that does not end in `fuel` passes, a recursive operator's. `k` numbers
the passes, so each puts its names apart. -/
def Expr.expand (defs : List (String × List String × Expr)) (want : String → List Expr → Bool)
    (letWant : List String → Expr → Expr → Bool) : Nat → Expr → StateM Nat Expr
  | 0, _ => pure (cannotExpand "a recursive operator")
  | fuel + 1, e => do
    let k ← modifyGet fun k => (k, k + 1)
    let e' := e.expandOnce defs want s!"x{k}"
    -- a LET's definition that primes: written in where it is used
    let e' := e'.unlet letWant s!"y{k}"
    if e'.same e then pure e else Expr.expand defs want letWant fuel e'

/-- `UNCHANGED v`, `[A]_v` and `<<A>>_v` as the primes they are
(`v' = v`), so that `Expr.primedTo` renames `v'` and not the `v` of the
current state. -/
def Expr.primesOut : Expr → Expr
  | .op "UNCHANGED" [a] => let a := a.primesOut; .op "=" [.op "'" [a], a]
  | .op "[A]_" [a, v] => let v := v.primesOut; .op "\\/" [a.primesOut, .op "=" [.op "'" [v], v]]
  | .op "<<A>>_" [a, v] => let v := v.primesOut; .op "/\\" [a.primesOut, .op "~" [.op "=" [.op "'" [v], v]]]
  | .op o args => .op o (args.attach.map fun ⟨a, _⟩ => a.primesOut)
  | .bind b x s body => .bind b x s.primesOut body.primesOut
  | .lambda ps body => .lambda ps body.primesOut
  | .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.primesOut))
  | .recordSet fs => .recordSet (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.primesOut))
  | .except f us => .except f.primesOut
      (us.attach.map fun ⟨q, _⟩ => (q.1.attach.map fun ⟨k, _⟩ => k.primesOut, q.2.primesOut))
  | .letIn x ps d body => .letIn x ps d.primesOut body.primesOut
  | .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (a.1.primesOut, a.2.primesOut))
      (match other with | some o => some o.primesOut | none => none)
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- In the twin `e` of an `ENABLED`, each variable of `xs` where a prime
reaches it, as `UNCHANGED` and `[A]_v`'s `v` do, written `x^j`. -/
def Expr.primedTo (xs : List String) (j : String) (pr : Bool) : Expr → Expr
  | .name x => if pr && xs.contains x then .name (x ++ "^" ++ j) else .name x
  | .op "'" [a] => .op "'" [a.primedTo xs j true]
  | .op "UNCHANGED" [a] => .op "UNCHANGED" [a.primedTo xs j true]
  | .op "[A]_" [a, v] => .op "[A]_" [a.primedTo xs j pr, v.primedTo xs j true]
  | .op "<<A>>_" [a, v] => .op "<<A>>_" [a.primedTo xs j pr, v.primedTo xs j true]
  | .op o args =>
    let args := args.attach.map fun ⟨a, _⟩ => a.primedTo xs j pr
    if pr && xs.contains o then .op (o ++ "^" ++ j) args else .op o args
  | .bind b x s body => .bind b x (s.primedTo xs j pr) (body.primedTo xs j pr)
  | .lambda ps body => .lambda ps (body.primedTo xs j pr)
  | .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.primedTo xs j pr))
  | .recordSet fs => .recordSet (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.primedTo xs j pr))
  | .except f us => .except (f.primedTo xs j pr)
      (us.attach.map fun ⟨q, _⟩ => (q.1.attach.map fun ⟨k, _⟩ => k.primedTo xs j pr, q.2.primedTo xs j pr))
  | .letIn x ps d body => .letIn x ps (d.primedTo xs j pr) (body.primedTo xs j pr)
  | .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (a.1.primedTo xs j pr, a.2.primedTo xs j pr))
      (match other with | some o => some (o.primedTo xs j pr) | none => none)
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

/-- Each `ENABLED A`, `WF_v(A)` and `SF_v(A)` of `e`, innermost first,
marked `$in(A, <<<<x^j, x>>, ...>>, T)` (of `WF_v`, its `<<A>>_v`): `T`
the action expanded (`defs`, those of `impure`), each `x` of `xs` a prime
reaches written `x^j`. One an inner instance marked keeps its marks and
gains this instance's. -/
def Expr.markAt (of_ : String) (xs : List String) (defs : List (String × List String × Expr)) (impure : List String) :
    Nat → Expr → StateM Nat Expr
  | 0, e => pure e
  | n + 1, e => do
    let mark (a : Expr) : StateM Nat Expr := do
      let (a, tup, t) := match a with
        | .op "$in" [a, .op "<<>>" tup, t] => (a, tup, t)
        | _ => (a, [], a)
      let t ← t.expand defs (fun x _ => impure.contains x)
        (fun ps d _ => primesHere xs ps d || d.uses.any impure.contains) 64
      let t ← t.markAt of_ xs defs impure n
      let j ← modifyGet fun k => (k, k + 1)
      let j := toString j ++ "." ++ of_
      let tup := tup.map (·.primedTo xs j false) ++ xs.map fun x => .op "<<>>" [.name (x ++ "^" ++ j), .name x]
      pure (.op "$in" [a, .op "<<>>" tup, t.primesOut.primedTo xs j false])
    match e with
    -- where no prime under it is renamed (a module already twinned), as written
    | .op "ENABLED" [a] => do
      match a, ← mark a with
      | .op "$in" _, m => pure (.op "ENABLED" [m])
      | _, m@(.op "$in" [_, _, t]) => pure (.op "ENABLED" [if t.same a then a else m])
      | _, m => pure (.op "ENABLED" [m])
    | .op "WF_" [v, a] | .op "SF_" [v, a] => do
      let o := match e with | .op o _ => o | _ => ""
      match a with
      | .op "$in" [a', tup, t] => pure (.op o [v, ← mark (.op "$in" [a', tup, t])])
      | _ => do
        let m ← mark (.op "<<A>>_" [a, v])
        pure (.op o [v, match m with | .op "$in" (_ :: r) => .op "$in" (a :: r) | m => m])
    | e => e.mapKids (Expr.markAt of_ xs defs impure n)

/-- `e`, a definition of an instance whose module's variables are named
`xs` in it and whose definitions are `defs`, as Specifying Systems has
it (above): each call of a definition that reaches an `ENABLED`, or that
is passed one, expanded, then each `ENABLED` marked (`markAt`). -/
def Expr.instEnabledOf (of_ : String) (xs : List String) (defs : List (String × List String × Expr)) (en impure : List String)
    (e : Expr) : Expr :=
  let carries (a : Expr) := !a.enabledActs.isEmpty || a.uses.any fun y => en.contains y || y == "$in"
  let want (x : String) (args : List Expr) := en.contains x || impure.contains x && args.any carries
  -- a LET's definition that primes, of a body with an `ENABLED`, is expanded too
  let letWant (ps : List String) (d body : Expr) :=
    carries d || !body.enabledActs.isEmpty && (primesHere xs ps d || d.uses.any impure.contains)
  (do e.expand defs want letWant 64 >>= Expr.markAt of_ xs defs impure 10000).run' 0

def Expr.instEnabled (of_ : String) (xs : List String) (defs : List (String × List String × Expr)) (e : Expr) : Expr :=
  if xs.isEmpty then e else
  let en := reaching defs fun _ e => !e.enabledActs.isEmpty || e.uses.contains "$in"
  let impure := reaching defs (primesHere xs)
  e.instEnabledOf of_ xs defs en impure

/-- `instEnabled` of each definition of `ds`. -/
def instEnabledAll (of_ : String) (xs : List String) (defs ds : List (String × List String × Expr)) :
    List (String × List String × Expr) :=
  ds.map fun (d, ps, e) => (d, ps, e.instEnabled of_ xs defs)

/-- As `instEnabledAll`, what `defs` reach read once for them all. -/
def instEnabledAllFast (of_ : String) (xs : List String) (defs ds : List (String × List String × Expr)) :
    List (String × List String × Expr) :=
  if xs.isEmpty then ds else
  let en := reaching defs fun _ e => !e.enabledActs.isEmpty || e.uses.contains "$in"
  let impure := reaching defs (primesHere xs)
  ds.map fun (d, ps, e) => (d, ps, e.instEnabledOf of_ xs defs en impure)

@[csimp] theorem instEnabledAll_fast : @instEnabledAll = @instEnabledAllFast := by
  funext of_ xs defs ds
  unfold instEnabledAll instEnabledAllFast Expr.instEnabled
  split <;> simp

end Manyanlib.Ref
