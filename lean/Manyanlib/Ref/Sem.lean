import Manyanlib.Ref.Syntax

/-!
# The meaning of a constant expression

`sem O w n σ ρ e` is the value of `e` in the states `σ`, where the
names are bound as `ρ` says and the module's as `w` says, following
*Specifying Systems* (chapter 16) and the definitions of the standard
modules. Evaluation nests at most `n` deep.

Where TLA⁺ does not say what a value is (`<<>>[1]`, `1 = "a"`,
`CHOOSE x \in {} : TRUE`), the result is `undef`: any value is right.
Logic is as TLAPS has it: `/\`, `\/`, `=>` and the quantifiers are
Booleans whatever their operands are, and a side that decides one
decides it, so `FALSE /\ e` is FALSE and `FALSE => e` TRUE for any `e`.

Some questions have answers no program computes: whether `\A x \in Nat :
P` holds, or which element `CHOOSE` takes. The oracle `O` answers them.
`Oracle.classical χ` answers each as TLA⁺ does, with `χ` the choice
function, so `sem (Oracle.classical χ)` is the definition; it is not
computable. `Oracle.exec` answers what is computable and is `unknown`
otherwise, so `sem Oracle.exec` is a reference to run, as TLC is one
specialized to finite models.
-/
namespace Manyanlib.Ref

structure Oracle where
  /-- `\A v \in S : p v`, for a set `S` (membership `mem`) not enumerated. -/
  all : (mem p : Val → M Bool) → M Bool
  /-- Whether two sets, one of them not enumerated, are equal. -/
  same : (memA memB : Val → M Bool) → M Bool
  /-- `IsFiniteSet(S)` and `Cardinality(S)`, for a set not enumerated. -/
  finite : (eq : Val → Val → M Bool) → (mem : Val → M Bool) → M Bool
  card : (eq : Val → Val → M Bool) → (mem : Val → M Bool) → M Nat
  /-- `CHOOSE` among the values `sat` holds of: `some` of them, if enumerated. -/
  choose : (sat : Val → M Bool) → Option (List Val) → M Val
  /-- `a = b` for values of different kinds, and `a \in b` for `b` not a set. -/
  apart : (why : String) → M Bool

def Oracle.exec : Oracle where
  all _ _ := unknown "a quantifier over a set not enumerated"
  same _ _ := unknown "the equality of a set not enumerated"
  finite _ _ := unknown "whether a set not enumerated is finite"
  card _ _ := unknown "the cardinality of a set not enumerated"
  choose _
    | some [w] => pure w
    | some [] => undef "CHOOSE with no value that satisfies it"
    | some _ => unknown "CHOOSE among several values: that is the choice function's"
    | none => unknown "CHOOSE from a set not enumerated"
  apart why := undef why

/-- `=` between values with nothing kept unevaluated, as the evaluator
computes it where it answers (`Manyanlib/Ref/Choice.lean`): sets with the same
elements, functions with the same graph, and values of different kinds
apart. -/
def Val.feq : Val → Val → Bool
  | .bool x, .bool y => x == y
  | .int x, .int y => x == y
  | .str x, .str y => x == y
  | .model x, .model y => x == y
  | .set x, .set y =>
    x.attach.all (fun ⟨a, _⟩ => y.attach.any fun ⟨b, _⟩ => feq a b) &&
    y.attach.all (fun ⟨b, _⟩ => x.attach.any fun ⟨a, _⟩ => feq a b)
  | .fcn x, .fcn y =>
    x.attach.all (fun ⟨p, _⟩ => y.attach.any fun ⟨q, _⟩ => feq p.1 q.1) &&
    y.attach.all (fun ⟨q, _⟩ => x.attach.any fun ⟨p, _⟩ => feq p.1 q.1) &&
    x.attach.all (fun ⟨p, _⟩ => y.attach.all fun ⟨q, _⟩ => !feq p.1 q.1 || feq p.2 q.2)
  | _, _ => false
termination_by a b => sizeOf a + sizeOf b
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ x›; have := List.sizeOf_lt_of_mem ‹_ ∈ y›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ x›; have := List.sizeOf_lt_of_mem ‹q ∈ y›
       cases p; cases q; simp at *; omega)

/-- Whether nothing in a value is kept unevaluated. -/
def Val.ground : Val → Bool
  | .set l => l.attach.all fun ⟨a, _⟩ => a.ground
  | .fcn g => g.attach.all fun ⟨p, _⟩ => p.1.ground && p.2.ground
  | .lazy _ => false
  | _ => true
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

/-- An answer, if only `undef`: not `unknown`, as for an expression
nested too deep. -/
def known {α} (r : M α) : Prop := ∀ why, r ≠ .error (.unknown why)

/-- An answer for every value. The definition answers a question about a
set whose membership is decided, a value whose membership TLA⁺ leaves
open counting as outside it. -/
def decided (f : Val → M Bool) : Prop := ∀ v, known (f v)

/-- `=` answers between any two members. -/
def decidedOn (eq : Val → Val → M Bool) (mem : Val → M Bool) : Prop :=
  ∀ v w, mem v = .ok true → mem w = .ok true → known (eq v w)

/-- A list of `k` members, one equal to each member, none equal to another:
the set has `k` members. -/
def Counts (eq : Val → Val → M Bool) (mem : Val → M Bool) (k : Nat) : Prop :=
  ∃ l : List Val, l.length = k ∧ (∀ w ∈ l, mem w = .ok true) ∧
    (∀ v, mem v = .ok true → ∃ w ∈ l, eq v w = .ok true) ∧ l.Pairwise (fun a b => eq a b = .ok false)

open Classical in
/-- The definition. TLA⁺ leaves open whether values of different kinds
are equal, as `1 = "a"`, and what the members of a value that is not a
set are, as in `1 \in 2`. It allows, all at once, that each such value is
a set of values no expression denotes, a different one for each: so values
of different kinds differ, and no value is a member of one that is not a
set. Taken value by value, as `undef` taken as outside, they would not
agree: `Nat \ {"a"}` would have no members.

It answers a question about a set where the answer cannot change with a
deeper evaluation: `unknown` while membership or what it depends on is. -/
noncomputable def Oracle.classical (χ : (Val → Prop) → Val) : Oracle where
  -- A member that makes the body FALSE decides it, whatever the others do.
  all mem p :=
    if decided mem ∧ ∀ v, mem v = .ok true → known (p v) then
      if ∃ v, mem v = .ok true ∧ p v = .ok false then pure false
      else if ∀ v, mem v = .ok true → p v = .ok true then pure true
      else undef "a quantifier whose body TLA⁺ leaves unspecified"
    else unknown "a quantifier over a set nested too deep"
  same a b :=
    if decided a ∧ decided b then pure (decide (∀ v, a v = .ok true ↔ b v = .ok true))
    else unknown "the equality of a set nested too deep"
  finite eq mem :=
    if decided mem ∧ decidedOn eq mem then
      pure (decide (∃ l : List Val, (∀ w ∈ l, mem w = .ok true) ∧
        ∀ v, mem v = .ok true → ∃ w ∈ l, eq v w = .ok true))
    else unknown "a set nested too deep"
  card eq mem :=
    if decided mem ∧ decidedOn eq mem then
      if h : ∃ k, Counts eq mem k then
        -- Every such list has the same length.
        pure (Classical.choose h)
      else undef "the cardinality of an infinite set"
    else unknown "a set nested too deep"
  -- From an enumerated set, the elements that satisfy P: χ's choice of
  -- a value equal to one of them, as the enumeration has it. A value kept
  -- unevaluated is equal to none, so among several the choice would be
  -- the enumeration's first, which depends on how the set is written.
  choose sat
    | some [] => undef "CHOOSE with no value that satisfies it"
    | some l@(w :: rest) =>
      if rest.isEmpty || l.all Val.ground then
        pure ((l.find? (Val.feq (χ fun v => ∃ u ∈ l, v.feq u = true))).getD w)
      else unknown "CHOOSE among several values, one kept unevaluated"
    | none =>
      if decided sat then
        if ∃ v, sat v = .ok true then pure (χ (fun v => sat v = .ok true))
        else undef "CHOOSE with no value that satisfies it"
      else unknown "CHOOSE from a set nested too deep"
  apart _ := pure false

/-! ## Values -/

def Val.isSet : Val → Bool
  | .set _ => true
  | .lazy (.fcn ..) => false
  | .lazy _ => true
  | _ => false

def Val.isFcn : Val → Bool
  | .fcn _ | .lazy (.fcn ..) => true
  | _ => false

def Val.isStr : Val → Bool
  | .str _ => true
  | _ => false

@[simp] theorem Val.isStr_bool {b} : (Val.bool b).isStr = false := rfl
@[simp] theorem Val.isStr_int {n} : (Val.int n).isStr = false := rfl
@[simp] theorem Val.isStr_str {s} : (Val.str s).isStr = true := rfl
@[simp] theorem Val.isStr_model {m} : (Val.model m).isStr = false := rfl
@[simp] theorem Val.isStr_set {l} : (Val.set l).isStr = false := rfl
@[simp] theorem Val.isStr_fcn {g} : (Val.fcn g).isStr = false := rfl
@[simp] theorem Val.isStr_lazy {s} : (Val.lazy s).isStr = false := rfl

/-- Whether a product's factors make it infinite, as `Int \X {1}`: a
factor `Nat`, `Int` or `STRING`, and none empty. -/
def manyProduct (fs : List Val) : Bool :=
  let many : Val → Bool | .lazy .nat | .lazy .int | .lazy .string => true | _ => false
  fs.any many && fs.all fun f => many f || match f with | .set (_ :: _) => true | _ => false

/-- A set the reference keeps unevaluated that is certainly infinite. -/
def Lazy.infinite : Lazy → Bool
  | .nat | .int | .string => true
  | .cup (.lazy a) (.lazy b) => a.infinite || b.infinite
  | .cup (.lazy a) _ | .cup _ (.lazy a) => a.infinite
  | .diff (.lazy a) (.set _) => a.infinite
  | .seq (.set (_ :: _)) => true
  | .product fs => manyProduct fs
  | _ => false

/-- The elements of an enumerated set. -/
def setList : Val → Option (List Val)
  | .set l => some l
  | _ => none

def tuple (vs : List Val) : Val :=
  .fcn ((List.range vs.length).map (fun i => Val.int (i + 1 : Nat)) |>.zip vs)

/-- The elements of a sequence, a function with the domain 1..n. -/
def Val.seq? : Val → Option (List Val)
  | .fcn g => (List.range g.length).mapM fun i =>
      -- A function's keys are distinct, so they are 1..n if each of 1..n is one.
      (g.find? fun (k, _) => match k with | .int j => j == i + 1 | _ => false).map Prod.snd
  | _ => none

/-- A code for a value with nothing kept unevaluated, which no other
such value has, ordered as TLC orders them where it can: numbers by
size, strings by their characters, sets and functions by their elements
in order. Each starts with a code of its kind, from 0 to 5, and ends
before -1, which no code starts with. -/
def Val.enc : Val → List Int
  | .bool b => [0, if b then 1 else 0]
  | .int n => [1, n]
  | .str s => 2 :: s.toList.map (fun ch => (ch.toNat : Int)) ++ [-1]
  | .model s => 3 :: s.toList.map (fun ch => (ch.toNat : Int)) ++ [-1]
  | .set l => 4 :: (l.attach.map fun ⟨a, _⟩ => a.enc).flatten ++ [-1]
  | .fcn g => 5 :: (g.attach.map fun ⟨p, _⟩ => p.1.enc ++ p.2.enc).flatten ++ [-1]
  | .lazy _ => [6]
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

/-- What a set's elements and a function's arguments are kept in order
of: the code of a value with nothing kept unevaluated, else `[6]`,
after every such code. -/
def Val.code (v : Val) : List Int := if v.ground then v.enc else [6]

/-- The list in order of `k`, each key but `[6]` once. -/
def sortBy {α} (k : α → List Int) (l : List α) : List α :=
  (nub ((l.map fun a => (k a, a)).mergeSort fun p q => decide (p.1 ≤ q.1))).map Prod.snd
where
  nub : List (List Int × α) → List (List Int × α)
    | [] => []
    | p :: l => p :: nub (l.dropWhile fun q => q.1 == p.1 && p.1 != [6])
  termination_by l => l.length
  decreasing_by
    simp_wf
    exact Nat.lt_succ_of_le ((List.dropWhile_suffix _).length_le)

/-- A value with its sets and functions in order of `Val.code`, as the
evaluator gives each, so that a value with nothing kept unevaluated is
kept one way. -/
def Val.canon : Val → Val
  | .set l => .set (sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon))
  | .fcn g => .fcn (sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon)))
  | v => v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; cases p; simp at *; omega)

/-- `(List.range' i k).mapM f`, without making the list first: it stops
at the first error, however large `k` is (`mapRange_eq`). -/
def mapRange {α} (f : Nat → M α) (i : Nat) : Nat → M (List α)
  | 0 => pure []
  | k + 1 => do let x ← f i; let xs ← mapRange f (i + 1) k; pure (x :: xs)

theorem mapRange_eq {α} (f : Nat → M α) : ∀ i k, mapRange f i k = (List.range' i k).mapM f
  | _, 0 => rfl
  | i, k + 1 => by
    rw [mapRange, List.range'_succ, List.mapM_cons, mapRange_eq f (i + 1) k]

/-- Whether `a ^ b` has more than 2^24 bits (2 MB), which the evaluator
does not compute: `2^2147483647` is `unknown`. -/
def powTooLarge (a b : Int) : Bool := a.natAbs > 1 && (a.natAbs.log2 + 1) * b.toNat > 2 ^ 24

/-- `a ^ k`, where `a` is `-1`, `0` or `1` computed from `k`'s parity:
Lean's runtime refuses a `Nat` exponent past 2^24. -/
def ipow (a : Int) (k : Nat) : Int := if a.natAbs ≤ 1 then a ^ (if k = 0 then 0 else 2 - k % 2) else a ^ k

theorem ipow_eq (a : Int) (k : Nat) : ipow a k = a ^ k := by
  unfold ipow
  split
  · next ha =>
    have h3 : a * a * a = a := by
      rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;> decide
    have step : ∀ j, a ^ (j + 3) = a ^ (j + 1) := fun j => by
      simp only [Int.pow_succ]; rw [Int.mul_assoc (a ^ j), Int.mul_assoc (a ^ j), h3]
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k, ih with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | j + 3, ih =>
        rw [step, ← ih (j + 1) (by omega)]
        simp only [Nat.add_eq_zero_iff, show (j + 3) % 2 = (j + 1) % 2 by omega]; simp
  · rfl

/-- How many elements an enumeration may have. -/
def limit : Nat := 100000

def asBool : Val → M Bool
  | .bool b => pure b
  | _ => undef "a Boolean operand that is not a Boolean"

def asInt : Val → M Int
  | .int n => pure n
  | _ => undef "an integer operand that is not an integer"

/-- A set's elements. One not enumerated, infinite or not, may still
have a value where its elements are needed (`{e : x \in Nat}`). -/
def asSet : Val → M (List Val)
  | .set l => pure l
  | .lazy _ => unknown "a set not enumerated where its elements are needed"
  | _ => unknown "a value whose elements TLA⁺ leaves open where its elements are needed"

/-- `TRUE` if one is, `FALSE` if all are, else `unknown` if one is, else
the first that is neither: an unspecified Boolean (as `<<>>[1] = 1`)
leaves `\/` unspecified only when nothing else is `TRUE`, or may be. -/
def anyOf : List (M Bool) → M Bool
  | [] => pure false
  | .ok true :: _ => pure true
  | .ok false :: rest => anyOf rest
  | .error e :: rest => match anyOf rest with
    | .ok true => pure true
    | .error (.unknown why) => .error (.unknown why)
    | _ => .error e

def allOf (l : List (M Bool)) : M Bool :=
  (! ·) <$> anyOf (l.map fun r => (! ·) <$> r)

/-- `allOf (a () :: l)`, but `FALSE` at the first of `l` that is
`FALSE`, without running the rest or `a`. -/
def allOfLazy (a : Unit → M Bool) (l : List (Unit → M Bool)) : M Bool := go [] l
where
  go (acc : List (M Bool)) : List (Unit → M Bool) → M Bool
    | [] => allOf (a () :: acc.reverse)
    | t :: ts => match t () with
      | .ok false => .ok false
      | r => go (r :: acc) ts

/-- An answer of Booleans, each a Boolean whatever TLA⁺ leaves open: a
Boolean whatever it leaves open. -/
def boolean {α} : M α → M α
  | .error (.undef why) => .error (.undefBool why)
  | r => r

@[simp] theorem boolean_pure {α} (v : α) : boolean (.ok v) = .ok v := rfl

theorem boolean_ok {α} {r : M α} {b} (h : boolean r = .ok b) : r = .ok b := by
  rcases r with (_ | _ | _) | _ <;> simp_all [boolean]

/-- What `o` gives: a Boolean whatever its operands are, as TLAPS has it,
for logic, `=`, `#`, `\in`, `\notin` and `\subseteq`. -/
def predicate (o : String) (r : M Val) : M Val :=
  if ["=", "#", "\\in", "\\notin", "\\subseteq", "~", "<=>", "/\\", "\\/", "=>"].contains o then boolean r else r

@[simp] theorem predicate_pure {o v} : predicate o (.ok v) = .ok v := by unfold predicate; split <;> rfl

theorem predicate_ok {o r v} (h : predicate o r = .ok v) : r = .ok v := by
  unfold predicate at h; split at h
  · rcases r with (_ | _ | _) | _ <;> simp_all [boolean]
  · exact h

/-- `/\`, `\/` or `=>`: a Boolean, which a side that decides it decides. -/
def connective (o : String) (x y : M Bool) : M Bool :=
  boolean <|
    if o == "/\\" then allOf [x, y] else if o == "\\/" then anyOf [x, y] else anyOf [(! ·) <$> x, y]

/-- A part of a value TLA⁺ leaves open: the value is still one, as
`<<1 \div 0>>` is a sequence of length 1, which the reference cannot
write. So `what` it is is `unknown`, not `undef`. -/
def soft {α} (what : String) : M α → M α
  | .error (.undef why) | .error (.undefBool why) => .error (.unknown s!"{what} ({why})")
  | r => r

theorem soft_ok {α} {what} {r : M α} {b} (h : soft what r = .ok b) : r = .ok b := by
  rcases r with (_ | _ | _) | _ <;> simp_all [soft]

@[simp] theorem soft_pure {α} {what} {v : α} : soft what (.ok v) = .ok v := rfl

/-- A part of a value: an element, a component, a function's value. -/
abbrev part {α} : M α → M α := soft "a value with a part TLA⁺ leaves open"

/-- An operand TLA⁺ leaves open which Boolean it is: what is made of it
may be known whichever it is (`(1 = "a") \in BOOLEAN` is TRUE), so
`unknown`, not `undef`. -/
def openBool {α} : M α → M α
  | .error (.undefBool why) => .error (.unknown s!"an operand that is a Boolean TLA⁺ leaves open ({why})")
  | r => r

/-- `k a b`, where TLA⁺ leaves both `a` and `b` open: unknown, as two such
values may be one (`1 \div 0` and `CHOOSE x \in {} : TRUE` are each the
CHOOSE of a predicate never true). -/
def bothOpen {α β} (a b : M α) (k : α → α → M β) : M β :=
  match a, b with
  | .ok x, .ok y => k x y
  | .error (.unknown why), _ | _, .error (.unknown why) => .error (.unknown why)
  | .error (.undef _), .error (.undef _) => unknown "two values TLA⁺ leaves open, which may be one"
  | .error e, _ | _, .error e => .error e

/-- `bothOpen` answers as `k` of both, or unknown. -/
theorem bothOpen_eq {α β} (a b : M α) (k : α → α → M β) :
    bothOpen a b k = (do k (← a) (← b)) ∨ ∃ why, bothOpen a b k = .error (.unknown why) := by
  rcases a with (_ | _ | _) | x <;> rcases b with (_ | _ | _) | y <;>
    simp [bothOpen, unknown, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem openBool_ok {α} {r : M α} {b} (h : openBool r = .ok b) : r = .ok b := by
  rcases r with (_ | _ | _) | _ <;> simp_all [openBool]

@[simp] theorem openBool_pure {α} {v : α} : openBool (.ok v) = .ok v := rfl

/-- An operand of `o`, a part of the value `o` builds for `{}`, `<<>>`
and `Append`. -/
def operand (o : String) (r : M Val) : M Val := openBool (if ["{}", "<<>>", "Append"].contains o then part r else r)

@[simp] theorem operand_ok {o v} : operand o (.ok v) = .ok v := by unfold operand; split <;> rfl

theorem operand_ok_iff {o r v} : operand o r = .ok v ↔ r = .ok v :=
  ⟨fun h => by unfold operand at h; split at h; exact soft_ok (openBool_ok h); exact openBool_ok h,
   fun h => by rw [h]; exact operand_ok⟩

/-- Whether a value is one of a set's elements listed so far: where TLA⁺
leaves it open, the set is still a value, `{1, "a"}` as much as `{1, 2}`,
which the reference cannot list. -/
abbrev settle : M Bool → M Bool := soft "a set whose elements TLA⁺ leaves open whether they are equal"

theorem settle_ok {r : M Bool} {b} (h : settle r = .ok b) : r = .ok b := soft_ok h

/-- The condition of `IF` or an arm of `CASE`: where TLA⁺ leaves it open,
the value is still one of the arms', not any value. -/
def guard (r : M Val) : M Bool := soft "a condition TLA⁺ leaves open" (r >>= asBool)

/-- Strict: every operand must be a Boolean. -/
def strictAll (l : List (M Bool)) : M Bool := do
  let bs ← l.mapM id
  pure (bs.all id)

/-! ## One level of evaluation

The steps are given the functions that evaluate one level deeper as a
`Ctx`; `tie` ties them, so no definition is recursive but `tie`, on the
depth. -/

/-- What a module and its model give: the definitions (constants
included), the variables, and the universe, the states a behavior may
take, which `ENABLED` ranges over, if there is one; else `enabled`
answers `ENABLED A` from a state, if it can. -/
structure World where
  defs : Env := []
  vars : List String := []
  states : Option (List State) := none
  enabled : Option (State → Env → Expr → M Bool) := none
  /-- `A \cdot B` of a step from `s` to `u`, from the search for the states between them. -/
  cdot : Option (State → State → Env → Expr → Expr → M Bool) := none

structure Ctx where
  O : Oracle
  w : World
  ev : St → Env → Expr → M Val
  mem : Val → Val → M Bool
  eq : Val → Val → M Bool
  app : Val → Val → M Val

/-- The pairs of a list's elements, each with one after it. -/
def pairs {α} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairs l

/-- `e` names `f` only as `f[x - j]`, `1 <= j <= c`, and binds neither. -/
partial def Expr.predOnly (f x : String) (c : Int) : Expr → Bool
  | .op "app" [.name g, a] =>
    if g == f then (match a with | .op "-" [.name y, .int k] => y == x && 1 ≤ k && k ≤ c | _ => false)
    else a.predOnly f x c
  | .name g => g != f
  | .op o args => o != f && args.all (·.predOnly f x c)
  | .bind _ y s b => y != f && y != x && s.predOnly f x c && b.predOnly f x c
  | .lambda ps b => !ps.contains f && !ps.contains x && b.predOnly f x c
  | .record fs | .recordSet fs => fs.all (·.2.predOnly f x c)
  | .except g us => g.predOnly f x c && us.all fun (p, v) => p.all (·.predOnly f x c) && v.predOnly f x c
  | .letIn y ps d b => y != f && y != x && !ps.contains f && !ps.contains x && d.predOnly f x c && b.predOnly f x c
  | .case arms o => arms.all (fun (p, a) => p.predOnly f x c && a.predOnly f x c) && o.all (·.predOnly f x c)
  | _ => true

/-- How far below `x` a recursive function may look, if `g` is the guard `x = 0` (1) or `x < c` (`c`) of
`IF g THEN a ELSE b`. -/
def Expr.guardBound (x : String) : Expr → Option Int
  | .op "=" [.name y, .int k] | .op "=" [.int k, .name y] => if y == x && k == 0 then some 1 else none
  | .op "<" [.name y, .int k] => if y == x then some k else none
  | _ => none

/-- The body of `f[x \in Nat] == IF x = 0 THEN a ELSE b` (or `IF x < c`), `f` not in `a` and in `b` only as
`f[x - j]`, `1 <= j <= c` (`c = 1` for `x = 0`): by strong recursion on the naturals, some function satisfies
the definition. -/
def Expr.byPred (x : String) : Expr → Bool
  | .letIn f [] (.name "$self") (.op "IF" [g, a, b]) =>
    match g.guardBound x with
    | some c => !(a.uses.contains f) && b.predOnly f x c
    | none => false
  | _ => false

/-- Whether `e` mentions the name `x`, other than where it binds it
(`Ref.Spec.Mentions`). -/
def mentions? (x : _root_.String) : Expr → Bool
  | .bool _ | .int _ | .str _ => false
  | .lambda ps e => decide (x ∈ ps) || mentions? x e
  | .name y => y == x
  | .op o args => o == x || args.attach.any fun ⟨a, _⟩ => mentions? x a
  | .bind b y s body => mentions? x s || (x != y && mentions? x body) || (b == .select && x == "SelectSeq")
  | .letIn y ps d body => decide (x ∈ ps) || mentions? x d || (x != y && mentions? x body)
  | .record fs => fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2
  | .recordSet fs => fs.attach.any fun ⟨fe, _⟩ => mentions? x fe.2
  | .except f us => mentions? x f ||
      us.attach.any fun ⟨q, _⟩ => (q.1.attach.any fun ⟨k, _⟩ => mentions? x k) || mentions? x q.2
  | .case arms other => (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) ||
      match other with
      | some o => mentions? x o
      | none => false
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

/-- Whether `e` is the name `x`. -/
def isVar (x : String) : Expr → Bool
  | .name y => y == x
  | _ => false

/-- What a conjunct says `x` ranges over, `x` not in it: `S` of `x \in S` (`true`),
or the value `e` of `x = e` or `e = x` (`false`). -/
def pointOf? (x : String) : Expr → Option (Expr × Bool)
  | .op "\\in" [.name y, s] => if y == x && !mentions? x s then some (s, true) else none
  | .op "=" [a, b] =>
    if isVar x a && !mentions? x b then some (b, false)
    else if isVar x b && !mentions? x a then some (a, false) else none
  | _ => none

/-- The parts of an unbounded `\E x : x \in S /\ p`, `\A x : x \in S => p` or
`CHOOSE x : x \in S /\ p`: its set, whether `x \in S` or `x = S`, and `p`; of `\E x : x = e`
and `CHOOSE x : x = e`, `p` is `TRUE`. -/
def unbindParts? : Binder → String → Expr → Option (Expr × Bool × Expr)
  | .ex, x, .op "/\\" [m, p] | .choose, x, .op "/\\" [m, p] | .all, x, .op "=>" [m, p] =>
    (pointOf? x m).map fun (s, el) => (s, el, p)
  | .ex, x, m | .choose, x, m => match pointOf? x m with
    | some (s, false) => some (s, false, .bool true)
    | _ => none
  | _, _, _ => none

/-- The quantifier over a set an unbounded one is: `x = e` is `x \in {e}`. -/
def unbind? (b : Binder) (x : String) (s body : Expr) : Option Expr :=
  match b, s with
  | .all, .name "$any" | .ex, .name "$any" | .choose, .name "$any" =>
    (unbindParts? b x body).map fun (s, el, p) => .bind b x (if el then s else .op "{}" [s]) p
  | _, _ => none

/-- The names `e` has, bound or not: all `mentions?` finds, and more. -/
def namesIn : Expr → List String
  | .bool _ | .int _ | .str _ => []
  | .lambda ps e => ps ++ namesIn e
  | .name y => [y]
  | .op o args => o :: args.attach.flatMap fun ⟨a, _⟩ => namesIn a
  | .bind _ y s body => y :: "SelectSeq" :: namesIn s ++ namesIn body
  | .letIn y ps d body => y :: ps ++ namesIn d ++ namesIn body
  | .record fs => fs.attach.flatMap fun ⟨fe, _⟩ => namesIn fe.2
  | .recordSet fs => fs.attach.flatMap fun ⟨fe, _⟩ => namesIn fe.2
  | .except f us => namesIn f ++
      us.attach.flatMap fun ⟨q, _⟩ => (q.1.attach.flatMap fun ⟨k, _⟩ => namesIn k) ++ namesIn q.2
  | .case arms other => (arms.attach.flatMap fun ⟨a, _⟩ => namesIn a.1 ++ namesIn a.2) ++
      match other with
      | some o => namesIn o
      | none => []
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

/-- The names the definition `z` of `ρ` has. -/
def bodyNames (ρ : Env) (z : String) : List String := match ρ.lookup z with
  | some (.op _ d _) | some (.expr d _) => namesIn d
  | _ => []

/-- Whether `o` is among the names `ys`, or those the definitions in `ρ`
of them have, expanding at most `n` deep. -/
def reaches (ρ : Env) (o : String) : Nat → List String → Bool
  | 0, _ => false
  | n + 1, ys => ys.contains o || reaches ρ o n (ys.flatMap (bodyNames ρ)).eraseDups

/-- Whether `o`, an operator of `ρ`, applies itself, through others too:
a recursive operator's, of definitions that may apply each other. -/
def cyclic? (ρ : Env) (o : String) : Bool := match ρ.lookup o with
  | some (.op _ d _) => reaches ρ o 32 (namesIn d)
  | _ => false

/-- Whether the definition `z` of `ρ`, an operator or not, applies itself, through others too. -/
def loops? (ρ : Env) (z : String) : Bool := reaches ρ z 32 (bodyNames ρ z)

theorem bodyNames_congr {ρ₁ ρ₂ : Env} (hl : ∀ x, ρ₁.lookup x = ρ₂.lookup x) : bodyNames ρ₁ = bodyNames ρ₂ := by
  funext z; simp only [bodyNames, hl]

theorem reaches_congr {ρ₁ ρ₂ : Env} (hl : ∀ x, ρ₁.lookup x = ρ₂.lookup x) (o : String) :
    ∀ n ys, reaches ρ₁ o n ys = reaches ρ₂ o n ys
  | 0, _ => rfl
  | n + 1, ys => by simp only [reaches, bodyNames_congr hl, reaches_congr hl o n]

theorem cyclic?_congr {ρ₁ ρ₂ : Env} (hl : ∀ x, ρ₁.lookup x = ρ₂.lookup x) : cyclic? ρ₁ = cyclic? ρ₂ := by
  funext o; simp only [cyclic?, hl, reaches_congr hl]

theorem mem_expand {ρ : Env} {w : String} {ys : List String} :
    w ∈ (ys.flatMap (bodyNames ρ)).eraseDups ↔ ∃ z ∈ ys, w ∈ bodyNames ρ z := by
  simp [List.mem_eraseDups, List.mem_flatMap]

theorem reaches_succ {ρ : Env} {o : String} {n : Nat} {ys : List String} :
    reaches ρ o (n + 1) ys = true ↔ o ∈ ys ∨ reaches ρ o n (ys.flatMap (bodyNames ρ)).eraseDups = true := by
  rw [reaches]; simp

theorem reaches_mono {ρ : Env} {o : String} : ∀ n {ws zs : List String}, (∀ w ∈ ws, w ∈ zs) →
    reaches ρ o n ws = true → reaches ρ o n zs = true
  | 0, _, _, _, h => by simp [reaches] at h
  | n + 1, ws, zs, hs, h => by
    rw [reaches_succ] at h ⊢
    rcases h with h | h
    · exact .inl (hs _ h)
    · refine .inr (reaches_mono n (fun w hw => ?_) h)
      rw [mem_expand] at hw ⊢
      obtain ⟨z, hz, hw⟩ := hw
      exact ⟨z, hs _ hz, hw⟩

theorem reaches_split {ρ : Env} {o : String} : ∀ n {ys : List String},
    reaches ρ o (n + 1) ys = true → ∃ z ∈ ys, reaches ρ o (n + 1) [z] = true
  | 0, ys, h => by
    rw [reaches_succ] at h
    exact ⟨o, h.resolve_right (by simp [reaches]), by simp [reaches]⟩
  | n + 1, ys, h => by
    by_cases ho : o ∈ ys
    · exact ⟨o, ho, by simp [reaches]⟩
    · rw [reaches_succ] at h
      obtain ⟨w, hw, h⟩ := reaches_split n (h.resolve_left ho)
      rw [mem_expand] at hw
      obtain ⟨z, hz, hw⟩ := hw
      refine ⟨z, hz, ?_⟩
      rw [reaches_succ]
      refine .inr (reaches_mono (n + 1) (fun w' hw' => ?_) h)
      rw [List.mem_singleton] at hw'
      rw [mem_expand]; exact ⟨z, by simp, hw' ▸ hw⟩

theorem reaches_step {ρ : Env} {y z : String} (hz : z ∈ bodyNames ρ y) : ∀ n {ys : List String},
    reaches ρ y n ys = true → reaches ρ z (n + 1) ys = true
  | 0, _, h => by simp [reaches] at h
  | n + 1, ys, h => by
    rw [reaches_succ] at h ⊢
    rcases h with h | h
    · refine .inr ?_
      rw [reaches_succ]; refine .inl ?_
      rw [mem_expand]; exact ⟨y, h, hz⟩
    · exact .inr (reaches_step hz n h)

theorem loops?_of_cyclic {ρ : Env} {y ps d ρ'} (hy : ρ.lookup y = some (.op ps d ρ')) (hc : cyclic? ρ y = true) :
    ∃ z ∈ namesIn d, loops? ρ z = true := by
  have hb : bodyNames ρ y = namesIn d := by simp [bodyNames, hy]
  simp only [cyclic?, hy] at hc
  obtain ⟨z, hz, h⟩ := reaches_split 31 hc
  refine ⟨z, hz, ?_⟩
  by_cases hzy : z = y
  · subst hzy; simpa [loops?, hb] using hc
  · rw [reaches_succ] at h
    have h := h.resolve_left (by simp [Ne.symm hzy])
    have := reaches_step (z := z) (by rw [hb]; exact hz) 31 h
    exact reaches_mono 32 (fun w hw => by rw [mem_expand] at hw; simpa using hw) this

namespace Ctx
variable (c : Ctx)

/-- A next state not complete yet: one enumeration is still giving
values (`Manyanlib/Ref/Gen.lean`). What needs it whole is `unknown` there, so
that an answer at it is the answer at each state completing it. -/
def unfinished (σ : St) : Bool := σ.nxt.any fun t => c.w.vars.any fun y => (t.lookup y).isNone

/-- `k σ` where the next state is whole; `unknown` where it is
unfinished, so that an answer there is the answer once it is whole
(`Manyanlib/Ref/Ext.lean`). -/
def whole {α} (σ : St) (why : String) (k : St → M α) : M α :=
  if c.unfinished σ then unknown why else k σ

/-- The values of `vs`, each once, as `=` tells them apart. -/
def distinct (vs : List Val) : M (List Val) :=
  vs.foldlM (fun out v => do pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])) []

/-- `{vs}`, each value once. -/
def mkSet (vs : List Val) : M Val :=
  if vs.length > limit then unknown "a set too large to enumerate" else .set <$> c.distinct vs

def mkFcn (g : List (Val × Val)) : M Val :=
  .fcn <$> g.foldlM (fun out (k, v) => do
    if ← anyOf (out.map fun (k', _) => c.eq k k') then undef "a function that maps a value twice"
    pure (out ++ [(k, v)])) []

def all (S : Val) (p : Val → M Bool) : M Bool :=
  match S with
  | .set l => strictAll (l.map p)
  | .lazy (.fcn ..) | .bool _ | .int _ | .str _ | .model _ | .fcn _ => unknown "a quantifier over a value whose elements TLA⁺ leaves open"
  | .lazy _ => c.O.all (c.mem · S) p

def any (S : Val) (p : Val → M Bool) : M Bool :=
  (! ·) <$> c.all S (fun v => (! ·) <$> p v)

def subseteq (A B : Val) : M Bool := c.all A (c.mem · B)

def domain : Val → M Val
  | .fcn g => pure (.set (g.map Prod.fst))
  | .lazy (.fcn d ..) => pure d
  | .str s => pure (.set ((List.range s.length).map fun (i : Nat) => .int (Int.ofNat i + 1)))
  | _ => undef "DOMAIN of a value that is not a function"

/-- The orders of a list: each `a :: l`'s puts `a` at each place of each of `l`'s. -/
def orders {α} : List α → List (List α)
  | [] => [[]]
  | a :: l => (orders l).flatMap fun p => (List.range (p.length + 1)).map (p.insertIdx · a)

/-- The tuples of factors, or `none` if there are more than `limit`. -/
def tuples : List (List Val) → Option (List (List Val))
  | [] => some [[]]
  | f :: fs => do
    let rest ← tuples fs
    if f.length * rest.length > limit then none
    else some (f.flatMap fun v => rest.map (v :: ·))

def product (factors : List Val) : M Val := do
  if !factors.all (·.isSet) then unknown "\\X of a value whose elements TLA⁺ leaves open" else
  if factors.any (fun | .set [] => true | _ => false) then return .set []
  match factors.mapM setList with
  | some ls => match tuples ls with
    | some ts => pure (.set (ts.map tuple))
    | none => pure (.lazy (.product factors))
  | none => pure (.lazy (.product factors))

def funSet (A B : Val) : M Val := do
  if !A.isSet || !B.isSet then unknown "[S -> T] of a value whose elements TLA⁺ leaves open" else
  match A, B with
  | .set [], _ => pure (.set [.fcn []])
  | .set _, .set [] => pure (.set [])
  | .set ks, .set vs => do
    -- each key once
    let ks ← c.distinct ks
    match tuples (ks.map fun _ => vs) with
    | some ts => pure (.set (ts.map fun t => .fcn (ks.zip t)))
    | none => pure (.lazy (.funSet A B))
  | _, _ => pure (.lazy (.funSet A B))

def recordSet (fields : List (String × Val)) : M Val := do
  if !decide (fields.map Prod.fst).Nodup then undef "a record set that names a field twice" else
  let p ← product (fields.map Prod.snd)
  match p with
  | .set ts => pure (.set (ts.map fun
      | .fcn g => .fcn (fields.map (fun (f, _) => Val.str f) |>.zip (g.map Prod.snd))
      | v => v))
  | _ => pure (.lazy (.recordSet fields))

/-- `[f EXCEPT !path = e]`, with `@` the value it replaces. Outside the
domain the function is unchanged: `[x \in DOMAIN f |-> IF x = k ...]`,
kept unevaluated where `f` is, on an infinite set, its other values `f`'s. -/
def update (σ : St) (ρ : Env) (f : Val) : List Val → Expr → M Val
  | [], e => part (c.ev σ (("@", .val f) :: ρ) e)
  | k :: path, e => match f with
    | .fcn g => .fcn <$> g.mapM fun (k', v) => do
      if ← c.eq k k' then pure (k', ← update σ ρ v path e) else pure (k', v)
    | .lazy (.fcn S@(.lazy d) x _ _ σ') => do
      if !d.infinite then unknown "EXCEPT of a function on a set not enumerated" else
      if !(← c.mem k S) then return f
      let v ← update σ ρ (← c.app f k) path e
      pure (.lazy (.fcn S x (.op "IF" [.op "=" [.name x, .name "$k"], .name "$v", .op "app" [.name "$f", .name x]])
        [("$k", .val k), ("$v", .val v), ("$f", .val f)] σ'))
    | _ => unknown "EXCEPT of a function not enumerated"

def constant : String → M Val
  | "Nat" => pure (.lazy .nat)
  | "Int" => pure (.lazy .int)
  | "STRING" => pure (.lazy .string)
  | "BOOLEAN" => pure (.set [.bool false, .bool true])
  | "TRUE" => pure (.bool true)
  | "FALSE" => pure (.bool false)
  | "$any" => unknown "a quantifier or CHOOSE over all values"
  | x => unknown s!"the name {x}"

/-- `FALSE` for a function that is not one on a finite set, as a
sequence, a tuple and a record are. -/
def notFinite : Val → M Bool
  | .lazy (.fcn (.lazy d) ..) => if d.infinite then pure false
                                 else unknown "a function on a set not enumerated where its graph is needed"
  | _ => pure false

/-- `v \in S` for a set `S` of functions, `v` not one the reference
writes as a finite one, or of sequences, `v` not one: `FALSE` for a
function, open for a value of another kind, which TLA⁺ may let be one,
as a string is. A function on a value not a number is open too: TLA⁺
may let the value be a number (in ZF `TRUE` is `1`), the function a
sequence. -/
def notFcn (v : Val) : M Bool :=
  match v with
  | .fcn g => if g.all (·.1 matches .int _) then pure false
              else c.O.apart "\\in a set of sequences of a function on a value that is not a number"
  | v =>
    if v.isFcn then notFinite v else
    let r := c.O.apart "\\in a set of functions of a value that is not one"
    if v matches .str _ then soft "a string, which TLAPS has as the sequence of its characters" r else r

/-- A function of a recursive definition on a finite domain, enumerated
for an operator that needs its graph. -/
def force (v : Val) : M Val :=
  match v with
  | .lazy (.fcn (.set ks) ..) => do c.mkFcn (← ks.mapM fun k => do pure (k, ← part (c.app v k)))
  | v => pure v

/-- A sequence's elements. A function kept unevaluated over a set not
enumerated may be one: `notFinite` tells. -/
def seqArg (v : Val) : M (List Val) :=
  match v.seq? with
  | some l => pure l
  | none => do
    let _ ← notFinite v
    if v matches .str _ then unknown "a string as the sequence of its characters, which the reference does not take apart"
    undef "a sequence operand that is not a sequence"

def binder (σ : St) (ρ : Env) (b : Binder) (x : String) (S : Val) (body : Expr) : M Val :=
  let at_ (v : Val) := c.ev σ ((x, .val v) :: ρ) body
  -- A value kept unevaluated keeps the state it is made at, so it needs it whole.
  let keep (l : St → Lazy) : M Val :=
    c.whole σ "a set or function kept unevaluated where the next state is not complete yet" fun σ => pure (.lazy (l σ))
  let test (v : Val) := at_ v >>= asBool
  match b with
  -- One member that decides a quantifier decides it: `\E x : p` is TRUE
  -- where some value makes `p` TRUE, whatever `p` is elsewhere.
  | .all => match S with
    | .set l => .bool <$> boolean (allOf (l.map test))
    | _ => .bool <$> boolean (c.all S test)
  | .ex => match S with
    | .set l => .bool <$> boolean (anyOf (l.map test))
    | _ => .bool <$> boolean (c.any S test)
  | .choose => match S with
    | .set l => do
      let sat ← l.filterM test
      c.O.choose (fun v => do pure ((← c.mem v S) && (← test v))) (some sat)
    | _ => if S.isSet then c.O.choose (fun v => do pure ((← c.mem v S) && (← test v))) none
           else undef "CHOOSE from a value that is not a set"
  | .filter => match S with
    | .set l => do c.mkSet (← l.filterM fun v => soft "a set whose members TLA⁺ leaves open" (test v))
    | _ => if S.isSet then keep (.filter S x body ρ) else unknown "{x \\in S : P} of a value whose elements TLA⁺ leaves open"
  | .map => do c.mkSet (← (← asSet S).mapM fun v => part (at_ v))
  | .fcn => match S with
    | .set l => do c.mkFcn (← l.mapM fun v => do pure (v, ← part (at_ v)))
    -- Of enumerated factors, a product is kept unevaluated only past `limit`.
    | .lazy (.product fs) => if fs.all Val.ground then unknown "[x \\in S |-> e] over a product too large to enumerate"
      else if S.isSet then keep (.fcn S x body ρ) else unknown "[x \\in S |-> e] of a value whose elements TLA⁺ leaves open"
    | _ => if S.isSet then keep (.fcn S x body ρ) else unknown "[x \\in S |-> e] of a value whose elements TLA⁺ leaves open"
  -- `f[x \in S] == e` is `CHOOSE f : f = [x \in S |-> e]`: its values are
  -- TLA⁺'s only where some function satisfies the definition. Over an
  -- enumerated set, the values computed each make one; over `Nat`,
  -- recursion on `n - j` below a bound `c` does. Over an enumerated set it is forced at
  -- once, at the current state alone (its next state gives no variable),
  -- so a next state not complete yet does not stop it.
  | .recfcn => match S with
    | .set _ => if σ.primed then do c.force (← keep (.fcn S x body ρ))
                else c.force (.lazy (.fcn S x body ρ (.mk σ.cur (some []) false)))
    | .lazy .nat => if body.byPred x then keep (.fcn S x body ρ) else unknown
        "a recursive function over Nat, not by recursion on n - j, 1 <= j <= c, below IF n < c: TLA⁺ gives it values only where some function satisfies its definition"
    | _ => unknown "a recursive function over a set not enumerated: TLA⁺ gives it values only where some function satisfies its definition"
  | .select => do tuple <$> (← seqArg S).filterM test

/-- An operator of Integers, if `o` is one. -/
def arith (o : String) : Option (Int → Int → M Val) :=
  match o with
  | "+" => some fun a b => pure (.int (a + b))
  | "-" => some fun a b => pure (.int (a - b))
  | "*" => some fun a b => pure (.int (a * b))
  -- a \div b and a % b are defined for b > 0, rounding down.
  | "\\div" => some fun a b => if b > 0 then pure (.int (a / b)) else undef "\\div by a number that is not positive"
  | "%" => some fun a b => if b > 0 then pure (.int (a % b)) else undef "% by a number that is not positive"
  -- ProtoReals' `^`: of `a # 0` to any integer power, of `0` to a positive one
  | "^" => some fun a b => if powTooLarge a b then unknown "a power too large to compute"
            else if b > 0 || (b == 0 && a != 0) then pure (.int (ipow a b.toNat))
            else if a == 1 || a == -1 then pure (.int (ipow a b.natAbs))
            else if a == 0 then undef "0 ^ b for b <= 0, outside ^'s domain"
            else unknown "a negative power, a real number that is not an integer"
  | "<" => some fun a b => pure (.bool (a < b))
  | ">" => some fun a b => pure (.bool (a > b))
  | "<=" => some fun a b => pure (.bool (a ≤ b))
  | ">=" => some fun a b => pure (.bool (a ≥ b))
  | ".." => some fun a b => if b - a ≥ limit then unknown "a range too large to enumerate"
            else pure (.set ((List.range (b - a + 1).toNat).map fun (i : Nat) => .int (a + i)))
  | _ => none

/-- An operator of one argument applied to its value. -/
def strict1 (o : String) (S : Val) : M Val :=
  match o with
  | "PrintT" => pure (.bool true)   -- TLC: PrintT(out) == TRUE
  | "TLCEval" => pure S              -- TLC: TLCEval(v) == v
  -- TLC: Permutations(S) == {f \in [S -> S] : \A w \in S : \E v \in S : f[v] = w}
  | "Permutations" => match S with
    | .set ks => if (List.range ks.length).foldl (fun n i => n * (i + 1)) 1 > limit then unknown "a set too large to enumerate"
                 else pure (.set ((orders ks).map (.fcn <| ks.zip ·)))
    | _ => if S.isSet then unknown "Permutations of a set not enumerated" else undef "Permutations of a value that is not a set"
  | "~" => .bool <$> (! ·) <$> asBool S
  | "-." => do pure (.int (- (← asInt S)))
  | "DOMAIN" => domain S
  | "UNION" => do
    let members ← asSet S
    if !members.all Val.isSet then unknown "UNION of values whose elements TLA⁺ leaves open" else
    match members.mapM (fun m => match m with | .set l => some l | _ => none) with
    | some ls => c.mkSet ls.flatten
    | none => pure (.lazy (.union members))
  | "SUBSET" => match S with
    | .set l => if l.length > 16 then pure (.lazy (.subset S))
                else pure (.set (l.foldr (fun v acc => acc ++ acc.map (fun s => match s with
                  | .set m => .set (v :: m) | s => s)) [.set []]))
    | _ => if S.isSet then pure (.lazy (.subset S)) else unknown "SUBSET of a value whose elements TLA⁺ leaves open"
  | "Seq" => match S with
    | .set [] => pure (.set [tuple []])
    | _ => if S.isSet then pure (.lazy (.seq S)) else unknown "Seq of a value whose elements TLA⁺ leaves open"
  | "Cardinality" => match S with
    -- Its distinct values, each known `=` to itself: one value, however
    -- deeply it is kept unevaluated.
    | .set l => do
      let m ← c.distinct l
      let _ ← m.mapM fun u => c.eq u u
      pure (.int m.length)
    | .lazy s => if s.infinite then undef "the cardinality of an infinite set"
                 else if S.isSet then .int <$> c.O.card c.eq (c.mem · S)
                 else undef "Cardinality of a value that is not a set"
    | _ => undef "Cardinality of a value that is not a set"
  -- an `\E` of FiniteSets: a Boolean, where TLA⁺ leaves it open too
  | "IsFiniteSet" => boolean <| match S with
    | .set _ => pure (.bool true)
    | .lazy s => if s.infinite then pure (.bool false)
                 else if S.isSet then .bool <$> c.O.finite c.eq (c.mem · S)
                 else undef "IsFiniteSet of a value that is not a set"
    | _ => undef "IsFiniteSet of a value that is not a set"
  -- Sequences.
  -- a string is a sequence of characters
  | "Len" => match S with
    | .str t => pure (.int t.length)
    | _ => do pure (.int (← seqArg S).length)
  | "Head" => c.app S (.int 1)
  | "Tail" => do
    match ← seqArg S with
    | [] => undef "Tail of the empty sequence"
    | _ :: rest => pure (tuple rest)
  | _ => unknown s!"the operator {o} with 1 arguments"

/-- An operator of two arguments applied to their values. -/
def strict2 (o : String) (A B : Val) : M Val :=
  match o with
  -- TLC: Print(out, val) == val, and Assert(val, out) TRUE where val is.
  | "Print" => pure B
  | "Assert" => do if ← asBool A then pure (.bool true) else undef "Assert of FALSE"
  | "/\\" | "\\/" | "=>" => .bool <$> connective o (asBool A) (asBool B)
  | "<=>" => do let x ← asBool A; let y ← asBool B; pure (.bool (x == y))
  | "=" => .bool <$> c.eq A B
  | "#" => .bool <$> (! ·) <$> c.eq A B
  | "\\in" => .bool <$> c.mem A B
  | "\\notin" => .bool <$> (! ·) <$> c.mem A B
  | "\\subseteq" => .bool <$> c.subseteq A B
  | "\\subset" => do pure (.bool ((← c.subseteq A B) && !(← c.eq A B)))
  | "\\supseteq" => .bool <$> c.subseteq B A
  | "\\supset" => do pure (.bool ((← c.subseteq B A) && !(← c.eq A B)))
  | "app" => c.app A B
  | "\\cup" => match A, B with
    | .set a, .set b => c.mkSet (a ++ b)
    | _, _ => if A.isSet && B.isSet then pure (.lazy (.cup A B)) else unknown "\\cup of a value whose elements TLA⁺ leaves open"
  | "\\cap" => match A, B with
    | .set a, _ => do c.mkSet (← a.filterM (c.mem · B))
    | _, .set b => do c.mkSet (← b.filterM (c.mem · A))
    | _, _ => if A.isSet && B.isSet then pure (.lazy (.diff A (.lazy (.diff A B))))
              else unknown "\\cap of a value whose elements TLA⁺ leaves open"
  | "\\" => match A with
    | .set a => do if !B.isSet then unknown "\\ of a value whose elements TLA⁺ leaves open" else c.mkSet (← a.filterM fun v => (! ·) <$> c.mem v B)
    | _ => if A.isSet && B.isSet then pure (.lazy (.diff A B)) else unknown "\\ of a value whose elements TLA⁺ leaves open"
  | "->" => c.funSet A B
  | "Append" => do pure (tuple ((← seqArg A) ++ [B]))
  | "\\o" => match A, B with
    | .str a, .str b => pure (.str (a ++ b))
    | _, _ => do pure (tuple ((← seqArg A) ++ (← seqArg B)))
  -- TLC: d :> e == [x \in {d} |-> e], and f @@ g, f's where both map.
  | ":>" => pure (.fcn [(A, B)])
  | "@@" => match A, B with
    | .fcn a, .fcn b => do
      let rest ← b.filterM fun (k, _) => (! ·) <$> anyOf (a.map fun (k', _) => c.eq k k')
      pure (.fcn (a ++ rest))
    | _, _ => if A.isFcn && B.isFcn then unknown "@@ of a function not enumerated"
              else unknown "@@ of a value whose domain TLA⁺ leaves open"
  | _ => match arith o with
    | some f => do f (← asInt A) (← asInt B)
    | none => unknown s!"the operator {o}"

/-- An operator applied to the values of its arguments. -/
def strict (o : String) (vs : List Val) : M Val :=
  match o, vs with
  | "{}", _ => c.mkSet vs
  | "<<>>", _ => pure (tuple vs)
  | "\\X", _ => product vs
  | _, [a] => c.strict1 o a
  | _, [a, b] => c.strict2 o a b
  | "SubSeq", [s, m, n] => do
    -- `[i \in 1..(1+n-m) |-> s[i+m-1]]`, of any `s`: a function, whose
    -- domain need not be `1..Len(s)`, or anything, where `1..(1+n-m)` is empty
    let m ← asInt m
    let n ← asInt n
    let k := (1 + n - m).toNat
    tuple <$> mapRange (fun (i : Nat) => part (c.app s (.int (i + m)))) 0 k
  | _, _ => unknown s!"the operator {o} with {vs.length} arguments"

/-- A state variable's value: in the next state, under a prime. -/
def var (σ : St) (x : String) : M Val :=
  if σ.primed then match σ.nxt with
    | some t => match t.lookup x with
      | some v => pure v
      | none => unknown s!"the variable {x} in a state that does not give it"
    | none => undef s!"{x}' where there is no next state"
  else match σ.cur.lookup x with
    | some v => pure v
    -- a state not given (TLA⁺ has no variable where there is none), or
    -- one not complete yet, as enumeration gives (`Manyanlib/Ref/Gen.lean`)
    | none => unknown s!"the variable {x} in a state that does not give it"

/-- An argument for a parameter: an operator for `LAMBDA` or an
operator's name, else the expression, evaluated where it is used. -/
def arg (ρ : Env) : Expr → Def
  | .lambda ps e => .op ps e ρ
  | e@(.name g) => match ρ.lookup g <|> c.w.defs.lookup g with
    | some d@(.op (_ :: _) _ _) => d
    | _ => .expr e ρ
  | e => .expr e ρ

/-- What a name stands for, or `none` for a variable or a built-in. -/
def lookup (ρ : Env) (x : String) : Option Def := ρ.lookup x <|> c.w.defs.lookup x

/-- The bounded quantifier an unbounded one is, where `$any` is no definition's name nor a variable's. -/
def unbind (ρ : Env) (b : Binder) (x : String) (s body : Expr) : Option Expr :=
  match b with
  | .all | .ex | .choose =>
    if (c.lookup ρ "$any").isNone && !c.w.vars.contains "$any" then unbind? b x s body else none
  | _ => none

/-- The operators `strict` knows. Of any other, ref knows no value,
whatever its arguments' are. -/
def strictOps : List String :=
  ["{}", "<<>>", "\\X", "SubSeq",
   "PrintT", "TLCEval", "Permutations", "~", "-.", "DOMAIN", "UNION", "SUBSET", "Seq", "Cardinality",
   "IsFiniteSet", "Len", "Head", "Tail",
   "Print", "Assert", "/\\", "\\/", "=>", "<=>", "=", "#", "\\in", "\\notin", "\\subseteq", "\\subset",
   "\\supseteq", "\\supset", "app", "\\cup", "\\cap", "\\", "->", "Append", "\\o", ":>", "@@",
   "+", "-", "*", "\\div", "%", "^", "<", ">", "<=", ">=", ".."]

/-- `e` is of constant level, `n` bounding the definitions expanded: it
mentions no variable, no name not defined but TLA⁺'s sets, and no
operator but those whose value is the same in every state. -/
def constLevel : Nat → Env → Expr → Bool
  | 0, _, _ => false
  | _ + 1, _, .bool _ | _ + 1, _, .int _ | _ + 1, _, .str _ => true
  | n + 1, ρ, .name x => match c.lookup ρ x with
    | none => !c.w.vars.contains x && ["Nat", "Int", "STRING", "BOOLEAN"].contains x
    | some (.val _) => true
    | some (.expr d ρ') | some (.op [] d ρ') => constLevel n ρ' d
    | some (.op ..) => false
  | n + 1, ρ, .op o args => match c.lookup ρ o with
    -- not of an operator whose body names a recursive one (its own, too),
    -- which TLA⁺ fixes only where expanding it ends (`Ref.Spec.Model.knot`)
    | some (.op ps d ρ') => ps.length == args.length && !mentions? o d &&
        constLevel n (ps.zip (args.map (c.arg ρ)) ++ ρ') d &&
        !(namesIn d).any (loops? c.w.defs)
    | some _ => false
    | none => (o == "IF" || strictOps.contains o) && args.all (constLevel n ρ)
  | _ + 1, _, _ => false

/-- `UNCHANGED e`, that is `e' = e`: TRUE of a constant `e`, whose
value, whatever it is, priming leaves alone. -/
def unchanged (σ : St) (ρ : Env) (e : Expr) : M Bool := do
  if σ.primed then undef "UNCHANGED under a prime" else
  if c.constLevel 100 ρ e then pure true else
  c.eq (← c.ev (.mk σ.cur σ.nxt true) ρ e) (← c.ev σ ρ e)

/-- `A \cdot B`: a step to `u` through some state `A` allows from the current one and `B` allows to `u`, as
the world's search finds. -/
def cdot (σ : St) (ρ : Env) (a b : Expr) : M Val :=
  if σ.primed then unknown "A \\cdot B primed" else
  match c.w.cdot with
  | none => unknown "A \\cdot B without a search"
  | some f => c.whole σ "A \\cdot B where the next state is not complete yet" fun σ => match σ.nxt with
    | some u => .bool <$> f σ.cur u ρ a b
    | none => unknown "A \\cdot B without a next state"

def op (σ : St) (ρ : Env) (o : String) (args : List Expr) : M Val :=
  match c.lookup ρ o, args with
  | some (.op ps body ρ'), _ =>
    if ps.length != args.length then undef s!"{o} applied to {args.length} arguments"
    else c.ev σ (ps.zip (args.map (c.arg ρ)) ++ ρ') body
  | some _, _ => undef s!"{o} applied to arguments, though it takes none"
  -- IF evaluates only the branch it takes.
  | none, [p, a, b] => if o == "IF" then do c.ev σ ρ (if ← guard (c.ev σ ρ p) then a else b)
                       -- an instance's marked action (`Expr.markEnabled`) is the action
                       else if o == "$in" then c.ev σ ρ p
                       else strictOp
  | none, [e] => match o with
    | "'" => if σ.primed then undef "a primed expression primed again"
             else c.ev (.mk σ.cur σ.nxt true) ρ e
    | "UNCHANGED" => do .bool <$> c.unchanged σ ρ e
    -- ENABLED A: some state of the universe is a next state A allows.
    -- (ENABLED A)': ENABLED A where the next state is the current one.
    | "ENABLED" => if σ.primed then c.whole σ "ENABLED primed where the next state is not complete yet" fun σ =>
        match σ.nxt with
        | some t => c.ev (.mk t none false) ρ (.op "ENABLED" [e])
        | none => undef "ENABLED primed where there is no next state"
      else
      -- TRUE where a state of the universe allows `A`; else as `A` allows any
      -- state (`w.enabled`), which one outside the universe may (§16.2.3).
      -- An instance's `ENABLED` primes its own variables, which the universe has not.
      let any : M Val := match c.w.enabled with
        | some f => .bool <$> f σ.cur ρ e
        | none => unknown "ENABLED without a universe of states"
      match c.w.states with
      | some ts => if e.marked then any else do
        if ← anyOf (ts.map fun t => c.ev (.mk σ.cur (some t) false) ρ e >>= asBool) then pure (.bool true) else any
      | none => any
    | "[]" | "<>" => unknown "a temporal formula where a value is needed"
    | _ => strictOp
  | none, [a, v] => match o with
    -- Every expression has a value, if one TLA⁺ leaves open: `e = e`.
    | "=" | "#" => if a.same v then pure (.bool (o == "=")) else
      -- Two values TLA⁺ leaves open may be one: `1 \div 0` and `CHOOSE x \in {} : TRUE`
      -- are each the CHOOSE of a predicate never true, so equal.
      predicate o <| bothOpen (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ v)) fun x y => do
        c.strict o (← [x, y].mapM c.force)
    -- [A]_v is A \/ v' = v, <<A>>_v A /\ v' # v: a step that keeps v decides it.
    | "[A]_" => .bool <$> connective "\\/" (c.ev σ ρ a >>= asBool) (c.unchanged σ ρ v)
    | "<<A>>_" => .bool <$>
      connective "/\\" (c.ev σ ρ a >>= asBool) ((! ·) <$> c.unchanged σ ρ v)
    | "\\cdot" => c.cdot σ ρ a v
    | "~>" | "WF_" | "SF_" => unknown "a temporal formula where a value is needed"
    -- `FALSE /\ e` is FALSE, `TRUE \/ e` TRUE: a side that decides it decides it.
    | "/\\" | "\\/" | "=>" => .bool <$>
      connective o (c.ev σ ρ a >>= asBool) (c.ev σ ρ v >>= asBool)
    | _ => strictOp
  | none, _ => strictOp
where
  -- A function applied is not forced: a recursive one applies itself.
  strictOp := if !strictOps.contains o then unknown s!"the operator {o}" else predicate o do
    let vs ← args.mapM fun a => operand o (c.ev σ ρ a)
    c.strict o (← if o == "app" then pure vs else vs.mapM c.force)

def eval (σ : St) (ρ : Env) : Expr → M Val
  | .bool b => pure (.bool b)
  | .int n => pure (.int n)
  | .str s => pure (.str s)
  | .name x => match c.lookup ρ x with
    | some (.val v) => pure v
    | some (.expr d ρ') => c.ev σ ρ' d
    | some (.op [] d ρ') => c.ev σ ρ' d
    | some (.op ..) => undef s!"the operator {x} without its arguments"
    | none => if c.w.vars.contains x then var σ x else constant x
  | .op o args => c.op σ ρ o args
  | .lambda .. => unknown "LAMBDA where a value is needed: an operator manyan-sem does not know"
  | .bind b x s body => match c.unbind ρ b x s body with
    | some e => c.ev σ ρ e
    | none => do c.binder σ ρ b x (← c.ev σ ρ s >>= c.force) body
  | .record fields => do c.mkFcn (← fields.mapM fun (f, e) => do pure (.str f, ← part (c.ev σ ρ e)))
  | .recordSet fields => do recordSet (← fields.mapM fun (f, e) => do pure (f, ← c.ev σ ρ e))
  | .except f updates => do
    updates.foldlM (fun v (path, e) => do c.update σ ρ v (← path.mapM (c.ev σ ρ)) e) (← c.ev σ ρ f >>= c.force)
  | .letIn x ps d body => c.ev σ ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .case arms other => do
    let guards ← arms.mapM fun (p, _) => guard (c.ev σ ρ p)
    let taken := (arms.zip guards).filter (·.2) |>.map (·.1.2)
    match taken, other with
    | [], some e => c.ev σ ρ e
    | [], none => undef "CASE with no true guard"
    | [e], _ => c.ev σ ρ e
    | e :: es, _ => do
      -- CASE is a CHOOSE among the values of the true arms.
      let v ← c.ev σ ρ e
      if ← allOf ((← es.mapM (c.ev σ ρ)).map (c.eq v)) then pure v
      else unknown "CASE among true arms of different values: that is the choice function's"

/-- `v \in S`. -/
def member (v : Val) : Val → M Bool
  | .set l => anyOf (l.map (c.eq v))
  | .lazy s => match s with
    -- A value of another kind may be one, as TLA⁺ leaves open: `apart`;
    -- a model value is not (`modelApart`).
    | .nat => match v with | .int n => pure (n ≥ 0) | .model _ => pure false | _ => c.O.apart "\\in Nat of a value that is not a number"
    | .int => match v with | .int _ => pure true | .model _ => pure false | _ => c.O.apart "\\in Int of a value that is not a number"
    | .string => match v with
      -- TLAPS has a character a pair of nibbles: of a byte
      | .str t => if t.toList.all (·.toNat < 256) then pure true
                  else unknown "\\in STRING of a string with a character TLAPS has no pair of nibbles for"
      | .fcn [] => pure true   -- `<<>>` is `""`
      | v =>
        let r := c.O.apart "\\in STRING of a value that is not a string"
        if v.isFcn then soft "a function, which TLAPS has a string if a sequence of pairs of nibbles" r else r
    | .filter S x p ρ σ => do
      if !(← c.mem v S) then return false
      c.ev σ ((x, .val v) :: ρ) p >>= asBool
    | .cup A B => anyOf [c.mem v A, c.mem v B]
    | .diff A B => do pure ((← c.mem v A) && !(← c.mem v B))
    | .union sets => anyOf (sets.map (c.mem v))
    | .subset S => if v.isSet then c.subseteq v S else c.O.apart "\\in SUBSET S of a value that is not a set"
    -- A recursive function on an enumerated set is as its graph, which
    -- these sets need: a value is forced only here.
    | .product fs => do
      let v ← c.force v
      match v.seq? with
      | some l => if l.length == fs.length then allOf ((l.zip fs).map fun (x, F) => c.mem x F) else pure false
      | none => c.notFcn v
    | .seq S => do
      let v ← c.force v
      match v.seq? with
      | some l => allOf (l.map (c.mem · S))
      | none => c.notFcn v
    | .funSet A B => if !v.isFcn then c.notFcn v else do
      if !(← c.eq (← domain v) A) then return false
      c.all A fun k => do c.mem (← c.app v k) B
    | .recordSet fields => do
      let v ← c.force v
      match v with
      | .fcn g => do
        if !(← c.eq (.set (g.map Prod.fst)) (.set (fields.map (Val.str ·.1)))) then return false
        allOf (fields.map fun (f, S) => do c.mem (← c.app v (.str f)) S)
      | _ => c.notFcn v
    | .fcn .. => c.O.apart "\\in a function"
  | _ => c.O.apart "\\in a value that is not a set"

/-- A string is a sequence of characters, which TLA⁺ leaves open
(*Specifying Systems* 16.1.10): it differs from a function enumerated
with another number of keys or a key a number outside its domain. -/
def strDiffers : Val → Val → Bool
  | .str s, .fcn g | .fcn g, .str s =>
    g.length != s.length || g.any fun (k, _) => match k with | .int i => i < 1 || s.length < i | _ => false
  | _, _ => false

/-- A model value and a value of another kind, enumerated: as TLC has
them, a model value is no other value (`Spec.Model.Fresh`). -/
def modelApart : Val → Val → Bool
  | .model _, .lazy _ | .lazy _, .model _ | .model _, .model _ => false
  | .model _, _ | _, .model _ => true
  | _, _ => false

/-- `a = b` for values of different kinds, as a string and a set, which
TLA⁺ leaves open: `apart`. A string is a function to TLAPS, so equal to
one whose values are its characters, each the pair of its nibbles. -/
def kinds (a b : Val) : M Bool :=
  if strDiffers a b || modelApart a b then pure false else
  let r := c.O.apart "= between values of different kinds"
  if a.isStr && b.isFcn || b.isStr && a.isFcn then
    soft "a string and a function, which TLAPS has equal if its values are the characters" r
  else r

theorem kinds_false {a b r} (h : ∀ why r, c.O.apart why = .ok r → r = false) (e : c.kinds a b = .ok r) :
    r = false := by
  unfold kinds at e; split at e
  · cases e; rfl
  · dsimp only at e
    by_cases hc : (a.isStr && b.isFcn || b.isStr && a.isFcn) = true
    · rw [if_pos hc] at e; exact h _ _ (soft_ok e)
    · rw [if_neg hc] at e; exact h _ _ e

theorem kinds_of {a b} (h : ∀ why, c.O.apart why = .ok false) : c.kinds a b = .ok false := by
  unfold kinds; simp [h, pure, Except.pure]

/-- `a = b`: extensional, and unspecified between values of different
kinds. -/
def equal (a b : Val) : M Bool :=
  match a, b with
  | .bool x, .bool y => pure (x == y)
  | .int x, .int y => pure (x == y)
  | .str x, .str y => pure (x == y)
  | .model x, .model y => pure (x == y)
  | .set x, .set y =>
    -- Sets whose elements, with nothing kept unevaluated, each differ from
    -- the others' have as many members: of different sizes, they differ,
    -- whatever TLA⁺ leaves open about the members, as `{1} = SUBSET {1, 2}`,
    -- which compares 1 with {} and {1}.
    -- Telling the elements apart takes a pair of each: it waits for the
    -- members, of which one not in the other set is enough.
    let apart (l : List Val) := allOf ((pairs l).map fun (u, v) => (! ·) <$> c.eq u v)
    let sizes (_ : Unit) : M Bool := if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
      if ← apart x then (! ·) <$> apart y else pure true
    allOfLazy sizes ((x.map fun u (_ : Unit) => c.mem u b) ++ (y.map fun u (_ : Unit) => c.mem u a))
  | .fcn x, .fcn y => do
    if !(← c.eq (.set (x.map Prod.fst)) (.set (y.map Prod.fst))) then return false
    allOf (x.map fun (k, v) => do c.eq v (← part (c.app b k)))
  | _, _ =>
    if a.isFcn && b.isFcn then do
      if !(← c.eq (← domain a) (← domain b)) then return false
      c.all (← domain a) fun k => do c.eq (← part (c.app a k)) (← part (c.app b k))
    else if a.isSet && b.isSet then
      match a, b with
      | .lazy s, .set _ | .set _, .lazy s => if s.infinite then pure false else c.O.same (c.mem · a) (c.mem · b)
      | _, _ => c.O.same (c.mem · a) (c.mem · b)
    else c.kinds a b

/-- The value a function's graph maps `a` to. -/
def lookupIn (a : Val) : List (Val × Val) → M Val
  | [] => undef "a function applied outside its domain"
  | (k, v) :: g => do if ← c.eq a k then pure v else lookupIn a g

/-- `f[a]`. -/
def apply (f a : Val) : M Val :=
  match f with
  | .fcn g => c.lookupIn a g
  | .lazy (.fcn S x e ρ σ) => do
    -- `$self` is the function, in the body of a recursive definition.
    if ← c.mem a S then c.ev σ ((x, .val a) :: ("$self", .val f) :: ρ) e
    else undef "a function applied outside its domain"
  | .str s => do
    if ← c.mem a (← domain (.str s)) then unknown "a character of a string, which TLAPS has as the pair of its nibbles"
    else undef "a function applied outside its domain"
  | _ => undef "application of a value that is not a function"

end Ctx

def tie (O : Oracle) (w : World) : Nat → Ctx
  | 0 =>
    let deep {α} : M α := unknown "an expression nested too deep"
    { O, w, ev := fun _ _ _ => deep, mem := fun _ _ => deep, eq := fun _ _ => deep, app := fun _ _ => deep }
  | n + 1 =>
    let c := tie O w n
    { O, w, ev := fun σ ρ e => Val.canon <$> c.eval σ ρ e, mem := c.member, eq := c.equal, app := c.apply }

def sem (O : Oracle) (w : World) (n : Nat) (σ : St) (ρ : Env) (e : Expr) : M Val := (tie O w n).ev σ ρ e

/-- Each two of `l`, `=` finds apart. -/
def pairsApart (c : Ctx) : List Val → Bool
  | [] => true
  | a :: l => l.all (fun b => match c.eq a b with | .ok false => true | _ => false) && pairsApart c l

/-- Each function in `v` has arguments `=` finds apart, each two: so a
function maps no element of any model twice (`wf_of_apart`). -/
def Val.apart : Val → Bool
  | .set l => l.attach.all fun ⟨a, _⟩ => a.apart
  | .fcn g => g.attach.all (fun ⟨p, _⟩ => p.1.apart && p.2.apart) &&
      pairsApart (tie Oracle.exec {} 1) (g.map Prod.fst)
  | _ => true
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹p ∈ g›; rcases p with ⟨_, _⟩; simp at *; omega)

end Manyanlib.Ref
