import Manyanlib.Ref.Spec.Den

/-!
# What a temporal formula means

`tden` says what a temporal formula means of a behavior of a model:
`[]` as *Specifying Systems* defines it, `<>`, `~>`, `WF` and `SF` as
Lamport defines them from it, `\EE` and `\AA` as *The Temporal Logic
of Actions* defines them, and `-+->` as *Specifying Systems* does. A part that is not temporal means what `den`
says of the behavior's first step. This file, with `Den.lean` and
`Logic.lean`, is what a reader trusts of a property.

Names are read as `den` reads them: a definition's meaning is made once,
in the scope of those before it, so no expansion has fuel or a depth;
definitions that apply each other, what their finite expansions fix. A
temporal scope gives each name that means a temporal formula what it means
of a behavior, of its arguments; a name bound to no temporal formula is
`none` there, and `den` reads it.

A `CASE` is read as TLA⁺ defines it, `CHOOSE v : (p1 /\ v = e1) \/ ...`
(`caseSat`): the arm's value where its true arms agree, open where they
differ or none is true and there is no `OTHER`.

Where TLA⁺ leaves the value open, `tden` is `False` (so its negation
`True`): a `RECURSIVE` temporal operator no finite expansion fixes; an operator not temporal applied to a
temporal argument; an atom of no Boolean value. Every bridge excludes
these (`tsemOk?`, `valsOk?`, `propAtomOk?`).
-/
namespace Manyanlib.Ref.Spec
universe u

/-- A behavior of a model: a state at each moment. -/
abbrev Behavior (U : Type u) := _root_.Nat → _root_.String → U

/-- A property of behaviors. -/
abbrev TProp (U : Type u) := Behavior U → Prop

/-- What an operator passed as an argument means (TLA⁺'s take only
expressions): of its arguments, as `den` reads them and, those that are
temporal, as `tden` does, a property of behaviors. -/
abbrev TOp (U : Type u) := List (Arg U) → List (Option (TProp U)) → TProp U

/-- What an argument means temporally, as `denArgs` reads it: of an
operator (a `LAMBDA`, or an operator's name), whether it is temporal of
itself and what it means; of an expression, its meaning if it is
temporal; else none. -/
abbrev TArg (U : Type u) := Option (Bool × TOp U)

/-- A temporal expression as an argument. -/
def TArg.ofProp {U : Type u} : Option (TProp U) → TArg U := Option.map fun f => (true, fun _ _ => f)

/-- An argument of an operator passed as one: an expression's meaning. -/
def TArg.prop {U : Type u} : TArg U → Option (TProp U) := Option.map fun (_, g) => g [] []

/-- What a temporal name means: of its arguments, as `den` reads them and,
temporally, as `tden` does, a property of behaviors. -/
abbrev TFn (U : Type u) := List (Arg U) → List (TArg U) → TProp U

/-- A temporal scope's entry: whether the name is temporal of itself (its
parameters, if any, given no temporal formula), and what it means. An
operator with parameters always has one, as its arguments may make it
temporal; a name without, only if it is temporal. -/
abbrev TEntry (U : Type u) := Bool × TFn U

/-- An operator's entry, as an argument: applied to expressions. -/
def TEntry.arg {U : Type u} : TEntry U → Bool × TOp U := fun (k, t) => (k, fun as ts => t as (ts.map TArg.ofProp))

abbrev TScope (U : Type u) := List (_root_.String × Option (TEntry U))

/-- The operators that make a formula temporal. -/
def temporalOps : List _root_.String := ["[]", "<>", "~>", "WF_", "SF_", "\\EE", "\\AA", "-+->"]

/-- `σ` is `τ` with stuttering steps added: each state of `τ` in turn, each
one or more times, finitely many. (`f` is unbounded: a behavior that ends
stuttering forever stretches a `τ` that repeats its last state forever,
as `♮` keeps it.) -/
def Stretches {S : Type _} (σ τ : Nat → S) : Prop :=
  ∃ f : Nat → Nat, f 0 = 0 ∧ (∀ k, f (k + 1) = f k ∨ f (k + 1) = f k + 1) ∧
    (∀ n, ∃ k, f k = n) ∧ ∀ k, σ k = τ (f k)

/-- `♮σ = ♮ρ`: both are one behavior with stuttering steps added. -/
def StutterEq {S : Type _} (σ ρ : Nat → S) : Prop := ∃ τ, Stretches σ τ ∧ Stretches ρ τ

/-- `\EE hs : P`: of the behavior `σ`, `P` of some behavior `r` with `σ`'s
stuttering added and removed (`StutterEq`) and each variable of `hs` given
values of its own, one name at a time (`\EE h, g : P` is `\EE h : \EE g : P`). -/
def hide {U : Type u} (hs : List _root_.String) (P : Behavior U → Prop) (σ : Behavior U) : Prop :=
  match hs with
  | [] => P σ
  | h :: hs => ∃ (r : Behavior U) (v : _root_.Nat → U), StutterEq σ r ∧
      hide hs P fun k x => if x = h then v k else r k x

mutual
/-- `e` is temporal: it applies a temporal operator, or names a temporal
formula, or gives one as an argument (an operator's of its own). -/
def tem {U : Type u} (τ : TScope U) : Expr → Bool
  | .name x => match τ.lookup x with
    | some (some (true, _)) => true
    | _ => false
  | .op o args => temporalOps.contains o || (match τ.lookup o with
    | some (some (true, _)) => true
    | _ => false) || temList τ args
  | .bind _ x s body => tem τ s || tem ((x, none) :: τ) body
  | .letIn x ps d body => tem (ps.map ((·, none)) ++ τ) d || tem ((x, none) :: τ) body
  | .lambda ps body => tem (ps.map ((·, none)) ++ τ) body
  | .case arms o => temArms τ arms || (match o with
    | some e => tem τ e
    | none => false)
  | _ => false
  termination_by structural e => e

def temList {U : Type u} (τ : TScope U) : List Expr → Bool
  | [] => false
  | e :: es => tem τ e || temList τ es
  termination_by structural l => l

def temArms {U : Type u} (τ : TScope U) : List (Expr × Expr) → Bool
  | [] => false
  | (p, e) :: as => tem τ p || tem τ e || temArms τ as
  termination_by structural l => l
end

/-- A formula not temporal applies neither `\EE` nor `\AA`. -/
theorem tem_op_ne {τ : TScope U} {o : _root_.String} {args : List Expr} (h : tem τ (.op o args) = false) :
    o ≠ "\\EE" ∧ o ≠ "\\AA" := by
  unfold tem at h
  simp only [Bool.or_eq_false_iff] at h
  constructor <;> rintro rfl <;> simp [temporalOps] at h

/-- Whether `ENABLED A` where an instance marks `A` (`enabledMarks`) is
`e`, or one of the parts of `e` joined by `~`, `/\`, `\/`, `=>` and `<=>`. -/
def marksIn : Expr → Bool
  | .op "ENABLED" [y] => (enabledMarks y).isSome
  | .op "~" [a] => marksIn a
  | .op "/\\" [a, c] | .op "\\/" [a, c] | .op "=>" [a, c] | .op "<=>" [a, c] => marksIn a || marksIn c
  | _ => false

namespace Model
variable {U : Type u} (M : Model U)

/-- `e` is true at the moment `m`, as `den` reads it; but `ENABLED A`
where an instance marks `A` (`enabledMarks`, as `Expr.markAt` writes
it), as Specifying Systems has `I!(ENABLED A)` (§17.8): `ENABLED` of `A`'s
twin `t`, each variable `x` the instance takes as its own valued `z` in
the current state, as `atomIn` reads it. So too one in a larger atom, if
only `~`, `/\`, `\/`, `=>` and `<=>` join it to the rest (`marksIn`): they
are read as connectives of the parts, which `den` reads as those of the
atom's. One deeper (under a quantifier, `IF`, `CASE` or an operator
applied to it) `den` reads with a value TLAPS's axioms leave open, which
is sound but not complete, and the bridges exclude it (#289). -/
def atomAt (ρ : Scope U) (e : Expr) (m : Moment U) : Prop :=
  match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => ∃ n, M.holds (M.den ρ t
        { cur := fun x => match xs.lookup x with
            | some z => M.den ρ (.name z) m
            | none => m.cur x,
          nxt := n })
    | none => M.holds (M.den ρ e m)
  | .op "~" [a] => if marksIn a then ¬ atomAt ρ a m else M.holds (M.den ρ e m)
  | .op "/\\" [a, c] => if marksIn a || marksIn c then atomAt ρ a m ∧ atomAt ρ c m else M.holds (M.den ρ e m)
  | .op "\\/" [a, c] => if marksIn a || marksIn c then atomAt ρ a m ∨ atomAt ρ c m else M.holds (M.den ρ e m)
  | .op "=>" [a, c] => if marksIn a || marksIn c then (atomAt ρ a m → atomAt ρ c m) else M.holds (M.den ρ e m)
  | .op "<=>" [a, c] => if marksIn a || marksIn c then (atomAt ρ a m ↔ atomAt ρ c m) else M.holds (M.den ρ e m)
  | _ => M.holds (M.den ρ e m)

/-- `e` is true of `b`'s first step. -/
def atom (ρ : Scope U) (e : Expr) (b : Behavior U) : Prop := M.atomAt ρ e ⟨b 0, b 1, false⟩

/-- An atom in which no instance marks `ENABLED` is what `den` says of the first step. -/
theorem atom_plain {ρ : Scope U} {e : Expr} (h : marksIn e = false) (b : Behavior U) :
    M.atom ρ e b ↔ M.holds (M.den ρ e ⟨b 0, b 1, false⟩) := by
  unfold atom atomAt
  split
  · next y => cases hm : enabledMarks y <;> simp_all [marksIn]
  · next a => simp_all [marksIn]
  · next a c => simp_all [marksIn]
  · next a c => simp_all [marksIn]
  · next a c => simp_all [marksIn]
  · next a c => simp_all [marksIn]
  · exact Iff.rfl

/-- `u` is in the bound `s` of a quantifier, as `den` reads it at `b`'s
first step: any value, where `s` is `$any` (an unbounded one). -/
def inBound (ρ : Scope U) (s : Expr) (u : U) (b : Behavior U) : Prop :=
  s = .name "$any" ∨ M.holds (M.mem u (M.den ρ s ⟨b 0, b 1, false⟩))

/-- `CASE p1 -> e1 [] ... [] pn -> en [] OTHER -> o`, as TLA⁺ defines it
(CaseExpressions.thy): the value the choice function picks among the true
arms (and `OTHER`, where no guard is true), each arm as the truth value it
means of the behavior. It is the arm's value where one guard, or every
true arm, says the same; open (as `CHOOSE x : FALSE` is) where the true
arms differ, or none is true and there is no `OTHER`. -/
def caseSat (arms : List (Prop × Prop)) (other : Option Prop) : Prop :=
  let ps := M.tuple (arms.map (M.ofProp ·.1))
  let es := M.tuple (arms.map (M.ofProp ·.2))
  M.holds (match other with
    | none => M.Case ps es
    | some o => M.CaseOther ps es (M.ofProp o))

/-- An operator's parameters bound to its arguments' temporal meanings;
one given none, or no argument, is not temporal. -/
def bindTemporal : List _root_.String → List (TArg U) → TScope U
  | [], _ => []
  | p :: ps, t :: ts => (p, t.map fun (k, f) => (k, fun as us => f as (us.map TArg.prop))) :: bindTemporal ps ts
  | p :: ps, [] => (p, none) :: bindTemporal ps []

/-- The entry of `x(ps) == d` above `ρ` and `τ`, `r ρ τ` what `d` means
there. An operator's: whether `d` is temporal of itself, and, of its
arguments, `d` read by `r` where they make it temporal, else its atom.
A name's, if `d` is temporal: its meaning. -/
def entry (ρ : Scope U) (τ : TScope U) : List _root_.String → Expr → (Scope U → TScope U → TProp U) →
    Option (TEntry U)
  | [], d, r => if tem τ d then some (true, fun _ _ => r ρ τ) else none
  | ps@(_ :: _), d, r => some (tem (ps.map ((·, none)) ++ τ) d, fun as ts =>
    if tem (bindTemporal ps ts ++ τ) d then r (M.bindParams ps as ++ ρ) (bindTemporal ps ts ++ τ)
    else M.atom (M.bindParams ps as ++ ρ) d)

/-- The temporal operators and the propositional ones, of their
arguments `args` and those arguments' meanings: `WF` and `SF` read theirs
as atoms, as `IF` its condition; an instance's mark on the action
(`markEnabled`) is for `ENABLED` alone. -/
def tprim (ρ : Scope U) : _root_.String → List Expr → List (TProp U) → TProp U
  | "~", _, [a] => fun b => ¬ a b
  | "/\\", _, [a, g] => fun b => a b ∧ g b
  | "\\/", _, [a, g] => fun b => a b ∨ g b
  | "=>", _, [a, g] => fun b => a b → g b
  | "<=>", _, [a, g] => fun b => (a b ↔ g b)
  | "[]", _, [a] => fun b => ∀ i, a fun k => b (i + k)
  -- `<>F == ~[]~F`
  | "<>", _, [a] => fun b => ¬ ∀ i, ¬ a fun k => b (i + k)
  -- `F ~> G == [](F => <>G)`
  | "~>", _, [a, g] => fun b => ∀ i, a (fun k => b (i + k)) → ¬ ∀ j, ¬ g fun k => b (i + (j + k))
  -- `WF_v(A) == []([]ENABLED <<A>>_v => <><<A>>_v)`
  | "WF_", [v, a], _ => fun b => ∀ i, (∀ j, M.atom ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ¬ ∀ j, ¬ M.atom ρ (.op "<<A>>_" [a.unmark, v]) fun k => b (i + (j + k))
  -- `SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v`
  | "SF_", [v, a], _ => fun b => (∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ∀ i, ¬ ∀ j, ¬ M.atom ρ (.op "<<A>>_" [a.unmark, v]) fun k => b (i + (j + k))
  -- `F -+-> G`, *Specifying Systems* §16.2.4 (`WhilePlus`, `Open.lean`): `F` true of a prefix is `F` true of
  -- some behavior that starts with it
  | "-+->", _, [a, g] => fun b => (a b → g b) ∧
      ∀ n, (∃ t : Behavior U, (∀ i < n, t i = b i) ∧ a t) → ∃ t : Behavior U, (∀ i < n + 1, t i = b i) ∧ g t
  | "IF", [p, _, _], [_, a, g] => fun b => (M.atom ρ p b → a b) ∧ (¬ M.atom ρ p b → g b)
  | _, _, _ => fun _ => False

/-- An argument's temporal meaning, as `denArgs` reads it: a `LAMBDA` or an
operator's name is an operator, `tb ρ τ` what the `LAMBDA`'s body means;
an expression is its meaning `te`, if it is temporal. -/
def targ (ρ : Scope U) (τ : TScope U) (e : Expr) (te : TProp U) (tb : Scope U → TScope U → TProp U) : TArg U :=
  let t : TArg U := if tem τ e then some (true, fun _ _ => te) else none
  match e with
  | .lambda ps body => (M.entry ρ τ ps body tb).map TEntry.arg
  | .name g => match ρ.lookup g with
    | some (.op _) => (τ.lookup g).join.map TEntry.arg
    | _ => t
  | _ => t

/-- The scope that reads each name of `hs` as the variable it is. -/
def hidden (hs : List _root_.String) (ρ : Scope U) : Scope U := hs.map (fun h => (h, Meaning.exp (M.free h))) ++ ρ

mutual
/-- What the temporal formula `e` means of the behavior `b`, its names
read in `ρ` and, those that are temporal, in `τ`. -/
noncomputable def tden (ρ : Scope U) (τ : TScope U) (e : Expr) (b : Behavior U) : Prop :=
  match e with
  | .name x => match τ.lookup x with
    | some (some (true, t)) => t [] [] b
    | _ => M.atom ρ (.name x) b
  -- `\EE h : F`, as Lamport defines it (`Hidden`, `Open.lean`); `h` is a variable of `F`
  | .op "\\EE" [.lambda hs body] => hide hs (tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) body) b
  -- `\AA h : F` is `~\EE h : ~F`
  | .op "\\AA" [.lambda hs body] => ¬ hide hs (fun b => ¬ tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) body b) b
  | .op o args => if !tem τ (.op o args) then M.atom ρ (.op o args) b else match τ.lookup o with
    | some (some (_, t)) => tdenArgs ρ τ args fun ts => t (M.denArgs ρ args) ts b
    | some none => False
    | none => tdenList ρ τ args fun ps => M.tprim ρ o args ps b
  | .bind .all x s body => if !tem τ (.bind .all x s body) then M.atom ρ (.bind .all x s body) b else
      ∀ u, M.inBound ρ s u b →
        tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) body b
  | .bind .ex x s body => if !tem τ (.bind .ex x s body) then M.atom ρ (.bind .ex x s body) b else
      ∃ u, M.inBound ρ s u b ∧
        tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) body b
  | .letIn x ps d body => if !tem τ (.letIn x ps d body) then M.atom ρ (.letIn x ps d body) b else
    let ρ' := if ps.isEmpty then (x, .exp (M.den ρ d)) :: ρ
      else (x, .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ
    tden ρ' ((x, M.entry ρ τ ps d fun ρ τ => tden ρ τ d) :: τ) body b
  | .case arms other => if !tem τ (.case arms other) then M.atom ρ (.case arms other) b else
    tdenArms ρ τ arms b fun gs => tdenOther ρ τ other b (M.caseSat gs)
  | e => if !tem τ e then M.atom ρ e b else False
  termination_by structural e

/-- `k` of the arguments' meanings. (The list is given to `k`, so that
this is a `Prop`, as `tden` is.) -/
noncomputable def tdenList (ρ : Scope U) (τ : TScope U) : List Expr → (List (TProp U) → Prop) → Prop
  | [], k => k []
  | e :: es, k => tdenList ρ τ es fun ps => k (tden ρ τ e :: ps)
  termination_by structural l => l

/-- `k` of the arguments' temporal meanings (`targ`). -/
noncomputable def tdenArgs (ρ : Scope U) (τ : TScope U) : List Expr → (List (TArg U) → Prop) → Prop
  | [], k => k []
  | e :: es, k => tdenArgs ρ τ es fun ts => k (M.targ ρ τ e (tden ρ τ e) (fun ρ τ => tdenLam ρ τ e) :: ts)
  termination_by structural l => l

/-- What a `LAMBDA`'s body means, in `ρ` and `τ`; another expression's
nothing. -/
noncomputable def tdenLam (ρ : Scope U) (τ : TScope U) (e : Expr) (b : Behavior U) : Prop :=
  match e with
  | .lambda _ body => tden ρ τ body b
  | _ => False
  termination_by structural e

/-- `k` of `CASE`'s arms: whether each guard holds of `b`, and what its arm
means of it. -/
noncomputable def tdenArms (ρ : Scope U) (τ : TScope U) : List (Expr × Expr) → Behavior U → (List (Prop × Prop) → Prop) → Prop
  | [], _, k => k []
  | (p, e) :: as, b, k => tdenArms ρ τ as b fun gs => k ((M.atom ρ p b, tden ρ τ e b) :: gs)
  termination_by structural l => l

/-- `k` of what `CASE`'s `OTHER` arm means of `b`, if it has one. -/
noncomputable def tdenOther (ρ : Scope U) (τ : TScope U) : Option Expr → Behavior U → (Option Prop → Prop) → Prop
  | none, _, k => k none
  | some o, b, k => k (some (tden ρ τ o b))
  termination_by structural o => o

end

/-- An operator other than `\EE` and `\AA` is read by its scope's entry, else as a connective. -/
theorem tden_op {ρ : Scope U} {τ : TScope U} {o : _root_.String} {args : List Expr} {b : Behavior U}
    (ho : o ≠ "\\EE" ∧ o ≠ "\\AA") :
    M.tden ρ τ (.op o args) b = (if !tem τ (.op o args) then M.atom ρ (.op o args) b else match τ.lookup o with
      | some (some (_, t)) => M.tdenArgs ρ τ args fun ts => t (M.denArgs ρ args) ts b
      | some none => False
      | none => M.tdenList ρ τ args fun ps => M.tprim ρ o args ps b) := by
  rw [tden]
  all_goals first
    | rfl
    | exact fun _ _ h _ => absurd h ho.1
    | exact fun _ _ h _ => absurd h ho.2

section
variable {M}

theorem tdenArms_eq {ρ : Scope U} {τ : TScope U} (b : Behavior U) :
    ∀ (l : List (Expr × Expr)) (k : List (Prop × Prop) → Prop), M.tdenArms ρ τ l b k ↔
      k (l.map fun q => (M.atom ρ q.1 b, M.tden ρ τ q.2 b))
  | [], k => by unfold tdenArms; rfl
  | (p, e) :: as, k => by unfold tdenArms; rw [tdenArms_eq b as]; rfl

theorem tdenOther_eq {ρ : Scope U} {τ : TScope U} (b : Behavior U) :
    ∀ (o : Option Expr) (k : Option Prop → Prop), M.tdenOther ρ τ o b k ↔ k (o.map fun e => M.tden ρ τ e b)
  | none, k => by unfold tdenOther; rfl
  | some e, k => by unfold tdenOther; rfl

end

/-- A part `tem` finds not temporal is its atom. -/
theorem tden_quiet {ρ : Scope U} {τ : TScope U} {e : Expr} (h : tem τ e = false) (b : Behavior U) :
    M.tden ρ τ e b ↔ M.atom ρ e b := by
  cases e with
  | name x =>
    unfold tem at h; unfold tden
    split
    · next t ht => rw [ht] at h; cases h
    · rfl
  | op o args => rw [M.tden_op (tem_op_ne h)]; simp only [h]; rfl
  | bind k x s body =>
    cases k <;> (unfold tden; rw [h]; rfl)
  | letIn x ps d body => unfold tden; rw [h]; rfl
  | case arms o => unfold tden; rw [h]; rfl
  | _ => unfold tden; rw [h]; rfl

/-- Entries for the names `ks`, each with whether it is temporal of
itself, its meaning read off `H` by position, from `i`. -/
def treadOff (H : _root_.Nat × List (Arg U) × List (TArg U) × Behavior U → Prop) :
    _root_.Nat → List (_root_.String × Bool) → TScope U
  | _, [] => []
  | i, (x, k) :: ks => (x, some (k, fun as ts b => H (i, as, ts, b))) :: treadOff H (i + 1) ks

/-- Of definitions that may apply each other, `mean τr` their entries
where `τr` gives theirs: which are temporal of themselves. The least
answer `mean` gives back: from none, each pass adds those the last makes
temporal, so as many passes as definitions find it. -/
def tkinds (mean : TScope U → TScope U) : List (_root_.String × Bool) :=
  let pass (ks : List (_root_.String × Bool)) := (mean (treadOff (fun _ => False) 0 ks)).map fun (x, t) =>
    (x, match t with
      | some (true, _) => true
      | _ => false)
  (List.range ((mean []).length + 1)).foldl (fun ks _ => pass ks) ((mean []).map fun (x, _) => (x, false))

/-- What `mean` gives the `a.1`th definition, its names read off `H`, of
the arguments `a.2`. -/
def tknotBody (mean : TScope U → TScope U) (H : _root_.Nat × List (Arg U) × List (TArg U) × Behavior U → Prop)
    (a : _root_.Nat × List (Arg U) × List (TArg U) × Behavior U) : Prop :=
  match (mean (treadOff H 0 (tkinds mean)))[a.1]? with
  | some (_, some (_, t)) => t a.2.1 a.2.2.1 a.2.2.2
  | _ => False

/-- Definitions that may apply each other, as `RECURSIVE` lets them, `mean
τr` their entries where `τr` gives theirs: true where expanding them a
finite number of times makes them so (`fixedAt`), as `knot` gives
values, else false. (`knot` takes a function the definitions give back
where there is one; each such has what expansions fix, where they fix
something, so a property takes that alone.) -/
noncomputable def tknot (mean : TScope U → TScope U) : TScope U :=
  let T (G : _root_.Nat × List (Arg U) × List (TArg U) × Behavior U → ULift.{u} Prop) a : ULift.{u} Prop :=
    ⟨tknotBody mean (fun a => (G a).down) a⟩
  treadOff (fun a => ∃ n v, fixedAt T n a = some v ∧ v.down) 0 (tkinds mean)

/-- The entries of a run `g` of definitions above `τ`, `τr` the run's own,
each definition read in the scope of those before it. -/
noncomputable def trunMean (ρ : Scope U) (τ : TScope U) (g : List (_root_.String × List _root_.String × Expr))
    (τr : TScope U) : TScope U :=
  g.foldl (fun acc (x, ps, d) => (x, M.entry ρ (τr ++ acc ++ τ) ps d fun ρ τ => M.tden ρ τ d) :: acc) []

/-- The temporal scope of definitions `x(ps) == d`, run by run as
`scopeRec` makes theirs (`runsBy`), each in the scope of those before it;
a run whose definitions apply each other by `tknot`. Their other names
are in `ρ`, the module's scope. -/
noncomputable def tscopeOf (ρ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) : TScope U :=
  (runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) Uses defs).foldl (fun τ g =>
    @ite _ (∃ q ∈ g, ∃ y ∈ g.map (·.1), Uses y q) (Classical.propDecidable _)
      (tknot (M.trunMean ρ τ g)) (M.trunMean ρ τ g []) ++ τ) []

/-- What the temporal formula `e` means of `b` in a module whose
definitions are `defs`, its constants' values `κ`, as `sem` reads it. -/
noncomputable def tsem (κ : Scope U) (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr)
    (b : Behavior U) : Prop :=
  let ρ := M.scopeRec (κ ++ M.preludeScope) defs
  M.tden ρ (M.tscopeOf ρ defs) e b

end Model
end Manyanlib.Ref.Spec
