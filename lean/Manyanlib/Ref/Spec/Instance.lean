import Manyanlib.Ref.Spec.Runs

/-!
# What a module means, its instances too

A module means its definitions, each in the scope of what is before it
as written: the definitions the modules it extends export, then its own
definitions and instances, in order (`Module.units`). An instance
`I(p) == INSTANCE N WITH c <- e` defines, for each definition `D(q)` `N`
exports, `I!D(p, q)`: `D` as `N` means it where each constant and
variable `c` of `N` means what `e` means here (by default, what `c`
does), `p` what `I` is given, and the prelude's operators theirs.
Substitution is of meanings, not of text, so the primes and `ENABLED`
inside `D` read `e` at the moment they make: `(I!A)'` and `ENABLED I!A`
are as Specifying Systems §17.8 has them. An `ENABLED A` written in `N`
is read as §17.8 has `I!(ENABLED A)`: `N`'s definitions `A` uses written
out, each primed variable of `N` in it first renamed apart (`twinOf`:
`x'` is `x^j'`, a name of the next state alone, which `ENABLED` binds as
the book's `$x`). Only `N`'s own definitions are
read so: an `ENABLED` in a module `N` extends, or reached through a name
`N` takes from one or from a nested instance, keeps the substituted
reading (`prove` refuses the first and leaves the others open). A
`WF_v(A)` or `SF_v(A)` written in `N` is read as its definition, so that
the `ENABLED <<A>>_v` in it is renamed too and `<<A>>_v` outside it is
substituted: `[]([]ENABLED <<A>>_v => <><<A>>_v)`, and
`[]<>ENABLED <<A>>_v => []<><<A>>_v`. So the book's `ENABLED (x' = 0 /\ y' = 1)` with `x <- z,
y <- z` is `TRUE`; and `C == B(A)`, `B(d) == ENABLED d`, is `I!C`, not
`I!B(I!A)`. A `LOCAL` definition or instance is not exported. A module not in
`mods` is a standard one, whose operators are the prelude's.
-/

namespace Manyanlib.Ref.Spec
namespace Model
variable {U : Type u} (M : Model U)

/-- A module's definitions and instances, as written. -/
def units (m : Module) : List ((_root_.String × List _root_.String × Expr) ⊕ Instance) :=
  (List.range (m.defs.length + 1)).flatMap fun k =>
    (m.instances.filter (·.after == k)).map .inr ++ (m.defs[k]?.map .inl).toList

/-- The constants and variables module `m` declares, and those the modules
it extends do: what an instance of it substitutes. -/
def declared (mods : List Module) : _root_.Nat → Module → List _root_.String
  | 0, _ => []
  | n + 1, m => m.extends_.flatMap (fun x => match mods.find? (·.name == x) with
      | some e => declared mods n e
      | none => []) ++ m.consts ++ m.vars

/-- The variables module `m` declares, and those the modules it extends do. -/
def declaredVars (mods : List Module) : _root_.Nat → Module → List _root_.String
  | 0, _ => []
  | n + 1, m => m.extends_.flatMap (fun x => match mods.find? (·.name == x) with
      | some e => declaredVars mods n e
      | none => []) ++ m.vars

omit M in
/-- `e` with each `ENABLED A` in it, innermost first, as its twin:
`UNCHANGED` and subscripts as the primes they are (`Expr.primesOut`),
then each variable of `xs` under a prime renamed `x^j` (`Expr.primedTo`),
`j` new for each `ENABLED` of the module `of_`, whose name it holds: an
argument may bring in another module's. -/
def twinIn (xs : List _root_.String) (of_ : _root_.String) : Expr → StateM _root_.Nat Expr
  | .op "ENABLED" [a] => do
    let a ← twinIn xs of_ a
    let j ← modifyGet fun k => (k, k + 1)
    pure (.op "ENABLED" [a.primesOut.primedTo xs (toString j ++ "." ++ of_) false])
  | .op o args => .op o <$> args.attach.mapM fun ⟨a, _⟩ => twinIn xs of_ a
  | .bind b x s body => do pure (.bind b x (← twinIn xs of_ s) (← twinIn xs of_ body))
  | .lambda ps body => .lambda ps <$> twinIn xs of_ body
  | .record fs => .record <$> fs.attach.mapM fun ⟨fe, _⟩ => do pure (fe.1, ← twinIn xs of_ fe.2)
  | .recordSet fs => .recordSet <$> fs.attach.mapM fun ⟨fe, _⟩ => do pure (fe.1, ← twinIn xs of_ fe.2)
  | .except f us => do
    pure (.except (← twinIn xs of_ f) (← us.attach.mapM fun ⟨q, _⟩ => do
      pure (← q.1.attach.mapM fun ⟨k, _⟩ => twinIn xs of_ k, ← twinIn xs of_ q.2)))
  | .letIn x ps d body => do pure (.letIn x ps (← twinIn xs of_ d) (← twinIn xs of_ body))
  | .case arms other => do
    pure (.case (← arms.attach.mapM fun ⟨a, _⟩ => do pure (← twinIn xs of_ a.1, ← twinIn xs of_ a.2))
      (← match other with | some o => some <$> twinIn xs of_ o | none => pure none))
  | e => pure e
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

omit M in
/-- `ENABLED a` as `twinAt` reads it: in `a` each definition of `defs`
written out (`Expr.expand`; a recursive one, which cannot be, as it is),
then the twin. -/
def twinEnabled (xs : List _root_.String) (of_ : _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (a : Expr) : StateM _root_.Nat Expr := do
  let recs := defs.filterMap fun (x, _, _) => if (reaching defs fun _ e => e.uses.contains x).contains x then some x else none
  let a ← a.expand defs (fun x _ => !recs.contains x) (fun _ _ _ => true) (defs.length + 2)
  twinIn xs of_ (.op "ENABLED" [a])

omit M in
/-- `e` with each `ENABLED A`, as Specifying Systems §17.8 (with its
correction to pages 337–338) instantiates it (`twinEnabled`), and each
`WF_v(A)` and `SF_v(A)` as its definition, its `ENABLED <<A>>_v` so. -/
def twinAt (xs : List _root_.String) (of_ : _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    Expr → StateM _root_.Nat Expr
  | .op "ENABLED" [a] => twinEnabled xs of_ defs a
  | .op "WF_" [v, a] => do
    let act := Expr.op "<<A>>_" [← twinAt xs of_ defs a, ← twinAt xs of_ defs v]
    let en ← twinEnabled xs of_ defs (.op "<<A>>_" [a, v])
    pure (.op "[]" [.op "=>" [.op "[]" [en], .op "<>" [act]]])
  | .op "SF_" [v, a] => do
    let act := Expr.op "<<A>>_" [← twinAt xs of_ defs a, ← twinAt xs of_ defs v]
    let en ← twinEnabled xs of_ defs (.op "<<A>>_" [a, v])
    pure (.op "=>" [.op "[]" [.op "<>" [en]], .op "[]" [.op "<>" [act]]])
  | .op o args => .op o <$> args.attach.mapM fun ⟨a, _⟩ => twinAt xs of_ defs a
  | .bind b x s body => do pure (.bind b x (← twinAt xs of_ defs s) (← twinAt xs of_ defs body))
  | .lambda ps body => .lambda ps <$> twinAt xs of_ defs body
  | .record fs => .record <$> fs.attach.mapM fun ⟨fe, _⟩ => do pure (fe.1, ← twinAt xs of_ defs fe.2)
  | .recordSet fs => .recordSet <$> fs.attach.mapM fun ⟨fe, _⟩ => do pure (fe.1, ← twinAt xs of_ defs fe.2)
  | .except f us => do
    pure (.except (← twinAt xs of_ defs f) (← us.attach.mapM fun ⟨q, _⟩ => do
      pure (← q.1.attach.mapM fun ⟨k, _⟩ => twinAt xs of_ defs k, ← twinAt xs of_ defs q.2)))
  | .letIn x ps d body => do pure (.letIn x ps (← twinAt xs of_ defs d) (← twinAt xs of_ defs body))
  | .case arms other => do
    pure (.case (← arms.attach.mapM fun ⟨a, _⟩ => do pure (← twinAt xs of_ defs a.1, ← twinAt xs of_ defs a.2))
      (← match other with | some o => some <$> twinAt xs of_ defs o | none => pure none))
  | e => pure e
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

/-- The operators under whose `ENABLED` an instance renames primes. -/
def twinned : List _root_.String := ["ENABLED", "WF_", "SF_"]

/-- Module `N` as an instance reads it, `xs` its variables: in each
definition, the calls of those that reach a `twinned` operator written out
(not a recursive one), then these as `twinAt` has them; `N` itself where
none reaches one (`twinOf_none`). -/
def twinOf (xs : List _root_.String) (N : Module) : Module :=
  let en := reaching N.defs fun _ e => e.uses.any twinned.contains
  let recs := N.defs.filterMap fun (x, _, _) =>
    if (reaching N.defs fun _ e => e.uses.contains x).contains x then some x else none
  if en.isEmpty then N else
  { N with defs := N.defs.map fun (x, ps, d) => (x, ps, (do
      let d ← d.expand N.defs (fun y _ => en.contains y && !recs.contains y) (fun _ _ _ => false) (N.defs.length + 2)
      twinAt xs N.name N.defs d).run' 0) }

omit M in
theorem reaching_none {defs : List (_root_.String × List _root_.String × Expr)} {pick : List _root_.String → Expr → Bool}
    (h : ∀ q ∈ defs, pick q.2.1 q.2.2 = false) : reaching defs pick = [] := by
  unfold reaching
  generalize List.range (defs.length + 1) = l
  induction l with
  | nil => rfl
  | cons _ l ih =>
    rw [List.foldl_cons]
    have : (defs.filterMap fun (d, ps, e) => if pick ps e || e.uses.any ([] : List _root_.String).contains then some d else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro q hq
      simp [h q hq]
    rw [this]; exact ih

omit M in
/-- A module none of whose definitions has an `ENABLED` is read as it is. -/
theorem twinOf_none {xs : List _root_.String} {N : Module} (h : ∀ q ∈ N.defs, q.2.2.uses.any twinned.contains = false) :
    twinOf xs N = N := by
  unfold twinOf
  rw [reaching_none h]
  rfl

omit M in
/-- Module `N` as an instance of it reads it. -/
abbrev twinMod (mods : List Module) (n : _root_.Nat) (N : Module) : Module := twinOf (declaredVars mods n N) N

omit M in
/-- Whether no definition of `N` has an `ENABLED`: then an instance reads
`N` as it is (`noEnabled?_twin`). -/
def noEnabled? (N : Module) : Bool := N.defs.all fun q => !q.2.2.uses.any twinned.contains

omit M in
theorem noEnabled?_twin {mods : List Module} {n : _root_.Nat} {N : Module} (h : noEnabled? N = true) :
    twinMod mods n N = N :=
  twinOf_none fun q hq => by simpa using List.all_eq_true.1 h q hq

omit M in
/-- `twinOf` changes no more than the definitions' bodies. -/
theorem twinOf_fields (xs : List _root_.String) (N : Module) :
    (twinOf xs N).name = N.name ∧ (twinOf xs N).extends_ = N.extends_ ∧ (twinOf xs N).consts = N.consts ∧
    (twinOf xs N).vars = N.vars ∧ (twinOf xs N).arities = N.arities ∧ (twinOf xs N).instances = N.instances ∧
    (twinOf xs N).locals = N.locals ∧ (twinOf xs N).defs.map (·.1) = N.defs.map (·.1) ∧
    (twinOf xs N).defs.map (·.2.1) = N.defs.map (·.2.1) ∧ (twinOf xs N).defs.length = N.defs.length := by
  dsimp only [twinOf]; split <;> simp [Function.comp_def]

/-- What a name, or an operator argument, means where `ρ` is in scope. -/
noncomputable def argMeaning (ρ : Scope U) (e : Expr) : Meaning U :=
  match M.denArgs ρ [e] with
  | [.op f] => .op fun as => f (as.map (Arg.toExp M))
  | [.exp d] => .exp d
  | _ => .exp (M.den ρ e)

omit M in
/-- How many arguments module `m`, or one it extends, declares `c` with
(`CONSTANT Op(_, _)`: 2); 0 for a constant or variable declared alone. -/
def declaredArity (mods : List Module) : _root_.Nat → Module → _root_.String → _root_.Nat
  | 0, _, _ => 0
  | n + 1, m, c => m.extends_.foldl (fun k x => match mods.find? (·.name == x) with
      | some e => max k (declaredArity mods n e c)
      | none => k) ((m.arities.lookup c).getD 0)

/-- Arguments `as` fit to `k`: those missing `default`, those past `k`
dropped, as parameters are bound (`bindParams`). -/
def fitArgs (k : _root_.Nat) (as : List (Arg U)) : List (Arg U) :=
  (as ++ List.replicate (k - as.length) (Arg.exp fun _ => M.default : Arg U)).take k

/-- What a constant or variable means where an instance substitutes `e`
for it: declared with `k` arguments, the operator `e` is, of `k`
arguments (a value applied to arguments is `default`, as in `den`);
else `e`'s value. -/
noncomputable def substMeaning (k : _root_.Nat) (ρ : Scope U) (e : Expr) : Meaning U :=
  if k = 0 then .exp (M.den ρ e) else match M.argMeaning ρ e with
    | .op f => .op fun as => f (M.fitArgs k as)
    | .exp _ => .op fun _ _ => M.default

/-- `mean` (a meaning of `D(q)`) under the instance's parameters: an
operator of `p ++ q` where `p` is not empty. -/
noncomputable def withParams (ps : List _root_.String) (ρ : Scope U) (mean : Scope U → Meaning U) : Meaning U :=
  if ps.isEmpty then mean ρ
  else .op fun as => match mean (M.bindParams ps (as.take ps.length) ++ ρ) with
    | .op f => f (as.drop ps.length)
    | .exp e => e

omit M in
/-- What the modules `m` extends export, the first first, `g e` what
module `e` defines. -/
def extWith (mods : List Module) (g : Module → List (Bool × _root_.String × Meaning U)) (m : Module) : Scope U :=
  m.extends_.foldl (fun ρ x => match mods.find? (·.name == x) with
    | some e => ρ ++ ((g e).filter (·.1)).map (·.2)
    | none => ρ) []

omit M in
/-- The definition a unit makes, which a unit before it may mention only
where `RECURSIVE` declares it. -/
def unitNames : (_root_.String × List _root_.String × Expr) ⊕ Instance → List _root_.String
  | .inl q => [q.1]
  | .inr _ => []

omit M in
/-- The names a unit mentions: a definition's, or what an instance
substitutes for the constants and variables of its module. -/
def unitMentions (mods : List Module) (n : _root_.Nat) (y : _root_.String) :
    (_root_.String × List _root_.String × Expr) ⊕ Instance → Prop
  | .inl q => Uses y q
  | .inr i => match mods.find? (·.name == i.module) with
    | none => False
    | some N => ∃ c ∈ declared mods n N, Mentions y ((i.substs.lookup c).getD (.name c))

/-- What module `m` of `mods` defines where `σ` gives its constants and
variables their meanings: each name with its meaning, the latest first,
and whether `m` exports it. Its units go run by run (`runFold`): a
definition mentions itself, and what is between, where `RECURSIVE`
declares it; an instance mentions what its substitutions do. `n` bounds
how deep modules nest. -/
noncomputable def defined (mods : List Module) : _root_.Nat → Module → Scope U → List (Bool × _root_.String × Meaning U)
  | 0, _, _ => []
  | n + 1, m, σ =>
    let ext : Scope U := extWith mods (fun e => defined mods n e σ) m
    M.runFold unitNames (unitMentions mods n)
      (fun seen ρ u => match u with
        | .inl (x, ps, d) => [(!m.locals.contains x, x, M.plainMeaning ρ ps d)]
        | .inr i => match mods.find? (·.name == i.module) with
          | none => []
          | some N =>
            let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
              (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
            let N := twinMod mods n N
            let pre := if i.name.isEmpty then "" else i.name ++ "!"
            let names := (((defined mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
            (names.reverse.filter fun x => !seen.contains (pre ++ x)).map (fun x => (!i.isLocal, pre ++ x, M.withParams i.params ρ fun ρ' =>
              (((defined mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default))))
      (ext.map (·.1)) (ext ++ σ) (units m) ++ ext.map ((true, ·))

/-- The meaning of `e` in module `m` of `mods`, its constants given by
`κ` (the configuration's values): `sem`'s, of the module as written. -/
noncomputable def modSem (mods : List Module) (n : _root_.Nat) (m : Module) (κ : Scope U) (e : Expr) : Exp U :=
  M.den ((M.defined mods n m (κ ++ M.preludeScope)).map (·.2) ++ κ ++ M.preludeScope) e

theorem range_flatMap {α β} (l : List α) (f : α → β) :
    ∀ k, (List.range k).flatMap (fun i => (l[i]?.map f).toList) = (l.take k).map f
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flatMap l f k, List.take_add_one, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    cases l[k]? <;> rfl

theorem units_plain {m : Module} (h : m.instances = []) : units m = m.defs.map .inl := by
  unfold units
  rw [h]
  simp only [List.filter_nil, List.map_nil, List.nil_append]
  rw [range_flatMap m.defs Sum.inl (m.defs.length + 1), List.take_of_length_le (by simp)]

omit M in
theorem fold_inl {α β γ δ : Type _} {F : List (α × β) → (γ ⊕ δ) → List (α × β)} {G : List β → γ → List β}
    (σ : List β) (hF : ∀ out q, (F out (.inl q)).map (·.2) ++ σ = G (out.map (·.2) ++ σ) q) :
    ∀ (l : List γ) out, ((l.map .inl).foldl F out).map (·.2) ++ σ = l.foldl G (out.map (·.2) ++ σ)
  | [], _ => rfl
  | q :: l, out => by rw [List.map_cons, List.foldl_cons, fold_inl σ hF l, hF, List.foldl_cons]

/-- Of a module with neither `EXTENDS` nor `INSTANCE`, the meaning is
`sem`'s, of its definitions as written. -/
theorem modSem_plain {mods : List Module} {n : _root_.Nat} {m : Module} (hi : m.instances = []) (he : m.extends_ = [])
    (κ : Scope U) (e : Expr) : M.modSem mods (n + 1) m κ e = M.sem κ m.defs e := by
  unfold modSem sem scopeRec
  simp only [defined, extWith, he, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append, units_plain hi,
    List.map_append, List.append_assoc]
  congr 2
  refine M.runFold_map Sum.inl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ ρ q => ?_) [] [] _ m.defs
  obtain ⟨x, ps, d⟩ := q; rfl

end Model
end Manyanlib.Ref.Spec
