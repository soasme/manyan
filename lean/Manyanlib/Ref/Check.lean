import Std.Data.HashMap
import Manyanlib.Ref.Sem
import Manyanlib.Ref.Fast
import Manyanlib.Ref.Parse
import Manyanlib.Ref.Behavior
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Gen
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Const
import Manyanlib.Ref.Guide
import Manyanlib.Ref.Unfixed

/-!
# What a model's verdict is

A model is a module, its configuration, and a universe: the states a
behavior may take, a set of records over the variables, named by a
definition of the module. Every behavior of the specification must stay in
it; the reference answers relative to it, and does not model what TLC does
to compute states. Its initial states are those of the universe the
initial predicate holds of; a step is a pair of them the specification's
`[][N]_v` allows. So `ENABLED`, `x' \in S`, `\E` in an action, or a
subscript that leaves a variable out mean what they mean in TLA⁺.

Temporal properties are decided as formulas of linear-time temporal logic
whose atoms are state predicates and actions of a step: the behaviors
of the universe that satisfy the specification and violate the property
are the accepted runs of a tableau's product with the state graph, empty
or not (a reachable cycle that fulfils every `<>`).
-/
namespace Manyanlib.Ref

def fuel : Nat := 10000

def world (O : Oracle) (w : World) : Ctx := tie O w fuel

/-- The context a model is checked in. -/
def modelCtx (w : World) : Ctx := world .exec w

/-- The value in `c` of a definition of constant level (`Ctx.constE`),
where it has one. -/
def constVal (c : Ctx) : Def → Option Val
  | .expr e ρ | .op [] e ρ => if c.constE 100 ρ e then (c.ev .empty ρ e).toOption else none
  | _ => none

/-- A value of `tie` is in order. -/
theorem tie_ev_canon {O w n σ ρ e v} (h : (tie O w n).ev σ ρ e = .ok v) : v.canon = v := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [tie, Functor.map, Except.map] at h
    split at h
    · cases h
    · cases h; exact canon_idem _ (canon_canon _)

theorem constVal_canon {O w n d v} (h : constVal (tie O w n) d = some v) : v.canon = v := by
  have k : ∀ {ρ e}, (if (tie O w n).constE 100 ρ e then ((tie O w n).ev .empty ρ e).toOption else none) =
      some v → v.canon = v := by
    intro ρ e h
    split at h
    · rcases e' : (tie O w n).ev .empty ρ e with _ | u <;> rw [e'] at h <;> simp [Except.toOption] at h
      cases h; exact tie_ev_canon e'
    · cases h
  unfold constVal at h
  split at h
  · exact k h
  · exact k h
  · cases h

/-- The depth a model's constants are evaluated at, once: deep enough for
any, and below the depths a model asks them at, where they have the same
value (`sem_mono`). -/
def constDepth : Nat := fuel / 2

/-- The sets of records and products `e` builds where no name is bound:
not under a binder, `LET` or `LAMBDA`. -/
partial def setsBuilt (e : Expr) : List Expr :=
  if e.kept then [e] else match e with
  | .op _ args => args.flatMap setsBuilt
  | .record fs => fs.flatMap fun p => setsBuilt p.2
  | .except f ups => setsBuilt f ++ ups.flatMap fun (ks, e) => ks.flatMap setsBuilt ++ setsBuilt e
  | .case arms other => arms.flatMap (fun (g, e) => setsBuilt g ++ setsBuilt e) ++ (other.map setsBuilt).getD []
  | _ => []

/-- A value but a set of fewer than eight elements: of those, `v \in S`
reads an expression's parts faster than it compares `v` with each. -/
def large : Option Val → Option Val
  | some (.set l) => if 8 ≤ l.length then some (.set l) else none
  | o => o

theorem large_some {o v} (h : large o = some v) : o = some v := by
  unfold large at h; split at h
  · split at h <;> simp_all
  · exact h

/-- The sets of records and products of constant level the world's
definitions build where no name is bound, each with its value in `c`:
not in a definition of constant level, whose value is kept whole
(`constVal`); not those enumerated of fewer than eight elements (`large`). -/
def keptSets (c : Ctx) : List (Expr × Val) :=
  let parts (e : Expr) := if c.constE 100 [] e then [] else setsBuilt e
  (c.w.defs.flatMap fun | (_, .expr e []) | (_, .op [] e []) => parts e | _ => []).filterMap fun e =>
    if c.constE 100 [] e then (large (c.ev .empty [] e).toOption).map (e, ·) else none

/-- `tie .exec w n`, the definitions of constant level evaluated once at
depth `b`, as TLC evaluates them, and the sets of records and products
of constant level they build (`keptSets`), each value the same at every depth above (`sem_mono`)
and in every state (`tie_constE`). -/
def constsTie (w : World) (b n : Nat) : Ctx :=
  let base := tieUp .exec w (table w.defs) (namesOf w) [] 0 (tie0 .exec w, none) b
  let ns := table (w.defs.map fun p => (p.1, p.2, constVal base.1 p.2))
  (tieUp .exec w (table w.defs) ns (keptSets base.1) b base (n - b)).1

theorem constsTie_eq (w : World) {b n : Nat} (hle : b ≤ n) : constsTie w b n = tie .exec w n := by
  have hb : tieUp .exec w (table w.defs) (namesOf w) [] 0 (tie0 .exec w, none) b = tieBelow .exec w b := by
    have := tieUp_eq (fun m _ => namesOf_names .exec w m) (namesOf_none w) (fun _ _ _ _ h => by simp at h) b
      (O := .exec) (w := w) (cs := []) (b := 0)
    rw [Nat.zero_add] at this
    exact this
  -- a value of constant level at depth `b` is the value at every depth above, in every state
  have hv : ∀ m, b ≤ m → ∀ {e ρ' v} σ, (tie .exec w b).constE 100 ρ' e = true →
      ((tie .exec w b).ev .empty ρ' e).toOption = some v → (tie .exec w m).ev σ ρ' e = .ok v := by
    intro m hm e ρ' v σ hl ho
    have hok : (tie .exec w b).ev .empty ρ' e = .ok v := by
      revert ho; cases (tie .exec w b).ev .empty ρ' e <;> simp [Except.toOption]
    have hm' := sem_mono .exec w mono_exec hm .empty ρ' e
    simp only [sem, hok, Refines] at hm'
    rw [← hm']
    exact tie_constE .exec w m 100 ρ' e
      ((Ctx.constE_w (c1 := tie .exec w b) (c2 := tie .exec w m) (by rw [tie_w, tie_w])) ▸ hl) _ _
  have hn : ∀ m, b ≤ m →
      (tie .exec w m).Names (table (w.defs.map fun p => (p.1, p.2, constVal (tie .exec w b) p.2))) := by
    intro m hm x
    simp only [table_get, lookup_map _ x, Option.map_map, tie_w]
    refine ⟨by cases w.defs.lookup x <;> rfl, fun d v h σ => ?_⟩
    cases hd : w.defs.lookup x with
    | none => rw [hd] at h; cases h
    | some d' =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases d' with
      | expr e ρ' =>
        simp only [constVal] at h
        split at h
        · next hl => exact hv m hm σ hl h
        · cases h
      | op ps e ρ' =>
        cases ps with
        | nil =>
          simp only [constVal] at h
          split at h
          · next hl => exact hv m hm σ hl h
          · cases h
        | cons => cases h
      | val => cases h
  have hc : ∀ m, b ≤ m → ∀ e v, (e, v) ∈ keptSets (tie .exec w b) → ∀ σ, (tie .exec w (m + 1)).ev σ [] e = .ok v := by
    intro m hm e v h σ
    obtain ⟨e', -, he⟩ := List.mem_filterMap.1 h
    split at he
    · next hl =>
      obtain ⟨v', ho, he⟩ := Option.map_eq_some_iff.1 he
      cases he
      exact hv (m + 1) (Nat.le_succ_of_le hm) σ hl (large_some ho)
    · cases he
  have hcn : ∀ (x : String) (d : Def) (v : Val), (table (w.defs.map fun p => (p.1, p.2, constVal (tie .exec w b) p.2)))[x]? =
      some (d, some v) → v.canon = v := by
    intro x d v h
    simp only [table_get, lookup_map _ x] at h
    cases hd : w.defs.lookup x with
    | none => rw [hd] at h; cases h
    | some d' =>
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact constVal_canon h
  have := tieUp_eq hn hcn hc (n - b) (b := b)
  rw [Nat.add_sub_cancel' hle] at this
  have h1 : (tieBelow .exec w b).1 = tie .exec w b := rfl
  unfold constsTie
  simp only [hb, h1]
  rw [this]
  rfl

/-- `modelCtx`, its constants evaluated once (`constsTie`). -/
def modelCtxFast (w : World) : Ctx := constsTie w constDepth fuel

@[csimp] theorem modelCtx_fast : @modelCtx = @modelCtxFast := by
  funext w
  exact (constsTie_eq w (by unfold constDepth; omega)).symm

/-- The depths `chk` may go through below a model's context. -/
def guideDepth : Nat := 1000

/-- The context a model's steps are checked in along their hints, its
constants evaluated once (`constsTie`). -/
def modelLow (w : World) : Ctx := tie .exec w (fuel - guideDepth)

def modelLowFast (w : World) : Ctx := constsTie w constDepth (fuel - guideDepth)

@[csimp] theorem modelLow_fast : @modelLow = @modelLowFast := by
  funext w
  exact (constsTie_eq w (by unfold constDepth guideDepth fuel; omega)).symm

def modelGuide (w : World) : Guide (modelCtx w) :=
  ⟨modelLow w, guideDepth, table w.defs, w, fuel - guideDepth, fuel, rfl, rfl,
   by unfold guideDepth fuel; omega, fun x => by rw [table_get]; unfold modelLow; rw [tie_w]⟩

/-- The names an expression mentions. -/
partial def Expr.names : Expr → List String
  | .name x => [x]
  | .op _ args => args.flatMap Expr.names
  | .bind _ _ s b => s.names ++ b.names
  | .lambda _ b => b.names
  | .record fs | .recordSet fs => fs.flatMap (·.2.names)
  | .except f us => f.names ++ us.flatMap fun (p, e) => p.flatMap Expr.names ++ e.names
  | .letIn _ _ d b => d.names ++ b.names
  | .case arms o => arms.flatMap (fun (p, e) => p.names ++ e.names) ++ (o.map Expr.names).getD []
  | _ => []

/-- The names `e` binds: its quantifiers', `LAMBDA`s' and `LET`s'. -/
partial def Expr.bound : Expr → List String
  | .op _ args => args.flatMap Expr.bound
  | .bind _ x s b => x :: s.bound ++ b.bound
  | .lambda ps b => ps ++ b.bound
  | .record fs | .recordSet fs => fs.flatMap (·.2.bound)
  | .except f us => f.bound ++ us.flatMap fun (p, e) => p.flatMap Expr.bound ++ e.bound
  | .letIn x ps d b => x :: ps ++ d.bound ++ b.bound
  | .case arms o => arms.flatMap (fun (p, e) => p.bound ++ e.bound) ++ (o.map Expr.bound).getD []
  | _ => []

/-- A state as a key: the evaluator keeps each value one way
(`Manyanlib/Ref/Canon.lean`), so equal finite states have the same key. -/
def stateKey (s : State) : List (List Int) := s.map (·.2.enc)

/-- A state of the variables `vars`, each value with nothing kept
unevaluated: such states have one key each (`stateKey_inj`). -/
def State.plain (vars : List String) (s : State) : Bool := s.map (·.1) == vars && s.all (·.2.ground)

/-- Each value of `s` is in canonical form (`Manyanlib/Ref/Canon.lean`). -/
def State.canonical (s : State) : Bool := s.all fun p => p.2.canon.code == p.2.code

/-- Each function in each value of `s` has arguments `=` finds apart. -/
def State.apart (s : State) : Bool := s.all (·.2.apart)

theorem stateKey_inj : ∀ {s s' : State}, s.map (·.1) = s'.map (·.1) →
    (∀ p ∈ s, p.2.ground) → (∀ p ∈ s', p.2.ground) → stateKey s = stateKey s' → s = s'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp at h
  | (x, a) :: s, (y, b) :: s', h, g, g', e => by
    simp only [List.map_cons, List.cons.injEq, stateKey] at h e
    have ga : a.ground := g (x, a) (List.mem_cons_self ..)
    have gb : b.ground := g' (y, b) (List.mem_cons_self ..)
    rw [h.1, enc_inj ga gb e.1,
      stateKey_inj h.2 (fun p hp => g p (List.mem_cons_of_mem _ hp))
        (fun p hp => g' p (List.mem_cons_of_mem _ hp)) e.2]

/-- Plain states of the same variables have one key each: `stateKey`
tells them apart, so the search's keys are as fine as its steps
(`Sys.cong_of_inj`, `searched_inj`). -/
theorem plain_inj {vars : List String} {s s' : State} (h : s.plain vars) (h' : s'.plain vars)
    (e : stateKey s = stateKey s') : s = s' := by
  simp only [State.plain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h h'
  exact stateKey_inj (h.1.trans h'.1.symm) h.2 h'.2 e

def asState (vars : List String) (v : Val) : M State :=
  match v with
  | .fcn g => vars.mapM fun x => match g.find? (fun (k, _) => match k with | .str f => f == x | _ => false) with
    | some (_, v) => pure (x, v)
    | none => undef s!"a state without the variable {x}"
  | _ => undef "a state that is not a record of the variables"

/-- The standard modules, whose operators the evaluator defines. -/
def standardModules : List String :=
  ["Naturals", "Integers", "Reals", "Sequences", "FiniteSets", "TLC", "Bags"]

/-- Standard modules `ref` reads as TLA⁺, each definition the standard
one, or one equal to it without `CHOOSE`: a bag's copies are counted as
the pairs `<<e, i>>`, `i` in `1..B[e]`, where the standard module sums
them by `CHOOSE`, which `ref` computes only where one value satisfies it. -/
def libraryText : String → Option String
  | "Bags" => some "---- MODULE Bags ----
LOCAL INSTANCE Naturals
LOCAL INSTANCE FiniteSets
IsABag(B) == B \\in [DOMAIN B -> {n \\in Nat : n > 0}]
BagToSet(B) == DOMAIN B
SetToBag(S) == [e \\in S |-> 1]
BagIn(e, B) == e \\in BagToSet(B)
EmptyBag == SetToBag({})
CopiesIn(e, B) == IF BagIn(e, B) THEN B[e] ELSE 0
B1 (+) B2 == [e \\in (DOMAIN B1) \\cup (DOMAIN B2) |->
  (IF e \\in DOMAIN B1 THEN B1[e] ELSE 0) + (IF e \\in DOMAIN B2 THEN B2[e] ELSE 0)]
B1 (-) B2 ==
  LET B == [e \\in DOMAIN B1 |-> IF e \\in DOMAIN B2 THEN B1[e] - B2[e] ELSE B1[e]]
  IN [e \\in {d \\in DOMAIN B : B[d] > 0} |-> B[e]]
BagUnion(S) == [e \\in UNION {BagToSet(B) : B \\in S} |->
  Cardinality(UNION {{<<B, i>> : i \\in 1..CopiesIn(e, B)} : B \\in S})]
B1 \\sqsubseteq B2 == /\\ (DOMAIN B1) \\subseteq (DOMAIN B2)
                     /\\ \\A e \\in DOMAIN B1 : B1[e] <= B2[e]
SubBag(B) == UNION {{SB \\in [S -> UNION {1..B[e] : e \\in S}] : \\A e \\in S : SB[e] <= B[e]} :
  S \\in SUBSET DOMAIN B}
BagOfAll(F(_), B) == [e \\in {F(d) : d \\in BagToSet(B)} |->
  Cardinality(UNION {{<<d, i>> : i \\in 1..B[d]} : d \\in {d \\in BagToSet(B) : F(d) = e}})]
BagCardinality(B) == Cardinality(UNION {{<<e, i>> : i \\in 1..B[e]} : e \\in DOMAIN B})
===="
  | _ => none

/-- The modules SANY has of its own, after the files beside a module
and before the modules after it in its file. -/
def libraryModules : List String :=
  standardModules ++ ["Json", "Randomization", "RealTime", "TLCExt", "Toolbox"]

/-- The standard modules whose operators extending (or instancing) the
standard module `x` brings in. -/
def stdExports : String → List String
  | "Integers" => ["Integers", "Naturals"]
  | "Reals" => ["Reals", "Integers", "Naturals"]
  | x => [x]

/-- The standard modules whose operators `m` may use, or `none` if it
uses a module not in `mods`, whose operators are not known; with `own`
false, those a module extending `m` may use, not `m`'s `LOCAL` ones.
`fuel` bounds how deep modules nest: past it, a module uses itself. -/
def stdScope (mods : List Module) (m : Module) (own := true) (fuel := mods.length + 1) : Option (List String) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let mut out := []
    for x in m.extends_ ++ (m.instances.filter fun i => i.name.isEmpty && (own || !i.isLocal)).map (·.module) do
      match mods.find? (·.name == x) with
      | some n => out := out ++ (← stdScope mods n false fuel)
      | none => if standardModules.contains x then out := out ++ stdExports x else none
    pure out

/-- The operators a standard module defines (SANY's, which `TLC`,
`Sequences` and `FiniteSets` see of the others by `LOCAL INSTANCE`). -/
def stdNames : String → List String
  | "Naturals" => ["Nat", "+", "-", "*", "^", "<", ">", "<=", ">=", "%", "\\div", ".."]
  | "Integers" => ["Int", "-."]
  | "Reals" => ["Real", "/", "Infinity"]
  | "Sequences" => ["Seq", "Len", "\\o", "Append", "Head", "Tail", "SubSeq", "SelectSeq"]
  | "FiniteSets" => ["IsFiniteSet", "Cardinality"]
  | "TLC" => ["Print", "PrintT", "Assert", "JavaTime", "TLCGet", "TLCSet", ":>", "@@", "Permutations",
      "SortSeq", "RandomElement", "Any", "ToString", "TLCEval"]
  | _ => []

/-- A name a module writes, not one `ref` makes (`D!p`, `N$x`, `P#`). -/
def written (x : String) : Bool := !x.any fun c => c == '!' || c == '$' || c == '#'

/-- The names `EXTENDS x` (or `INSTANCE x` without a name) gives a
module, each with the module that defines or declares it and how: `c` a
constant, `v` a variable, `d` a definition; `decls` false for an
instance, which declares nothing. None from the modules `seen`, which
use it (a module that uses itself is an error of its own). -/
def exportsOf (mods : List Module) (seen : List String) (x : String) (decls : Bool) (fuel := mods.length + 1) :
    List (String × String × Char) :=
  match fuel, mods.find? (·.name == x) with
  | 0, _ => []
  | _, none => (stdExports x).flatMap fun s => (stdNames s).map (·, s, 'd')
  | fuel + 1, some n =>
    if seen.contains x then [] else
    (if decls then n.consts.map (·, n.name, 'c') ++ n.vars.map (·, n.name, 'v') else []) ++
    ((n.defs.map (·.1) ++ (n.instances.filter (!·.name.isEmpty)).map (·.name)).filter
      (fun d => written d && !n.locals.contains d)).map (·, n.name, 'd') ++
    n.extends_.flatMap (exportsOf mods (x :: seen) · decls fuel) ++
    (n.instances.filter fun i => i.name.isEmpty && !i.isLocal).flatMap (exportsOf mods (x :: seen) ·.module false fuel)

/-- A name an expression binds that is already in scope `sc`, as SANY
has it an error, if any: of those it writes (not `$a`, `@e`). -/
partial def Expr.rebinds (sc : List String) : Expr → Option String
  | .op _ args => args.findSome? (·.rebinds sc)
  | .bind _ x s b => s.rebinds sc <|> (if hit x then some x else b.rebinds (x :: sc))
  | .lambda ps b => ps.find? hit <|> dup ps <|> b.rebinds (ps ++ sc)
  | .letIn x ps d b => (if hit x then some x else none) <|> ps.find? hit <|> dup ps <|>
      d.rebinds (ps ++ sc) <|> b.rebinds (x :: sc)
  | .record fs | .recordSet fs => fs.findSome? (·.2.rebinds sc)
  | .except f us => f.rebinds sc <|> us.findSome? fun (p, e) => p.findSome? (·.rebinds sc) <|> e.rebinds sc
  | .case arms o => arms.findSome? (fun (p, e) => p.rebinds sc <|> e.rebinds sc) <|> o.bind (·.rebinds sc)
  | _ => none
where
  hit (x : String) : Bool := written x && !x.startsWith "@" && sc.contains x
  dup (ps : List String) : Option String := ps.find? fun x => written x && ps.count x > 1

/-- A bare expression binds no name it has bound already, as SANY has it. -/
def checkValue (e : Expr) : M Unit := do
  if let some x := e.rebinds [] then undef s!"{x}, which the expression binds where it has it already"

/-- The level of a built-in operator (*Specifying Systems* 17.2): 1 a
state's, 2 an action's, 3 a temporal formula's; 0 one of its operands. -/
def opLevel : String → Nat
  | "ENABLED" => 1
  | "'" | "UNCHANGED" | "[A]_" | "<<A>>_" | "\\cdot" => 2
  | "[]" | "<>" | "WF_" | "SF_" | "~>" | "-+->" | "\\EE" | "\\AA" => 3
  | _ => 0

/-- A definition, the levels of its arguments, and the level of its call. -/
abbrev LevelM := StateT (Std.HashMap (String × List Nat) Nat) (Except String)

/-- The level of `e` (*Specifying Systems* 17.2), or why it has none: a
variable's 1, `e'` and `UNCHANGED e` 2 of an `e` of level at most 1,
`ENABLED A` 1 of an `A` at most 2, `[A]_v` 2 and `WF_v(A)` and
`[][A]_v` 3 of those and a `v` at most 1, `[]F`, `<>F` and `\EE x : F`
3 of an `F` not an action; any other operator the greatest of its operands' levels, but
not of an action and a temporal formula together, as an action is not
a temporal formula. A call has the level its definition's body has with
each parameter its argument's (`env`), and `locals` are the `LET`
definitions with what their parameters had where written. A name it does
not see (`I!D`), an operator as an argument and a definition calling
itself have level 0: a level too low rejects nothing. -/
partial def levelOf (defs : List (String × List String × Expr)) (vars : List String)
    (locals : List (String × List String × Expr × List (String × Nat))) (env : List (String × Nat)) :
    Expr → LevelM Nat
  | .name x => match env.lookup x with
    | some l => pure l
    | none => if vars.contains x then pure 1 else call x []
  | .op o args => do
    if env.lookup o |>.isNone then
      if let some l ← callIf o args then return l
    let go := levelOf defs vars locals env
    let atMost (k : Nat) (what : String) (a : Expr) : LevelM Unit := do
      if (← go a) > k then throw s!"{o} of {what} (17.2)"
    match o, args with
    | "'", [a] | "UNCHANGED", [a] => atMost 1 "an action" a; pure 2
    | "ENABLED", [a] => atMost 2 "a temporal formula" a; pure 1
    | "[A]_", [a, v] | "<<A>>_", [a, v] => atMost 2 "a temporal formula" a; atMost 1 "an action as subscript" v; pure 2
    | "WF_", [v, a] | "SF_", [v, a] => atMost 2 "a temporal formula" a; atMost 1 "an action as subscript" v; pure 3
    | "\\cdot", [a, b] => atMost 2 "a temporal formula" a; atMost 2 "a temporal formula" b; pure 2
    | "[]", [.op "[A]_" [a, v]] | "<>", [.op "<<A>>_" [a, v]] =>   -- [][A]_v, <><<A>>_v
      atMost 2 "a temporal formula" a; atMost 1 "an action as subscript" v; pure 3
    | "[]", [a] | "<>", [a] => notAction o [← go a]
    | "~>", [a, b] | "-+->", [a, b] => notAction o [← go a, ← go b]
    | "\\EE", [.lambda xs b] | "\\AA", [.lambda xs b] =>
      notAction o [← levelOf defs vars locals (xs.map (·, 1) ++ env) b]
    | _, _ => mix o (← (args.filter fun a => !(a matches .lambda ..)).mapM go)
  | .bind _ x s b => do
    mix "a bound" [← levelOf defs vars locals env s, ← levelOf defs vars locals ((x, 0) :: env) b]
  | .lambda ps b => levelOf defs vars locals (ps.map (·, 0) ++ env) b
  | .letIn x ps d b => do
    if ps.isEmpty then
      levelOf defs vars locals ((x, ← levelOf defs vars locals env d) :: env) b
    else levelOf defs vars ((x, ps, d, env) :: locals) (env.filter (·.1 != x)) b
  | .record fs | .recordSet fs => do mix "a record" (← fs.mapM (levelOf defs vars locals env ·.2))
  | .except f us => do
    mix "EXCEPT" (← (f :: us.flatMap fun (ks, e) => e :: ks).mapM (levelOf defs vars locals env))
  | .case arms o => do
    mix "CASE" (← (arms.flatMap (fun (p, a) => [p, a]) ++ o.toList).mapM (levelOf defs vars locals env))
  | _ => pure 0
where
  mix (o : String) (ls : List Nat) : LevelM Nat :=
    if ls.contains 2 && ls.contains 3 then throw s!"{o} of an action and a temporal formula (17.2)"
    else pure (ls.foldl max 0)
  notAction (o : String) (ls : List Nat) : LevelM Nat :=
    if ls.contains 2 then throw s!"{o} of an action, which is not a temporal formula (17.2)" else pure 3
  /-- The level of a call of `x`, a definition, with arguments of levels `ls`. -/
  call (x : String) (ls : List Nat) : LevelM Nat := do
    match locals.find? (·.1 == x) with
    | some (_, ps, d, denv) =>
      if ps.length != ls.length then return 0
      levelOf defs vars (locals.filter (·.1 != x)) (ps.zip ls ++ denv) d
    | none =>
    match defs.find? (·.1 == x) with
    | some (_, ps, d) =>
      if ps.length != ls.length then return 0
      if let some l := (← get).get? (x, ls) then return l
      modify (·.insert (x, ls) 0)   -- a call of itself: 0
      let l ← levelOf defs vars [] (ps.zip ls) d
      modify (·.insert (x, ls) l)
      pure l
    | none => pure 0
  callIf (o : String) (args : List Expr) : LevelM (Option Nat) := do
    if !(locals.any (·.1 == o) || defs.any (·.1 == o)) then return none
    let ls ← args.mapM fun a => match a with
      | .lambda .. => pure 0
      | a => levelOf defs vars locals env a
    some <$> call o ls

/-- The definitions of module `x` and of those it extends. -/
def defsOf (mods : List Module) (x : String) : Nat → List (String × List String × Expr)
  | 0 => []
  | fuel + 1 => match mods.find? (·.name == x) with
    | some n => n.defs ++ n.extends_.flatMap (defsOf mods · fuel)
    | none => []

/-- `m`'s definitions and assumptions level-correct (17.2). -/
def checkLevels (mods : List Module) (m : Module) : M Unit := do
  let ext := m.extends_.flatMap (exportsOf mods [m.name] · true)
  let vars := m.vars ++ (ext.filter (·.2.2 == 'v')).map (·.1)
  let defs := m.defs ++ m.extends_.flatMap (defsOf mods · (mods.length + 1))
  for (x, ps, e) in m.defs.filter (written ·.1) ++ m.assumes.map ("ASSUME", [], ·) do
    if let .error why := (levelOf defs vars [] (ps.map (·, 0)) e).run' {} then
      undef s!"{x} in {m.name}: {why}"

/-- Each instance in `m` legal as *Specifying Systems* 17.5.5 has it:
it substitutes only `N`'s declarations, each once; one it leaves is a
name where it is; its parameters are new names; and where `N` is not
constant, a constant's substitution is of constant level, a variable's
of level 0 or 1. -/
def checkInstances (mods : List Module) (m : Module) : M Unit := do
  let ext := m.extends_.flatMap (exportsOf mods [m.name] · true)
  let std := ((stdScope mods m).getD []).flatMap stdNames
  let vars := m.vars ++ (ext.filter (·.2.2 == 'v')).map (·.1)
  let defs := m.defs ++ m.extends_.flatMap (defsOf mods · (mods.length + 1))
  for i in m.instances do
    if !(i.name.isEmpty || written i.name) then continue
    let ndcl := (exportsOf mods [m.name] i.module true).filter (·.2.2 != 'd')
    if ndcl.isEmpty && (mods.find? (·.name == i.module)).isNone then continue   -- a standard module
    let decls := (m.consts ++ m.vars).filter fun x => (m.declAt.lookup x).all (· ≤ i.after)
    let sc := ext.map (·.1) ++ std ++ decls ++ (m.defs.take i.after).map (·.1) ++ m.instances.flatMap fun j =>
      if j.after > i.after || j.name == i.name then [] else
      if j.name.isEmpty then (exportsOf mods [m.name] j.module false).map (·.1) else [j.name]
    for (q, _) in i.substs do
      if !ndcl.any (·.1 == q) then undef s!"{q} <-, which {i.module} does not declare"
      if (i.substs.filter (·.1 == q)).length > 1 then undef s!"{q} <- twice in INSTANCE {i.module}"
    for p in i.params do
      if sc.contains p then undef s!"{p}, a parameter of {i.name}, which {m.name} has already"
    for (q, _, _) in ndcl do
      if !(i.substs.any (·.1 == q)) && !sc.contains q && !i.params.contains q then
        undef s!"{q}, which INSTANCE {i.module} substitutes for itself, and {m.name} does not have"
    let ndefs := defsOf mods i.module (mods.length + 1)
    let constant := ndcl.all (·.2.2 == 'c') && ndefs.all fun (_, _, d) => d.uses.all (opLevel · == 0)
    if constant then continue
    for (q, _, k) in ndcl do
      let e := (i.substs.lookup q).getD (.name q)
      let l ← match (levelOf defs vars [] (i.params.map (·, 0)) e).run' {} with
        | .ok l => pure l
        | .error why => undef s!"{q} <- {why}"
      if k == 'c' && l > 0 then undef s!"{q} <- an expression of level {l}: {i.module} is not constant, and {q} a constant"
      if k == 'v' && l > 1 then undef s!"{q} <- an expression of level {l}: {q} a variable of {i.module}"

/-- The names `e` binds anywhere in it. -/
partial def Expr.binds : Expr → List String
  | .op _ args => args.flatMap Expr.binds
  | .bind _ x s b => x :: s.binds ++ b.binds
  | .lambda ps b => ps ++ b.binds
  | .letIn x ps d b => x :: ps ++ d.binds ++ b.binds
  | .record fs | .recordSet fs => fs.flatMap (·.2.binds)
  | .except f us => f.binds ++ us.flatMap fun u => u.1.flatMap Expr.binds ++ u.2.binds
  | .case arms o => arms.flatMap (fun a => a.1.binds ++ a.2.binds) ++ o.toList.flatMap Expr.binds
  | _ => []

/-- `m`'s definitions use no built-in operator of a standard module it
does not extend: TLA⁺ gives such an operator no meaning there. And, as
SANY has it, `m` defines each name once, declares none it defines, has
none again from what it extends but a constant or variable declared
again as one, declares none an instance without a name gives it, and
defines none after such an instance gives it. (Such an instance may
give a name `m` has already: SANY warns, and keeps the earlier.) -/
def checkScope (mods : List Module) (m : Module) (names := false) : M Unit := do
  let ext := m.extends_.flatMap (exportsOf mods [m.name] · true)
  let inst (i : Instance) := if i.name.isEmpty then exportsOf mods [m.name] i.module false else []
  let mine := m.consts.map (·, 'c') ++ m.vars.map (·, 'v') ++
    ((m.defs.map (·.1) ++ (m.instances.filter (!·.name.isEmpty)).map (·.name)).filter written).map (·, 'd')
  -- a constant or variable declared again as one is the same
  let again (k k' : Char) := k == k' && k != 'd'
  for (x, k) in mine do
    if mine.any fun (y, k') => y == x && !again k k' then
      if (mine.filter (·.1 == x)).length > 1 then undef s!"{x}, which {m.name} defines or declares twice"
    if let some (_, o, _) := ext.find? fun (y, _, k') => y == x && !again k k' then
      undef s!"{x}, which {m.name} has from {o} and defines or declares again"
  for (x, _) in m.consts.map (·, ()) ++ m.vars.map (·, ()) do
    if let some i := m.instances.find? fun i => (inst i).any (·.1 == x) then
      undef s!"{x}, which {m.name} declares and has from INSTANCE {i.module}"
  for i in m.instances do
    for (x, _) in inst i do
      let later := (m.defs.drop i.after).map (·.1) ++
        (m.instances.filter fun j => !j.name.isEmpty && j.after ≥ i.after && j.name != i.name).map (·.name)
      if later.contains x then undef s!"{x}, which {m.name} has from INSTANCE {i.module} and defines again"
  -- what a definition binds is not a name in scope where it is
  let std := ((stdScope mods m).getD []).flatMap stdNames
  let top := ext.map (·.1) ++ std
  -- the names in scope after `k` definitions, and the constants and variables `decls` declared
  let scopeAt (k : Nat) (decls : List String) :=
    top ++ decls ++ (m.defs.take k).map (·.1) ++ m.instances.flatMap fun i =>
      if i.after > k then [] else if i.name.isEmpty then (inst i).map (·.1) else [i.name]
  let mut k := 0
  for (d, ps, e) in m.defs do
    if written d then
      -- a constant or variable is in scope after it is declared
      let decls := (m.consts ++ m.vars).filter fun x => (m.declAt.lookup x).all (· ≤ k)
      if let some x := (Expr.lambda ps e).rebinds (scopeAt k decls) then
        undef s!"{x}, which {d} binds where {m.name} has it already"
    k := k + 1
  for (a, i) in m.assumes.zipIdx do
    let (j, ds) := m.assumeAt[i]?.getD (m.defs.length, m.consts ++ m.vars)
    if let some x := a.rebinds (scopeAt j ds) then
      undef s!"{x}, which an ASSUME binds where {m.name} has it already"
  let some scope := stdScope mods m | pure ()
  -- its own, or of a module it extends or instantiates (a file of a standard module's name)
  let own := m.consts ++ m.vars ++ m.defs.map (·.1) ++ top ++ (m.instances.flatMap inst).map (·.1)
  for (ps, e) in m.defs.map (·.2) ++ m.assumes.map ([], ·) do
    for o in e.uses do
      if let some x := builtinModule o then
        if !scope.contains x && !own.contains o && !ps.contains o then
          undef s!"{o}, an operator of {x}, which {m.name} does not extend"
  -- what a USE or HIDE outside proofs names is here, as SANY has it
  let facts := m.theorems ++ mods.flatMap (·.theorems)
  let known := own ++ facts ++ m.instances.map (·.name) ++ scope.flatMap stdNames
  if let some why := refsError m known facts scope then undef why
  -- each name is defined, as SANY has it: a lenient reading, which takes a name bound anywhere in the
  -- definition, and leaves symbols and the parts of a definition (`D!1`) alone
  let ident (x : String) := x.all (fun c => c.isAlphanum || c == '_') && x.any Char.isAlpha
  let language := ["app", "IF", "ENABLED", "UNCHANGED", "SUBSET", "UNION", "DOMAIN", "BOOLEAN", "STRING",
    "TRUE", "FALSE", "WF_", "SF_", "SelectSeq"]
  -- a `LOCAL` definition of an operator declared `RECURSIVE` is the module's to see, as SANY has it
  let recLocal (x : String) := mods.any fun n => n.locals.contains x && n.recursive.any (·.1 == x)
  let defined (x : String) := known.contains x || language.contains x || recLocal x
  if names then for (ps, e) in m.defs.map (·.2) ++ m.assumes.map ([], ·) do
    let bound := ps ++ e.binds
    for o in e.uses do
      if bound.contains o then continue
      match o.splitOn "!" with
      | [x] => if ident x && !defined x then undef s!"{x}, which {m.name} does not define"
      | d :: x :: _ =>   -- `I!x` of an instance: `x` a definition of its module
        if let some i := m.instances.find? (·.name == d) then
          let exported := exportsOf mods [m.name] i.module false
          if (!exported.isEmpty || mods.any (·.name == i.module)) && ident x && !exported.any (fun p => p.1 == x) && !recLocal x then
            undef s!"{o}, which {i.module} does not define"
      | [] => pure ()

/-- `checkScope` with its names, of `m` and each module it uses. Not part of
flattening: the module as written (`asWritten`) lacks the definitions a
configuration replaces. -/
def checkNames (mods : List Module) (m : Module) (fuel := mods.length + 1) : M Unit :=
  match fuel with
  | 0 => pure ()
  | fuel + 1 => do
    checkScope mods m true
    for x in m.extends_ ++ m.instances.map (·.module) do
      if let some n := mods.find? (·.name == x) then checkNames mods n fuel

/-- `n` as a module that extends or instantiates it sees it: its `LOCAL`
definitions under names no module can write, `N$x`. -/
def hideLocals (n : Module) : Module :=
  let hidden (x : String) := s!"{n.name}${x}"
  let f (x : String) : Option (Option (List Expr) → Expr) :=
    if !n.locals.contains x then none else some fun
      | some args => .op (hidden x) args
      | none => .name (hidden x)
  { n with defs := n.defs.map fun (d, ps, e) => (if n.locals.contains d then hidden d else d, ps, e.rename f ps),
           assumes := n.assumes.map (·.rename f), locals := [] }

/-- `mods`, each with a definition `D!p` for each name `…D!p` a module
uses where `D` is a definition of it and `p` names a part of `D`
(`select`): an instance's `I!D!p` is then its `D!p`. Each is defined
right after `D`, so that what may use `D` may use it. -/
def withParts (mods : List Module) : List Module :=
  let used := (mods.flatMap fun m => (m.defs.map (·.2.2) ++ m.assumes ++
    m.instances.flatMap (·.substs.map (·.2))).flatMap Expr.uses).eraseDups.filter (·.contains '!')
  mods.map fun m =>
    let parts := (m.surface.flatMap fun (d, ps, e) => used.filterMap fun u =>
      let cs := u.splitOn "!"
      (List.range cs.length).findSome? fun i =>
        let path := cs.drop (i + 1)
        if cs[i]! != d || path.isEmpty then none else
        let x := "!".intercalate (d :: path)
        if m.defs.any (·.1 == x) then none else
        match select ps e path with
        | .ok (qs, e) => some (d, x, qs, e)
        | .error _ => none).foldl (fun out p => if out.any (·.2.1 == p.2.1) then out else out ++ [p]) []
    -- the parts of the `j`th definition, where it is the first of its name
    let after (j : Nat) (d : String) :=
      if (m.defs.take j).any (·.1 == d) then [] else (parts.filter (·.1 == d)).map (·.2)
    let shift (k : Nat) := k + ((m.defs.take k).zipIdx.map fun (q, j) => (after j q.1).length).sum
    { m with defs := m.defs.zipIdx.flatMap (fun (q, j) => q :: after j q.1) ++
               ((parts.filter fun p => !m.defs.any (·.1 == p.1)).map (·.2)),
             instances := m.instances.map fun i => { i with after := shift i.after },
             declAt := m.declAt.map fun (x, k) => (x, shift k) }

/-- `m` without its definitions of the names `xs`. -/
def Module.dropDefs (m : Module) (xs : List String) : Module :=
  let keep (q : String × List String × Expr) := !xs.contains q.1
  let shift (k : Nat) := ((m.defs.take k).filter keep).length
  { m with defs := m.defs.filter keep, instances := m.instances.map fun i => { i with after := shift i.after },
           declAt := m.declAt.map fun (x, k) => (x, shift k) }

/-- The modules as written, the first `m`: each §17.3 name `D!p` defined
as the part it selects, and without the definitions of `m` that `cfg`
replaces, `D <- E` or `D = e`, which are its constants. -/
def asWritten (mods : List Module) (m : Module) (cfg : Config) : Module × List Module :=
  match withParts (m :: mods) with
  | m' :: mods' => (m'.dropDefs (cfg.substs.map (·.1) ++ cfg.consts.map (·.1)), mods')
  | [] => (m, mods)

/-- `body` under `LET q == p IN` for each pair, the first innermost: it
sees `q` bound as a parameter `q` would be. -/
def letsOf (qps : List (String × String)) (body : Expr) : Expr :=
  qps.foldl (fun b (q, p) => .letIn q [] (.name p) b) body

/-- The parameters `#p0, …` of the definition an instance makes for an
operator constant of `k` arguments. -/
def opParams (k : Nat) : List String := (List.range k).map (s!"#p{·}")

/-- The parameters and body of the definition an instance makes for a
constant of arity `k` it substitutes `e` for. An operator constant
`Op(_)` takes values: an operator passed to it is `default`
(`Model.argMeaning`), as `LET x == #p IN …` makes it. -/
def substDef : Expr → Nat → List String × Expr
  | .lambda qs body, _ => (opParams qs.length, letsOf (qs.zip (opParams qs.length)) body)   -- `Op <- LAMBDA x : e`
  | .name y, k@(_ + 1) =>   -- `Op <- F`, `F` an operator: `Op(a)` is `F(a)`
    (opParams k, .op y ((opParams k).map fun p => .letIn "#z" [] (.name p) (.name "#z")))
  | e, _ => ([], e)

/-- Whether an argument can reach an `ENABLED`, `WF` or `SF` of `n`: some
definition with parameters has one, or uses a definition that does. -/
def passesIn (n : Module) : Bool :=
  let en := reaching n.defs fun _ e => !e.enabledActs.isEmpty || e.uses.contains "$in"
  n.defs.any fun (d, ps, _) => !ps.isEmpty && en.contains d

/-- The names `n`'s variables stand for, whose primes its `ENABLED` binds
(`Expr.instEnabled`): a kept one of `INSTANCE N` matters only where an
argument can bring in the instantiating module's own prime. -/
def instXs (i : Instance) (n : Module) : List String :=
  if (n.defs.all fun (_, _, e) => e.enabledActs.isEmpty) then []
  else n.vars.filter fun v => !(i.name.isEmpty && match (i.substs.lookup v).getD (.name v) with
    | .name y => y == v | _ => false) || passesIn n

/-- The definitions an instance `i` of module `n` (flattened) adds: for each
definition `D(q)` of `n`, `I!D(p, q)`, `n`'s names in it renamed to the
instance's; for each constant or variable `c` of `n`, one for what it
stands for (its substitution); and the twins `ENABLED` reads. -/
def instanceDefs (i : Instance) (n : Module) : List (String × List String × Expr) :=
  let p := if i.name.isEmpty then "" else i.name ++ "!"
  let declared := n.vars ++ n.consts
  let own := declared ++ n.defs.map (·.1)
  -- what a constant or variable of `N` stands for, under a name no module can
  -- write: as SANY, `I!v` names nothing (a trivial one of `INSTANCE N` is `v` itself)
  let trivial (v : String) := match (i.substs.lookup v).getD (.name v) with | .name y => y == v | _ => false
  -- (`N$v` for an instance without a name, as `N`'s LOCAL definitions are)
  let inner (x : String) :=
    if !declared.contains x || p.isEmpty && trivial x then p ++ x
    else (if p.isEmpty then i.module else p) ++ "$" ++ x
  -- The instance's parameters, passed on under names no module uses.
  let fresh := (List.range i.params.length).map (s!"#{p}{·}")   -- apart from those of instances in `N`
  let pre := fresh.map Expr.name
  let f (x : String) : Option (Option (List Expr) → Expr) :=
    if !own.contains x then none else some fun
      | some args => .op (inner x) (pre ++ args)
      | none => match pre, ((n.defs.find? (·.1 == x)).map (·.2.1.length)).getD ((n.arities.lookup x).getD 0) with
        | [], _ => .name (inner x)
        | _, 0 => .op (inner x) pre
        | _, k =>   -- an operator as an argument
          let qs := (List.range k).map (s!"#q{·}")
          .lambda qs (.op (inner x) (pre ++ qs.map Expr.name))
  let substs := declared.filterMap fun v =>
    if p.isEmpty && trivial v then none else
    let (ps, e) := substDef ((i.substs.lookup v).getD (.name v)) ((n.arities.lookup v).getD 0)
    some (inner v, i.params ++ ps, e)
  -- twinned in `N`'s own names, as the spec does (`twinOf`), then renamed
  let defs := (instEnabledAll i.module (instXs i n) n.defs n.defs).map fun (d, ps, e) => (p ++ d, fresh ++ ps, e.rename f ps)
  substs ++ defs

/-- `xs` with each list of `adds` placed before the element at its index
(after the last at `xs.length`). -/
def interleave {α} (adds : List (Nat × List α)) (xs : List α) : List α :=
  (List.range (xs.length + 1)).flatMap fun j => (adds.filter (·.1 == j)).flatMap (·.2) ++ xs[j]?.toList

/-- What `name` has from two modules it extends, `a` those before `b`.
SANY rejects a definition of one that is a constant or variable of the
other. Of two definitions written differently it only warns: `name` has the
first, as the flattening does, and each module its own, which the flattening
does not: `unknown` where the later module uses its own. -/
def checkClashes (name : String) (a b : Module) : M Unit := do
  let decls (k : Module) := k.consts ++ k.vars
  let both := fun (k k' : Module) => (k.defs.map (·.1)).find? (decls k').contains
  if let some x := (both a b).orElse fun _ => both b a then
    undef s!"{x}, which {name} has as a definition and as a constant or variable"
  for (d, _, _) in b.defs do
    if let (some (_, ps, e), some (_, ps', e')) := (a.defs.find? (·.1 == d), b.defs.find? (·.1 == d)) then
      if !(ps == ps' && e.same e') &&
          (b.defs.any (fun (_, qs, u) => !qs.contains d && u.uses.contains d) || b.assumes.any (·.uses.contains d)) then
        unknown s!"{d}, which modules {name} extends define differently, the later using its own"

/-- What renames each name of `xs` to `$user!x`, as `Expr.rename` takes it. -/
def userRen (xs : List String) (z : String) : Option (Option (List Expr) → Expr) :=
  if !xs.contains z then none else some fun
    | some args => .op s!"$user!{z}" args
    | none => .name s!"$user!{z}"

/-- `k` with each name of `xs` that it defines or declares, and each use of one in it, as `$user!x`. -/
def Module.renameOwn (k : Module) (xs : List String) : Module :=
  let n (x : String) := if xs.contains x then s!"$user!{x}" else x
  { k with consts := k.consts.map n, vars := k.vars.map n, arities := k.arities.map fun (x, a) => (n x, a),
           defs := k.defs.map fun (d, ps, e) => (n d, ps, e.rename (userRen xs) ps),
           assumes := k.assumes.map (·.rename (userRen xs)),
           instances := k.instances.map fun i => { i with substs := i.substs.map fun (v, e) => (v, e.rename (userRen xs) i.params) },
           locals := k.locals.map n, declAt := k.declAt.map fun (x, a) => (n x, a),
           recursive := k.recursive.map fun (x, a) => (n x, a) }

/-- A module without instances, `mods` the modules it may use: those it
extends declare its names; an instance `I(p) == INSTANCE N WITH v <- e`
defines `I!D(p, q)` for each definition `D(q)` of `N`, its variables and
constants `I!v(p)` the expressions substituted for them (by default, the
names themselves). A module not in `mods` is a standard one. A definition
`D` of a module `N` with `(N, D)` in `over` is what the configuration gives it,
under a name no module can write, `$cfg!N!D`. `fuel` bounds how deep
modules nest: past it, a module extends or instantiates itself. Without
`check`, it skips the static checks, which reject a module and change no
definition (`flattenParts_unchecked`): what the kernel can compute. -/
def flattenParts (mods : List Module) (m : Module) (over : List (String × String) := [])
    (fuel := mods.length + 1) (check := true) (root := false) : M Module :=
  match fuel with
  | 0 => undef s!"{m.name}, a module that extends or instantiates itself"
  | fuel + 1 => do
  if check then checkScope mods m
  if check then checkInstances mods m
  if check then checkLevels mods m
  for (n, x) in over do
    let ns := (m :: mods).filter (·.name == n)
    if !ns.any (·.defs.any (·.1 == x)) then
      if ns.any fun k => (k.extends_ ++ k.instances.map (·.module)).any standardModules.contains then
        unknown s!"[{n}] {x} in the configuration, where {x} may be an operator of a standard module {n} uses"
      else undef s!"[{n}] {x} in the configuration, where {n} defines no {x}"
  let find (x : String) := mods.find? (·.name == x)
  let mut out : Module := { m with extends_ := [], instances := [], defs := [] }
  for x in m.extends_ do
    if let some e := find x then
      let e := hideLocals (← flattenParts mods e over fuel check)
      if check then checkClashes m.name out e
      out := { out with consts := e.consts ++ out.consts, vars := e.vars ++ out.vars, arities := e.arities ++ out.arities,
                        defs := out.defs ++ e.defs, assumes := e.assumes ++ out.assumes, assumeAt := [] }
  -- the root's own name an instance's module uses of a standard module, which the root's
  -- would take: the root's is `$user!x` instead (as `userOps` does), nothing else reads it
  let shadow ← if !root then pure [] else do
    let own := (out.defs ++ m.defs).map (·.1) ++ out.consts ++ out.vars
    let mut xs : List String := []
    for i in m.instances do
      let some n := find i.module | continue
      let n := hideLocals (← flattenParts mods n over fuel check)
      let its := n.defs.map (·.1) ++ n.consts ++ n.vars
      for (_, ps, e) in n.defs do
        for x in e.uses do
          if !its.contains x && !ps.contains x && own.contains x && !over.any (·.2 == x) && !xs.contains x then
            xs := xs ++ [x]
    pure xs
  let m := m.renameOwn shadow
  out := out.renameOwn shadow
  let ext := out.defs
  for i in m.instances do
    -- a standard module's operators are the evaluator's own
    if (find i.module).isNone && standardModules.contains i.module then continue
    let some n := find i.module |
      if libraryModules.contains i.module then unknown s!"INSTANCE {i.module}, a library module the reference does not have"
      else undef s!"INSTANCE {i.module}, a module not found"
    let n := hideLocals (← flattenParts mods n over fuel check)
    -- a definition the module has before the instance it keeps, as SANY does
    let earlier := (m.defs.take i.after).map (·.1)
    let added := (instanceDefs i n).filter (!earlier.contains ·.1)
    -- a `LOCAL INSTANCE N` or `LOCAL I == INSTANCE N`: its definitions are
    -- this module's own, hidden from one that extends or instantiates it
    let isLocal := i.isLocal || !i.name.isEmpty && m.locals.contains i.name
    out := { out with defs := out.defs ++ added,
                      locals := if isLocal then out.locals ++ added.map (·.1) else out.locals,
                      -- the configuration's names, the same in every instance
                      arities := out.arities ++ n.arities.filter (·.1.startsWith "$cfg!") }
  let mine := m.defs.map fun (d, ps, e) =>
    if !over.contains (m.name, d) then (d, ps, e) else
    let y := s!"$cfg!{m.name}!{d}"
    (d, ps, if ps.isEmpty then .name y else .op y (ps.map .name))
  let given := m.defs.filterMap fun (d, ps, _) =>
    if over.contains (m.name, d) then some (s!"$cfg!{m.name}!{d}", ps.length) else none
  -- `$capture`: `M!D` of a LET's instance, applied to the names passed to it
  let capture (x : String) : Option (Option (List Expr) → Expr) :=
    if x != "$capture" then none else some fun
      | some (.name z :: caps) =>
        let k := (((out.defs ++ m.defs).find? (·.1 == z)).map (·.2.1.length)).getD caps.length - caps.length
        if k == 0 then .op z caps else
          let qs := (List.range k).map (s!"#q{·}")
          .lambda qs (.op z (caps ++ qs.map Expr.name))
      | args => .op x (args.getD [])
  let mine := mine.map fun (d, ps, e) => (d, ps, e.rename capture)
  -- a name an instance's module uses but neither defines nor declares is
  -- a standard module's, which this module's own of that name would take
  let own := (out.defs ++ mine).map (·.1) ++ out.consts ++ out.vars
  for i in m.instances do
    let some n := find i.module | continue
    let n := hideLocals (← flattenParts mods n over fuel check)
    let its := n.defs.map (·.1) ++ n.consts ++ n.vars
    for (_, ps, e) in n.defs do
      for x in e.uses do
        if !its.contains x && !ps.contains x && own.contains x then
          unknown s!"INSTANCE {i.module} in {m.name}, where {i.module}'s {x} is a standard module's and {m.name} has its own"
    -- a definition this module has before an instance without a name that
    -- gives it again: its own uses mean the instance's, which flattening
    -- cannot keep apart, unless the two are written alike of the same names
    let earlier := (m.defs.take i.after).map (·.1)
    let kept (y : String) := (n.vars ++ n.consts).contains y &&
      match (i.substs.lookup y).getD (.name y) with | .name z => z == y | _ => false
    let added := instanceDefs i n
    for (d, ps, e) in added.filter (earlier.contains ·.1) do
      let used := added.any fun q => !earlier.contains q.1 && q.2.2.uses.contains d
      let same := match m.defs.find? (·.1 == d) with
        | some (_, ps', e') => ps == ps' && e.same e' &&
            e.uses.all fun y => ps.contains y || kept y || !its.contains y && !own.contains y
        | none => false
      if used && !same then
        unknown s!"INSTANCE {i.module} in {m.name}, which has {d} already: {i.module}'s definitions use its own {d}"
  -- each instance's definitions where it is written, so that each name is
  -- defined before what uses it
  let adds ← m.instances.mapM fun i => do
    let some n := find i.module | pure (0, [])
    let n := hideLocals (← flattenParts mods n over fuel check)
    pure (min i.after m.defs.length, (instanceDefs i n).filter (!((m.defs.take i.after).map (·.1)).contains ·.1))
  pure { out with defs := ext ++ interleave adds mine, arities := given ++ out.arities }

/-- `m` with each parameter named as one of its definitions, as
`Ign(P(_)) == FALSE` before `P == ...`, named apart: `P#` (more `#`
while taken). A bound name means the same by any name; so each name is
bound once, as the theorems take it (`ModOk`). -/
def Module.paramsApart (m : Module) : Module :=
  let names := m.defs.map (·.1)
  { m with defs := m.defs.map fun (x, ps, e) =>
      let clash := ps.filter names.contains
      if clash.isEmpty then (x, ps, e) else
      let fresh (p : String) : String := Id.run do
        let mut q := p ++ "#"
        for _ in [0:ps.length + names.length] do
          if names.contains q || ps.contains q then q := q ++ "#"
        pure q
      let new (p : String) : String := if clash.contains p then fresh p else p
      (x, ps.map new, e.rename fun y => if clash.contains y then
        some fun | none => .name (new y) | some as => .op (new y) as else none) }

/-- Whether the parameter `p` is primed in `e`, as SANY has it: in `e'`
or `UNCHANGED e`, as a subscript (`[A]_v`, `<<A>>_v`, `WF_v`, `SF_v`),
or in an argument for a parameter primed in the definition applied, a
`LET`'s too (`seen` those being read). -/
partial def primedIn (defs : List (String × List String × Expr)) (seen : List String) (p : String) (e : Expr) : Bool :=
  go defs [] e
where
  /-- Whether `a` mentions `p`, itself or by a `LET` name of no parameters. -/
  has (lets : List (String × Expr)) (a : Expr) : Bool :=
    a.uses.any fun y => y == p || (lets.lookup y).any (has (lets.filter (·.1 != y)))
  go (defs : List (String × List String × Expr)) (lets : List (String × Expr)) : Expr → Bool
    | .op "'" [a] | .op "UNCHANGED" [a] => has lets a
    | .op "[A]_" [a, v] | .op "<<A>>_" [a, v] | .op "WF_" [v, a] | .op "SF_" [v, a] => has lets v || go defs lets a
    | .op f args => args.any (go defs lets) || match defs.find? (·.1 == f) with
      | some (_, ps, d) => !seen.contains f && (ps.zip args).any fun (q, a) => has lets a && primedIn defs (f :: seen) q d
      | none => false
    | .letIn x ps d b => go defs lets d ||
      if ps.isEmpty then go defs ((x, d) :: lets) b else go ((x, ps, d) :: defs) lets b
    | e => ((e.mapKids (m := StateM (List Expr)) fun k => do modify (k :: ·); pure k).run []).2.any (go defs lets)

/-- No parameter of a recursive operator primed, as SANY checks: its
level checking assumes none is ("Argument 1 of recursive operator R is
primed"); and a fixed point shown of each (`unfixed?`), else `unknown`. The
operators are those `m` and the modules it extends declare `RECURSIVE`
(`recs`), `fm` the module flattened. -/
def checkRecursive (fm : Module) (recs : List (String × Nat)) : M Unit := do
  for (x, k) in recs do
    let some (_, ps, d) := fm.defs.find? (·.1 == x) | continue
    for (p, i) in (ps.drop k).zipIdx do
      if primedIn fm.defs [x] p d then
        undef s!"argument {i + 1} of the recursive operator {(x.splitOn "$").head!} is primed, which SANY rejects"
    if unfixed? fm.defs x k then
      unknown s!"RECURSIVE {(x.splitOn "$").head!}, whose fixed point is not shown to exist"

/-- `flattenParts` of the modules with the parts of definitions they
name (`withParts`), parameters named apart (`paramsApart`); no
parameter of a recursive operator primed (`checkRecursive`). -/
def flatten (mods : List Module) (m : Module) (over : List (String × String) := []) : M Module := do
  let fm ← match withParts (m :: mods) with
    | m :: mods => flattenParts mods m over (root := true)
    | [] => flattenParts mods m over (root := true)
  -- the modules `m` extends, whose definitions keep their names
  let rec ext (fuel : Nat) (k : Module) : List Module := match fuel with
    | 0 => []
    | fuel + 1 => k :: k.extends_.flatMap fun x => ((mods.find? (·.name == x)).map (ext fuel)).getD []
  checkRecursive fm ((ext (mods.length + 1) m).flatMap (·.recursive))
  pure fm.paramsApart

/-- The names of `e` that nothing in `defs` defines, as the model values
they are in a trace; in a configuration, where `defs` is empty, every
name is one, a definition's too, as TLC reads it. -/
def modelValues (defs : Env) (e : Expr) : Env :=
  (e.names.filter fun n => (defs.lookup n).isNone && !["Nat", "Int", "BOOLEAN", "STRING"].contains n).map
    fun n => (n, .val (.model n))

/-- `cfg` with each name `x` of a constant, a definition or an operator it gives that `flatten` read as
`$user!x` of `fm` (`flattenParts`, where an instance's module uses a standard operator `x` that the root has its own of): that. -/
def Config.userNames (cfg : Config) (fm : Module) : Config :=
  let r (x : String) := if (fm.consts ++ fm.defs.map (·.1)).contains s!"$user!{x}" then s!"$user!{x}" else x
  { cfg with consts := cfg.consts.map fun (x, e) => (r x, e), rows := cfg.rows.map fun (x, a, e) => (r x, a, e),
             substs := cfg.substs.map fun (x, y) => (r x, r y) }

/-- The configuration's substitutions `C <- D`, and `C <- [N] D` as one
for `$cfg!N!C`, the name `flattenParts` gives `N`'s `C`. -/
def Config.allSubsts (cfg : Config) : List (String × String) :=
  cfg.substs ++ cfg.modSubsts.map fun ((n, x, y) : String × String × String) => (s!"$cfg!{n}!{x}", y)

/-- The configuration's constants `C = e`, and `C = [N] e` as one for
`$cfg!N!C`. -/
def Config.allConsts (cfg : Config) : List (String × Expr) :=
  cfg.consts ++ cfg.modConsts.map fun ((n, x, e) : String × String × Expr) => (s!"$cfg!{n}!{x}", e)

/-- The world of a module and its configuration: the configuration's
constants and substitutions over the module's definitions; a constant's
names that nothing defines are model values. Its rows are not read: they are
definitions by then (`Spec.Model.rowsAsDefs`). -/
def mkWorld (m : Module) (cfg : Config) : M World := do
  let defs : Env := m.defs.map fun (x, ps, e) => (x, if ps.isEmpty then .expr e [] else .op ps e [])
  let base : World := { defs, vars := m.vars }
  let c := world .exec base
  let consts ← cfg.allConsts.mapM fun (x, e) => do pure (x, Def.val (← c.ev .empty (modelValues [] e) e))
  let substs ← cfg.allSubsts.mapM fun (x, y) => match (consts ++ defs).lookup y with
    | some d => pure (x, d)
    | none =>
      -- an operator of the language or a standard module: Plus <- +, PLen <- Len
      let binary := (infixes.lookup y).isSome
      if !binary && (builtinModule y).isNone then undef s!"{x} <- {y}, which nothing defines" else
      let ps := (List.range (if binary then 2 else (m.arities.lookup x).getD 0)).map (s!"${·}")
      pure (x, if ps.isEmpty then Def.expr (.name y) [] else Def.op ps (.op y (ps.map .name)) [])
  pure { base with defs := consts ++ substs ++ defs }

/-! ## Linear-time temporal logic -/

/-- Atoms are state predicates and actions of a step (`Manyanlib/Ref/Behavior.lean`). -/
abbrev Formula := Ltl (Expr × Env)

/-- Whether an expression is temporal, its definitions expanded: each of
the world's once, as one found not temporal stays so. -/
def temporal (c : Ctx) (ρ : Env) (depth : Nat) (e : Expr) : Bool :=
  (go ρ depth e).run' [] |>.run
where
  -- `x`'s body `b`, in `ρ'`, unless `x`, a definition of the world, was expanded before
  expand (ρ : Env) (x : String) (ρ' : Env) (depth : Nat) (b : Expr) : StateM (List String) Bool := do
    if (ρ.lookup x).isNone then
      if (← get).contains x then return false
      modify (x :: ·)
    go ρ' depth b
  termination_by (depth, sizeOf b + 1)
  go (ρ : Env) (depth : Nat) (e : Expr) : StateM (List String) Bool := match e with
    | .op o args => do
      if ["[]", "<>", "~>", "WF_", "SF_"].contains o then return true
      if ← args.attach.anyM (fun ⟨a, _⟩ => go ρ depth a) then return true
      match depth with
      | 0 => return false
      | k + 1 =>
        match c.lookup ρ o with
        | some (.op _ body ρ') => expand ρ o ρ' k body
        | _ => return false
    | .name x => do
      match depth with
      | 0 => return false
      | k + 1 =>
        match c.lookup ρ x with
        | some (.expr e ρ') | some (.op [] e ρ') => expand ρ x ρ' k e
        | _ => return false
    | .letIn _ _ d b => do pure ((← go ρ depth d) || (← go ρ depth b))
    | .bind _ _ S b => do pure ((← go ρ depth S) || (← go ρ depth b))
    | .case arms o => do
      if ← arms.attach.anyM (fun ⟨(p, e), _⟩ => do pure ((← go ρ depth p) || (← go ρ depth e))) then return true
      match o with
      | some e => go ρ depth e
      | none => return false
    | _ => return false
  termination_by (depth, sizeOf e)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; simp; omega)
      | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at this ⊢; omega)

/-- `f /\ g`, a constant side deciding it or dropped. -/
def Ltl.conj : Ltl α → Ltl α → Ltl α
  | .ff, _ | _, .ff => .ff
  | .tt, g | g, .tt => g
  | f, g => .and f g

/-- `f \/ g`, a constant side deciding it or dropped. -/
def Ltl.disj : Ltl α → Ltl α → Ltl α
  | .tt, _ | _, .tt => .tt
  | .ff, g | g, .ff => g
  | f, g => .or f g

/-- The value of an expression of constant level, the same in every
state (`tie_const`), if it is a Boolean. -/
def constBool (c : Ctx) (ρ : Env) (e : Expr) : Option Bool :=
  if c.constLevel 100 ρ e then (c.ev .empty ρ e >>= asBool).toOption else none

/-- What a temporal formula binds a name to: an expression of constant
level is its value, the same in every state (`tie_const`), as `\\A` and
`\\E` bind one. -/
def foldDef (c : Ctx) : Def → Def
  | .expr e ρ => if c.constLevel 100 ρ e then
      match c.ev .empty ρ e with
      | .ok v => .val v
      | .error _ => .expr e ρ
    else .expr e ρ
  | d => d

/-- A part not temporal (or its negation, if not `pos`): its atom, or the
constant it is, if of constant level. -/
def leaf (c : Ctx) (ρ : Env) (pos : Bool) (e : Expr) : Formula :=
  match constBool c ρ e with
  | some b => if b == pos then .tt else .ff
  | none => .atom (e, ρ) pos

/-- A definition that keeps an expression to evaluate where it is used, with the
environment it was made in. -/
def Def.isClosure : Def → Bool
  | .val _ => false
  | .expr .. | .op .. => true

/-- What the `LET` of `n` wraps: the expression of the closure `ρ` binds it to, wrapped by `wrap`
in the environment it was made in. -/
def wrapDef (wrap : Env → Expr → Option Expr) (ρ : Env) (n : String) : Option (String × List String × Expr) :=
  match ρ.lookup n with
  | some (.expr d ρ') => (wrap ρ' d).map fun w => (n, ([] : List String), w)
  | some (.op ps d ρ') => if ps.isEmpty || !ρ'.isEmpty then none else some (n, ps, d)
  | _ => none

/-- Whether `ρ` binds a name `e` mentions to a value. -/
def valNamed (ρ : Env) (e : Expr) : Bool :=
  (namesIn e).any fun n => match ρ.lookup n with | some (.val _) => true | _ => false

/-- `l`, each name once. -/
def dedupNames (l : List String) : List String :=
  l.foldr (fun n acc => if acc.contains n then acc else n :: acc) []

/-- The closures of `ρ` that `e` names, once each. -/
def closureNames (ρ : Env) (e : Expr) : List String :=
  dedupNames ((namesIn e).filter fun n => (ρ.lookup n).any Def.isClosure)

/-- No `LET` captures a name of an earlier one: no expression a `LET` wraps names a `LET` before it (the first is
outermost). An expression may name its own `LET`'s name, or a later one's: where it is read, neither is bound. -/
def safeOrder : List (String × List String × Expr) → Bool
  | [] => true
  | q :: L => L.all (fun q' => !(namesIn q'.2.2).contains q.1) && safeOrder L

/-- The `LET`s do not capture (`safeOrder`). -/
def wrapSafe (_ : List String) (ws : List (String × List String × Expr)) : Bool := safeOrder ws

/-- `e`, the closures of `ρ` it names wrapped around it as `LET`s, each with the expression it
keeps, wrapped in turn (`f` the depth that reaches): `e` in the empty environment means what
`e` means in `ρ`. None where that is not so: a name `e` mentions bound to a value (not a
closure), an operator `LET` made in an environment that is not empty, or a name a `LET`
wraps that an expression a later `LET` wraps mentions too (the earlier `LET` would capture). -/
def wrapEnv : Nat → Env → Expr → Option Expr
  | 0, _, _ => none
  | f + 1, ρ, e =>
    if valNamed ρ e then none else
    (((closureNames ρ e).mapM (wrapDef (wrapEnv f) ρ)).bind fun ws =>
      if wrapSafe (closureNames ρ e) ws then some (ws.foldr (fun (n, ps, w) acc => Expr.letIn n ps w acc) e) else none)

/-- `ENABLED y`'s `y`. -/
def enabledArg : Expr → Option Expr
  | .op "ENABLED" [y] => some y
  | _ => none

/-- What a part not temporal is an atom of: itself with `ρ`, or, where `ρ` has closures,
the part with them wrapped around it (`wrapEnv`; of `ENABLED`, its argument) in the empty
environment, so that the atom has no closure. -/
def leafAtomOf (ρ : Env) (e : Expr) : Expr × Env :=
  if ρ.any (·.2.isClosure) then
    match enabledArg e with
    | some y => match wrapEnv 64 ρ y with
      | some y' => (.op "ENABLED" [y'], [])
      | none => (e, ρ)
    | none => match wrapEnv 64 ρ e with
      | some e' => (e', [])
      | none => (e, ρ)
  else (e, ρ)

/-- `leaf`, its atom `leafAtomOf`: where `ρ` has no closure, `leaf`. -/
def leafAtom (c : Ctx) (ρ : Env) (pos : Bool) (e : Expr) : Formula :=
  match constBool c ρ e with
  | some b => if b == pos then .tt else .ff
  | none => .atom (leafAtomOf ρ e) pos

theorem atomOf_vals {ρ : Env} (h : ρ.any (·.2.isClosure) = false) (e : Expr) : leafAtomOf ρ e = (e, ρ) := by
  unfold leafAtomOf; simp only [h]; rfl

theorem leafAtom_vals {c : Ctx} {ρ : Env} (h : ρ.any (·.2.isClosure) = false) (pos : Bool) (e : Expr) :
    leafAtom c ρ pos e = leaf c ρ pos e := by
  unfold leafAtom leaf
  cases constBool c ρ e with
  | some b => rfl
  | none => simp only [atomOf_vals h]

theorem leafAtom_nil (c : Ctx) (pos : Bool) (e : Expr) : leafAtom c [] pos e = leaf c [] pos e :=
  leafAtom_vals rfl pos e

/-- The arms of a `CASE`, each guard (`wrapEnv`) with the closures of `ρ` it names wrapped around it, to be
read in the empty environment: the arm's expression is kept. None where a guard cannot be wrapped. -/
def wrapArms (ρ : Env) (arms : List (Expr × Expr)) : Option (List (Expr × Expr)) :=
  arms.mapM fun q => (wrapEnv 64 ρ q.1).map fun g => (g, q.2)

/-- The environment and arms the guards of a `CASE` are read in: where `ρ` has closures, the empty one and the
arms with their guards wrapped (`wrapArms`), so that a guard is the one written at the call site with what it
names around it; else `ρ` and the arms. -/
def caseEnv (ρ : Env) (arms : List (Expr × Expr)) : Env × List (Expr × Expr) :=
  if ρ.any (·.2.isClosure) then
    match wrapArms ρ arms with
    | some arms' => ([], arms')
    | none => (ρ, arms)
  else (ρ, arms)

theorem caseEnv_vals {ρ : Env} (h : ρ.any (·.2.isClosure) = false) (arms : List (Expr × Expr)) :
    caseEnv ρ arms = (ρ, arms) := by
  unfold caseEnv; simp only [h]; rfl

/-- The arm a `CASE` whose guards are of constant level takes: that of
the true guards if they all have the same arm, else `OTHER` if none is.
(Of true arms that differ, `CASE` chooses among them.) -/
def caseArm (c : Ctx) (ρ : Env) (arms : List (Expr × Expr)) (other : Option Expr) : Option Expr :=
  if arms.any fun q => (constBool c ρ q.1).isNone then none else
  match arms.filter fun q => constBool c ρ q.1 == some true, other with
  | q :: t, _ => if t.all fun q' => q'.2.same q.2 then some q.2 else none
  | [], some o => some o
  | [], none => none

theorem caseArm_lt {c ρ arms other a} (h : caseArm c ρ arms other = some a) :
    sizeOf a < sizeOf (Expr.case arms other) := by
  unfold caseArm at h
  split at h; · simp at h
  split at h
  · next q t heq =>
    split at h
    · cases h
      have hm : q ∈ arms := (List.mem_filter.1 (heq ▸ List.mem_cons_self ..)).1
      have := List.sizeOf_lt_of_mem hm
      obtain ⟨p, a'⟩ := q
      simp at this ⊢; omega
    · simp at h
  · cases h; simp; omega
  · simp at h

theorem pair_snd_lt (q : Expr × Expr) : sizeOf q.2 < sizeOf q := by cases q; simp; omega

/-- `f /\ g` of the formulas (`f \/ g`, if not `pos`: the dual). -/
def Ltl.pand {α} (pos : Bool) (f g : Ltl α) : Ltl α := if pos then Ltl.conj f g else Ltl.disj f g

/-- `f \/ g` of the formulas (`f /\ g`, if not `pos`: the dual). -/
def Ltl.por {α} (pos : Bool) (f g : Ltl α) : Ltl α := if pos then Ltl.disj f g else Ltl.conj f g

/-- `Ltl.pand`, no constant folded: every atom is kept. -/
def Ltl.rand {α} (pos : Bool) (f g : Ltl α) : Ltl α := if pos then .and f g else .or f g

/-- `Ltl.por`, no constant folded: every atom is kept. -/
def Ltl.ror {α} (pos : Bool) (f g : Ltl α) : Ltl α := if pos then .or f g else .and f g

/-- What `CASE` means of guards some of which are not constants, where they
leave no value open (`settledF`): the arm of the first guard that holds, else
`OTHER`'s `o`, else nothing; as a formula (its dual, if not `pos`). `fs` are the
arms' formulas. -/
def caseFormula (c : Ctx) (ρ : Env) (pos : Bool) : List (Expr × Expr) → List Formula → Formula → Formula
  | (g, _) :: arms, f :: fs, o =>
    Ltl.por pos (Ltl.pand pos (leaf c ρ pos g) f)
      (Ltl.pand pos (leaf c ρ (!pos) g) (caseFormula c ρ pos arms fs o))
  | _, _, o => o

/-- Where the guards of `CASE` `arms` (`other`: whether it has `OTHER`) leave no
value open, as a formula (its dual, if not `pos`): the first guard that holds has
each later one that holds say the same arm (`Expr.same`, as `caseArm` asks), or no
guard holds and there is an `OTHER`. No constant is folded, so that it reads every
guard (`settledF_all`). -/
def settledF (c : Ctx) (ρ : Env) (other pos : Bool) : List (Expr × Expr) → Formula
  | [] => if other == pos then .tt else .ff
  | (g, a) :: arms =>
    Ltl.ror pos
      (Ltl.rand pos (leaf c ρ pos g) (arms.foldr (fun q r => if q.2.same a then r else Ltl.rand pos (leaf c ρ (!pos) q.1) r)
        (if pos then .tt else .ff)))
      (Ltl.rand pos (leaf c ρ (!pos) g) (settledF c ρ other pos arms))

/-- Whether a `CASE`'s guards, with its `OTHER` or not, in an environment, leave no
value open at each step a property is read at: what a check of those steps says. -/
abbrev Calm := Env → List (Expr × Expr) → Bool → M Bool

/-- No `CASE` is known to leave no value open. -/
def Calm.never : Calm := fun _ _ _ => pure false

/-- Each `CASE` is taken to leave no value open: to write the formula a property is
read as, as `ref model` writes it where its search finds it so; no answer rests on it. -/
def Calm.assumed : Calm := fun _ _ _ => pure true

/-- `e` (or `~e`, if not `pos`) in negation normal form; `depth` the
definitions expanded to reach it. A part of constant level is a
constant: a side it decides decides `/\` or `\/`, whatever the other
side is. A `CASE` whose guards are not all constants is read only where `settled`
says its guards leave no value open at any step the formula is read at: TLA⁺
leaves the value open where several guards hold with arms that differ, or none
holds and there is no `OTHER`. -/
def toLtl (c : Ctx) (ρ : Env) (pos : Bool) (e : Expr) (depth : Nat := 0) (settled : Calm := Calm.never) : M Formula := do
  if !temporal c ρ 64 e then return leafAtom c ρ pos e
  if h : depth > 1000 then unknown "a temporal formula nested too deep" else
  -- `f /\ g` (`f \/ g`, if not `pos`), and its dual
  let and (f g : Formula) := if pos then Ltl.conj f g else Ltl.disj f g
  let or (f g : Formula) := if pos then Ltl.disj f g else Ltl.conj f g
  let always (f : Formula) := if pos then Ltl.always f else Ltl.eventually f
  let eventually (f : Formula) := if pos then Ltl.eventually f else Ltl.always f
  match e with
  | .op "~" [a] => toLtl c ρ (!pos) a depth settled
  | .op "/\\" [a, b] => do pure (and (← toLtl c ρ pos a depth settled) (← toLtl c ρ pos b depth settled))
  | .op "\\/" [a, b] => do pure (or (← toLtl c ρ pos a depth settled) (← toLtl c ρ pos b depth settled))
  | .op "=>" [a, b] => do pure (or (← toLtl c ρ (!pos) a depth settled) (← toLtl c ρ pos b depth settled))
  -- (a => b) /\ (b => a)
  | .op "<=>" [a, b] => do
    let ab := or (← toLtl c ρ (!pos) a depth settled) (← toLtl c ρ pos b depth settled)
    pure (and ab (or (← toLtl c ρ (!pos) b depth settled) (← toLtl c ρ pos a depth settled)))
  | .op "[]" [a] => do pure (always (← toLtl c ρ pos a depth settled))
  | .op "<>" [a] => do pure (eventually (← toLtl c ρ pos a depth settled))
  -- [](a => <>b)
  | .op "~>" [a, b] => do
    let na ← toLtl c ρ (!pos) a depth settled
    pure (always (or na (eventually (← toLtl c ρ pos b depth settled))))
  -- WF_v(A) == <>[](ENABLED <<A>>_v) => []<><<A>>_v, that is []<>(~ENABLED <<A>>_v \/ <<A>>_v):
  -- one eventuality, not a choice between two that a tableau would carry along.
  -- SF_v(A): []<> in place of <>[], negated <>[]~; the two do not merge.
  | .op "WF_" [v, a] => pure (always (eventually (or (leafAtom c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]]))
                               (leafAtom c ρ pos (.op "<<A>>_" [a.unmark, v])))))
  | .op "SF_" [v, a] => pure (or (eventually (always (leafAtom c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]]))))
                               (always (eventually (leafAtom c ρ pos (.op "<<A>>_" [a.unmark, v])))))
  | .op "IF" [p, a, b] =>
    -- a guard of constant level is a constant: the formula is the branch it chooses
    match constBool c ρ p with
    | some g => toLtl c ρ pos (if g then a else b) depth settled
    | none => do
      -- (p /\ a) \/ (~p /\ b)
      let pa := and (leafAtom c ρ pos p) (← toLtl c ρ pos a depth settled)
      pure (or pa (and (leafAtom c ρ (!pos) p) (← toLtl c ρ pos b depth settled)))
  | .case arms other => match h : caseArm c ρ arms other with
    | some a => have := caseArm_lt h; toLtl c ρ pos a depth settled
    | none =>
      -- guards all constants and none the one TRUE: TLA⁺ leaves it open
      if arms.all (fun q => (constBool c ρ q.1).isSome) then
        unknown "a CASE in a temporal formula whose guards are not constant, or of several TRUE"
      else if ← settled (caseEnv ρ arms).1 (caseEnv ρ arms).2 other.isSome then do
        let fs ← arms.mapM fun q => toLtl c ρ pos q.2 depth settled
        let o ← match other with
          | some o => toLtl c ρ pos o depth settled
          | none => pure (if pos then .ff else .tt)
        pure (caseFormula c (caseEnv ρ arms).1 pos (caseEnv ρ arms).2 fs o)
      else unknown "a CASE in a temporal formula whose guards leave a value open at a state"
  | .letIn x ps d b => toLtl c ((x, foldDef c (if ps.isEmpty then .expr d ρ else .op ps d ρ)) :: ρ) pos b depth settled
  | .bind .all x s b | .bind .ex x s b => do
    let quantified := match e with | .bind .all .. => true | _ => false
    let vs ← asSet (← c.ev .empty ρ s)
    let parts ← vs.mapM fun v => toLtl c ((x, .val v) :: ρ) pos b depth settled
    let conj := quantified == pos   -- \A, or ~\E
    pure (parts.foldl (if conj then .conj else .disj) (if conj then .tt else .ff))
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => toLtl c ρ' pos d (depth + 1) settled
    | _ => unknown s!"the temporal formula {x}"
  | .op f args => match c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length != args.length then undef s!"{f} applied to {args.length} arguments"
      else toLtl c (ps.zip (args.map (foldDef c ∘ c.arg ρ)) ++ ρ') pos body (depth + 1) settled
    | _ => unknown s!"the temporal operator {f}"
  | _ => unknown "a temporal formula of this form"
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega) | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases ‹Expr × Expr›; simp at this ⊢; omega)

/-- Each answer of `x` is `y`'s. -/
def M.le {α} (x y : M α) : Prop := ∀ a, x = .ok a → y = .ok a

theorem M.le_refl {α} (x : M α) : M.le x x := fun _ h => h
theorem M.le_pure {α} (a : α) : M.le (pure a : M α) (pure a) := fun _ h => h
theorem M.le_bind {α β} {x y : M α} {k l : α → M β} (hx : M.le x y) (hk : ∀ a, M.le (k a) (l a)) :
    M.le (x >>= k) (y >>= l) := by
  intro r h
  cases hx' : x with
  | error e => rw [hx'] at h; simp [bind, Except.bind] at h
  | ok a =>
    rw [hx'] at h
    simp only [bind, Except.bind] at h ⊢
    rw [hx _ hx']
    exact hk a r h

theorem M.le_bind' {α β} {x y : M α} {k l : α → M β}
    (hx : ∀ a, x = .ok a → ∀ r, k a = .ok r → y = .ok a) (hk : ∀ a r, k a = .ok r → l a = .ok r) :
    M.le (x >>= k) (y >>= l) := by
  intro r h
  cases hx' : x with
  | error e => rw [hx'] at h; simp [bind, Except.bind] at h
  | ok a =>
    rw [hx'] at h
    simp only [bind, Except.bind] at h ⊢
    rw [hx a hx' r h]
    exact hk a r h

theorem M.le_map {α β} {x y : M α} {g : α → β} (hx : M.le x y) : M.le (g <$> x) (g <$> y) := by
  intro r h
  cases hx' : x with
  | error e => rw [hx'] at h; simp [Functor.map, Except.map] at h
  | ok a =>
    rw [hx'] at h
    simp only [Functor.map, Except.map] at h ⊢
    rw [hx _ hx']; exact h

theorem M.le_mapM {α β} {f g : α → M β} : ∀ {l : List α}, (∀ a ∈ l, M.le (f a) (g a)) → M.le (l.mapM f) (l.mapM g)
  | [], _ => M.le_refl _
  | a :: l, h => by
    simp only [List.mapM_cons]
    exact M.le_bind (h a (.head _)) fun b => M.le_bind (M.le_mapM fun x hx => h x (.tail _ hx)) fun _ => M.le_refl _

/-- Where `toLtl` reads a formula with `Z₁`, it reads it as it does with a `Z₂` that says each `CASE` leaves no
value open that `Z₁` does: its answers, with `Z₁`, are its answers with `Z₂`. -/
theorem toLtl_mono {c : Ctx} {Z₁ Z₂ : Calm} (hZ : ∀ ρ arms other, Z₁ ρ arms other = .ok true → Z₂ ρ arms other = .ok true)
    (ρ : Env) (pos : Bool) (e : Expr) (depth : Nat) :
    M.le (toLtl c ρ pos e depth Z₁) (toLtl c ρ pos e depth Z₂) := by
  fun_induction toLtl c ρ pos e depth Z₁
  all_goals (conv => arg 2; rw [toLtl.eq_def])
  all_goals simp only [*, ↓reduceIte, Bool.false_eq_true, ↓reduceDIte]
  all_goals repeat (first
    | exact M.le_refl _
    | exact M.le_pure _
    | assumption
    | (apply M.le_bind (by assumption); intro _)
    | (apply M.le_map (by assumption)))
  case case25 =>
    have ih := ‹M.le _ _›
    have e : ∀ (args : List Expr) (g : Expr → Def),
        List.map (fun x : {x // x ∈ args} => match x with | ⟨x, h⟩ => g x) args.attach = List.map g args := by
      intro args g; simp
    rw [e] at ih
    exact ih
  case case19 => exact M.le_bind (M.le_refl _) fun _ => M.le_bind (M.le_refl _) fun _ => M.le_bind (M.le_mapM fun v _ => by solve_by_elim) fun _ => M.le_refl _
  case case20 => exact M.le_bind (M.le_refl _) fun _ => M.le_bind (M.le_refl _) fun _ => M.le_bind (M.le_mapM fun v _ => by solve_by_elim) fun _ => M.le_refl _
  case case15 =>
    have h1 := ‹caseArm c _ _ _ = some _›
    split
    · next a' heq =>
      have := Option.some.inj (heq.symm.trans h1)
      subst this
      assumption
    · next heq => rw [‹caseArm c _ _ _ = some _›] at heq; cases heq
  case case16 =>
    split
    · next a' heq => rw [‹caseArm c _ _ _ = none›] at heq; cases heq
    · exact M.le_refl _
  case case17 =>
    split
    all_goals
      generalize caseArm c _ _ _ = ca at *
      obtain rfl : ca = none := ‹ca = none›
      refine M.le_bind' (fun z hz r hk => ?_) (fun z r hk => ?_)
      · cases z
        · simp [unknown, throw, throwThe, MonadExceptOf.throw] at hk
        · exact hZ _ _ _ hz
      · cases z
        · exact hk
        · simp only [↓reduceIte] at hk ⊢
          refine (M.le_bind (M.le_mapM fun q hq => by solve_by_elim) fun fs => ?_) r hk
          first
            | exact M.le_refl _
            | exact M.le_bind (by solve_by_elim) fun _ => M.le_refl _

/-- A formula's conjuncts. -/
def Ltl.conjuncts : Formula → List Formula
  | .and a b => a.conjuncts ++ b.conjuncts
  | .tt => []
  | f => [f]

/-! ## The tableau -/

/-- A formula numbered by its subformulas: `nodes[i]` names its operands
by their numbers. -/
inductive Node where
  | atom (a : Expr × Env) (pos : Bool)
  | tt | ff
  | and (a b : Nat) | or (a b : Nat)
  | always (a : Nat) | eventually (a : Nat)
  deriving Inhabited

def number (f : Formula) : StateM (Array Node) Nat := do
  let n ← match f with
    | .atom a p => pure (Node.atom a p)
    | .tt => pure .tt
    | .ff => pure .ff
    | .and a b => do pure (.and (← number a) (← number b))
    | .or a b => do pure (.or (← number a) (← number b))
    | .always a => do pure (.always (← number a))
    | .eventually a => do pure (.eventually (← number a))
  modifyGet fun ns => (ns.size, ns.push n)

/-- One way a step meets its obligations: the atoms it must satisfy, the
obligations of the next step, and the `<>`s it puts off. -/
structure Way where
  atoms : List Nat
  next : List Nat
  deferred : List Nat

def Node.always? : Node → Option Nat
  | .always a => some a
  | _ => none

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

theorem pow3_lt {a i : Nat} (h : a < i) : 3 ^ a < 3 ^ i := Nat.pow_lt_pow_right (by omega) h

theorem pow3_add_lt {a b i : Nat} (ha : a < i) (hb : b < i) : 3 ^ a + 3 ^ b < 3 ^ i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 := Nat.pow_le_pow_right (show 0 < 3 by omega) (show a ≤ j by omega)
  have h2 := Nat.pow_le_pow_right (show 0 < 3 by omega) (show b ≤ j by omega)
  have h3 := Nat.pow_pos (show 0 < 3 by omega) (n := j)
  rw [Nat.pow_succ]; omega

/-- Node `i` holds on a step, as `val` says of its atoms, through `/\\`
and `\\/` alone: `false` where it cannot say. -/
def nowHolds (ns : Array Node) (val : Nat → Option Bool) (i : Nat) : Bool :=
  match ns[i]! with
  | .atom .. => val i == some true
  | .tt => true
  | .and a b => if _h : a < i ∧ b < i then nowHolds ns val a && nowHolds ns val b else false
  | .or a b => if _h : a < i ∧ b < i then nowHolds ns val a || nowHolds ns val b else false
  | _ => false
termination_by i

/-- The ways to meet the obligations `todo` on a step whose atoms `val`
gives, where it knows them. `number` numbers each operand before the
formula it is of, so each step puts obligations of smaller numbers in
place of one: a node not so meets nothing. An atom the step does not meet
meets nothing, and a `<>` the step meets is not put off. -/
def expandAt (ns : Array Node) (val : Nat → Option Bool) (todo : List Nat) (w : Way) : List Way :=
  match todo with
  | [] => [w]
  | i :: rest => match ns[i]! with
    | .atom .. => if val i == some false then [] else expandAt ns val rest { w with atoms := insertSorted i w.atoms }
    | .tt => expandAt ns val rest w
    | .ff => []
    | .and a b => if _h : a < i ∧ b < i then expandAt ns val (a :: b :: rest) w else []
    | .or a b => if _h : a < i ∧ b < i then expandAt ns val (a :: rest) w ++ expandAt ns val (b :: rest) w else []
    | .always a => if _h : a < i then expandAt ns val (a :: rest) { w with next := insertSorted i w.next } else []
    | .eventually a => if _h : a < i then
        if nowHolds ns val a then expandAt ns val (a :: rest) w else
        expandAt ns val (a :: rest) w ++
        expandAt ns val rest { w with
          next := (if w.next.any (fun j => ns[j]!.always? == some i) then w.next else insertSorted i w.next)
          deferred := insertSorted i w.deferred } else []
termination_by (todo.map (3 ^ ·)).sum
decreasing_by
  all_goals simp only [List.map_cons, List.sum_cons]
  all_goals have := Nat.pow_pos (n := i) (show 0 < 3 by omega)
  all_goals first
    | omega
    | (have := pow3_add_lt _h.1 _h.2; omega)
    | (have := pow3_lt _h.1; omega)
    | (have := pow3_lt _h.2; omega)
    | (have := pow3_lt _h; omega)

/-- The ways to meet the obligations `todo`, of any step. -/
def expand (ns : Array Node) (todo : List Nat) (w : Way) : List Way := expandAt ns (fun _ => none) todo w

/-- What a step's row (`nodeAt` of each node) says of node `i`: whether
the step meets it, if it is an atom with a value there. -/
def rowVal (ns : Array Node) (row : Array (M Bool)) (i : Nat) : Option Bool :=
  match ns[i]! with
  | .atom .. => match row[i]? with
    | some (.ok v) => some v
    | _ => none
  | _ => none

/-- A state graph: `succ[i]` are the states a step from state `i` may go to. -/
structure Graph where
  states : Array State
  init : List Nat
  succ : Array (List Nat)

/-- The nodes after `x` on a shortest path along `edges` to a node `goal`
holds of, through nodes `inside` holds of, the goal last; `none` if
there is none. -/
def pathTo (edges : Array (List Nat)) (inside : Nat → Bool) (x : Nat) (goal : Nat → Bool) :
    Option (List Nat) := Id.run do
  let mut parent : Array (Option Nat) := Array.replicate edges.size none
  let mut queue := [x]
  let mut next := []
  let mut found := none
  -- breadth first, a level at a time, at most as many levels as nodes
  for _ in [0:edges.size + 1] do
    if found.isSome || (queue.isEmpty && next.isEmpty) then break
    for v in queue do
      if found.isSome then break
      for u in edges[v]! do
        if found.isNone && inside u && parent[u]!.isNone && u != x then
          parent := parent.set! u (some v)
          if goal u then found := some u else next := next ++ [u]
        else if found.isNone && u == x && goal x && parent[x]!.isNone then
          parent := parent.set! x (some v); found := some x
    queue := next
    next := []
  let some y := found | return none
  -- back from `y` to `x`
  let mut out := [y]
  let mut v := y
  for _ in [0:edges.size + 1] do
    let some p := parent[v]! | return none
    if p == x then return some out
    out := p :: out
    v := p
  return none

/-- An atom's answer on the step of `g` from state `s` to `t`. -/
def Graph.atom (c : Ctx) (g : Graph) (a : Expr × Env) (s t : Nat) : M Bool :=
  c.ev (.mk g.states[s]! (some g.states[t]!) false) a.2 a.1 >>= asBool

/-- Whether the step of `g` from `s` to `t` meets node `x`: as its atom
says, if it is one. -/
def nodeAt (c : Ctx) (g : Graph) (s t : Nat) : Node → M Bool
  | .atom e pos => do pure ((← g.atom c e s t) == pos)
  | _ => pure true

/-- What `satisfiable` found where it finds no behavior, checked: from
each initial state, the root's node (`find` says where); from each node,
for each way to meet its obligations and each step the way's atoms allow,
an edge to the node of the step's state and the way's obligations, with
the `<>`s it puts off; and ranks `comp` that no edge rises along, each
edge within a rank putting off the `<>` `block` names for it. Then a
behavior of `g` keeps to one rank, and puts off that `<>` for ever, so
none satisfies the formula (`tableau_none`). Each atom is evaluated on
each step, and where one has no value, neither has the formula. -/
def checkNoneWith (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) (find : Nat × List Nat → Option Nat)
    (nodes : Array (Nat × List Nat)) (edges : Array (List (Nat × List Nat))) (comp : Array Nat)
    (block : Array (Option Nat)) (rows : Array (List (Nat × Array (M Bool)))) : M Bool := do
  let n := nodes.size
  let ranked := edges.size == n && (List.range n).all fun v => edges[v]!.all fun (u, d) =>
    u < n && comp[u]! ≤ comp[v]! && (comp[u]! != comp[v]! || block[comp[v]!]!.any d.contains)
  let rooted := g.init.all fun s => (find (s, [root])).any fun i => i < n && nodes[i]! == (s, [root])
  if !(ranked && rooted) then return false
  -- each atom has a value on each step of `g`: where one has none, so has the formula
  let _ ← rows.toList.mapM fun r => r.mapM fun p => p.2.toList.mapM id
  (List.range n).allM fun i =>
    (rows.getD nodes[i]!.1 []).allM fun (t, row) => (expandAt ns (rowVal ns row) nodes[i]!.2 ⟨[], [], []⟩).allM fun w => do
      let met ← w.atoms.allM fun a => row.getD a (nodeAt c g nodes[i]!.1 t ns[a]!)
      pure (!met || edges[i]!.any fun (j, d) => d == w.deferred && j < n && nodes[j]! == (t, w.next))

/-- Each node's answer (`nodeAt`) on each step of `g`: from each state,
each successor with its row. -/
def naiveRows (c : Ctx) (g : Graph) (ns : Array Node) : Array (List (Nat × Array (M Bool))) :=
  g.succ.mapIdx fun s ts => ts.map fun t => (t, ns.map (nodeAt c g s t))

/-- `checkNoneWith`, of the rows `nodeAt` gives. -/
def checkNone (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) (find : Nat × List Nat → Option Nat)
    (nodes : Array (Nat × List Nat)) (edges : Array (List (Nat × List Nat))) (comp : Array Nat)
    (block : Array (Option Nat)) : M Bool :=
  checkNoneWith c g ns root find nodes edges comp block (naiveRows c g ns)

/-- An atom of the current state alone, where `ENABLED` is not defined in
the world: `ENABLED A`, `ENABLED` not bound. -/
def stateAtom : Node → Bool
  | .atom (.op "ENABLED" [_], ρ) _ => (ρ.lookup "ENABLED").isNone
  | _ => false

/-- `c` evaluates `ENABLED A`, not redefined, alike whatever the next state. -/
def StateOnly (c : Ctx) : Prop :=
  ∀ (ρ : Env) A s t t', ρ.lookup "ENABLED" = none → c.w.defs.lookup "ENABLED" = none →
    c.ev (.mk s (some t) false) ρ (.op "ENABLED" [A]) = c.ev (.mk s (some t') false) ρ (.op "ENABLED" [A])

theorem tie_stateOnly {O : Oracle} {w : World} {n : Nat} : StateOnly (tie O w n) := by
  intro ρ A s t t' hρ hd
  cases n with
  | zero => rfl
  | succ n =>
    have hw : (tie O w n).w = w := by cases n <;> rfl
    have hd : w.defs.lookup "ENABLED" = none := hd
    simp only [tie, Ctx.eval, Ctx.op, Ctx.lookup, hρ, hd, hw]
    rfl

/-- `naiveRows`, where `ENABLED` is not defined in the world, an atom of
the current state alone (`stateAtom`) evaluated once from each state, on
the step to its first successor. -/
def stepRows (c : Ctx) (g : Graph) (ns : Array Node) : Array (List (Nat × Array (M Bool))) :=
  let share := (c.w.defs.lookup "ENABLED").isNone
  g.succ.mapIdx fun s ts =>
    let once : Array (Option (M Bool)) := match ts with
      | t0 :: _ => ns.map fun n => if share && stateAtom n then some (nodeAt c g s t0 n) else none
      | [] => #[]
    ts.map fun t => (t, ns.mapIdx fun i n => match once[i]? with
      | some (some v) => v
      | _ => nodeAt c g s t n)

/-- What the search of the product of `g` and a formula's tableau finds:
a lasso, as its states and the position its last state goes back to, or
where it finds none, what it built, for `checkNone`. -/
inductive Found where
  | lasso (run : List Nat) (loop : Nat)
  | none (find : Nat × List Nat → Option Nat) (nodes : Array (Nat × List Nat))
      (edges : Array (List (Nat × List Nat))) (comp : Array Nat) (block : Array (Option Nat))

/-- The search of the product of `g` and the tableau `ns`, `root` the
formula's node: a run of the product reaching a cycle that fulfils every
`<>`, or what it built where there is none. -/
def productSearch (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) (rows : Array (List (Nat × Array (M Bool)))) :
    M Found := do
  let eventualities := (List.range ns.size).filter fun i => match ns[i]! with | .eventually _ => true | _ => false
  -- The product: node (state, obligations), numbered as found.
  let mut ids : Std.HashMap (Nat × List Nat) Nat := {}
  let mut nodes : Array (Nat × List Nat) := #[]
  let mut edges : Array (List (Nat × List Nat)) := #[]  -- (target, deferred)
  for s in g.init do
    if !ids.contains (s, [root]) then
      ids := ids.insert (s, [root]) nodes.size
      nodes := nodes.push (s, [root])
  let mut i := 0
  while i < nodes.size do
    let (s, obl) := nodes[i]!
    let mut out := []
    for (t, row) in rows.getD s [] do
      for w in expandAt ns (rowVal ns row) obl ⟨[], [], []⟩ do
        if ← w.atoms.allM fun a => row.getD a (nodeAt c g s t ns[a]!) then
          let key := (t, w.next)
          let j ← match ids.get? key with
            | some j => pure j
            | none => do
              let j := nodes.size
              ids := ids.insert key j
              nodes := nodes.push key
              pure j
          out := (j, w.deferred) :: out
    edges := edges.push out
    i := i + 1
  -- Tarjan's strongly connected components, iteratively.
  let n := nodes.size
  let mut index : Array (Option Nat) := Array.replicate n none
  let mut low : Array Nat := Array.replicate n 0
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : List Nat := []
  let mut counter := 0
  let mut comp : Array Nat := Array.replicate n 0
  let mut comps := 0
  for r in List.range n do
    if index[r]!.isSome then continue
    let mut work : List (Nat × List Nat) := [(r, (edges[r]!.map (·.1)))]
    index := index.set! r (some counter); low := low.set! r counter; counter := counter + 1
    stack := r :: stack; onStack := onStack.set! r true
    while !work.isEmpty do
      match work with
      | [] => break
      | (v, todo) :: rest =>
        match todo with
        | u :: more =>
          work := (v, more) :: rest
          match index[u]! with
          | none =>
            index := index.set! u (some counter); low := low.set! u counter; counter := counter + 1
            stack := u :: stack; onStack := onStack.set! u true
            work := (u, edges[u]!.map (·.1)) :: work
          | some iu => if onStack[u]! then low := low.set! v (min low[v]! iu)
        | [] =>
          work := rest
          if low[v]! == index[v]!.get! then
            repeat
              match stack with
              | [] => break
              | w :: st =>
                stack := st; onStack := onStack.set! w false; comp := comp.set! w comps
                if w == v then break
            comps := comps + 1
          match rest with
          | (p, _) :: _ => low := low.set! p (min low[p]! low[v]!)
          | [] => pure ()
  -- A component with an edge inside it, and inside it, for each <>, an edge that does not put it off.
  let mut cyclic : Array Bool := Array.replicate comps false
  let mut fulfilled : Array (List Nat) := Array.replicate comps []
  for v in List.range n do
    for (u, deferred) in edges[v]! do
      if comp[v]! == comp[u]! then
        let k := comp[v]!
        cyclic := cyclic.set! k true
        for e in eventualities do
          if !deferred.contains e && !fulfilled[k]!.contains e then
            fulfilled := fulfilled.set! k (e :: fulfilled[k]!)
  let some k := (List.range comps).find? fun k => cyclic[k]! && eventualities.all (fulfilled[k]!.contains ·)
    -- for each component, a <> each edge inside it puts off
    | return .none ids.get? nodes edges comp ((Array.range comps).map fun k =>
        eventualities.find? (!fulfilled[k]!.contains ·))
  -- A lasso through component k: a path to it from an initial node, then a
  -- cycle through it with, for each <>, an edge that does not put it off.
  let succ := edges.map (·.map (·.1))
  let inK (v : Nat) := comp[v]! == k
  let roots := (List.range nodes.size).filter fun v => g.init.contains nodes[v]!.1 && nodes[v]!.2 == [root]
  let some (r, toK) := roots.findSome? fun r => if inK r then some (r, []) else (pathTo succ (fun _ => true) r inK).map (r, ·)
    | unknown "no path to an accepting component: a bug in manyan-sem"
  let v0 := (toK.getLast?).getD r
  let inner := (List.range n).flatMap fun v => (edges[v]!.filter fun (u, _) => inK v && inK u).map fun (u, d) => (v, u, d)
  let needed := eventualities.filterMap fun e => (inner.find? fun (_, _, d) => !d.contains e).map fun (v, u, _) => (v, u)
  let needed := if needed.isEmpty then (inner.head?.map fun (v, u, _) => (v, u)).toList else needed
  let mut cycle : List Nat := []
  let mut cur := v0
  for (a, b) in needed do
    if cur != a then
      let some p := pathTo succ inK cur (· == a) | unknown "a component not strongly connected: a bug in manyan-sem"
      cycle := cycle ++ p
    cycle := cycle ++ [b]
    cur := b
  if cur != v0 then
    let some p := pathTo succ inK cur (· == v0) | unknown "a component not strongly connected: a bug in manyan-sem"
    cycle := cycle ++ p
  let run := r :: toK ++ cycle.dropLast
  pure (.lasso (run.map (nodes[·]!.1)) toK.length)

/-- A behavior of the graph that satisfies `f`, if there is one: a lasso,
as its states and the position its last state goes back to. Where the
search finds none, what it built is checked (`tableau_none`). -/
def satisfiable (c : Ctx) (g : Graph) (f : Formula) : M (Option (List Nat × Nat)) := do
  let (root, ns) := (number f).run #[]
  -- each atom on each step, evaluated once for the search and its check
  let rows := stepRows c g ns
  match ← productSearch c g ns root rows with
  | .lasso run j => pure (some (run, j))
  | .none find nodes edges comp block =>
    if ← checkNoneWith c g ns root find nodes edges comp block rows then pure none
    else unknown "the tableau's search does not check: a bug in manyan-sem"

/-- Whether the guards of a `CASE` leave no value open at each step of each
run of `g`, which the property is read on: no run reaches a step where
`settledF` is false. -/
def Graph.settledAt (c : Ctx) (g : Graph) : Calm := fun ρ arms other => do
  pure (← satisfiable c g (.eventually (settledF c ρ other false arms))).isNone

/-! ## Checking a model -/

structure Verdict where
  states : Nat
  init : Nat
  depth : Nat
  /-- Each invariant violated, and the least depth of a state violating it. -/
  invariants : List (String × Nat)
  deadlock : Option Nat
  /-- Each property, holds or violated, or why ref cannot say. -/
  properties : List (String × M Bool)

structure Model where
  c : Ctx
  init : List Formula     -- atoms of the first state
  box : List (Expr × Env) -- actions every step satisfies
  next : Option (Expr × Env)  -- the action whose steps are not a deadlock
  fairness : List Formula
  invariants : List (String × Expr)
  properties : List (String × Expr)
  constraints : List Expr
  actionConstraints : List Expr
  deadlock : Bool
  /-- The universe, if there is one; else states are enumerated (`Manyanlib/Ref/Gen.lean`). -/
  univ : Option (List State)
  /-- `ENABLED` reads no next state (`tie_stateOnly`). -/
  stateOnly : StateOnly c
  /-- Where its steps are checked along the part of the action that gave them (`Manyanlib/Ref/Guide.lean`). -/
  guide : Guide c

def holds (c : Ctx) (s : State) (t : Option State) (ρ : Env) (e : Expr) : M Bool :=
  c.ev (.mk s t false) ρ e >>= asBool

/-- An initial predicate holds of `s`: `s` as the next state from none,
as enumeration evaluates it (`Manyanlib/Ref/Gen.lean`). A state predicate means the
same of it as of `s` current; what is not one, as `x'`, is `undef`. -/
def Ltl.holdsInit (c : Ctx) (s : State) : Formula → M Bool
  | .atom (e, ρ) pos => do pure ((← c.ev (.mk [] (some s) true) ρ e >>= asBool) == pos)
  | _ => unknown "a temporal formula about the initial state"

/-- A conjunct of a specification that is of its first state: an atom,
or `FALSE`. -/
def Ltl.initPart : Formula → Option Formula
  | .atom a pos => some (.atom a pos)
  | .ff => some (.atom (.bool false, []) true)
  | _ => none

/-- A conjunct of a specification that every step satisfies: `[]A`. -/
def Ltl.boxPart : Formula → Option (Expr × Env)
  | .always (.atom a true) => some a
  | _ => none

theorem genStates_fill {c : Ctx} {s : Option State} {ρ : Env} {e : Expr} {any : Bool} :
    genStates c s ρ e any = (Gen.mk c s).states 1000 [] ρ e >>= fillStates c s any := rfl

/-! ### `Gen` reading the world's definitions from a table

`Gen.states` asks `lookup` of every operator it goes through, `/\` and
`=` among them, and `lookup` reads the world's definitions in a list,
to its end where the name is a built-in. `statesFast` reads them from a
table built once a call; as `@[csimp]` the compiled `ref` runs it. -/

/-- The states of a list of states with hints. -/
def fsts {α} (l : List (State × α)) : List State := l.map Prod.fst

theorem fsts_bind {α β} {X : M (List (State × α))} {Y : M (List State)} {F : List (State × α) → M β}
    {G : List State → M β} (hX : fsts <$> X = Y) (hF : ∀ l, F l = G (fsts l)) : X >>= F = Y >>= G := by
  rcases X with _ | l <;> subst hX <;> simp [bind, Except.bind, Functor.map, Except.map, hF]

theorem fsts_flatMapM {α β γ} (π : β → γ) {F : β → M (List (State × α))} {G : γ → M (List State)}
    (hF : ∀ x, fsts <$> F x = G (π x)) : ∀ l : List β, fsts <$> l.flatMapM F = (l.map π).flatMapM G
  | [] => rfl
  | x :: l => by
    simp only [List.flatMapM_cons, List.map_cons, ← hF x, ← fsts_flatMapM π hF l]
    rcases F x with _ | a <;> rcases l.flatMapM F with _ | b <;>
      simp [bind, Except.bind, Functor.map, Except.map, pure, Except.pure, fsts]

@[simp] theorem fsts_tag {α} (f : α → α) (l : List (State × α)) : fsts (l.map fun p => (p.1, f p.2)) = fsts l := by
  simp [fsts]

@[simp] theorem fsts_append {α} (l r : List (State × α)) : fsts (l ++ r) = fsts l ++ fsts r := by
  simp [fsts]

theorem fsts_map {α} (f : α → α) (X : M (List (State × α))) :
    fsts <$> ((fun l => l.map fun p => (p.1, f p.2)) <$> X) = fsts <$> X := by
  rcases X with _ | l <;> simp only [Functor.map, Except.map, fsts_tag]

@[simp] theorem fsts_full (l : List State) : fsts (l.map (·, Hint.full)) = l := by
  induction l <;> simp_all [fsts]

namespace Gen
variable (g : Gen) (tb : Std.HashMap String Def)

/-- `var`, the world's definitions read from `tb`. -/
def varT : (fuel : Nat) → Env → Expr → Option String
  | 0, _, _ => none
  | n + 1, ρ, e => match e with
    | .name x => match Ctx.lookupT tb ρ x with
      | none => if g.c.w.vars.contains x then some x else none
      | some (.expr d ρ') | some (.op [] d ρ') => varT n ρ' d
      | _ => none
    | .op f args => match Ctx.lookupT tb ρ f with
      | some (.op ps d ρ') => if ps.length == args.length then varT n (ps.zip (args.map (Ctx.argT tb ρ)) ++ ρ') d else none
      | _ => none
    | _ => none

/-- `target`, the world's definitions read from `tb`. -/
def targetT : (fuel : Nat) → Env → Expr → Option String
  | 0, _, _ => none
  | n + 1, ρ, e => match e with
    | .op "'" [e] => if g.cur.isSome && (Ctx.lookupT tb ρ "'").isNone then g.varT tb n ρ e else none
    | .letIn x ps d body => targetT n ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
    | e@(.name x) => match Ctx.lookupT tb ρ x with
      | some (.expr d ρ') | some (.op [] d ρ') => match d with
        | .op "'" _ | .name _ | .letIn .. => targetT n ρ' d
        | _ => if g.cur.isNone then g.varT tb n ρ e else none
      | _ => if g.cur.isNone then g.varT tb n ρ e else none
    | e@(.op _ _) => if g.cur.isNone then g.varT tb n ρ e else none
    | _ => none

/-- `leaves`, the world's definitions read from `tb`. -/
def leavesT : (fuel : Nat) → Env → Expr → Option (List String)
  | 0, _, _ => none
  | n + 1, ρ, e => match e with
    | .name x => match Ctx.lookupT tb ρ x with
      | none => if g.c.w.vars.contains x then some [x] else none
      | some (.expr d ρ') | some (.op [] d ρ') => leavesT n ρ' d
      | _ => none
    | .op "<<>>" vs =>
      if (Ctx.lookupT tb ρ "<<>>").isNone then List.flatten <$> vs.mapM (leavesT n ρ) else none
    | .op f args => match Ctx.lookupT tb ρ f with
      | some (.op ps d ρ') => if ps.length == args.length then leavesT n (ps.zip (args.map (Ctx.argT tb ρ)) ++ ρ') d else none
      | _ => none
    | _ => none

/-- `states`, the world's definitions read from `tb`. -/
def statesT : Gen → (fuel : Nat) → State → Env → Expr → M (List State)
  | _, 0, _, _, _ => unknown "definitions nested too deep to enumerate"
  | g, fuel + 1, t, ρ, e =>
  let go := statesT g fuel
  let keeps (t : State) : M (List State) := do pure (if (← g.cond t ρ e) == some false then [] else [t])
  let guard (_ : Unit) := keeps t
  let unchanged (v : Expr) : M (List State) := match g.cur, g.leavesT tb fuel ρ v with
    | some s, some xs => keeps ((g.keep s t xs).getD t)
    | _, _ => guard ()
  match e with
  | .op f args => match Ctx.lookupT tb ρ f with
    | some (.op ps body ρ') =>
      if ps.length == args.length then go t (ps.zip (args.map (Ctx.argT tb ρ)) ++ ρ') body else guard ()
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
      | "=", [l, r] => match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let v ← g.eval t ρ r
          if v.ground then pure [g.put t x v] else unknown s!"{x} given a value kept unevaluated"
        | none => guard ()
      | "\\subseteq", [l, S] => match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let SV ← g.eval t ρ S
          match SV with
          | .set vs =>
            if (Val.set vs).ground && vs.length ≤ 16 then pure ((sublists vs).map fun m => g.put t x (Val.set m).canon)
            else unknown s!"{x} given a subset of a set kept unevaluated or too large"
          | _ => unknown s!"{x} given a subset of a value kept unevaluated"
        | none => guard ()
      | "\\in", [l, S] => match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then guard () else do
          let vs ← asSet (← g.eval t ρ S)
          if vs.all Val.ground then pure (vs.map (g.put t x)) else unknown s!"{x} given a value kept unevaluated"
        | none => guard ()
      | "UNCHANGED", [v] => unchanged v
      | "\\cdot", [a, b] => match g.cur with
        | some s => g.cdotStates (fun cur => statesT (Gen.mk g.c cur) fuel) s t ρ a b
        | none => guard ()
      | _, _ => guard ()
  | .bind .ex x S body => do
    (← asSet (← g.eval t ρ S)).flatMapM fun v => go t ((x, .val v) :: ρ) body
  | .case arms other => do
    let guards ← arms.mapM fun (p, _) => g.cond t ρ p
    let taken := (arms.zip guards).filterMap fun ((_, a), b) => if b == some false then none else some a
    let rest ← (if guards.contains (some true) then pure [] else match other with
      | some o => go t ρ o
      | none => guard () : M (List State))
    pure ((← taken.flatMapM (go t ρ ·)) ++ rest)
  | .letIn x ps d body => go t ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .name x => match Ctx.lookupT tb ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' d
    | _ => guard ()
  | _ => guard ()

variable {g tb}

theorem lookupT_fn (ht : g.c.Table tb) : Ctx.lookupT tb = g.c.lookup :=
  funext fun ρ => funext (g.c.lookupT_eq ht ρ)

theorem argT_fn (ht : g.c.Table tb) : Ctx.argT tb = g.c.arg := funext (g.c.argT_eq ht)

theorem varT_eq (ht : g.c.Table tb) : ∀ n, g.varT tb n = g.var n
  | 0 => rfl
  | n + 1 => by
    funext ρ e; simp only [varT, lookupT_fn ht, argT_fn ht, varT_eq ht n]
    rw [var.eq_def g (n + 1) ρ e]; cases e <;> rfl

theorem targetT_eq (ht : g.c.Table tb) : ∀ n, g.targetT tb n = g.target n
  | 0 => rfl
  | n + 1 => by
    funext ρ e; simp only [targetT, lookupT_fn ht, varT_eq ht n, targetT_eq ht n]
    rw [target.eq_def g (n + 1) ρ e]; cases e <;> first | rfl | (split <;> split <;> first | rfl | simp_all)

theorem leavesT_eq (ht : g.c.Table tb) : ∀ n, g.leavesT tb n = g.leaves n
  | 0 => rfl
  | n + 1 => by
    funext ρ e; simp only [leavesT, lookupT_fn ht, argT_fn ht, leavesT_eq ht n]
    rw [leaves.eq_def g (n + 1) ρ e]; cases e <;> first | rfl | (split <;> split <;> first | rfl | simp_all)

theorem statesT_eq {c : Ctx} (ht : c.Table tb) : ∀ n (g : Gen), g.c = c → g.statesT tb n = g.states n
  | 0, _, _ => rfl
  | n + 1, g, hg => by
    subst hg
    have ih : ∀ cur, statesT tb (Gen.mk g.c cur) n = states (Gen.mk g.c cur) n := fun _ => statesT_eq ht n _ rfl
    funext t ρ e
    simp only [statesT, lookupT_fn ht, argT_fn ht, targetT_eq ht n, leavesT_eq ht n, ih, statesT_eq ht n g rfl]
    rw [states.eq_def g (n + 1) t ρ e]; cases e <;> rfl

/-- `states`, from a table of the world's definitions. -/
def statesFast (g : Gen) : Nat → State → Env → Expr → M (List State) := g.statesT (table g.c.w.defs)

@[csimp] theorem states_fast : @states = @statesFast := by
  funext g n; exact (statesT_eq (table_get _) n g rfl).symm

variable (g tb)

/-- `statesT`, each state with the `Hint` of the part of `e` that gave it. -/
def statesP : Gen → (fuel : Nat) → State → Env → Expr → M (List (State × Hint))
  | _, 0, _, _, _ => unknown "definitions nested too deep to enumerate"
  | g, fuel + 1, t, ρ, e =>
  let go := statesP g fuel
  let full (l : M (List State)) : M (List (State × Hint)) := (·.map (·, .full)) <$> l
  let keeps (t : State) : M (List State) := do pure (if (← g.cond t ρ e) == some false then [] else [t])
  let guard (_ : Unit) := full (keeps t)
  let unchanged (v : Expr) : M (List State) := match g.cur, g.leavesT tb fuel ρ v with
    | some s, some xs => keeps ((g.keep s t xs).getD t)
    | _, _ => keeps t
  let tag (f : Hint → Hint) (l : List (State × Hint)) := l.map fun p => (p.1, f p.2)
  match e with
  | .op f args => match Ctx.lookupT tb ρ f with
    | some (.op ps body ρ') =>
      if ps.length == args.length then go t (ps.zip (args.map (Ctx.argT tb ρ)) ++ ρ') body else guard ()
    | some _ => guard ()
    | none => match f, args with
      | "/\\", [a, b] => do (← go t ρ a).flatMapM fun p => tag (.both p.2) <$> go p.1 ρ b
      | "\\/", [a, b] => do pure (tag .left (← go t ρ a) ++ tag .right (← go t ρ b))
      | "[A]_", [a, v] => do pure (tag .left (← go t ρ a) ++ (← full (unchanged v)))
      | "<<A>>_", [a, _] => go t ρ a
      | "IF", [p, a, b] => do match ← g.cond t ρ p with
        | some true => go t ρ a
        | some false => go t ρ b
        | none => pure ((← go t ρ a) ++ (← go t ρ b))
      | "=", [l, r] => full <| match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then keeps t else do
          let v ← g.eval t ρ r
          if v.ground then pure [g.put t x v] else unknown s!"{x} given a value kept unevaluated"
        | none => keeps t
      | "\\subseteq", [l, S] => full <| match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then keeps t else do
          let SV ← g.eval t ρ S
          match SV with
          | .set vs =>
            if (Val.set vs).ground && vs.length ≤ 16 then pure ((sublists vs).map fun m => g.put t x (Val.set m).canon)
            else unknown s!"{x} given a subset of a set kept unevaluated or too large"
          | _ => unknown s!"{x} given a subset of a value kept unevaluated"
        | none => keeps t
      | "\\in", [l, S] => full <| match g.targetT tb fuel ρ l with
        | some x => if (t.lookup x).isSome then keeps t else do
          let vs ← asSet (← g.eval t ρ S)
          if vs.all Val.ground then pure (vs.map (g.put t x)) else unknown s!"{x} given a value kept unevaluated"
        | none => keeps t
      | "UNCHANGED", [v] => full (unchanged v)
      | "\\cdot", [a, b] => full <| match g.cur with
        | some s => g.cdotStates (fun cur => statesT tb (Gen.mk g.c cur) fuel) s t ρ a b
        | none => keeps t
      | _, _ => guard ()
  | .bind .ex x S body => do
    (← asSet (← g.eval t ρ S)).zipIdx.flatMapM fun p => tag (.pick p.2) <$> go t ((x, .val p.1) :: ρ) body
  | .case arms other => do
    let guards ← arms.mapM fun (p, _) => g.cond t ρ p
    let taken := (arms.zip guards).filterMap fun ((_, a), b) => if b == some false then none else some a
    let rest ← (if guards.contains (some true) then pure [] else match other with
      | some o => go t ρ o
      | none => guard () : M (List (State × Hint)))
    pure ((← taken.flatMapM (go t ρ ·)) ++ rest)
  | .letIn x ps d body => go t ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body
  | .name x => match Ctx.lookupT tb ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => go t ρ' d
    | _ => guard ()
  | _ => guard ()

/-- `statesP` gives `statesT`'s states. -/
theorem statesP_fsts : ∀ n t ρ e, fsts <$> g.statesP tb n t ρ e = g.statesT tb n t ρ e
  | 0, _, _, _ => rfl
  | n + 1, t, ρ, e => by
    have ih := statesP_fsts n
    have fm : ∀ X : M (List State), fsts <$> ((·.map (·, Hint.full)) <$> X) = X := fun X => by
      rcases X with _ | l <;> simp only [Functor.map, Except.map, fsts_full]
    rw [statesP.eq_def, statesT.eq_def]
    dsimp only
    have pairs : ∀ {α} (X : M α) {F : α → M (List (State × Hint))} {G : α → M (List State)},
        (∀ a, fsts <$> F a = G a) → fsts <$> (X >>= F) = X >>= G := by
      intro α X F G h; simp only [map_bind, h]
    split
    · split
      · split
        · exact ih _ _ _
        · exact fm _
      · exact fm _
      · split
        · -- `/\`
          rw [map_bind]
          refine fsts_bind (ih _ _ _) fun l => ?_
          apply fsts_flatMapM Prod.fst
          intro x; exact (fsts_map _ _).trans (ih _ _ _)
        · -- `\/`
          rw [← ih, ← ih]
          simp only [map_bind, bind_map_left, map_pure, fsts_append, fsts_tag]
        · -- `[A]_`
          rw [← ih]
          simp only [map_bind, bind_map_left, map_pure, fsts_append, fsts_tag]
          simp only [fsts_full]
        · exact ih _ _ _
        · -- `IF`
          refine pairs _ fun a => ?_
          split
          · exact ih _ _ _
          · exact ih _ _ _
          · rw [← ih, ← ih]; simp only [map_bind, bind_map_left, map_pure, fsts_append]
        all_goals exact fm _
    · -- `\E`
      refine pairs _ fun _ => pairs _ fun a => ?_
      conv => rhs; rw [← List.zipIdx_map_fst 0 a]
      apply fsts_flatMapM Prod.fst
      intro x; exact (fsts_map _ _).trans (ih _ _ _)
    · -- `CASE`
      rename_i arms_1 _
      refine pairs _ fun gs => ?_
      rw [map_bind]
      refine fsts_bind ?_ fun rest => ?_
      · split
        · rfl
        · split
          · exact ih _ _ _
          · exact fm _
      · rw [map_bind]
        refine fsts_bind ?_ fun d => ?_
        · have := fsts_flatMapM id (fun x => ih t ρ x)
            ((arms_1.zip gs).filterMap fun x => if (x.snd == some false) = true then none else some x.1.snd)
          rwa [List.map_id] at this
        · simp only [map_pure, fsts_append]
    · exact ih _ _ _
    · split
      · exact ih _ _ _
      · exact ih _ _ _
      · exact fm _
    · exact fm _
end Gen

/-- `genStates` through `statesFast`, which its compiled code, built
before `states_fast`, does not call. -/
def genStatesFast (c : Ctx) (s : Option State) (ρ : Env) (e : Expr) (any := false) : M (List State) :=
  (Gen.mk c s).statesFast 1000 [] ρ e >>= fillStates c s any

@[csimp] theorem genStates_fast : @genStates = @genStatesFast := by
  funext c s ρ e any; rw [genStates_fill, genStatesFast, Gen.states_fast]

/-- `ENABLED A` from `s` with no universe: whether `A` allows a state it
enumerates, with nothing kept unevaluated, a variable it leaves open as
in `s`. `FALSE` only where each state it enumerates gives each variable:
of `x' = 1 /\ y' # y`, `y` left as in `s` is no witness against it.
It enumerates once, and tries the states only until one allows `A`. -/
def enabledBy (c : Ctx) (s : State) (ρ : Env) (e : Expr) : M Bool := do
  let raw ← (Gen.mk c (some s)).states 1000 [] ρ e
  let ts ← fillStates c (some s) true raw
  if !ts.all (State.plain c.w.vars) then unknown "a state with a value kept unevaluated"
  if ← anyOfL (ts.map fun t _ => c.ev (.mk s (some t) false) ρ e >>= asBool) then pure true else do
  let _ ← fillStates c (some s) false raw
  pure false

/-- `A \cdot B` of a step from `s` to `u`: whether some state `A` allows from `s` is one `B` allows to `u`.
`FALSE` only where each state `A` allows gives each variable a value. It tries the states only until
one does. -/
def cdotBy (c : Ctx) (s u : State) (ρ : Env) (a b : Expr) : M Bool := do
  let ts ← genStates c (some s) ρ a
  if !ts.all (State.plain c.w.vars) then unknown "a state with a value kept unevaluated"
  anyOfL (ts.map fun t _ => do
    if ← c.ev (.mk s (some t) false) ρ a >>= asBool then c.ev (.mk t (some u) false) ρ b >>= asBool else pure false)

/-- `ENABLED e` in `s`. Where an instance `I == INSTANCE N WITH v <- e`
marks it, its `v` is `e` and its `v'` a variable of its own, as
Specifying Systems (§17.8) has `I!(ENABLED A)`: it reads `A`'s twin,
whose `I$v^` is a variable here, valued `e` in `s`. -/
def enabledAt (c : Ctx) (s : State) (ρ : Env) (e : Expr) : M Bool :=
  match enabledMarks e with
  | none => enabledBy c s ρ e
  | some (xs, t) => do
    let own ← xs.mapM fun (x, y) => do pure (x, ← c.ev (.mk s none false) [] (.name y))
    enabledBy (world .exec { c.w with vars := c.w.vars ++ xs.map (·.1) }) (s ++ own) ρ t

/-- The parts of a property as TLC splits it (`processConfigProps`): at
`/\`, a definition, `LET` and `\A x \in S`, and nowhere else. `~`, `\/`,
`=>`, `IF`, `CASE` and `\E` it leaves whole, though `toLtl` sees through
a constant side: `TRUE => []P` is one temporal part, not `[]P`. Each part
with the depth `toLtl` reads it at. -/
def tlcParts (c : Ctx) (ρ : Env) (e : Expr) (depth : Nat := 0) : M (List (Expr × Env × Nat)) := do
  if !temporal c ρ 64 e then return [(e, ρ, depth)]
  if h : depth > 1000 then unknown "a temporal formula nested too deep" else
  match e with
  | .op "~" [_] | .op "\\/" [_, _] | .op "=>" [_, _] | .op "<=>" [_, _] | .op "[]" [_] | .op "<>" [_]
  | .op "~>" [_, _] | .op "WF_" [_, _] | .op "SF_" [_, _] | .op "IF" [_, _, _] | .case _ _ =>
    pure [(e, ρ, depth)]
  | .op "/\\" [a, b] => do pure ((← tlcParts c ρ a depth) ++ (← tlcParts c ρ b depth))
  | .letIn x ps d b => tlcParts c ((x, foldDef c (if ps.isEmpty then .expr d ρ else .op ps d ρ)) :: ρ) b depth
  | .bind .all x s b => do
    let vs ← asSet (← c.ev .empty ρ s)
    pure (← vs.mapM fun v => tlcParts c ((x, .val v) :: ρ) b depth).flatten
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => tlcParts c ρ' d (depth + 1)
    | _ => pure [(e, ρ, depth)]
  | .op f args => match c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length != args.length then pure [(e, ρ, depth)]
      else tlcParts c (ps.zip (args.map (foldDef c ∘ c.arg ρ)) ++ ρ') body (depth + 1)
    | _ => pure [(e, ρ, depth)]
  | _ => pure [(e, ρ, depth)]
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; simp; omega)

/-- The conjuncts of a specification, each with whether its part is temporal:
the parts `tlcParts` splits it into, each read by `toLtl`. -/
def specParts (c : Ctx) (s : _root_.String) : M (List (Formula × Bool)) := do
  (← tlcParts c [] (.name s)).flatMapM fun (e, ρ, d) => do
    let t := temporal c ρ 64 e
    pure ((← toLtl c ρ true e d).conjuncts.map (·, t))

theorem flatMapM_mem {α β} {f : α → M (List β)} : ∀ {l : List α} {r : List β},
    l.flatMapM f = .ok r → ∀ x ∈ r, ∃ a ∈ l, ∃ y, f a = .ok y ∧ x ∈ y
  | [], r, h, x, hx => by simp [List.flatMapM_nil, pure, Except.pure] at h; subst h; simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.flatMapM_cons, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i y hy
    split at h <;> try contradiction
    rename_i z hz
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨a, by simp, y, hy, hx⟩
    · obtain ⟨b, hb, w⟩ := flatMapM_mem hz x hx
      exact ⟨b, by simp [hb], w⟩

theorem flatMapM_ok_mem {α β} {f : α → M (List β)} : ∀ {l : List α} {r : List β},
    l.flatMapM f = .ok r → ∀ a ∈ l, ∃ y, f a = .ok y ∧ ∀ z ∈ y, z ∈ r
  | [], r, h, a, ha => by simp at ha
  | a :: l, r, h, x, hx => by
    simp only [List.flatMapM_cons, bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i y hy
    split at h <;> try contradiction
    rename_i z hz
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy, fun w hw => List.mem_append_left _ hw⟩
    · obtain ⟨w, hw, hsub⟩ := flatMapM_ok_mem hz x hx
      exact ⟨w, hw, fun u hu => List.mem_append_right _ (hsub u hu)⟩

/-- Each of `tlcParts`' parts reads as a formula, whose conjuncts `specParts` has, with whether the
part is temporal. -/
theorem specParts_ok {c s parts} (h : specParts c s = .ok parts) :
    ∃ ps, tlcParts c [] (.name s) = .ok ps ∧
      ∀ p ∈ ps, ∃ F, toLtl c p.2.1 true p.1 p.2.2 = .ok F ∧
        ∀ g ∈ F.conjuncts, (g, temporal c p.2.1 64 p.1) ∈ parts := by
  unfold specParts at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i ps hps
  refine ⟨ps, hps, fun p hp => ?_⟩
  obtain ⟨y, hy, hsub⟩ := flatMapM_ok_mem h p hp
  obtain ⟨e, ρ, d⟩ := p
  simp only [bind, Except.bind] at hy
  split at hy <;> try contradiction
  rename_i F hF
  simp only [pure, Except.pure, Except.ok.injEq] at hy
  subst hy
  exact ⟨F, hF, fun g hg => hsub _ (List.mem_map.2 ⟨g, hg, rfl⟩)⟩

/-- Each conjunct of `specParts` is of one of `tlcParts`' parts. -/
theorem specParts_mem {c s parts} (h : specParts c s = .ok parts) :
    ∃ ps, tlcParts c [] (.name s) = .ok ps ∧
      ∀ q ∈ parts, ∃ p ∈ ps, ∃ F, toLtl c p.2.1 true p.1 p.2.2 = .ok F ∧ q.1 ∈ F.conjuncts := by
  unfold specParts at h
  simp only [bind, Except.bind] at h
  split at h <;> try contradiction
  rename_i ps hps
  refine ⟨ps, hps, fun q hq => ?_⟩
  obtain ⟨⟨e, ρ, d⟩, hp, y, hy, hqy⟩ := flatMapM_mem h q hq
  simp only [bind, Except.bind] at hy
  split at hy <;> try contradiction
  rename_i F hF
  simp only [pure, Except.pure, Except.ok.injEq] at hy
  subst hy
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hqy
  exact ⟨(e, ρ, d), hp, F, hF, hg⟩

/-- The model a module, its configuration and a universe give: with no
universe, one whose behaviors can be checked but not searched. -/
def mkModel (m : Module) (cfg : Config) (univ : Option Expr) : M Model := do
  let w ← mkWorld m cfg
  let c0 := world .exec w
  let states ← match univ with
    | some u => do (← asSet (← c0.ev .empty [] u)).mapM (asState m.vars)
    | none => pure []
  let w := { w with states := univ.map fun _ => states }
  -- over a universe too: ENABLED A FALSE of its states need not be of every state
  let w := { w with enabled := some (enabledAt (world .exec { w with states := none })),
                    cdot := some (cdotBy (world .exec { w with states := none })) }
  let c := modelCtx w
  let vars := Expr.op "<<>>" (m.vars.map .name)
  let (init, box, next, fairness) ← match cfg.spec, cfg.init, cfg.next with
    | some s, _, _ => do
      -- split as TLC does (`processConfigSpec`), then read each part: a temporal part
      -- folded to FALSE is a fairness conjunct, as TLC has it, not the initial predicate
      let parts ← specParts c s
      let init := parts.filterMap fun (g, t) => if t && g matches .ff then none else Ltl.initPart g
      let fairness := parts.filter fun (g, t) => (t && g matches .ff) || ((Ltl.initPart g).isNone && (Ltl.boxPart g).isNone)
      let parts := parts.map (·.1)
      let box := parts.filterMap Ltl.boxPart
      let nexts := box.filterMap fun (e, ρ) => match e with | .op "[A]_" [a, v] => some (a, v, ρ) | _ => none
      -- [A]_v /\ [B]_v is [A /\ B]_v (Specifying Systems 8.2): its steps are the
      -- next-state action's, which deadlock reads
      let next := match nexts with
        | [] => none
        | [(a, _, ρ)] => some (a, ρ)
        | (a, v, ρ) :: rest =>
          if rest.all fun (_, v', ρ') => v'.same v && ρ'.isEmpty && ρ.isEmpty then
            some (rest.foldl (fun e (b, _, _) => Expr.op "/\\" [e, b]) a, ρ)
          else some (.op "a next-state action of [][A]_v /\\ [][B]_w, two subscripts" [], ρ)
      pure (init, box, next, fairness.map (·.1))
    | none, some i, some n =>
      pure ([Ltl.atom (.name i, []) true], [(Expr.op "[A]_" [.name n, vars], ([] : Env))], some (Expr.name n, ([] : Env)), [])
    | _, _, _ => undef "a configuration without SPECIFICATION or INIT and NEXT"
  pure { c, init, box, next, fairness, deadlock := cfg.deadlock,
         invariants := cfg.invariants.map (fun x => (x, .name x)),
         properties := cfg.properties.map (fun x => (x, .name x)),
         constraints := cfg.constraints.map .name, actionConstraints := cfg.actionConstraints.map .name,
         univ := univ.map fun _ => states, stateOnly := tie_stateOnly, guide := modelGuide w }

/-- Whether the step from `s` to `t` is one of the specification's: each
action under `[]` holds of it. -/
def Model.step (md : Model) (s t : State) : M Bool :=
  md.box.allM fun (e, ρ) => holds md.c s (some t) ρ e

/-- An atom of a formula, of a step. -/
def Model.atom (md : Model) (a : Expr × Env) (s t : State) : M Bool := holds md.c s (some t) a.2 a.1

/-- An outcome that rests on what TLA⁺ leaves open. -/
abbrev outcome {α} : M α → M α := soft "an outcome that rests on what TLA⁺ leaves open"

/-- States among which are all that `e` allows, from `s` or initial:
the universe's, or those `e` enumerates, each plain (`plain_inj`).
Where TLA⁺ leaves some open (`x' = <<>>[1]`), they are still states, one
for each value, and what is said of the others may hold whatever it is
(`x' = 1 \/ x' = <<>>[1]` reaches 1): `unknown`, not `undef`. -/
def Model.candidates (md : Model) (s : Option State) (e : Expr × Env) : M (List State) := do
  let ts ← match md.univ with
    | some u => pure u
    | none => soft "states TLA⁺ leaves open" (genStates md.c s e.2 e.1)
  if !ts.all (State.plain md.c.w.vars) then unknown "a state with a value kept unevaluated"
  pure ts

/-- The initial predicate to enumerate: of none (a specification's
`TRUE` is dropped, `Ref.toLtl`), `TRUE`. -/
def Model.initAtom (md : Model) : Expr × Env :=
  match md.init.find? fun | .atom _ true => true | _ => false with
  | some (.atom a true) => a
  | _ => (.bool true, [])

/-- The initial states. -/
def Model.initStates (md : Model) : M (List State) := do
  (← md.candidates none md.initAtom).filterM fun s => md.init.allM (·.holdsInit md.c s)

/-- The action to enumerate: of none (a specification's `[][TRUE]_v`
is dropped, `Ref.toLtl`), `TRUE`. -/
def Model.stepAtom (md : Model) : Expr × Env := md.box.head?.getD (.bool true, [])

/-- The states a step of the specification from `s` may go to. -/
def Model.steps (md : Model) (s : State) : M (List State) := do
  (← md.candidates (some s) md.stepAtom).filterM (md.step s)

/-- Whether the action `n` allows a step from `s` to a state `ok` holds of. -/
def Model.moves (md : Model) (n : Expr × Env) (s : State) (ok : State → M Bool := fun _ => pure true) :
    M Bool := do
  (← md.candidates (some s) n).anyM fun t => do pure ((← holds md.c s (some t) n.2 n.1) && (← ok t))

/-- Whether TLC keeps the state `t`, found by a step from `s` or initial:
its constraints hold of `t`, and its action constraints of the step. -/
def Model.inModel (md : Model) (s : Option State) (t : State) : M Bool := do
  pure ((← md.constraints.allM (holds md.c t none [] ·)) &&
        (← match s with
          | some s => md.actionConstraints.allM (holds md.c s (some t) [] ·)
          | none => pure true))

/-- The elements of a list `p` holds of, and the others, each in order. -/
def partitionM {α} (p : α → M Bool) : List α → M (List α × List α)
  | [] => pure ([], [])
  | a :: l => do
    let b ← p a
    let (y, n) ← partitionM p l
    pure (if b then (a :: y, n) else (y, a :: n))

/-- The initial states in the constraints, and those outside. -/
def Model.initial (md : Model) : M (List State × List State) := do
  partitionM (md.inModel none) (← md.initStates)

/-- `fillStates`, each state with its hint. -/
def fillP (c : Ctx) (s : Option State) (ps : List (State × Hint)) : M (List (State × Hint)) :=
  ps.mapM fun p => do pure (← fillState c s false p.1, p.2)

theorem fillP_fsts (c : Ctx) (s : Option State) :
    ∀ ps, fsts <$> fillP c s ps = fillStates c s false (fsts ps)
  | [] => rfl
  | p :: ps => by
    have ih := fillP_fsts c s ps
    unfold fillP fillStates at *
    simp only [fsts, List.map_cons, List.mapM_cons] at *
    rw [← ih]
    simp only [map_bind, bind_assoc, pure_bind, bind_map_left, map_pure, fsts, List.map_cons]

theorem filterAux_fsts {q : State × Hint → M Bool} {f : State → M Bool} (hq : ∀ p, q p = f p.1) :
    ∀ ps acc, fsts <$> ps.filterAuxM q acc = (fsts ps).filterAuxM f (fsts acc)
  | [], _ => rfl
  | p :: ps, acc => by
    simp only [List.filterAuxM, fsts, List.map_cons, hq]
    rcases f p.1 with _ | b
    · rfl
    · have := filterAux_fsts hq ps (cond b (p :: acc) acc)
      cases b <;> exact this

theorem filterM_fsts {q : State × Hint → M Bool} {f : State → M Bool} (hq : ∀ p, q p = f p.1) (ps) :
    fsts <$> ps.filterM q = (fsts ps).filterM f := by
  unfold List.filterM
  rw [show ([] : List State) = fsts [] from rfl, ← filterAux_fsts hq ps []]
  rcases ps.filterAuxM q [] with _ | r
  · rfl
  · simp [fsts, List.map_reverse, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

/-- `steps`, each state the action gives checked along the part that
gave it first (`chk`), and only where that does not find it `TRUE` by `step`. -/
def Model.stepsG (md : Model) (s : State) : M (List State) :=
  match md.univ, md.box with
  | none, (e, ρ) :: rest => do
    let ps ← soft "states TLA⁺ leaves open"
      ((Gen.mk md.c (some s)).statesP md.guide.tb 1000 [] ρ e >>= fillP md.c (some s))
    if !(fsts ps).all (State.plain md.c.w.vars) then unknown "a state with a value kept unevaluated"
    fsts <$> ps.filterM fun p =>
      if chk md.guide.low md.guide.tb md.guide.depth (.mk s (some p.1) false) ρ e p.2 then
        rest.allM fun (e, ρ) => holds md.c s (some p.1) ρ e
      else md.step s p.1
  | _, _ => md.steps s

@[csimp] theorem Model.steps_guided : @Model.steps = @Model.stepsG := by
  funext md s
  unfold Model.stepsG
  split
  · next e ρ rest hu hb =>
    have ht : md.c.Table md.guide.tb := by
      obtain ⟨w, L, N, hc, hl, -, ht⟩ := md.guide.ok
      intro x; rw [ht x, hl, hc, tie_w, tie_w]
    have hg : genStates md.c (some s) ρ e = fsts <$> ((Gen.mk md.c (some s)).statesP md.guide.tb 1000 [] ρ e >>=
        fillP md.c (some s)) := by
      rw [genStates_fill, ← Gen.statesT_eq ht 1000 (Gen.mk md.c (some s)) rfl, ← Gen.statesP_fsts, map_bind,
        bind_map_left]
      exact bind_congr fun ps => (fillP_fsts _ _ ps).symm
    have hs : ∀ (Y : M (List (State × Hint))), soft "states TLA⁺ leaves open" (fsts <$> Y) =
        fsts <$> soft "states TLA⁺ leaves open" Y := fun Y => by
      rcases Y with (_ | _ | _) | _ <;> rfl
    unfold Model.steps Model.candidates Model.stepAtom
    rw [hu, hb]
    simp only [List.head?, Option.getD, hg, hs, bind_map_left, bind_assoc]
    refine bind_congr fun ps => ?_
    split
    · rfl
    · simp only [pure_bind]
      refine (filterM_fsts (fun p => ?_) ps).symm
      split
      · next hc =>
        have hv := md.guide.sound hc
        simp only [Model.step, hb, List.allM_cons, holds, hv, bind, Except.bind, asBool, pure, Except.pure]
        rfl
      · rfl
  · rfl

/-- The steps from `s` in the action constraints, and those outside. -/
def Model.successors (md : Model) (s : State) : M (List State × List State) := do
  -- TLC's behaviors may always stutter, whatever the action constraints.
  partitionM (fun t => do pure (stateKey t == stateKey s || (← md.inModel (some s) t))) (← md.steps s)

/-- `successors`, a step's key compared with `s`'s value by value with
`cmp` (`keysEq`), neither key built. -/
def Model.successorsF (md : Model) (s : State) : M (List State × List State) := do
  partitionM (fun t => do pure (keysEq t s || (← md.inModel (some s) t))) (← md.steps s)

@[csimp] theorem Model.successors_fast : @Model.successors = @Model.successorsF := by
  funext md s
  simp only [Model.successors, Model.successorsF, keysEq_eq, stateKey]

/-- The levels of the breadth-first search from the initial states
(`exploreFast`, which is `explore`, which `Manyanlib/Ref/Behavior.lean` proves
finds each reachable state at its least depth), each state with the steps from it in the
constraints and those outside; and the initial states outside: TLC
checks each state's invariants and each step's action properties as it
finds them, and keeps only the states its constraints allow. -/
def Model.explore (md : Model) : M (List (List (Visit State (List State))) × List State) := do
  let (init, outside) ← md.initial
  -- each level has a state of its own: at most as many levels as states
  let fuel := match md.univ with | some u => u.length | none => 1000000
  pure (← exploreFast stateKey md.successors fuel init, outside)

/-- The state graph of the levels: each state numbered by its place in
them, and a state reached, initial or a successor, by the number of the
state with its key (`graph_path`). -/
def graph (levels : List (List (Visit State (List State)))) : Graph :=
  let vs := levels.flatten.toArray
  let ids : Std.HashMap (List (List Int)) Nat :=
    (List.range vs.size).foldl (fun m i => m.insert (stateKey vs[i]!.1) i) {}
  let id (s : State) := ids.getD (stateKey s) 0
  { states := vs.map (·.1), init := (levels.headD []).map (id ·.1), succ := vs.map (·.2.1.map id) }

/-- Where TLC checks a part of a property as it finds states: at an
initial state, at each state, or on each step. -/
inductive Place | init | state | step

/-- Whether TLC checks a part as it finds states: one not temporal, or
`[]P` of a `P` not temporal. -/
def tlcBoxed (c : Ctx) (ρ : Env) : Expr → Bool
  | .op "[]" [p] => !temporal c ρ 64 p
  | e => !temporal c ρ 64 e

/-- What TLC checks of a part as it finds states, of its formula: a state
predicate (FALSE, one of none), `[]P` and `[][A]_v`. -/
def Ltl.boxes : Formula → List (Expr × Env × Place)
  | .and f g => f.boxes ++ g.boxes
  | .always (.atom (p@(.op "[A]_" _), ρ) true) => [(p, ρ, .step)]
  | .always (.atom (p, ρ) true) => [(p, ρ, .state)]
  | .atom (p, ρ) true => [(p, ρ, .init)]
  | .ff | .always .ff => [(.bool false, [], .init)]
  | _ => []

/-- Whether the guards of a `CASE` leave no value open at each step of a
lasso, which the property is read on. -/
def Model.settledOn (md : Model) (trace : List State) (j : Nat) (h : j < trace.length) : Calm :=
  fun ρ arms other => holdsOnLasso md.atom trace j h (.always (settledF md.c ρ other true arms)) 0

/-- Whether a behavior Manyan prints is one of the specification's: its
first state initial, each step allowed (`accepts`, which `Manyanlib/Ref/Behavior.lean`
proves the start of a behavior), and, for a lasso (the last state going
back to `loop`, a behavior too), one that violates the property `prop`,
fair if `fair` (a prefix that violates a safety property is one
stuttering at its end, which need not be fair), as `holdsOnLasso` decides
it, which `Manyanlib/Ref/Behavior.lean` proves. -/
def Model.validate (md : Model) (trace : List State) (loop : Option Nat) (prop : Option Expr)
    (fair : Bool) : M Bool := do
  if !(← accepts (fun s => md.init.allM (·.holdsInit md.c s)) md.step trace) then return false
  match loop, prop with
  | some j, some e => do
    if h : j < trace.length then
      if !(← md.step trace.getLast! trace[j]) then return false
      let f := (if fair then md.fairness else []).foldl .and (← toLtl md.c [] false e 0 (md.settledOn trace j h))
      holdsOnLasso md.atom trace j h f 0
    else pure false
  | _, _ => pure true

/-- A lasso `validate` accepts, fair, is a behavior of the specification
(its first state initial, each step one of its steps) on which the
fairness conditions hold and the property `e` does not: `e` is violated,
and by that behavior. -/
theorem Model.validate_sound {md : Model} {trace : List State} {j : Nat} {e : Expr}
    (hv : md.validate trace (some j) (some e) true = .ok true) :
    ∃ (hj : j < trace.length) (f : Formula), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      md.init.allM (·.holdsInit md.c (lasso trace j hj 0)) = .ok true ∧
      (∀ i, md.step (lasso trace j hj i) (lasso trace j hj (i + 1)) = .ok true) ∧
      (∀ i (hi : i < trace.length), lasso trace j hj i = trace[i]) ∧
      (md.fairness.foldl .and f).Sat (evalAtoms md.atom) (lasso trace j hj) := by
  simp only [Model.validate, bind, Except.bind] at hv
  split at hv; · cases hv
  rename_i acc hacc
  cases acc
  · simp [pure, Except.pure] at hv
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hv
  by_cases hj : j < trace.length
  · simp only [hj, dite_true] at hv
    split at hv; · cases hv
    rename_i st hst
    cases st
    · simp [pure, Except.pure] at hv
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hv
    split at hv; · cases hv
    rename_i f hf
    refine ⟨hj, f, hf, ?_⟩
    have hlast : trace.getLast! = trace[trace.length - 1]'(by omega) := by
      cases trace with
      | nil => simp at hj
      | cons a l => simp [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?]
    rw [hlast] at hst
    obtain ⟨h0, hs, hat⟩ := lasso_steps hj hacc hst
    refine ⟨h0, hs, hat, ?_⟩
    have h := (holdsOnLasso_iff hj _ (by omega) hv).2 rfl
    simpa only [Nat.zero_add] using h
  · simp [hj, pure, Except.pure] at hv

/-- The formula of a property's negation `e` that `ref model` searches `g` for:
as `toLtl` writes it where no `CASE` of it has guards that change, else with
those that leave no value open at a step of `g` read, which a search of `g` checks. -/
def Model.negated (md : Model) (g : Graph) (e : Expr) : M Formula :=
  match toLtl md.c [] false e with
  | .ok f => pure f
  | .error _ => toLtl md.c [] false e 0 (Graph.settledAt md.c g)

/-- Whether a fair behavior of `g` violates the property `e`. One the
tableau finds is checked as a trace from any checker is (`validate`,
which `validate_sound` proves), so a bug in the tableau is unknown, never
a wrong violation; where it finds none, there is none
(`Model.violatedIn_false`). -/
def Model.violatedIn (md : Model) (g : Graph) (e : Expr) : M Bool := do
  match ← satisfiable md.c g (md.fairness.foldl .and (← md.negated g e)) with
  | none => pure false
  | some (run, j) =>
    let trace := run.map (g.states[·]!)
    if trace.all (fun s => s.plain md.c.w.vars && s.canonical && s.apart) && (← md.validate trace (some j) (some e) true)
    then pure true
    else unknown "the tableau's counterexample does not check: a bug in manyan-sem"

/-- The states found outside the constraints, the state each is a step
from, if any, and their depth: the initial ones at 1, a step from a
state at level `d` at `d + 2`. -/
def outsideOf (levels : List (List (Visit State (List State)))) (init : List State) :
    List (Option State × State × Nat) :=
  init.map (none, ·, 1) ++ (levels.zipIdx.flatMap fun (l, d) =>
    l.flatMap fun (s, _, out) => out.map (some s, ·, d + 2))

/-- The least of `found` and the depths of the states of `outside` that
`bad` holds of. -/
def leastBad (outside : List (Option State × State × Nat)) (found : Option Nat) (bad : State → M Bool) :
    M (Option Nat) :=
  outside.foldlM (init := found) fun l (_, t, d) => do pure (if ← bad t then some (min d (l.getD d)) else l)

/-- The states the search finds in the constraints, each of level `d` at
`d + 1`, and the steps from them, at `d + 2`. -/
def insideOf (levels : List (List (Visit State (List State)))) : List (Option State × State × Nat) :=
  levels.zipIdx.flatMap fun (l, d) => l.flatMap fun (s, ins, _) => (none, s, d + 1) :: ins.map (some s, ·, d + 2)

/-- The states and steps on which TLC checks a property's parts
(`Ltl.boxes`) as it finds them: those outside the constraints, which are no
behavior's, and, where there are constraints, those in them, which need
not be a fair behavior's. -/
def Model.found (md : Model) (levels : List (List (Visit State (List State)))) (initOutside : List State) :
    List (Option State × State × Nat) :=
  outsideOf levels initOutside ++
    if md.constraints.isEmpty && md.actionConstraints.isEmpty then [] else insideOf levels

/-- Whether a part of a property is false at one of `found`: at an initial
state, of depth 1, at a state, or on a step. -/
def boxFalse (c : Ctx) : Expr × Env × Place → Option State × State × Nat → M Bool
  | (p, ρ, .init), (none, t, 1) | (p, ρ, .state), (_, t, _) => do pure !(← holds c t none ρ p)
  | (a, ρ, .step), (some s, t, _) => do pure !(← holds c s (some t) ρ a)
  | _, _ => pure false

/-- Whether a state or step of `found` violates a part of the property `e`
TLC checks as it finds states. -/
def boxViolates (c : Ctx) (found : List (Option State × State × Nat)) (e : Expr) : M Bool := do
  (← tlcParts c [] e).anyM fun (p, ρ, d) => do
    if !tlcBoxed c ρ p then return false
    (← toLtl c ρ true p d).boxes.anyM fun b => found.anyM (boxFalse c b)

/-- The errors TLC reports as it finds states, of the levels: each
invariant violated, with the least depth of a state that violates it,
in the levels or outside the constraints; and the least depth of a
deadlock. -/
def Model.errors (md : Model) (levels : List (List (Visit State (List State)))) (initOutside : List State) :
    M (List (String × Nat) × Option Nat) := do
  let least := leastBad (outsideOf levels initOutside)
  let violates (e : Expr) (s : State) : M Bool := do pure !(← holds md.c s none [] e)
  let invariants ← md.invariants.filterMapM fun (x, e) => do
    let found := (← firstBad (violates e) levels).map (· + 1)
    pure ((← least found (violates e)).map (x, ·))
  let deadlock ← match md.deadlock, md.next with
    | true, some (n, ρ) => do pure ((← firstBad (fun s => do pure !(← md.moves (n, ρ) s)) levels).map (· + 1))
    | _, _ => pure none
  pure (invariants, deadlock)

/-- The verdict on the model of the levels of its search. -/
def Model.verdict (md : Model) (levels : List (List (Visit State (List State)))) (initOutside : List State) :
    M Verdict := do
  let g := graph levels
  let (invariants, deadlock) ← md.errors levels initOutside
  let properties := md.properties.map fun (x, e) => (x, outcome do
    pure !(← if ← boxViolates md.c (md.found levels initOutside) e then pure true else md.violatedIn g e))
  pure { states := g.states.size, init := g.init.length, depth := levels.length,
         invariants, deadlock, properties }

/-- The verdict on the model. One value TLA⁺ leaves open need not leave
it open (`x' = 1 \/ x' = <<>>[1]` reaches 1 whatever the other is), and
the reference does not tell, so such a verdict is `unknown`. -/
def Model.check (md : Model) : M Verdict := outcome do
  let (levels, initOutside) ← md.explore
  md.verdict levels initOutside

/-- The first `fuel` levels of the search `Model.explore` makes, whether
it has more, and the initial states outside the constraints. -/
def Model.exploreTo (md : Model) (fuel : Nat) :
    M (List (List (Visit State (List State))) × Bool × List State) := do
  let (init, outside) ← md.initial
  let (levels, cut) ← exploreToFast stateKey md.successors fuel init
  pure (levels, cut, outside)

end Manyanlib.Ref
