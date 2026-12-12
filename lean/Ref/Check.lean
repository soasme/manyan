import Std.Data.HashMap
import Ref.Sem
import Ref.Parse
import Ref.Behavior
import Ref.Canon
import Ref.Gen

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
namespace Ref

def fuel : Nat := 10000

def world (O : Oracle) (w : World) : Ctx := tie O w fuel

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
(`Ref/Canon.lean`), so equal finite states have the same key. -/
def stateKey (s : State) : List (List Int) := s.map (·.2.enc)

/-- A state of the variables `vars`, each value with nothing kept
unevaluated: such states have one key each (`stateKey_inj`). -/
def State.plain (vars : List String) (s : State) : Bool := s.map (·.1) == vars && s.all (·.2.ground)

/-- Each value of `s` is in canonical form (`Ref/Canon.lean`). -/
def State.canonical (s : State) : Bool := s.all fun p => p.2.canon.code == p.2.code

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
CopiesIn(e, B) == IF BagIn(e, B) THEN B[e] ELSE 0
===="
  | _ => none

/-- The modules SANY has of its own, after the files beside a module
and before the modules after it in its file. -/
def libraryModules : List String :=
  standardModules ++ ["Json", "Randomization", "RealTime", "TLCExt", "Toolbox"]

/-- The standard module that defines a built-in operator, if it is one
that a module has to extend. -/
def builtinModule : String → Option String
  | "+" | "-" | "*" | "^" | "<" | ">" | "<=" | ">=" | "\\div" | "%" | ".." | "Nat" => some "Naturals"
  | "-." | "Int" => some "Integers"
  | "Seq" | "Len" | "\\o" | "Append" | "Head" | "Tail" | "SubSeq" => some "Sequences"
  | "IsFiniteSet" | "Cardinality" => some "FiniteSets"
  | ":>" | "@@" | "Print" | "PrintT" | "Assert" | "TLCEval" | "Permutations" => some "TLC"
  | _ => none

/-- The standard modules whose operators extending (or instancing) the
standard module `x` brings in. -/
def stdExports : String → List String
  | "Integers" => ["Integers", "Naturals"]
  | "Reals" => ["Reals", "Integers", "Naturals"]
  | "TLC" => ["TLC", "Naturals", "Sequences"]
  | x => [x]

/-- The standard modules whose operators `m` may use, or `none` if it
uses a module not in `mods`, whose operators are not known; with `own`
false, those a module extending `m` may use, not `m`'s `LOCAL` ones. -/
partial def stdScope (mods : List Module) (m : Module) (own := true) : Option (List String) := do
  let mut out := []
  for x in m.extends_ ++ (m.instances.filter fun i => i.name.isEmpty && (own || !i.isLocal)).map (·.module) do
    match mods.find? (·.name == x) with
    | some n => out := out ++ (← stdScope mods n false)
    | none => if standardModules.contains x then out := out ++ stdExports x else none
  pure out

/-- `m`'s definitions use no built-in operator of a standard module it
does not extend: TLA⁺ gives such an operator no meaning there. -/
def checkScope (mods : List Module) (m : Module) : M Unit := do
  let some scope := stdScope mods m | pure ()
  let own := m.consts ++ m.vars ++ m.defs.map (·.1)
  for (ps, e) in m.defs.map (·.2) ++ m.assumes.map ([], ·) do
    for o in e.uses do
      if let some x := builtinModule o then
        if !scope.contains x && !own.contains o && !ps.contains o then
          undef s!"{o}, an operator of {x}, which {m.name} does not extend"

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
(`select`): an instance's `I!D!p` is then its `D!p`. -/
def withParts (mods : List Module) : List Module :=
  let used := (mods.flatMap fun m => (m.defs.map (·.2.2) ++ m.assumes ++
    m.instances.flatMap (·.substs.map (·.2))).flatMap Expr.uses).eraseDups.filter (·.contains '!')
  mods.map fun m =>
    let parts := m.surface.flatMap fun (d, ps, e) => used.filterMap fun u =>
      let cs := u.splitOn "!"
      (List.range cs.length).findSome? fun i =>
        let path := cs.drop (i + 1)
        if cs[i]! != d || path.isEmpty then none else
        let x := "!".intercalate (d :: path)
        if m.defs.any (·.1 == x) then none else
        match select ps e path with
        | .ok (qs, e) => some (x, qs, e)
        | .error _ => none
    { m with defs := m.defs ++ parts.foldl (fun out p => if out.any (·.1 == p.1) then out else out ++ [p]) [] }

/-- The definitions of `defs` that `xs` name, and those they use, in turn. -/
partial def reachable (defs : List (String × List String × Expr)) (xs : List String) (seen : List String := []) :
    List String :=
  match xs.find? fun x => !seen.contains x && defs.any (·.1 == x) with
  | none => seen
  | some x => reachable defs (xs ++ (defs.filter (·.1 == x)).flatMap (·.2.2.uses)) (seen ++ [x])

/-- A module without instances, `mods` the modules it may use: those it
extends declare its names; an instance `I(p) == INSTANCE N WITH v <- e`
defines `I!D(p, q)` for each definition `D(q)` of `N`, its variables and
constants `I!v(p)` the expressions substituted for them (by default, the
names themselves). A module not in `mods` is a standard one. A definition
`D` of a module `N` with `(N, D)` in `over` is what the configuration gives it,
under a name no module can write, `$cfg!N!D`. -/
partial def flattenParts (mods : List Module) (m : Module) (over : List (String × String) := []) :
    M Module := do
  checkScope mods m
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
      let e := hideLocals (← flattenParts mods e over)
      out := { out with consts := e.consts ++ out.consts, vars := e.vars ++ out.vars, arities := e.arities ++ out.arities,
                        defs := out.defs ++ e.defs, assumes := e.assumes ++ out.assumes }
  for i in m.instances do
    -- a standard module's operators are the evaluator's own
    if (find i.module).isNone && standardModules.contains i.module then continue
    let some n := find i.module |
      if libraryModules.contains i.module then unknown s!"INSTANCE {i.module}, a library module the reference does not have"
      else undef s!"INSTANCE {i.module}, a module not found"
    let n := hideLocals (← flattenParts mods n over)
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
    -- `Op(a)` where `Op <- D`: `D(a)`, D a name of the instancing module
    let named (x : String) : Option String :=
      if !declared.contains x then none else match (i.substs.lookup x).getD (.name x) with
        | .name y => if i.params.contains y then none else some y
        | _ => none
    let f (x : String) : Option (Option (List Expr) → Expr) :=
      if !own.contains x then none else some fun
        | some args => match named x with
          | some y => .op y args
          | none => .op (inner x) (pre ++ args)
        | none => match pre, ((n.defs.find? (·.1 == x)).map (·.2.1.length)).getD ((n.arities.lookup x).getD 0) with
          | [], _ => .name (inner x)
          | _, 0 => .op (inner x) pre
          | _, k =>   -- an operator as an argument
            let qs := (List.range k).map (s!"#q{·}")
            .lambda qs (.op (inner x) (pre ++ qs.map Expr.name))
    -- `Op <- LAMBDA x : e` for an operator constant `Op(_)`
    let substs := declared.filterMap fun v =>
      let e := (i.substs.lookup v).getD (.name v)
      if p.isEmpty && trivial v then none else some <| match e, (n.arities.lookup v).getD 0 with
        | .lambda qs body, _ => (inner v, i.params ++ qs, body)
        | .name y, k@(_ + 1) =>   -- `Op <- F`, `F` an operator: `Op(a)` is `F(a)`
          let qs := (List.range k).map (s!"#q{·}")
          (inner v, i.params ++ qs, .op y (qs.map Expr.name))
        | _, _ => (inner v, i.params, e)
    -- the names `N`'s variables stand for, which its `ENABLED` takes as its own,
    -- reading the twins of its definitions (`markEnabled`)
    let reach := reachable n.defs (n.defs.flatMap fun (_, _, e) => e.enabledActs.flatMap Expr.uses)
    let xs := if (n.defs.all fun (_, _, e) => e.enabledActs.isEmpty) then []
      else n.vars.filterMap fun v => if p.isEmpty && trivial v then none else some (inner v)
    let ds := reach.map (p ++ ·)
    let twins := if xs.isEmpty then [] else n.defs.filterMap fun (d, ps, e) =>
      if reach.contains d then some (p ++ d ++ "^", fresh ++ ps, (e.rename f ps).twin xs ds) else none
    out := { out with defs := out.defs ++ substs ++ twins ++ n.defs.map fun (d, ps, e) =>
                        (p ++ d, fresh ++ ps, (e.rename f ps).markEnabled xs ds),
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
  pure { out with defs := out.defs ++ mine, arities := given ++ out.arities }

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

/-- `flattenParts` of the modules with the parts of definitions they
name (`withParts`), parameters named apart (`paramsApart`). -/
def flatten (mods : List Module) (m : Module) (over : List (String × String) := []) : M Module :=
  Module.paramsApart <$> match withParts (m :: mods) with
  | m :: mods => flattenParts mods m over
  | [] => flattenParts mods m over

/-- The names of `e` that nothing in `defs` defines, as the model values
they are in a trace; in a configuration, where `defs` is empty, every
name is one, a definition's too, as TLC reads it. -/
def modelValues (defs : Env) (e : Expr) : Env :=
  (e.names.filter fun n => (defs.lookup n).isNone && !["Nat", "Int", "BOOLEAN", "STRING"].contains n).map
    fun n => (n, .val (.model n))

/-- The configuration's substitutions `C <- D`, and `C <- [N] D` as one
for `$cfg!N!C`, the name `flattenParts` gives `N`'s `C`. -/
def Config.allSubsts (cfg : Config) : List (String × String) :=
  cfg.substs ++ cfg.modSubsts.map fun ((n, x, y) : String × String × String) => (s!"$cfg!{n}!{x}", y)

/-- The world of a module and its configuration: the configuration's
constants and substitutions over the module's definitions; a constant's
names that nothing defines are model values. -/
def mkWorld (m : Module) (cfg : Config) : M World := do
  let defs : Env := m.defs.map fun (x, ps, e) => (x, if ps.isEmpty then .expr e [] else .op ps e [])
  let base : World := { defs, vars := m.vars }
  let c := world .exec base
  let consts ← (cfg.consts ++ cfg.modConsts.map fun ((n, x, e) : String × String × Expr) => (s!"$cfg!{n}!{x}", e)).mapM fun (x, e) => do pure (x, Def.val (← c.ev .empty (modelValues [] e) e))
  -- F(a) = e, F(b) = d: F(p) == CASE p = a -> e [] p = b -> d
  let ops := (cfg.rows.map (·.1)).eraseDups.map fun f =>
    let rows := cfg.rows.filter (·.1 == f)
    let ps := (List.range ((rows.head?.map (·.2.1.length)).getD 0)).map (s!"#{·}")
    let guard (args : List Expr) : Expr :=
      (ps.zip args).foldr (fun (p, a) g => Expr.op "/\\" [.op "=" [.name p, a], g]) (.bool true)
    let body := Expr.case (rows.map fun (_, args, e) => (guard args, e)) none
    (f, Def.op ps body (modelValues [] body))
  let substs ← cfg.allSubsts.mapM fun (x, y) => match (consts ++ ops ++ defs).lookup y with
    | some d => pure (x, d)
    | none =>
      -- an operator of the language or a standard module: Plus <- +, PLen <- Len
      let binary := (infixes.lookup y).isSome
      if !binary && (builtinModule y).isNone then undef s!"{x} <- {y}, which nothing defines" else
      let ps := (List.range (if binary then 2 else (m.arities.lookup x).getD 0)).map (s!"${·}")
      pure (x, if ps.isEmpty then Def.expr (.name y) [] else Def.op ps (.op y (ps.map .name)) [])
  pure { base with defs := consts ++ ops ++ substs ++ defs }

/-! ## Linear-time temporal logic -/

/-- Atoms are state predicates and actions of a step (`Ref/Behavior.lean`). -/
abbrev Formula := Ltl (Expr × Env)

/-- Whether an expression is temporal, its definitions expanded: each of
the world's once, as one found not temporal stays so. -/
partial def temporal (c : Ctx) (ρ : Env) (depth : Nat) (e : Expr) : Bool :=
  (go ρ depth e).run' [] |>.run
where
  -- `x`'s body `b`, in `ρ'`, unless `x`, a definition of the world, was expanded before
  expand (ρ : Env) (x : String) (ρ' : Env) (depth : Nat) (b : Expr) : StateM (List String) Bool := do
    if (ρ.lookup x).isNone then
      if (← get).contains x then return false
      modify (x :: ·)
    go ρ' depth b
  go (ρ : Env) (depth : Nat) : Expr → StateM (List String) Bool
    | .op o args => do
      if ["[]", "<>", "~>", "WF_", "SF_"].contains o then return true
      if ← args.anyM (go ρ depth) then return true
      if depth == 0 then return false
      match c.lookup ρ o with
      | some (.op _ body ρ') => expand ρ o ρ' (depth - 1) body
      | _ => return false
    | .name x => do
      if depth == 0 then return false
      match c.lookup ρ x with
      | some (.expr e ρ') | some (.op [] e ρ') => expand ρ x ρ' (depth - 1) e
      | _ => return false
    | .letIn _ _ d b => do pure ((← go ρ depth d) || (← go ρ depth b))
    | .bind _ _ S b => do pure ((← go ρ depth S) || (← go ρ depth b))
    | .case arms o => do
      if ← arms.anyM (fun (p, e) => do pure ((← go ρ depth p) || (← go ρ depth e))) then return true
      match o with
      | some e => go ρ depth e
      | none => return false
    | _ => return false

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

/-- The arm a `CASE` whose guards are of constant level takes: that of
the one guard TRUE, else `OTHER` if none is. (Of several TRUE, `CASE`
chooses among them.) -/
def caseArm (c : Ctx) (ρ : Env) (arms : List (Expr × Expr)) (other : Option Expr) : Option Expr :=
  let gs := arms.map fun (p, a) => (constBool c ρ p, a)
  if gs.any (·.1.isNone) then none else
  match gs.filter (·.1 == some true), other with
  | [(_, a)], _ => some a
  | [], some o => some o
  | _, _ => none

theorem caseArm_lt {c ρ arms other a} (h : caseArm c ρ arms other = some a) :
    sizeOf a < sizeOf (Expr.case arms other) := by
  unfold caseArm at h
  dsimp only at h
  split at h; · simp at h
  split at h
  · next p _ heq =>
    cases h
    have hm : (p, a) ∈ (arms.map fun (p, a) => (constBool c ρ p, a)) :=
      (List.mem_filter.1 (heq ▸ List.mem_singleton_self _)).1
    obtain ⟨⟨q, a'⟩, hq, e⟩ := List.mem_map.1 hm
    cases e
    have := List.sizeOf_lt_of_mem hq
    simp at this ⊢; omega
  · cases h; simp; omega
  · simp at h

/-- `e` (or `~e`, if not `pos`) in negation normal form; `depth` the
definitions expanded to reach it. A part of constant level is a
constant: a side it decides decides `/\` or `\/`, whatever the other
side is. -/
def toLtl (c : Ctx) (ρ : Env) (pos : Bool) (e : Expr) (depth : Nat := 0) : M Formula := do
  if !temporal c ρ 64 e then return leaf c ρ pos e
  if h : depth > 1000 then unknown "a temporal formula nested too deep" else
  -- `f /\ g` (`f \/ g`, if not `pos`), and its dual
  let and (f g : Formula) := if pos then Ltl.conj f g else Ltl.disj f g
  let or (f g : Formula) := if pos then Ltl.disj f g else Ltl.conj f g
  let always (f : Formula) := if pos then Ltl.always f else Ltl.eventually f
  let eventually (f : Formula) := if pos then Ltl.eventually f else Ltl.always f
  match e with
  | .op "~" [a] => toLtl c ρ (!pos) a depth
  | .op "/\\" [a, b] => do pure (and (← toLtl c ρ pos a depth) (← toLtl c ρ pos b depth))
  | .op "\\/" [a, b] => do pure (or (← toLtl c ρ pos a depth) (← toLtl c ρ pos b depth))
  | .op "=>" [a, b] => do pure (or (← toLtl c ρ (!pos) a depth) (← toLtl c ρ pos b depth))
  -- (a => b) /\ (b => a)
  | .op "<=>" [a, b] => do
    let ab := or (← toLtl c ρ (!pos) a depth) (← toLtl c ρ pos b depth)
    pure (and ab (or (← toLtl c ρ (!pos) b depth) (← toLtl c ρ pos a depth)))
  | .op "[]" [a] => do pure (always (← toLtl c ρ pos a depth))
  | .op "<>" [a] => do pure (eventually (← toLtl c ρ pos a depth))
  -- [](a => <>b)
  | .op "~>" [a, b] => do
    let na ← toLtl c ρ (!pos) a depth
    pure (always (or na (eventually (← toLtl c ρ pos b depth))))
  -- WF_v(A) == <>[](ENABLED <<A>>_v) => []<><<A>>_v, its premise negated: []<>~ENABLED <<A>>_v.
  -- SF_v(A): []<> in place of <>[], negated <>[]~.
  | .op "WF_" [v, a] => pure (or (always (eventually (leaf c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]]))))
                               (always (eventually (leaf c ρ pos (.op "<<A>>_" [a.unmark, v])))))
  | .op "SF_" [v, a] => pure (or (eventually (always (leaf c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]]))))
                               (always (eventually (leaf c ρ pos (.op "<<A>>_" [a.unmark, v])))))
  | .op "IF" [p, a, b] =>
    -- a guard of constant level is a constant: the formula is the branch it chooses
    match constBool c ρ p with
    | some g => toLtl c ρ pos (if g then a else b) depth
    | none => do
      -- (p /\ a) \/ (~p /\ b)
      let pa := and (leaf c ρ pos p) (← toLtl c ρ pos a depth)
      pure (or pa (and (leaf c ρ (!pos) p) (← toLtl c ρ pos b depth)))
  | .case arms other => match h : caseArm c ρ arms other with
    | some a => have := caseArm_lt h; toLtl c ρ pos a depth
    | none => unknown "a CASE in a temporal formula whose guards are not constant, or of several TRUE"
  | .letIn x ps d b => toLtl c ((x, foldDef c (if ps.isEmpty then .expr d ρ else .op ps d ρ)) :: ρ) pos b depth
  | .bind .all x s b | .bind .ex x s b => do
    let quantified := match e with | .bind .all .. => true | _ => false
    let vs ← asSet (← c.ev .empty ρ s)
    let parts ← vs.mapM fun v => toLtl c ((x, .val v) :: ρ) pos b depth
    let conj := quantified == pos   -- \A, or ~\E
    pure (parts.foldl (if conj then .conj else .disj) (if conj then .tt else .ff))
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => toLtl c ρ' pos d (depth + 1)
    | _ => unknown s!"the temporal formula {x}"
  | .op f args => match c.lookup ρ f with
    | some (.op ps body ρ') =>
      if ps.length != args.length then undef s!"{f} applied to {args.length} arguments"
      else toLtl c (ps.zip (args.map (foldDef c ∘ c.arg ρ)) ++ ρ') pos body (depth + 1)
    | _ => unknown s!"the temporal operator {f}"
  | _ => unknown "a temporal formula of this form"
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega)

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

/-- The ways to meet the obligations `todo`. `number` numbers each
operand before the formula it is of, so each step puts obligations of
smaller numbers in place of one: a node not so meets nothing. -/
def expand (ns : Array Node) (todo : List Nat) (w : Way) : List Way :=
  match todo with
  | [] => [w]
  | i :: rest => match ns[i]! with
    | .atom .. => expand ns rest { w with atoms := insertSorted i w.atoms }
    | .tt => expand ns rest w
    | .ff => []
    | .and a b => if _h : a < i ∧ b < i then expand ns (a :: b :: rest) w else []
    | .or a b => if _h : a < i ∧ b < i then expand ns (a :: rest) w ++ expand ns (b :: rest) w else []
    | .always a => if _h : a < i then expand ns (a :: rest) { w with next := insertSorted i w.next } else []
    | .eventually a => if _h : a < i then expand ns (a :: rest) w ++
        expand ns rest { w with next := if w.next.any (fun j => ns[j]!.always? == some i) then w.next else insertSorted i w.next,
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
def checkNone (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) (find : Nat × List Nat → Option Nat)
    (nodes : Array (Nat × List Nat)) (edges : Array (List (Nat × List Nat))) (comp : Array Nat)
    (block : Array (Option Nat)) : M Bool := do
  let n := nodes.size
  let ranked := edges.size == n && (List.range n).all fun v => edges[v]!.all fun (u, d) =>
    u < n && comp[u]! ≤ comp[v]! && (comp[u]! != comp[v]! || block[comp[v]!]!.any d.contains)
  let rooted := g.init.all fun s => (find (s, [root])).any fun i => i < n && nodes[i]! == (s, [root])
  if !(ranked && rooted) then return false
  -- each node's answer on each step of `g`, evaluated once
  let rows := g.succ.mapIdx fun s ts => ts.map fun t => (t, ns.map (nodeAt c g s t))
  -- each atom has a value on each step of `g`: where one has none, so has the formula
  let _ ← rows.toList.mapM fun r => r.mapM fun p => p.2.toList.mapM id
  (List.range n).allM fun i =>
    (expand ns nodes[i]!.2 ⟨[], [], []⟩).allM fun w => (rows.getD nodes[i]!.1 []).allM fun (t, row) => do
      let met ← w.atoms.allM fun a => row.getD a (nodeAt c g nodes[i]!.1 t ns[a]!)
      pure (!met || edges[i]!.any fun (j, d) => d == w.deferred && j < n && nodes[j]! == (t, w.next))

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
def productSearch (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) : M Found := do
  let eventualities := (List.range ns.size).filter fun i => match ns[i]! with | .eventually _ => true | _ => false
  let mut cache : Std.HashMap (Nat × Nat × Nat) Bool := {}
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
    for w in expand ns obl ⟨[], [], []⟩ do
      for t in g.succ[s]! do
        let mut ok := true
        for a in w.atoms do
          if !ok then break
          let v ← match cache.get? (a, s, t) with
            | some v => pure v
            | none => do
              let .atom e pos := ns[a]! | pure true
              pure ((← g.atom c e s t) == pos)
          cache := cache.insert (a, s, t) v
          ok := v
        if ok then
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
    | unknown "no path to an accepting component: a bug in ref"
  let v0 := (toK.getLast?).getD r
  let inner := (List.range n).flatMap fun v => (edges[v]!.filter fun (u, _) => inK v && inK u).map fun (u, d) => (v, u, d)
  let needed := eventualities.filterMap fun e => (inner.find? fun (_, _, d) => !d.contains e).map fun (v, u, _) => (v, u)
  let needed := if needed.isEmpty then (inner.head?.map fun (v, u, _) => (v, u)).toList else needed
  let mut cycle : List Nat := []
  let mut cur := v0
  for (a, b) in needed do
    if cur != a then
      let some p := pathTo succ inK cur (· == a) | unknown "a component not strongly connected: a bug in ref"
      cycle := cycle ++ p
    cycle := cycle ++ [b]
    cur := b
  if cur != v0 then
    let some p := pathTo succ inK cur (· == v0) | unknown "a component not strongly connected: a bug in ref"
    cycle := cycle ++ p
  let run := r :: toK ++ cycle.dropLast
  pure (.lasso (run.map (nodes[·]!.1)) toK.length)

/-- A behavior of the graph that satisfies `f`, if there is one: a lasso,
as its states and the position its last state goes back to. Where the
search finds none, what it built is checked (`tableau_none`). -/
def satisfiable (c : Ctx) (g : Graph) (f : Formula) : M (Option (List Nat × Nat)) := do
  let (root, ns) := (number f).run #[]
  match ← productSearch c g ns root with
  | .lasso run j => pure (some (run, j))
  | .none find nodes edges comp block =>
    if ← checkNone c g ns root find nodes edges comp block then pure none
    else unknown "the tableau's search does not check: a bug in ref"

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
  /-- The universe, if there is one; else states are enumerated (`Ref/Gen.lean`). -/
  univ : Option (List State)

def holds (c : Ctx) (s : State) (t : Option State) (ρ : Env) (e : Expr) : M Bool :=
  c.ev (.mk s t false) ρ e >>= asBool

/-- An initial predicate holds of `s`: `s` as the next state from none,
as enumeration evaluates it (`Ref/Gen.lean`). A state predicate means the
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

/-- `ENABLED A` from `s` with no universe: whether `A` allows a state it
enumerates, with nothing kept unevaluated, a variable it leaves open as
in `s`. `FALSE` only where each state it enumerates gives each variable:
of `x' = 1 /\ y' # y`, `y` left as in `s` is no witness against it. -/
def enabledBy (c : Ctx) (s : State) (ρ : Env) (e : Expr) : M Bool := do
  let ts ← genStates c (some s) ρ e (any := true)
  if !ts.all (State.plain c.w.vars) then unknown "a state with a value kept unevaluated"
  if ← anyOf (ts.map fun t => c.ev (.mk s (some t) false) ρ e >>= asBool) then pure true else do
  let _ ← genStates c (some s) ρ e
  pure false

/-- Where an instance marks `ENABLED A` (`markEnabled`), the variables it
takes as its own, each with the name whose value it has in the current
state, and what it reads: `$in(A, <<<<x^, x>>, ...>>, T)`, or
`<<$in(A, ..., T)>>_e` of `WF_e(A)` and `SF_e(A)`, reads `T`. -/
def enabledMarks : Expr → Option (List (String × String) × Expr)
  | .op "$in" [_, .op "<<>>" xs, t] | .op "<<A>>_" [.op "$in" [_, .op "<<>>" xs, t], _] =>
    some (xs.filterMap (fun | .op "<<>>" [.name x, .name y] => some (x, y) | _ => none), t)
  | _ => none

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

/-- The model a module, its configuration and a universe give: with no
universe, one whose behaviors can be checked but not searched. -/
def mkModel (m : Module) (cfg : Config) (univ : Option Expr) : M Model := do
  let w ← mkWorld m cfg
  let c0 := world .exec w
  let states ← match univ with
    | some u => do (← asSet (← c0.ev .empty [] u)).mapM (asState m.vars)
    | none => pure []
  let w := { w with states := univ.map fun _ => states }
  let w := if univ.isSome then w else { w with enabled := some (enabledAt (world .exec w)) }
  let c := world .exec w
  let vars := Expr.op "<<>>" (m.vars.map .name)
  let (init, box, next, fairness) ← match cfg.spec, cfg.init, cfg.next with
    | some s, _, _ => do
      let parts := (← toLtl c [] true (.name s)).conjuncts
      let box := parts.filterMap Ltl.boxPart
      let nexts := box.filterMap fun (e, ρ) => match e with | .op "[A]_" [a, _] => some (a, ρ) | _ => none
      pure (parts.filterMap Ltl.initPart, box, nexts.head?,
            parts.filter fun p => (Ltl.initPart p).isNone && (Ltl.boxPart p).isNone)
    | none, some i, some n =>
      pure ([Ltl.atom (.name i, []) true], [(Expr.op "[A]_" [.name n, vars], ([] : Env))], some (Expr.name n, ([] : Env)), [])
    | _, _, _ => undef "a configuration without SPECIFICATION or INIT and NEXT"
  pure { c, init, box, next, fairness, deadlock := cfg.deadlock,
         invariants := cfg.invariants.map (fun x => (x, .name x)),
         properties := cfg.properties.map (fun x => (x, .name x)),
         constraints := cfg.constraints.map .name, actionConstraints := cfg.actionConstraints.map .name,
         univ := univ.map fun _ => states }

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

/-- The steps from `s` in the action constraints, and those outside. -/
def Model.successors (md : Model) (s : State) : M (List State × List State) := do
  -- TLC's behaviors may always stutter, whatever the action constraints.
  partitionM (fun t => do pure (stateKey t == stateKey s || (← md.inModel (some s) t))) (← md.steps s)

/-- The levels of the breadth-first search from the initial states
(`exploreFast`, which is `explore`, which `Ref/Behavior.lean` proves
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

/-- `P` of a property `[]P`, `P` a state predicate or `[A]_v`, and
whether it is an action. -/
def boxOf (c : Ctx) (e : Expr) : M (Option (Expr × Env × Bool)) := do
  match ← toLtl c [] true e with
  | .always (.atom (p@(.op "[A]_" _), ρ) true) => pure (some (p, ρ, true))
  | .always (.atom (p, ρ) true) => pure (some (p, ρ, false))
  | _ => pure none

/-- Whether a behavior Manyan prints is one of the specification's: its
first state initial, each step allowed (`accepts`, which `Ref/Behavior.lean`
proves the start of a behavior), and, for a lasso (the last state going
back to `loop`, a behavior too), one that violates the property `prop`,
fair if `fair` (a prefix that violates a safety property is one
stuttering at its end, which need not be fair), as `holdsOnLasso` decides
it, which `Ref/Behavior.lean` proves. -/
def Model.validate (md : Model) (trace : List State) (loop : Option Nat) (prop : Option Expr)
    (fair : Bool) : M Bool := do
  if !(← accepts (fun s => md.init.allM (·.holdsInit md.c s)) md.step trace) then return false
  match loop, prop with
  | some j, some e => do
    if h : j < trace.length then
      if !(← md.step trace.getLast! trace[j]) then return false
      let f := (if fair then md.fairness else []).foldl .and (← toLtl md.c [] false e)
      holdsOnLasso md.atom trace j h f 0
    else pure false
  | _, _ => pure true

/-- A lasso `validate` accepts, fair, is a behavior of the specification
(its first state initial, each step one of its steps) on which the
fairness conditions hold and the property `e` does not: `e` is violated,
and by that behavior. -/
theorem Model.validate_sound {md : Model} {trace : List State} {j : Nat} {e : Expr}
    (hv : md.validate trace (some j) (some e) true = .ok true) :
    ∃ (hj : j < trace.length) (f : Formula), toLtl md.c [] false e = .ok f ∧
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

/-- Whether a fair behavior of `g` violates the property `e`. One the
tableau finds is checked as a trace from any checker is (`validate`,
which `validate_sound` proves), so a bug in the tableau is unknown, never
a wrong violation; where it finds none, there is none
(`Model.violatedIn_false`). -/
def Model.violatedIn (md : Model) (g : Graph) (e : Expr) : M Bool := do
  match ← satisfiable md.c g (md.fairness.foldl .and (← toLtl md.c [] false e)) with
  | none => pure false
  | some (run, j) =>
    let trace := run.map (g.states[·]!)
    if trace.all (fun s => s.plain md.c.w.vars && s.canonical) && (← md.validate trace (some j) (some e) true)
    then pure true
    else unknown "the tableau's counterexample does not check: a bug in ref"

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

/-- The states and steps on which TLC checks a property's `[]P` and
`[][A]_v` as it finds them: those outside the constraints, which are no
behavior's, and, where there are constraints, those in them, which need
not be a fair behavior's. -/
def Model.found (md : Model) (levels : List (List (Visit State (List State)))) (initOutside : List State) :
    List (Option State × State × Nat) :=
  outsideOf levels initOutside ++
    if md.constraints.isEmpty && md.actionConstraints.isEmpty then [] else insideOf levels

/-- Whether a state of `found` violates the property `e`'s `[]P`, or a
step of it its `[][A]_v`. -/
def boxViolates (c : Ctx) (found : List (Option State × State × Nat)) (e : Expr) : M Bool := do
  match ← boxOf c e with
  | some (p, ρ, false) => found.anyM fun (_, t, _) => do pure !(← holds c t none ρ p)
  | some (a, ρ, true) => found.anyM fun
      | (some s, t, _) => do pure !(← holds c s (some t) ρ a)
      | (none, _, _) => pure false
  | none => pure false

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

/-- The verdict on the model. One value TLA⁺ leaves open need not leave
it open (`x' = 1 \/ x' = <<>>[1]` reaches 1 whatever the other is), and
the reference does not tell, so such a verdict is `unknown`. -/
def Model.check (md : Model) : M Verdict := outcome do
  let (levels, initOutside) ← md.explore
  let g := graph levels
  let (invariants, deadlock) ← md.errors levels initOutside
  let properties := md.properties.map fun (x, e) => (x, outcome do
    pure !(← if ← boxViolates md.c (md.found levels initOutside) e then pure true else md.violatedIn g e))
  pure { states := g.states.size, init := g.init.length, depth := levels.length,
         invariants, deadlock, properties }

/-- The first `fuel` levels of the search `Model.explore` makes, whether
it has more, and the initial states outside the constraints. -/
def Model.exploreTo (md : Model) (fuel : Nat) :
    M (List (List (Visit State (List State))) × Bool × List State) := do
  let (init, outside) ← md.initial
  let (levels, cut) ← exploreToFast stateKey md.successors fuel init
  pure (levels, cut, outside)

end Ref
