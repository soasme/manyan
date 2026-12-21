import Manyanlib.Ref.Spec.OpSubst

/-!
# The module as written

`ref proof`'s theorems (`model_invariant_holds` and the others) are of
the module `ref` checks: `flatten`'s, its instances' and extended
modules' definitions made its own. Here they are of the module as
written, its meaning `modSem`'s, where they hold: each
substitution of the configuration, `N <- D`, is a constant, `N` of `D`'s
value (`substConsts?`), and so is each override `Nat <- NatOverride`
(`overConsts?`), and `flatOk?` holds of each expression the model is of
(`writtenOk?`). `manyan-sem proof` gives them the modules with each
name of a part of a definition, `D!1` (Specifying Systems §17.3),
defined as that part (`withParts`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

/-- What `e` means in module `m` of `mods` as written: `modSem`'s, with
the constants and operator constants of `writtenScope`, each name ref
gives an instance's substitution (`I!$v`) that `e` mentions defined
around it as that substitution's expression (`substLets`, `wrapLets`). -/
noncomputable def writtenSem (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (mods : List Module)
    (m fm : Module) (ops : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (M.writtenScope ι Γ mods m ops) (wrapLets (substLets mods m fm) e)

/-- `writtenOk?` of `e` with the `LET`s `writtenSem` puts around it. -/
def writtenOkL? (mods : List Module) (m fm : Module) (D : List (_root_.String × List _root_.String × Expr))
    (Γ : List _root_.String) (O : List (_root_.String × _root_.String)) (e : Expr) : Bool :=
  writtenOk? mods m fm D Γ O (wrapLets (substLets mods m fm) e)

/-- Whether the values `ρ` binds bind none of `B`'s names nor what its
expressions mention. -/
def letsFree? (ρ : Env) (B : List (_root_.String × Expr)) : Bool :=
  B.all fun p => (vals ρ).all fun x => x.1 != p.1 && !mentions? x.1 p.2

/-- `writtenOkL?` of what an atom `a` reads, and its values bind none of
the `LET`s. -/
def writtenAtomOk? (mods : List Module) (m fm : Module) (D : List (_root_.String × List _root_.String × Expr))
    (Γ : List _root_.String) (O : List (_root_.String × _root_.String)) (a : Expr × Env) : Bool :=
  (atomExprs a.1).all (writtenOkL? mods m fm D Γ O) && letsFree? a.2 (substLets mods m fm)

/-- The first states of `md`, its expressions meaning what `sem` gives
them: `modelInit` with `sem` of the module as written (`writtenSem`). -/
def writtenInit (M : Model U) (sem : Expr → Exp U) (vars : List _root_.String) (md : Ref.Model) (s : _root_.String → U) : Prop :=
  (∀ x ∉ vars, s x = M.default) ∧ (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (sem e ⟨s, s, false⟩) ↔ pos = true)) ∧
  ∀ e ∈ md.constraints, M.holds (sem e ⟨s, s, false⟩)

/-- A step of `md`, its expressions meaning what `sem` gives them:
`modelStep` with `sem` of the module as written (`writtenSem`). -/
def writtenStep (M : Model U) (sem : Expr → Exp U) (vars : List _root_.String) (md : Ref.Model) (s s' : _root_.String → U) : Prop :=
  (∀ x ∉ vars, s' x = M.default) ∧
    (∀ e, (e, ([] : Env)) ∈ md.box → M.holds (sem e ⟨s, s', false⟩)) ∧
    (∀ e ∈ md.constraints, M.holds (sem e ⟨s', s', false⟩)) ∧
    ∀ e ∈ md.actionConstraints, M.holds (sem e ⟨s, s', false⟩)

/-- The specification of `md`, its expressions meaning what `sem` gives
them: `specSys` with `sem` of the module as written (`writtenSem`). -/
def writtenSys (M : Model U) (ι : _root_.String → U) (sem : Expr → Exp U) (md : Ref.Model) : Sys State where
  init s := ∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (sem e (M.moment ι s s)) ↔ pos = true)
  step s t := ∀ e, (e, ([] : Env)) ∈ md.box →
    M.holds (sem e (M.moment ι s t))

theorem init_mem {md : Ref.Model} {e pos} (h : Ltl.atom (e, ([] : Env)) pos ∈ md.init) : e ∈ modelExprs md :=
  by simp only [modelExprs, List.mem_append]; exact .inl (.inl (.inl (List.mem_filterMap.2 ⟨_, h, rfl⟩)))

theorem box_mem {md : Ref.Model} {e} (h : (e, ([] : Env)) ∈ md.box) : e ∈ modelExprs md :=
  by simp only [modelExprs, List.mem_append]; exact .inl (.inl (.inr (List.mem_map.2 ⟨_, h, rfl⟩)))

theorem constraint_mem {md : Ref.Model} {e} (h : e ∈ md.constraints) : e ∈ modelExprs md := by
  simp only [modelExprs, List.mem_append]; exact .inl (.inr h)

theorem actionConstraint_mem {md : Ref.Model} {e} (h : e ∈ md.actionConstraints) : e ∈ modelExprs md := by
  simp only [modelExprs, List.mem_append]; exact .inr h

/-- The definitions of `m` as written, in order: what it extends, then
its own and its instances'. -/
def writtenDefs (mods : List Module) (m : Module) : List (_root_.String × List _root_.String × Expr) :=
  extFlat mods mods.length m ++ (units m).flatMap (unitDefs mods mods.length m)

/-- Where `writtenOk?` holds of each of `es` in the definitions `D''` and
constants `Γ ++ vs` that `writtenConsts?` and `opSubsts?` make of `D` and
`Γ`, with `val` right of them, each means in `m` as written with
`writtenScope` what it means in `D` with `Γ`. -/
theorem written_sem {U : Type _} {M : Model U} {ι : _root_.String → U} {val : Expr → Option Val}
    {mods : List Module} {m fm : Module} {D D' D'' ops : List (_root_.String × List _root_.String × Expr)}
    {Γ vs : List (_root_.String × Val)} {Ns : List _root_.String} {O S : List (_root_.String × _root_.String)}
    {es : List Expr}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) d m = M.ofVal ι v)
    (hfl : flattenParts mods m [] (mods.length + 1) = .ok fm)
    (hcs : writtenConsts? val (Γ.map (·.1)) Ns O D = some (vs, D'))
    (hops : opSubsts? ((Γ ++ vs).map (·.1)) S D' = some (ops, D'')) (hio : ops = [] ∨ m.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m fm) = true)
    (hl : Later D) (h : es.all (writtenOkL? mods m fm D'' ((Γ ++ vs).map (·.1)) O) = true) :
    ∀ e ∈ es, M.writtenSem ι (Γ ++ vs) mods m fm ops e = M.sem (M.constScope ι Γ) D e :=
  fun e he => by
    unfold sem writtenSem; rw [scopeRec_flat hl]
    exact written_ops_in hval hfl hcs hops hio hob hlb (List.all_eq_true.1 h e he) [] (fun _ _ => ⟨by simp, by simp⟩)

universe u in
/-- `worldVal?` is right of the definitions `ref` checks, where the
configuration and module are of the fragment. -/
theorem written_val {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hl : Later (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) :
    ∀ d v, worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel d = some v → ∀ m',
      M.den (M.scopeOf (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) d m' = M.ofVal ι v := by
  obtain ⟨hv, hwd⟩ := mkWorld_defs h3 hsub hw hord
  exact fun d v h m' => scopeRec_flat hl ▸ worldVal?_sound hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv h m'

section
variable {U : Type _} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)} {sem : Expr → Exp U} {mods : List Module}
  {m : Module} {D : List (_root_.String × List _root_.String × Expr)} {md : Ref.Model} {vars : List _root_.String}

theorem written_init (hm : ∀ e ∈ modelExprs md,
    sem e = M.sem (M.constScope ι Γ) D e) {s} :
    writtenInit M sem vars md s ↔ modelInit M ι Γ D vars md s := by
  unfold writtenInit modelInit
  refine and_congr Iff.rfl (and_congr (forall_congr' fun e => forall_congr' fun pos => forall_congr' fun h => ?_)
    (forall_congr' fun e => forall_congr' fun h => ?_))
  · rw [hm e (init_mem h)]
  · rw [hm e (constraint_mem h)]

theorem written_step (hm : ∀ e ∈ modelExprs md,
    sem e = M.sem (M.constScope ι Γ) D e) {s s'} :
    writtenStep M sem vars md s s' ↔ modelStep M ι Γ D vars md s s' := by
  unfold writtenStep modelStep
  refine and_congr Iff.rfl (and_congr (forall_congr' fun e => forall_congr' fun h => ?_)
    (and_congr (forall_congr' fun e => forall_congr' fun h => ?_) (forall_congr' fun e => forall_congr' fun h => ?_)))
  · rw [hm e (box_mem h)]
  · rw [hm e (constraint_mem h)]
  · rw [hm e (actionConstraint_mem h)]

theorem written_sys (hm : ∀ e ∈ modelExprs md,
    sem e = M.sem (M.constScope ι Γ) D e) :
    writtenSys M ι sem md = specSys M ι Γ D md := by
  unfold writtenSys specSys
  congr 1
  · funext s; exact propext (forall_congr' fun e => forall_congr' fun pos => forall_congr' fun h => by
      rw [hm e (init_mem h)])
  · funext s t; exact propext (forall_congr' fun e => forall_congr' fun h => by rw [hm e (box_mem h)])

end

universe u in
/-- `model_invariant_holds` of the module as written: where `ref model`
reports an invariant of a module not violated, of such a configuration
and the checkers find the module and what `ref model` checks of it of
the fragment, and `flatOk?` holds of the invariant and each expression
of the model, the invariant holds at every state of every behavior of
the specification, each read in the module as written (`modSem`), in
every model of TLAPS's axioms where the constants are as ref has them. -/
theorem written_invariant_holds {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants)
    (hwr : (e :: modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops)
        m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops e ⟨b k, b k, false⟩) := by
  intro V M hM ι hι b hi hs k
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  rw [key e (.head _)]
  exact model_invariant_holds h3 hsub hw hmd hord hok hspec h hxe hinv hx V M hM ι hι b ((written_init hm).1 hi)
    (fun i => (hs i).imp id (written_step hm).1) k

universe u in
/-- `model_invariant_violated` of the module as written: where `ref
model` reports an invariant violated, and `flatOk?` holds of it and of
each expression of the model besides, a run of the specification read
in the module as written (`modSem`) ends at a state the invariant is
false of, in every model of TLAPS's axioms where the constants are as
ref has them. -/
theorem written_invariant_violated {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true)
    (hwr : ∀ e, (x, e) ∈ md.invariants → (e :: modelExprs md).all (writtenOkL? mods m₀ fm D''
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init (p 0) ∧
      (∀ i < k, (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step
        (p i) (p (i + 1))) ∧
      ¬ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, hxe, k, p, hp⟩ := model_invariant_violated h3 hsub hw hmd hord hok hspec h hinv
  refine ⟨e, hxe, k, p, fun V M hM ι hι => ?_⟩
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) (hwr e hxe)
  rw [written_sys fun e' he' => key e' (.tail _ he'), key e (.head _)]
  exact hp V M hM ι hι

universe u in
/-- `model_deadlock_reached` of the module as written: where `ref model`
reports a deadlock, and `flatOk?` holds of the next-state action and of
each expression of the model besides, a run of the specification read in
the module as written (`modSem`) ends at a state the action allows no
step from, in every model of TLAPS's axioms where the constants are as
ref has them. -/
theorem written_deadlock_reached {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {d} (h : md.ReportsDeadlock d)
    (hwr : ∀ a, md.next = some a → (a.1 :: modelExprs md).all (writtenOkL? mods m₀ fm D''
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init (p 0) ∧
      (∀ i < k, (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step (p i) (p (i + 1))) ∧
      ∀ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) →
        ¬ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a.1
          ⟨(M.moment ι (p k) (p k)).cur, m', false⟩) := by
  obtain ⟨a, ha, k, p, hp⟩ := model_deadlock_reached h3 hsub hw hmd hord hok hspec hnext h
  refine ⟨a, ha, k, p, fun V M hM ι hι => ?_⟩
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) (hwr a ha)
  rw [written_sys fun e' he' => key e' (.tail _ he'), key a.1 (.head _)]
  exact hp V M hM ι hι

universe u in
/-- `model_deadlock_free` of the module as written: where `ref model`
reports no deadlock, and `flatOk?` holds of the next-state action and of
each expression of the model besides, the action allows a step from
every state of every behavior of the specification, each read in the
module as written (`modSem`), in every model of TLAPS's axioms where the
constants are as ref has them. -/
theorem written_deadlock_free {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true) (hnext : nextOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a)
    (hwr : ∀ a, md.next = some a → (a.1 :: modelExprs md).all (writtenOkL? mods m₀ fm D''
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b i) (b (i + 1))) →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a.1 ⟨b k, m', false⟩) := by
  intro V M hM ι hι b hi hs k
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) (hwr a hna)
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  simp only [key a.1 (.head _)]
  exact model_deadlock_free h3 hsub hw hmd hord hok hspec hnext hdl h hd hna V M hM ι hι b ((written_init hm).1 hi)
    (fun i => (hs i).imp id (written_step hm).1) k

/-- What `e` means in module `m` of `mods` as written with `ρ`'s values
bound, the `LET`s of `B` around it: `semIn` with `modSem`'s scope. -/
noncomputable def writtenIn (M : Model U) (ι : _root_.String → U) (κ : Scope U) (B : List (_root_.String × Expr))
    (mods : List Module) (m : Module) (ρ : Env) (e : Expr) : Exp U :=
  M.den (M.constScope ι (vals ρ) ++ ((M.defined mods (mods.length + 1) m (κ ++ M.preludeScope)).map (·.2) ++ κ ++
    M.preludeScope)) (wrapLets B e)

/-- What an atom of a temporal formula means in module `m` of `mods` as
written: `atomIn` with `writtenIn` for `semIn`. -/
noncomputable def writtenAtom (M : Model U) (ι : _root_.String → U) (κ : Scope U) (B : List (_root_.String × Expr))
    (mods : List Module) (m : Module) (ρ : Env) (e : Expr) : Exp U :=
  match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => fun s => M.ofProp (∃ n, M.holds (writtenIn M ι κ B mods m ρ t
        { cur := fun x => match xs.lookup x with
            | some z => writtenIn M ι κ B mods m [] (.name z) s
            | none => s.cur x,
          nxt := n }))
    | none => writtenIn M ι κ B mods m ρ e
  | _ => writtenIn M ι κ B mods m ρ e

/-- Where `writtenAtomOk?` holds of an atom, it means in the module as written
what it means in the flattened definitions `D`. -/
theorem writtenAtom_eq {U : Type _} {M : Model U} {ι : _root_.String → U} {val : Expr → Option Val}
    {mods : List Module} {m fm : Module} {D D' D'' ops : List (_root_.String × List _root_.String × Expr)}
    {Γ vs : List (_root_.String × Val)} {Ns : List _root_.String} {O S : List (_root_.String × _root_.String)}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) d m = M.ofVal ι v)
    (hfl : flattenParts mods m [] (mods.length + 1) = .ok fm)
    (hcs : writtenConsts? val (Γ.map (·.1)) Ns O D = some (vs, D'))
    (hops : opSubsts? ((Γ ++ vs).map (·.1)) S D' = some (ops, D'')) (hio : ops = [] ∨ m.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m fm D'' ((Γ ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m fm) = true) (hl : Later D)
    {e : Expr} {ρ : Env} (h : writtenAtomOk? mods m fm D'' ((Γ ++ vs).map (·.1)) O (e, ρ) = true) :
    writtenAtom M ι (M.writtenScope ι (Γ ++ vs) mods m ops) (substLets mods m fm) mods m ρ e =
      atomIn M ι (M.constScope ι Γ) D ρ e := by
  simp only [writtenAtomOk?, Bool.and_eq_true] at h
  have hin : ∀ e' ∈ atomExprs e, ∀ ρ, letsFree? ρ (substLets mods m fm) = true →
      writtenIn M ι (M.writtenScope ι (Γ ++ vs) mods m ops) (substLets mods m fm) mods m ρ e' =
      semIn M ι (M.constScope ι Γ) D ρ e' := fun e' he' ρ hρ => by
    unfold semIn writtenIn; rw [scopeRec_flat hl]
    refine written_ops_in hval hfl hcs hops hio hob hlb (List.all_eq_true.1 h.1 e' he') _ fun p hp => ?_
    have hc : (M.constScope ι (vals ρ)).map (·.1) = (vals ρ).map (·.1) := by unfold constScope; rw [List.map_map]; rfl
    have hp' := List.all_eq_true.1 (List.all_eq_true.1 hρ p hp)
    rw [hc]
    refine ⟨fun h' => ?_, fun z hz h' => ?_⟩
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h'
      have := hp' x hx
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      exact this.1 hxe
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h'
      have := hp' x hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [hxe, mentions?_complete hz] at this; cases this.2
  have h0 : letsFree? [] (substLets mods m fm) = true := by simp [letsFree?, vals]
  by_cases hE : ∃ y, e = .op "ENABLED" [y]
  · obtain ⟨y, rfl⟩ := hE
    rw [writtenAtom.eq_1, atomIn.eq_1]
    cases hm : enabledMarks y with
    | none => exact hin _ (.head _) ρ h.2
    | some p =>
      obtain ⟨xs, t⟩ := p
      have hmem : ∀ e', e' = t ∨ (∃ p ∈ xs, e' = .name p.2) → e' ∈ atomExprs (.op "ENABLED" [y]) := by
        intro e' he'
        simp only [atomExprs, hm, List.mem_cons, List.mem_map]
        rcases he' with rfl | ⟨p, hp, rfl⟩
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨p, hp, rfl⟩)
      dsimp only
      rw [hin t (hmem _ (.inl rfl)) ρ h.2]
      funext s
      congr 1
      refine propext (exists_congr fun n => iff_of_eq ?_)
      congr 3
      funext x
      cases hl : xs.lookup x with
      | none => rfl
      | some z => exact congrFun (hin _ (hmem _ (.inr ⟨(x, z), mem_of_lookup hl, rfl⟩)) [] h0) s
  · have hE' : ∀ y, e = .op "ENABLED" [y] → False := fun y h => hE ⟨y, h⟩
    rw [writtenAtom.eq_2 _ _ _ _ _ _ _ _ hE', atomIn.eq_2 _ _ _ _ _ _ hE']
    exact hin _ (.head _) ρ h.2

universe u in
/-- `model_property_holds` of the module as written: where `ref model`
reports a property holds, and `flatOk?` holds of each expression of the
model, each run of each behavior of the specification read in the module
as written (`modSem`) is one ref's search finds, of which the property
holds, in every model of TLAPS's axioms where the constants are as ref
has them. -/
theorem written_property_holds {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties)
    (hwm : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∃ e, (x, e) ∈ md.properties ∧
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b 0) →
      (∀ i, writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b i) (b (i + 1))) →
      ∃ run : _root_.Nat → State, (∀ k, StateOk M ι m.vars (run k) ∧
          b k = fun x => ((run k).lookup x).map (M.ofVal ι) |>.getD M.default) ∧
        ((∀ g ∈ md.fairness, g.Sat (evalAtoms md.atom) run) → TSat md.c [] e 0 run) := by
  obtain ⟨e, he, hp⟩ := model_property_holds h3 hsub hw hmd hord hok hspec h hx
  refine ⟨e, he, fun V M hM ι hι b hi hs => ?_⟩
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwm
  exact hp V M hM ι hι b ((written_init key).1 hi) fun i => (written_step key).1 (hs i)

universe u in
/-- `model_property_holds_model` of the module as written: where `ref
model` reports a property holds, and `flatOk?` holds of what each atom
of it and of the fairness reads and of each expression of the model, no
behavior of the specification read in the module as written (`modSem`,
`writtenAtom`) has the fairness and not the property, in every model of
TLAPS's axioms where the constants are as ref has them. -/
theorem written_property_holds_model {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties)
    (hwm : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true ∧
          writtenAtomOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O a = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b 0) →
      (∀ i, writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b i) (b (i + 1))) →
      ¬ (md.fairness.foldl .and f).Sat (fun a s t pos =>
        M.holds (writtenAtom M ι (M.writtenScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ ops) (substLets mods m₀ fm) mods m₀ a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, hxe, hf, hn⟩ := model_property_holds_model h3 hsub hw hmd hord hok hspec h hx
  refine ⟨e, f, hxe, hf, fun ha V M hM ι hι b hi hs hsat => ?_⟩
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwm
  refine hn (ha.imp fun _ h => ⟨h.1, h.2.1⟩) V M hM ι hι b ((written_init key).1 hi)
    (fun i => (written_step key).1 (hs i)) ((Ltl.sat_congr _ (ha.imp fun a h k pos => ?_)).1 hsat)
  rw [writtenAtom_eq (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) h.2.2]

universe u in
/-- `model_property_violated_model` of the module as written: where `ref
model` reports a property violated, of a model with no constraints, and
`flatOk?` holds of what each atom of it and of the fairness reads and of
each expression of the model, a lasso of states is a behavior of the
specification read in the module as written (`modSem`, `writtenAtom`)
with the fairness and not the property, in every model of TLAPS's axioms
where the constants are as ref has them. -/
theorem written_property_violated_model {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties)
    (hwm : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∃ e f, (x, e) ∈ md.properties ∧ toLtl md.c [] false e = .ok f ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length),
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true ∧
          writtenAtomOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O a = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b 0) ∧
      (∀ i, writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl .and f).Sat (fun a s t pos =>
        M.holds (writtenAtom M ι (M.writtenScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ ops) (substLets mods m₀ fm) mods m₀ a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, hxe, hf, trace, j, hj, hn⟩ := model_property_violated_model h3 hsub hw hmd hcon hacon hord hok hspec h hx
  refine ⟨e, f, hxe, hf, trace, j, hj, fun ha V M hM ι hι => ?_⟩
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwm
  obtain ⟨h1, h2, hsat⟩ := hn (ha.imp fun _ h => ⟨h.1, h.2.1⟩) V M hM ι hι
  exact ⟨(written_init key).2 h1, fun i => (written_step key).2 (h2 i),
    (Ltl.sat_congr _ (ha.imp fun a h k pos => by rw [writtenAtom_eq (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) h.2.2])).2 hsat⟩

universe u in
/-- `model_assume_holds` of the module as written: where ref evaluates an
assumption of the fragment, and `flatOk?` holds of it, it means in the
module as written (`modSem`) what ref says it is, in every model of
TLAPS's axioms where the constants are as ref has them. -/
theorem written_assume_holds {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {a : Expr} (ha : core? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs a = true)
    {n : _root_.Nat} {b : Bool} (ev : ((tie Oracle.exec w n).ev .empty [] a >>= asBool) = .ok b)
    (hwa : writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O a = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a (M.moment ι [] [])) ↔ b = true) := by
  intro V M hM ι hι
  rw [written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) (es := [a]) (by simpa using hwa) a (.head _)]
  exact model_assume_holds h3 hsub hw hord hok ha ev V M hM ι hι

universe u in
/-- `model_trace_behaves` of the module as written, where `flatOk?` holds of
each expression of the model. -/
theorem written_trace_behaves {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none)
    (hwr : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ s0, trace.head? = some s0 ∧ (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init s0 ∧
        ∀ i (hi : i + 1 < trace.length), (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step trace[i] trace[i + 1] := by
  intro V M hM ι hι
  rw [written_sys (written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr)]
  exact model_trace_behaves h3 hsub hw hmd hord hok hspec htr h V M hM ι hι

universe u in
/-- `model_trace_wrong` of the module as written, where `flatOk?` holds of
each expression of the model. -/
theorem written_trace_wrong {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {k : _root_.Nat} (h : md.firstWrong trace = .ok (some k))
    (hwr : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      trace = [] ∨ ∃ s0 rest, trace = s0 :: rest ∧ (k = 1 → ¬ (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init s0) ∧
        ((h2 : 2 ≤ k) → (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init s0 ∧ ∃ hk : k ≤ trace.length,
          (∀ i (hi : i + 2 < k), (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step trace[i] trace[i + 1]) ∧
          ¬ (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step trace[k - 2] trace[k - 1]) := by
  intro V M hM ι hι
  rw [written_sys (written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr)]
  exact model_trace_wrong h3 hsub hw hmd hord hok hspec htr h V M hM ι hι

universe u in
/-- `model_trace_invariant` of the module as written, where `flatOk?` holds
of the invariant. -/
theorem written_trace_invariant {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {e : Expr}
    (hinv : invOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true)
    {r : Option _root_.Nat} (h : md.firstViolation trace e = .ok r)
    (hwe : [e].all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ i (hi : i < trace.length), (∀ k, r = some k → i + 1 ≤ k) →
        (M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops e (M.moment ι trace[i] trace[i])) ↔ r ≠ some (i + 1)) := by
  intro V M hM ι hι
  rw [written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwe e (.head _)]
  exact model_trace_invariant h3 hsub hw hmd hord hok hspec htr hinv h V M hM ι hι

universe u in
/-- `model_trace_lasso` of the module as written, where `flatOk?` holds of
each expression of the model. -/
theorem written_trace_lasso {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) {j : _root_.Nat} (hj : j < trace.length) {b : Bool}
    (hl : md.step (trace[trace.length - 1]'(by omega)) trace[j] = .ok b)
    (hwr : (modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init (lasso trace j hj 0) ∧
      ((∀ i, (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step (lasso trace j hj i) (lasso trace j hj (i + 1))) ↔ b = true) := by
  intro V M hM ι hι
  rw [written_sys (written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr)]
  exact model_trace_lasso h3 hsub hw hmd hord hok hspec htr h hj hl V M hM ι hι

universe u in
/-- `model_trace_sat` of the module as written, where `flatOk?` holds of
what each atom of the formula reads. -/
theorem written_trace_sat {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {trace : List State} (htr : ∀ s ∈ trace, (s.plain m.vars && s.canonical && s.apart) = true)
    {j : _root_.Nat} (hj : j < trace.length) {f : Formula}
    (hf : f.All fun a => valsOk? Rs a.2 = true ∧ propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true)
    {b : Bool} (h : holdsOnLasso md.atom trace j hj f 0 = .ok b)
    (hwf : f.All fun a => writtenAtomOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O a = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (f.Sat (fun a s t pos => M.holds (writtenAtom M ι (M.writtenScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ ops) (substLets mods m₀ fm) mods m₀ a.2 a.1 (M.moment ι s t)) ↔ pos = true)
        (lasso trace j hj) ↔ b = true) := by
  intro V M hM ι hι
  exact (Ltl.sat_congr f (hwf.imp fun a h k pos => by rw [writtenAtom_eq (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) h])).trans
    (model_trace_sat h3 hsub hw hmd hord hok hspec htr hj hf h V M hM ι hι)

universe u in
/-- `model_validate_follows` of the module as written, where `flatOk?` holds
of the next-state action and each expression of the model. -/
theorem written_validate_follows {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {c : _root_.Nat} (h : md.followed trace = .ok c)
    (hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ k < c, ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ p : _root_.Nat → State, (∀ i ≤ k, StateOk M ι m.vars (p i)) ∧
        (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init (p 0) ∧
        (∀ i < k, (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step (p i) (p (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a (M.moment ι (p i) (p (i + 1))))) ∧
        ∀ i ≤ k, ∃ e, trace[i]? = some e ∧
          ∀ q ∈ e, ∃ u, (p i).lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2 := by
  intro k hk V M hM ι hι
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e ∈ modelExprs md, _ := fun e he => key e (List.mem_append_right _ he)
  have ha : ∀ a, md.next = some (a, []) → _ := fun a h => key a (List.mem_append_left _ (by simp [h]))
  rw [written_sys hm]
  refine (model_validate_follows h3 hsub hw hmd hord hok hspec hact hev h k hk V M hM ι hι).imp
    fun p ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun i hi => (h3 i hi).imp id fun ⟨a, hna, hh⟩ => ⟨a, hna, ?_⟩, h4⟩
  rw [ha a hna]; exact hh

universe u in
/-- `model_validate_none` of the module as written, where `flatOk?` holds
of the next-state action and each expression of the model. -/
theorem written_validate_none {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {c : _root_.Nat} (h : md.followed trace = .ok c)
    (hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ k < trace.length, ∀ x : _root_.Nat → _root_.String → V,
        writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (x 0) →
        (∀ i < k, writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (x i) (x (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a ⟨x i, x (i + 1), false⟩)) →
        (∀ i ≤ k, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) → k < c := by
  intro V M hM ι hι k hk x hx0 hxs hxt
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e ∈ modelExprs md, _ := fun e he => key e (List.mem_append_right _ he)
  have ha : ∀ a, md.next = some (a, []) → _ := fun a h => key a (List.mem_append_left _ (by simp [h]))
  refine model_validate_none h3 hsub hw hmd hord hok hspec hact hev h V M hM ι hι k hk x
    ((written_init hm).1 hx0) (fun i hi => ?_) hxt
  obtain ⟨h1, a, hna, hh⟩ := hxs i hi
  exact ⟨(written_step hm).1 h1, a, hna, by rw [← ha a hna]; exact hh⟩

universe u in
/-- `model_next_follows` of the module as written, where `flatOk?` holds of
the next-state action and each expression of the model. -/
theorem written_next_follows {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {ts : List State} (h : md.reachedNext trace = .ok ts)
    (hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ t ∈ ts, ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∃ p : _root_.Nat → State, p trace.length = t ∧ (∀ i ≤ trace.length, StateOk M ι m.vars (p i)) ∧
        (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).init (p 0) ∧
        (∀ i < trace.length, (writtenSys M ι (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) md).step (p i) (p (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a (M.moment ι (p i) (p (i + 1))))) ∧
        ∀ i < trace.length, ∀ e, trace[i]? = some e →
          ∀ q ∈ e, ∃ u, (p i).lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2 := by
  intro t ht V M hM ι hι
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e ∈ modelExprs md, _ := fun e he => key e (List.mem_append_right _ he)
  have ha : ∀ a, md.next = some (a, []) → _ := fun a h => key a (List.mem_append_left _ (by simp [h]))
  rw [written_sys hm]
  refine (model_next_follows h3 hsub hw hmd hord hok hspec hact hev h t ht V M hM ι hι).imp
    fun p ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h1, h2, fun i hi => (h3 i hi).imp id fun ⟨a, hna, hh⟩ => ⟨a, hna, ?_⟩, h4⟩
  rw [ha a hna]; exact hh

universe u in
/-- `model_next_all` of the module as written, where `flatOk?` holds of
the next-state action and each expression of the model. -/
theorem written_next_all {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs w fuel)
      ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length).map (·.1)) Ns O (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hio : ops = [] ∨ m₀.instances = [])
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    (hact : actOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs md = true)
    {trace : List Event} (hev : eventsOk? m.vars trace = true) {ts : List State} (h : md.reachedNext trace = .ok ts)
    (hwr : (md.next.toList.map (·.1) ++ modelExprs md).all (writtenOkL? mods m₀ fm D'' ((constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs).map (·.1)) O) = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ x : _root_.Nat → _root_.String → V,
        writtenInit M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (x 0) →
        (∀ i < trace.length, writtenStep M (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops) m.vars md (x i) (x (i + 1)) ∧
          ∃ a, md.next = some (a, []) ∧ M.holds (M.writtenSem ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length ++ vs) mods m₀ fm ops a ⟨x i, x (i + 1), false⟩)) →
        (∀ i < trace.length, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) →
        ∃ t ∈ ts, x trace.length = fun y => ((t.lookup y).map (M.ofVal ι)).getD M.default := by
  intro V M hM ι hι x hx0 hxs hxt
  have key := written_sem (written_val h3 hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hio hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e ∈ modelExprs md, _ := fun e he => key e (List.mem_append_right _ he)
  have ha : ∀ a, md.next = some (a, []) → _ := fun a h => key a (List.mem_append_left _ (by simp [h]))
  refine model_next_all h3 hsub hw hmd hord hok hspec hact hev h V M hM ι hι x
    ((written_init hm).1 hx0) (fun i hi => ?_) hxt
  obtain ⟨h1, a, hna, hh⟩ := hxs i hi
  exact ⟨(written_step hm).1 h1, a, hna, by rw [← ha a hna]; exact hh⟩

end Manyanlib.Ref.Spec.Model
