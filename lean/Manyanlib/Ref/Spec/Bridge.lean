import Manyanlib.Ref.Spec.TemporalRun
import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Written
import Manyanlib.Ref.Spec.InitState

/-!
# The model `mkModel` builds is the behaviors of the `SPECIFICATION`

`mkModel` splits a `SPECIFICATION` into `md.init`, `md.box` and `md.fairness` (`mkModel_spec`). The
theorems of `Decide.lean` are about the behaviors of those parts: `modelInit` and `modelStep`.
`spec_behavior_model` says a behavior of the specification, as `tsem` reads it, is one, where the states
are of the module's variables and the configuration's constraints hold; the theorems below restate
each verdict of the specification's behaviors.
-/
namespace Manyanlib.Ref.Spec
open Manyanlib.Ref
universe u

namespace Model

/-- The definitions the checkers read of a module and a configuration, in the order `order`. -/
abbrev readDefsOf (m : Module) (cfg : Config) (order : List _root_.String) :=
  reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order

/-- The constants the checkers read of a world. -/
abbrev readConstsOf (m : Module) (cfg : Config) (w : World) :=
  constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length

/-- The model's initial atoms mean of a step what they mean of its first state, as any state predicate
does (`initState_of_ok`). -/
def InitState {U : Type u} (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Prop :=
  ∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init → ∀ m n : _root_.String → U,
    M.sem (M.constScope ι Γ) defs e ⟨m, n, false⟩ = M.sem (M.constScope ι Γ) defs e ⟨m, m, false⟩

theorem initState_of_ok {U : Type u} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {md : Ref.Model}
    (h : initStateOk? defs md = true) : InitState M ι Γ defs md := by
  simp only [initStateOk?, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hl, hi⟩ := h
  intro e pos hat m n
  have hκ : AllState (M.constScope ι Γ) := fun x v hv => by
    obtain ⟨p, -, e⟩ := List.mem_map.1 (lookup_mem hv)
    cases e; exact statePred_const _
  have := statePred_of_scope (M := M) hκ (D := defs) (e := e) (by simpa using hi _ hat)
  unfold Model.sem
  rw [scopeRec_flat fun pre q post e => ⟨fun y hy hu => (laterOk?_sound hl pre q post e).1 y hy hu.1, (laterOk?_sound hl pre q post e).2⟩]
  exact this ⟨m, n, false⟩ ⟨m, m, false⟩ rfl

/-- A behavior of the module's variables, in which the configuration's constraints hold: the states of
`modelInit` and `modelStep`. -/
def InConfig {U : Type u} (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (vars : List _root_.String) (md : Ref.Model)
    (b : _root_.Nat → _root_.String → U) : Prop :=
  (∀ i, ∀ x ∉ vars, b i x = M.default) ∧
  (∀ i, ∀ e ∈ md.constraints, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b i, b i, false⟩)) ∧
  (∀ i, ∀ e ∈ md.actionConstraints, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b i, b (i + 1), false⟩))

/-- Each conjunct of the parts `mkModel` splits a `SPECIFICATION` into holds of a behavior of it, as `tsem`
reads it: its atoms as `atomIn` reads them. -/
theorem spec_parts_sat {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    {s : _root_.String}
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    {V : Type u} (M : Model V) (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    {b : _root_.Nat → _root_.String → V}
    (hb : M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b)
    {parts} (hparts : specParts md.c s = .ok parts) :
    ∀ g t, (g, t) ∈ parts → g.Sat (AtomSat M ι (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order)) b := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨ps, hps, hpok⟩ := specParts_ok hparts
  obtain ⟨ps', hps', hmem⟩ := specParts_mem hparts
  obtain rfl : ps' = ps := Except.ok.inj (hps'.symm.trans hps)
  obtain ⟨F, hF, -⟩ := tlcParts_conv.{0} [] (.name s) 0 hps fun p hp => (hpok p hp).imp fun _ h => h.1
  have hF' := hF
  have hS' := hS
  rw [hc] at hF' hS'
  have hFs := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv (mkModel_enabledOk hmd hc hM hι (modOk?_sound hok).depth (by rw [hv]; exact (modOk?_sound hok).hv)) hF' hS' b (CalmIn.never _ _ _ _ _ _ _)).2 (by simpa using hb)
  intro g t hg
  obtain ⟨p, hp, G, hG, hgG⟩ := hmem _ hg
  exact conjuncts_sat G (tlcParts_sat [] (.name s) 0 hps hF hFs p hp G hG) g hgG

/-- A behavior of a `SPECIFICATION`, as `tsem` reads it, whose states are of the module's variables, and
in which the configuration's constraints hold, has the model's initial state and steps. -/
theorem spec_behavior_model {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true)
    {V : Type u} (M : Model V) (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    {b : _root_.Nat → _root_.String → V}
    (hb : M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b)
    (hcn : InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b) :
    modelInit M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md (b 0) ∧
      ∀ i, modelStep M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md (b i) (b (i + 1)) := by
  have hst := initState_of_ok (M := M) (ι := ι) (Γ := readConstsOf m cfg w) hini
  obtain ⟨parts, hparts, hinit, hbox, -⟩ := mkModel_spec hmd hs
  have part := spec_parts_sat hsub hw hmd hord hok hS M hM hι hb hparts
  simp only [initPlain?, Bool.and_eq_true, List.all_eq_true] at hpl
  -- an atom of the initial predicate or an action reads as `sem` does
  have plain : ∀ {e' : Expr}, marksFree e' = true → ∀ μ,
      atomIn M ι (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) [] e' μ = M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e' μ := fun h' μ => by
    rw [atomIn_of_none fun y hy => by subst hy; simpa [marksFree] using h', semIn_nil]
  obtain ⟨hvars, hcon, hacon⟩ := hcn
  refine ⟨⟨hvars 0, fun e pos hat => ?_, hcon 0⟩, fun i => ⟨hvars (i + 1), fun e hbe => ?_, hcon (i + 1), hacon i⟩⟩
  · have hat' := hat
    rw [hinit] at hat'
    obtain ⟨⟨g, t⟩, hgt, hg⟩ := List.mem_filterMap.1 hat'
    have hsat := part g t hgt
    have hpe := hpl.1 _ hat
    simp only at hpe
    cases g with
    | atom a p' =>
      simp [Ltl.initPart] at hg
      obtain ⟨ha, hp⟩ := hg
      rw [ha, hp] at hsat
      have h1 : M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e ⟨b 0, b 1, false⟩) ↔ pos = true := by
        rw [← plain hpe]; exact hsat
      rw [hst e _ hat] at h1
      exact h1
    | ff => exact hsat.elim
    | _ => simp [Ltl.initPart] at hg
  · have hbe' := hbe
    rw [hbox] at hbe'
    obtain ⟨g, hg, hgb⟩ := List.mem_filterMap.1 hbe'
    obtain ⟨⟨g0, t⟩, hgt, rfl⟩ := List.mem_map.1 hg
    have hsat := part g0 t hgt
    have hpe := hpl.2 _ hbe
    simp only at hpe
    cases g0 with
    | always g' =>
      cases g' with
      | atom a' p' =>
        cases p' <;> simp only [Ltl.boxPart, Option.some.injEq, reduceCtorEq] at hgb
        subst hgb
        have := hsat i
        simp only [Ltl.Sat, AtomSat, plain hpe, Nat.add_zero] at this
        simpa using this
      | _ => simp [Ltl.boxPart] at hgb
    | _ => simp [Ltl.boxPart] at hgb

/-- Where `ref model` reports an invariant of a configuration with a `SPECIFICATION` not violated, and the
checkers find the module, what `ref model` checks of it and the specification (`tsemOk?`), the invariant holds
at every state of every behavior of the specification, as `tsem` reads it, in the model's constraints, in every
model of TLAPS's axioms where the constants are as ref has them and the initial atoms are of the first state. -/
theorem model_invariant_holds_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      ∀ k, M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e ⟨b k, b k, false⟩) :=
  fun V M hM ι hι b hb hcn =>
    let hm := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
    model_invariant_holds hsub hw hmd hord hok hspec h hxe hinv hx V M hM ι hι b hm.1 fun i => .inr (hm.2 i)

/-- Where `ref model` checks deadlock of a configuration with a `SPECIFICATION` and reports none, the
next-state action allows a step from each state of each behavior of the specification, as `tsem` reads it, in
the model's constraints (`model_invariant_holds_spec`'s premises). -/
theorem model_deadlock_free_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    (hnext : nextOk? θ (opsOf (readDefsOf m cfg order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) a.1 ⟨b k, m', false⟩) :=
  fun V M hM ι hι b hb hcn =>
    let hm := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
    model_deadlock_free hsub hw hmd hord hok hspec hnext hdl h hd hna V M hM ι hι b hm.1 fun i => .inr (hm.2 i)

/-- Where `ref model` reports a property of a configuration with a `SPECIFICATION` holds, and the checkers
find the module, what `ref model` checks of it and the atoms of the formula it searched for: no behavior of the
specification, as `tsem` reads it, in the model's constraints, satisfies the formula `toLtl` writes of the
property's negation (`model_invariant_holds_spec`'s premises). -/
theorem model_property_holds_model_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (readDefsOf m cfg order) S) Rs m.vars (readDefsOf m cfg order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      CalmIn M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md.c
        (AtomOkP θ (opsOf (readDefsOf m cfg order) S) Rs m.vars (readDefsOf m cfg order)) Z b ∧
      ¬ f.Sat (AtomSat M ι (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order)) b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_model hsub hw hmd hord hok hspec h hx
  refine ⟨e, f, Z, hxe, hf, fun ha V M hM ι hι b hb hcn => ?_⟩
  obtain ⟨h0, hstep⟩ := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
  obtain ⟨hcalm, hnot⟩ := hn ha V M hM ι hι b h0 hstep
  obtain ⟨parts, hparts, -, -, hfair⟩ := mkModel_spec hmd hs
  refine ⟨hcalm, fun hfs => hnot ((foldl_and_sat _ _).2 ⟨hfs, fun g hg => ?_⟩)⟩
  obtain ⟨⟨g', t⟩, hg', rfl⟩ := List.mem_map.1 (hfair ▸ hg)
  exact spec_parts_sat hsub hw hmd hord hok hS M hM hι hb hparts g' t (List.mem_filter.1 hg').1

/-- `model_property_holds_model_spec` where `tsemOk?` covers the property too: each behavior of the
specification, as `tsem` reads it, in the model's constraints, satisfies the property, as `tsem` reads it. -/
theorem model_property_holds_tsem_spec {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (readDefsOf m cfg order) S) Rs m.vars (readDefsOf m cfg order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_tsem hsub hw hmd hord hok hspec h hx
  refine ⟨e, f, Z, hxe, hf, fun ha he V M hM ι hι b hb hcn => ?_⟩
  obtain ⟨h0, hstep⟩ := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
  obtain ⟨parts, hparts, -, -, hfair⟩ := mkModel_spec hmd hs
  refine hn ha he V M hM ι hι b h0 hstep fun g hg => ?_
  obtain ⟨⟨g', t⟩, hg', rfl⟩ := List.mem_map.1 (hfair ▸ hg)
  exact spec_parts_sat hsub hw hmd hord hok hS M hM hι hb hparts g' t (List.mem_filter.1 hg').1

/-- `b` satisfies the conjuncts of a `SPECIFICATION` that `mkModel` reads as the initial predicate and the
actions every step satisfies, and not those it reads as fairness: a behavior of the specification's safety
part. -/
def SpecSafety {U : Type u} (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) (s : _root_.String)
    (b : _root_.Nat → _root_.String → U) : Prop :=
  ∀ parts, specParts md.c s = .ok parts → ∀ g t, (g, t) ∈ parts →
    ((if t && g matches .ff then none else Ltl.initPart g).isSome ∨ (Ltl.boxPart g).isSome) →
    g.Sat (AtomSat M ι (M.constScope ι Γ) defs) b

/-- A run of the model, whose last state repeated satisfies its actions, is the start of a behavior of the
specification's safety part: the run, then its last state forever. -/
theorem run_safety {θ : Kinds} {m : Module} {cfg : Config}
    {w : World} {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {s : _root_.String} (hs : cfg.spec = some s) (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true)
    {V : Type u} (M : Model V) (ι : _root_.String → V)
    {k : _root_.Nat} {p : _root_.Nat → State}
    (h0 : (specSys M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md).init (p 0))
    (hstep : ∀ i < k, (specSys M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md).step (p i) (p (i + 1)))
    (hstut : ∀ e, (e, ([] : Env)) ∈ md.box →
      M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e (M.moment ι (p k) (p k)))) :
    ∃ b : _root_.Nat → _root_.String → V,
      (∀ i ≤ k, b i = fun x => (((p i).lookup x).map (M.ofVal ι)).getD M.default) ∧
      SpecSafety M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md s b := by
  refine ⟨fun i x => (((p (min i k)).lookup x).map (M.ofVal ι)).getD M.default,
    fun i hi => by simp [Nat.min_eq_left hi], fun parts hparts g t hgt hsh => ?_⟩
  have hst := initState_of_ok (M := M) (ι := ι) (Γ := readConstsOf m cfg w) hini
  obtain ⟨parts', hparts', hinit, hbox, -⟩ := mkModel_spec hmd hs
  obtain rfl : parts' = parts := Except.ok.inj (hparts'.symm.trans hparts)
  obtain ⟨-, hi, hbA, -, -, -⟩ := specOk?_sound hspec
  simp only [initPlain?, Bool.and_eq_true, List.all_eq_true] at hpl
  have plain : ∀ {e' : Expr}, marksFree e' = true → ∀ μ,
      atomIn M ι (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) [] e' μ = M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e' μ := fun h' μ => by
    rw [atomIn_of_none fun y hy => by subst hy; simpa [marksFree] using h', semIn_nil]
  rcases hsh with hsh | hsh
  · obtain ⟨a, hga⟩ := Option.isSome_iff_exists.1 hsh
    have hat : a ∈ md.init := by rw [hinit]; exact List.mem_filterMap.2 ⟨_, hgt, hga⟩
    obtain ⟨e, pos, rfl, -⟩ := hi a hat
    have hpe := hpl.1 _ hat
    simp only at hpe
    have h1 := h0 e pos hat
    cases g with
    | atom a' p' =>
      simp [Ltl.initPart] at hga
      obtain ⟨ha, hp⟩ := hga
      rw [ha, hp]
      simp only [Ltl.Sat, AtomSat, plain hpe, Nat.zero_le, Nat.min_eq_left]
      rw [hst e pos hat]
      exact h1
    | ff =>
      simp [Ltl.initPart] at hga
      obtain ⟨-, ha, hp⟩ := hga
      subst ha hp
      have := h1.2 rfl
      simp [Model.sem, Model.den] at this
      exact absurd this M.falseE
    | _ => simp [Ltl.initPart] at hga
  · obtain ⟨a, hga⟩ := Option.isSome_iff_exists.1 hsh
    have hbx : a ∈ md.box := by
      rw [hbox]; exact List.mem_filterMap.2 ⟨g, List.mem_map.2 ⟨_, hgt, rfl⟩, hga⟩
    obtain ⟨ha2, -⟩ := hbA a hbx
    obtain ⟨e, ρ⟩ := a
    simp only at ha2; subst ha2
    have hpe := hpl.2 _ hbx
    simp only at hpe
    cases g with
    | always g' =>
      cases g' with
      | atom a' p' =>
        cases p' <;> simp only [Ltl.boxPart, Option.some.injEq, reduceCtorEq] at hga
        subst hga
        intro i
        simp only [Ltl.Sat, AtomSat, plain hpe, Nat.add_zero]
        rcases Nat.lt_or_ge i k with hik | hik
        · have := hstep i hik e hbx
          simpa [Model.moment, Nat.min_eq_left (Nat.le_of_lt hik), Nat.min_eq_left hik] using this
        · have := hstut e hbx
          simpa [Model.moment, Nat.min_eq_right hik, Nat.min_eq_right (Nat.le_succ_of_le hik)] using this
      | _ => simp [Ltl.boxPart] at hga
    | _ => simp [Ltl.boxPart] at hga

/-- Where `ref model` reports an invariant of a configuration with a `SPECIFICATION` violated, the run ends
at a state the invariant is false of, and the run, its last state then repeated forever, is a behavior of the
specification's safety part (`SpecSafety`), where the last state repeated satisfies the actions and the
initial atoms are of the first state. -/
theorem model_invariant_violated_prefix {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {x d} (h : md.ReportsInvariant x d)
    (hinv : ∀ e, (x, e) ∈ md.invariants → invOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) e = true)
    {s : _root_.String} (hs : cfg.spec = some s) (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ e', (e', ([] : Env)) ∈ md.box →
        M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e' (M.moment ι (p k) (p k)))) →
      ∃ b : _root_.Nat → _root_.String → V,
        (∀ i ≤ k, b i = fun x => (((p i).lookup x).map (M.ofVal ι)).getD M.default) ∧
        SpecSafety M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md s b ∧
        ¬ M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e ⟨b k, b k, false⟩) := by
  obtain ⟨e, he, k, p, hp⟩ := model_invariant_violated hsub hw hmd hord hok hspec h hinv
  refine ⟨e, he, k, p, fun V M hM ι hι hstut => ?_⟩
  obtain ⟨h0, hstep, hn⟩ := hp V M hM ι hι
  obtain ⟨b, hb, hsafe⟩ := run_safety hmd hspec hs hpl hini M ι h0 hstep hstut
  refine ⟨b, hb, hsafe, ?_⟩
  have hbk := hb k (Nat.le_refl k)
  rwa [show (⟨b k, b k, false⟩ : Moment V) = M.moment ι (p k) (p k) by rw [hbk]; rfl]

/-- Where `ref model` reports a deadlock of a configuration with a `SPECIFICATION`, the run ends at a state the
next-state action allows no step from, and it is the start of a behavior of the specification's safety part
(`model_invariant_violated_prefix`'s premises). -/
theorem model_deadlock_reached_prefix {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    (hnext : nextOk? θ (opsOf (readDefsOf m cfg order) S) Rs md = true) {d} (h : md.ReportsDeadlock d)
    {s : _root_.String} (hs : cfg.spec = some s) (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ e', (e', ([] : Env)) ∈ md.box →
        M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) e' (M.moment ι (p k) (p k)))) →
      ∃ b : _root_.Nat → _root_.String → V,
        (∀ i ≤ k, b i = fun x => (((p i).lookup x).map (M.ofVal ι)).getD M.default) ∧
        SpecSafety M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md s b ∧
        ∀ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) →
          ¬ M.holds (M.sem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) a.1 ⟨b k, m', false⟩) := by
  obtain ⟨a, ha, k, p, hp⟩ := model_deadlock_reached hsub hw hmd hord hok hspec hnext h
  refine ⟨a, ha, k, p, fun V M hM ι hι hstut => ?_⟩
  obtain ⟨h0, hstep, hn⟩ := hp V M hM ι hι
  obtain ⟨b, hb, hsafe⟩ := run_safety hmd hspec hs hpl hini M ι h0 hstep hstut
  refine ⟨b, hb, hsafe, fun m' hm' => ?_⟩
  have hbk := hb k (Nat.le_refl k)
  have := hn m' hm'
  rwa [show b k = (M.moment ι (p k) (p k)).cur by rw [hbk]; rfl]

/-- `model_invariant_holds_spec` of the module as written: each behavior of the specification, as `tsem` reads
it, keeps the invariant, read in the module as written (`written_invariant_holds`). -/
theorem written_invariant_holds_spec {θ : Kinds} {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm)
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (readDefsOf m cfg order) S) Rs w fuel)
      ((readConstsOf m cfg w).map (·.1)) Ns O (readDefsOf m cfg order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? (((readConstsOf m cfg w) ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' (((readConstsOf m cfg w) ++ vs).map (·.1)) [] O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants)
    (hwr : (e :: modelExprs md).all (writtenOkL? mods m₀ fm D'' (((readConstsOf m cfg w) ++ vs).map (·.1)) (ops.map (·.1)) O) = true)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      ∀ k, M.holds (M.writtenSem ι ((readConstsOf m cfg w) ++ vs) mods m₀ fm ops e ⟨b k, b k, false⟩) := by
  intro V M hM ι hι b hb hcn k
  have key := written_sem hM (written_val hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hob hlb (writtenConsts?_later hcs) hwr
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  obtain ⟨h0, hst⟩ := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
  rw [key e (.head _)]
  exact model_invariant_holds hsub hw hmd hord hok hspec h hxe hinv hx V M hM ι hι b h0 (fun i => .inr (hst i)) k

/-- `model_deadlock_free_spec` of the module as written (`written_deadlock_free`). -/
theorem written_deadlock_free_spec {θ : Kinds} {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm)
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (readDefsOf m cfg order) S) Rs w fuel)
      ((readConstsOf m cfg w).map (·.1)) Ns O (readDefsOf m cfg order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? (((readConstsOf m cfg w) ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' (((readConstsOf m cfg w) ++ vs).map (·.1)) [] O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    (hnext : nextOk? θ (opsOf (readDefsOf m cfg order) S) Rs md = true)
    (hdl : md.deadlock = true) {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a)
    (hwr : ∀ a, md.next = some a → (a.1 :: modelExprs md).all (writtenOkL? mods m₀ fm D''
      (((readConstsOf m cfg w) ++ vs).map (·.1)) (ops.map (·.1)) O) = true)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ m.vars, m' x = M.default) ∧
        M.holds (M.writtenSem ι ((readConstsOf m cfg w) ++ vs) mods m₀ fm ops a.1 ⟨b k, m', false⟩) := by
  intro V M hM ι hι b hb hcn k
  have key := written_sem hM (written_val hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hob hlb (writtenConsts?_later hcs) (hwr a hna)
  have hm : ∀ e' ∈ modelExprs md, _ := fun e' he' => key e' (.tail _ he')
  obtain ⟨h0, hst⟩ := spec_behavior_model hsub hw hmd hord hok hs hS hpl hini M hM hι hb hcn
  simp only [key a.1 (.head _)]
  exact model_deadlock_free hsub hw hmd hord hok hspec hnext hdl h hd hna V M hM ι hι b h0 (fun i => .inr (hst i)) k

/-- The atoms of `f` are all of `foldl .and f`'s. -/
theorem All_of_foldl_and {α} {P : α → Prop} : ∀ (l : List (Ltl α)) {f : Ltl α}, (l.foldl .and f).All P → f.All P
  | [], _, h => h
  | _ :: l, _, h => (All_of_foldl_and l h).1

/-- `model_property_holds_model_spec` of the module as written (`written_property_holds_model`). -/
theorem written_property_holds_model_spec {θ : Kinds} {mods : List Module} {m₀ fm m : Module} {cfg : Config}
    (hfl : flattenParts mods m₀ [] (mods.length + 1) = .ok fm)
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs : List (_root_.String × Val)}
    {D' : List (_root_.String × List _root_.String × Expr)}
    (hcs : writtenConsts? (worldVal? θ (opsOf (readDefsOf m cfg order) S) Rs w fuel)
      ((readConstsOf m cfg w).map (·.1)) Ns O (readDefsOf m cfg order) = some (vs, D'))
    {ops D'' : List (_root_.String × List _root_.String × Expr)}
    (hops : opSubsts? (((readConstsOf m cfg w) ++ vs).map (·.1)) cfg.allSubsts D' = some (ops, D''))
    (hob : ops.all (fun q => writtenOk? mods m₀ fm D'' (((readConstsOf m cfg w) ++ vs).map (·.1)) [] O q.2.2) = true)
    (hlb : letsOk? (O.map (·.1)) (substLets mods m₀ fm) = true)
    (hok : modOk? θ (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties)
    {s : _root_.String} (hs : cfg.spec = some s)
    (hS : tsemOk? md.c θ (opsOf (readDefsOf m cfg order) S) Rs (readDefsOf m cfg order) true (.name s) = true)
    (hpl : initPlain? md = true)
    (hini : initStateOk? (readDefsOf m cfg order) md = true) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (readDefsOf m cfg order) S) Rs m.vars (readDefsOf m cfg order) a.2 a.1 = true ∧
          writtenAtomOk? mods m₀ fm D'' (((readConstsOf m cfg w) ++ vs).map (·.1)) (ops.map (·.1)) O a = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      M.tsem (M.constScope ι (readConstsOf m cfg w)) (readDefsOf m cfg order) (.name s) b →
      InConfig M ι (readConstsOf m cfg w) (readDefsOf m cfg order) m.vars md b →
      CalmIn M ι (readConstsOf m cfg w) (readDefsOf m cfg order) md.c
        (AtomOkP θ (opsOf (readDefsOf m cfg order) S) Rs m.vars (readDefsOf m cfg order)) Z b ∧
      ¬ f.Sat (fun a s t pos =>
        M.holds (writtenAtom M ι (M.writtenScope ι ((readConstsOf m cfg w) ++ vs) mods m₀ ops) (substLets mods m₀ fm) mods m₀ a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_model_spec hsub hw hmd hord hok hspec h hx hs hS hpl hini
  refine ⟨e, f, Z, hxe, hf, fun ha V M hM ι hι b hb hcn => ?_⟩
  obtain ⟨hcalm, hno⟩ := hn (ha.imp fun _ h => ⟨h.1, h.2.1⟩) V M hM ι hι b hb hcn
  refine ⟨hcalm, fun hsat => hno ((Ltl.sat_congr _ ((All_of_foldl_and _ ha).imp fun a h k pos => ?_)).1 hsat)⟩
  rw [writtenAtom_eq hM (written_val hsub hw hord hok hM hι (writtenConsts?_later hcs)) hfl hcs hops hob hlb (writtenConsts?_later hcs) h.2.2]

end Model

end Manyanlib.Ref.Spec
