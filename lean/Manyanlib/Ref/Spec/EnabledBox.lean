import Manyanlib.Ref.Spec.TemporalRun

/-!
# A specification with an action that is an atom, `ENABLED` too

`specOk?` has each action of the model's `[]` (`md.box`) of `Core`, which has no `ENABLED`: a
specification with a conjunct `[](ENABLED Next)` is not of it. `specOkA?` has an action an atom
(`AtomE`: `ENABLED` of a `Core` action, and `~`, `/\`, `\/`, `=>`, `<=>` of atoms), the first of
`md.box`, which ref's search enumerates the next states of, of `Core`; the theorems below say, of a
property, what `model_property_holds_tsem`, `model_property_holds_spec`,
`model_property_violated_tsem` and `model_property_violated_spec` say, of such a model: ref's
filtering by an atom at each step is the model's (`atom_holds`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
universe u

variable {U : Type _} {M : Model U} {θ : Kinds}

/-- Whether what `ref model` checks of the module is of the fragment, an action of `[]` an atom. -/
def specOkA? (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Bool :=
  md.univ.isNone &&
  md.init.all (initOk? θ O R) &&
  md.box.all (fun a => a.2.isEmpty && atomOk? θ O R a.1) &&
  (md.box.head?.all fun a => core? θ O R a.1) &&
  md.constraints.all (invOk? θ O R defs) && md.actionConstraints.all (invOk? θ O R defs)

theorem specOkA?_sound {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {md : Ref.Model} (h : specOkA? θ O R defs md = true) :
    md.univ = none ∧ (∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ O R e) ∧
    (∀ a ∈ md.box, a.2 = [] ∧ AtomE θ O R a.1) ∧ (∀ a rest, md.box = a :: rest → Core θ O R a.1) ∧
    (∀ e ∈ md.constraints, InvE θ O R defs e) ∧ (∀ e ∈ md.actionConstraints, InvE θ O R defs e) := by
  simp only [specOkA?, initOk?, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨hu, hi⟩, hb⟩, hh⟩, hk⟩, hak⟩ := h
  refine ⟨hu, fun f hf => ?_, fun a ha => ⟨(hb a ha).1, atomOk?_sound (hb a ha).2⟩, fun a rest hbx => ?_,
    fun e h => invOk?_sound (hk e h), fun e h => invOk?_sound (hak e h)⟩
  · have := hi f hf
    split at this
    · rename_i e ρ pos
      simp only [Bool.and_eq_true, List.isEmpty_iff] at this
      obtain ⟨rfl, hc⟩ := this
      exact ⟨e, pos, rfl, core?_sound hc⟩
    · cases this
  · rw [hbx] at hh
    simp only [List.head?_cons, Option.all_some] at hh
    exact core?_sound hh

/-- An atom of the initial predicate or an action is no `ENABLED` of an action an instance marks:
`atomIn` reads it as `sem` does. -/
def marksFree (e : Expr) : Bool :=
  match e with
  | .op "ENABLED" [y] => (enabledMarks y).isNone
  | _ => true

/-- The model's initial atoms and actions have no `ENABLED` of an action an instance marks at their
top, so an atom of a formula reads them as the model's states do. -/
def initPlainA? (md : Ref.Model) : Bool :=
  md.init.all (fun f => match f with
    | .atom (e, _) _ => marksFree e
    | _ => true) && md.box.all fun a => marksFree a.1

/-- `fragmentOf?`, where an action of `[]` may be an atom (`specOkA?`). -/
def fragmentOfA? (m : Module) (cfg : Config) (w : World) (md : Ref.Model) :
    Option (List _root_.String × List _root_.String × List _root_.String) :=
  (moduleOf? m cfg w).filter fun (order, S, Rs) =>
    let defs := reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order
    specOkA? (kindsOf defs) (opsOf defs S) Rs defs md

/-- What `fragmentOfA?` finds meets the premises the `model_..A` theorems share. -/
theorem fragmentOfA?_sound {m : Module} {cfg : Config} {w : World} {md : Ref.Model} {order S Rs : List _root_.String}
    (h : fragmentOfA? m cfg w md = some (order, S, Rs)) :
    cfg.rows = [] ∧
    cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true ∧
    (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true ∧
    modOk? (kindsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true ∧
    specOkA? (kindsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true := by
  unfold fragmentOfA? at h
  obtain ⟨h, hp⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨(moduleOf?_sound h).1, (moduleOf?_sound h).2.1, (moduleOf?_sound h).2.2.1, (moduleOf?_sound h).2.2.2, hp⟩

/-- A model's states of a behavior of the specification, of a module and
specification of the fragment, its constraints too, are ref's: an initial
one is a state ref finds initial, and a step from a state ref reaches is
a step of ref's search, each to a state of ref's values. -/
theorem reachedA {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ (opsOf defs S) Rs a.1)
    (hhd : ∀ a rest, md.box = a :: rest → Core θ (opsOf defs S) Rs a.1)
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars)
    {init outside : List State} (hin : md.initial = .ok (init, outside))
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    (hkM : ∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t)))
    (hakM : ∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t))) :
    (∀ m, modelInit M ι Γ defs vars md m → ∃ u ∈ init, StateOk M ι vars u ∧
      m = fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default) ∧
    (∀ s ts out, md.successors s = .ok (ts, out) → StateOk M ι vars s →
      ∀ m', modelStep M ι Γ defs vars md (fun x => ((s.lookup x).map (M.ofVal ι)).getD M.default) m' →
      ∃ u ∈ ts, StateOk M ι vars u ∧ m' = fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default) := by
  subst hwv
  have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
    .nil ((mo.defsRep hΓw).congr fun x => (hwd x).symm)
  -- a state the model's constraints allow, ref's allow
  have inM : ∀ {s0 : Option State} {t : State} {b}, StateOk M ι w.vars t →
      (∀ e ∈ md.constraints, M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t))) →
      (∀ s1, s0 = some s1 → StateOk M ι w.vars s1 ∧
        ∀ e ∈ md.actionConstraints, M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s1 t))) →
      md.inModel s0 t = .ok b → b = true := by
    intro s0 t b ht hK hA h
    unfold Model.inModel at h
    obtain ⟨b1, h1, h⟩ := bind_ok h
    have e1 : b1 = true := by
      cases b1
      · obtain ⟨e, he, hf⟩ := by simpa using allM_ok h1
        exact absurd (hK e he) (hkM e he t ht hf)
      · rfl
    subst e1
    cases s0 with
    | none => have : Except.ok (ε := Err) true = .ok b := h; cases this; rfl
    | some s1 =>
      obtain ⟨hs1, hA⟩ := hA s1 rfl
      obtain ⟨b2, h2, h⟩ := bind_ok h
      have e2 : b2 = true := by
        cases b2
        · obtain ⟨e, he, hf⟩ := by simpa using allM_ok h2
          exact absurd (hA e he) (hakM e he s1 t hs1 ht hf)
        · rfl
      subst e2
      have : Except.ok (ε := Err) true = .ok b := h; cases this; rfl
  refine ⟨fun m hb0 => ?_, fun s ts out hsucc hok m' hst => ?_⟩
  obtain ⟨hm, hI, hK⟩ := hb0
  unfold Model.initial at hin
  obtain ⟨is, his, hpart⟩ := bind_ok hin
  unfold Model.initStates at his
  obtain ⟨cs, hcs, hf⟩ := bind_ok his
  have hg := candidates_gen hu hcs
  rw [hc] at hg
  obtain ⟨hA2, cA, hhA⟩ : md.initAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.initAtom.1 ∧
      M.holds (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) md.initAtom.1 (mom M ι none m)) := by
    unfold Model.initAtom
    split
    next a hfd =>
      have hmem := List.mem_of_find?_eq_some hfd
      obtain ⟨e', pos, he', ce'⟩ := hi _ hmem
      cases he'
      exact ⟨rfl, ce', (hI e' true hmem).2 rfl⟩
    next => exact ⟨rfl, .bool true, (holds_of_rep (ι := ι) (rep_bool true)).2 rfl⟩
  rw [hA2] at hg
  obtain ⟨u, hu', hok, hbu⟩ :=
    genStates_M hM hι rfl mo.hv (s := none) (fun _ e => by cases e) hm (Nat.le_refl _)
      (.nil ((mo.defsRep hΓw).congr fun x => (hwd x).symm)) cA hhA hg
  obtain ⟨bb, hbb⟩ := filterM_total hf u hu'
  have hbt : bb = true := by
    have ha := allM_ok hbb
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨f, hfm, hff⟩ := ha
      obtain ⟨e', pos, rfl, ce'⟩ := hi f hfm
      simp only [Ltl.holdsInit, hc] at hff
      obtain ⟨b', eb, hpos⟩ := bind_ok hff
      have h1 := fragment_holds hM hι mo hΓw hwd rfl (stRep_init hok rfl) ce' eb
      have h2 : M.holds (M.sem (M.constScope ι Γ) defs e' (M.moment ι u u)) ↔ pos = true := by
        have := hI e' pos hfm; rw [hbu] at this; exact this
      have hbp : b' = pos := Bool.eq_iff_iff.2 (h1.symm.trans h2)
      subst hbp
      simp [pure, Except.pure] at hpos
    · rfl
  subst hbt
  have hui := (filterM_ok hf u).2 ⟨hu', hbb⟩
  obtain ⟨bi, hbi⟩ := partitionM_total hpart u hui
  have hbi' := inM hok (fun e he => by have := hK e he; rw [hbu] at this; exact this) (fun _ e => by cases e) hbi
  subst hbi'
  exact ⟨u, partitionM_true hpart u hui hbi, hok, hbu⟩
  obtain ⟨hm, hB, hK, hA⟩ := hst
  have hsucc0 := hsucc
  unfold Model.successors at hsucc
  obtain ⟨ss, hss, hpart⟩ := bind_ok hsucc
  unfold Model.steps at hss
  obtain ⟨cs, hcs, hf⟩ := bind_ok hss
  have hg := candidates_gen hu hcs
  rw [hc] at hg
  obtain ⟨hA2, cA, hhA⟩ : md.stepAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.stepAtom.1 ∧
      M.holds (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) md.stepAtom.1
        (mom M ι (some s) m')) := by
    unfold Model.stepAtom
    cases hbx : md.box with
    | nil => exact ⟨rfl, .bool true, (holds_of_rep (ι := ι) (rep_bool true)).2 rfl⟩
    | cons a rest =>
      have hmem : a ∈ md.box := hbx ▸ .head _
      have ha2 := (hb a hmem).1
      have ca := hhd a rest hbx
      refine ⟨ha2, ca, ?_⟩
      obtain ⟨a1, a2⟩ := a
      simp only at ha2
      subst ha2
      exact hB a1 hmem
  rw [hA2] at hg
  obtain ⟨u, hu', hok', hbu⟩ :=
    genStates_M hM hι rfl mo.hv (s := some s) (fun _ e => by cases e; exact hok) hm (Nat.le_refl _)
      (.nil ((mo.defsRep hΓw).congr fun x => (hwd x).symm)) cA hhA hg
  obtain ⟨bb, hbb⟩ := filterM_total hf u hu'
  have hbt : bb = true := by
    have hbb' := hbb
    unfold Model.step at hbb'
    have ha := allM_ok hbb'
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨⟨e', ρa⟩, ham, haf⟩ := ha
      obtain ⟨ha2, ca⟩ := hb _ ham
      simp only at ha2
      subst ha2
      have h1 := atom_holds mo hc hwd rfl hst hen hd₀ hv₀ hM hι hΓw hok hok' (a := (e', [])) ⟨⟨nofun, nofun⟩, ca⟩ (v := false) haf
      have h2 := hB e' ham
      rw [hbu] at h2
      exact absurd (h1.1 h2) (by simp)
    · rfl
  subst hbt
  have hui := (filterM_ok hf u).2 ⟨hu', hbb⟩
  obtain ⟨bi, hbi⟩ := partitionM_total hpart u hui
  have hin2 : u ∈ ts := partitionM_true hpart u hui (by
    obtain ⟨bm, hbm, -⟩ := bind_ok hbi
    have := inM hok' (fun e he => by have := hK e he; rw [hbu] at this; exact this)
      (fun s1 e => by cases e; exact ⟨hok, fun e he => by have := hA e he; rw [hbu] at this; exact this⟩) hbm
    subst this
    simp [hbm, pure, Except.pure, bind, Except.bind])
  exact ⟨u, hin2, hok', hbu⟩

/-- Each behavior of the specification in a model, its every step one the
specification allows, of a module and specification of the fragment, its
constraints too, is a run of ref's search, of ref's values: from a state
ref finds initial, step by step. -/
theorem behavior_runA {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ (opsOf defs S) Rs a.1)
    (hhd : ∀ a rest, md.box = a :: rest → Core θ (opsOf defs S) Rs a.1)
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars)
    {init outside : List State} (hin : md.initial = .ok (init, outside))
    (hall : ∀ s, (searched md.successors init).Reachable s → ∃ r, md.successors s = .ok r)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    (hkM : ∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t)))
    (hakM : ∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t)))
    {b : _root_.Nat → _root_.String → V} (hb0 : modelInit M ι Γ defs vars md (b 0))
    (hbs : ∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) :
    ∃ r : _root_.Nat → State, r 0 ∈ init ∧ (∀ k, (searched md.successors init).step (r k) (r (k + 1))) ∧
      ∀ k, StateOk M ι vars (r k) ∧ b k = fun x => ((r k).lookup x).map (M.ofVal ι) |>.getD M.default := by
  obtain ⟨hI0, hS⟩ := reachedA mo hc hwd hwv hu hi hb hhd hst hen hd₀ hv₀ hin hM hι hΓw hkM hakM
  let P (k : _root_.Nat) (s : State) : Prop := (searched md.successors init).Reachable s ∧ StateOk M ι vars s ∧
    b k = fun x => ((s.lookup x).map (M.ofVal ι)).getD M.default
  have h0 : ∃ s, s ∈ init ∧ P 0 s := by
    obtain ⟨u, hu', hok, hbu⟩ := hI0 _ hb0
    exact ⟨u, hu', ⟨0, .init hu'⟩, hok, hbu⟩
  have hn : ∀ k (s : {s // P k s}), ∃ u : {u // P (k + 1) u}, (searched md.successors init).step s.1 u.1 := by
    rintro k ⟨s, hrs, hok, hbk⟩
    have hst := hbs k
    rw [hbk] at hst
    obtain ⟨⟨ts, out⟩, hsucc⟩ := hall s hrs
    obtain ⟨u, hu', hok', hbu⟩ := hS s ts out hsucc hok _ hst
    have hsu : (searched md.successors init).step s u := ⟨ts, out, hsucc, hu'⟩
    obtain ⟨j, hj⟩ := hrs
    exact ⟨⟨u, ⟨j + 1, .step hj hsu⟩, hok', hbu⟩, hsu⟩
  let r' : (k : _root_.Nat) → {s // P k s} := fun k => Nat.rec ⟨h0.choose, h0.choose_spec.2⟩
    (fun k ih => (hn k ih).choose) k
  refine ⟨fun k => (r' k).1, h0.choose_spec.1, fun k => (hn k (r' k)).choose_spec, fun k => ⟨(r' k).2.2.1, (r' k).2.2.2⟩⟩

/-- Where `ref model` reports a property holds, of a module and
specification of the fragment, its constraints too, and no universe, and
the formula `f` it searched for, the fairness and the property's
negation as `toLtl` writes them, has atoms of `PropAtom`:
no behavior of the specification in every model satisfies `f`, its atoms meaning what `atomIn` has them
mean in the model. -/
theorem property_holds_modelA {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ (opsOf defs S) Rs a.1)
    (hhd : ∀ a rest, md.box = a :: rest → Core θ (opsOf defs S) Rs a.1)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, outside, e, hex, -, -⟩ := Model.check_property h hx
  obtain ⟨init, hin, hall⟩ := Model.explore_reachable hex
  obtain ⟨levels', e, init', outside', f, hex', hxe, hin', hf, hn⟩ := Model.check_holds h hx
  rw [hex] at hex'
  cases hex'
  rw [hin] at hin'
  cases hin'
  suffices main : ∀ Z : Calm, (∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true) →
      toLtl md.c [] false e 0 Z = .ok f →
      ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) by
    obtain ⟨Z, hf, hZ⟩ : ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
        ∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true := by
      rcases Model.negated_ok hf with hf | hf
      · exact ⟨Calm.never, hf, fun ρ arms other hz => by simp [Calm.never, pure, Except.pure] at hz⟩
      · exact ⟨_, hf, fun _ _ _ hz => hz⟩
    obtain ⟨Z', hf', hh⟩ := main Z hZ hf
    exact ⟨e, f, Z', hxe, hf', hh⟩
  intro Z hZ hf
  refine ⟨Z, hf, fun hfc V M hM ι hι hΓw b hb0 hbs => ?_⟩
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hd₀ hv₀ hk hak hM hι hΓw
  obtain ⟨run, h0, hs, hok⟩ := behavior_runA mo hc hwd hwv hu hi hb hhd hst hen hd₀ hv₀ hin
    (fun s hs => by obtain ⟨k, vv, -, rfl, hsucc⟩ := hall s hs; exact ⟨_, hsucc⟩) hM hι hΓw hkM hakM hb0 hbs
  -- what ref finds of an atom at a step of the run, the model finds
  have hcong : ∀ a : Expr × Env, ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1 →
      (∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) →
      ∀ j pos, evalAtoms md.atom a (run j) (run (j + 1)) pos ↔ AtomSat M ι (M.constScope ι Γ) defs a (b j) (b (j + 1)) pos := by
    intro a ⟨ha2, hap, ca⟩ hva j pos
    obtain ⟨v, ev⟩ := hva j
    show md.atom a (run j) (run (j + 1)) = .ok pos ↔
      (M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true)
    have hm : M.moment ι (run j) (run (j + 1)) = ⟨b j, b (j + 1), false⟩ := by
      rw [(hok j).2, (hok (j + 1)).2]; rfl
    rw [ev, ← hm, propAtom_holds mo hc hwd hwv hst hen hd₀ hv₀ hM hι hΓw (hok j).1 (hok (j + 1)).1 ⟨⟨ha2, ha2.wf hM hι hap⟩, ca⟩ ev]
    cases v <;> cases pos <;> simp
  obtain ⟨hv, hns⟩ := hn run h0 hs
  refine ⟨fun ρ arms other hz hP k => ?_, fun hsat => hns ((Ltl.sat_congr _ ?_).2 hsat)⟩
  · obtain ⟨init2, hi2, hn2⟩ := Graph.settledAt_sound hex (hZ _ _ _ hz)
    obtain rfl : init2 = init := (Prod.mk.inj (Except.ok.inj (hi2.symm.trans hin))).1
    obtain ⟨hall2, hsat2⟩ := hn2 run h0 hs
    refine (Ltl.sat_congr _ (r := fun i => run (k + i)) (b := fun i => b (k + i)) ?_).1 (hsat2 k)
    refine (Ltl.All.and hall2 ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)).imp
      fun a ⟨hva, hp⟩ j pos => hcong a hp hva (k + j) pos
  · refine (Ltl.All.and hv hfc).imp fun a ⟨hva, hp⟩ j pos => hcong a hp hva j pos

/-- `property_violated_model`, and each initial atom holds, as ref finds
it, of the lasso's first two states too, not its first alone: ref
evaluates it with the first state, reading no next one. -/
theorem property_violated_model_initA {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ (opsOf defs S) Rs a.1)
    (hhd : ∀ a rest, md.box = a :: rest → Core θ (opsOf defs S) Rs a.1)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧
      (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e ⟨b 0, b 1, false⟩) ↔ pos = true)) ∧
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, init, e, hex, hxe, hbox | ⟨trace, j, hpl, hv⟩⟩ := Model.check_violated h hx
  · exfalso
    have hin : ∀ s t, md.inModel s t = .ok true := by
      intro s t; unfold Model.inModel; rw [hcon, hacon]; cases s <;> rfl
    obtain ⟨⟨is, -, hout⟩, hvis⟩ := Model.outside_exact hex
    have none : ∀ q, q ∉ md.found levels init := by
      intro ⟨p, t, d⟩ hq
      unfold Model.found at hq
      simp only [hcon, hacon, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.append_nil] at hq
      rcases outsideOf_mem hq with ⟨-, -, ht⟩ | ⟨k, v, hv, -, ht, -⟩
      · have := ((hout t).1 ht).2; rw [hin] at this; cases this
      · obtain ⟨_, _, _, _, _, hiff⟩ := hvis k v hv
        have := ((hiff t).1 ht).2.2; rw [hin] at this; cases this
    obtain ⟨-, -, -, -, -, -, -, -, -, q, hm, -⟩ := boxViolates_true hbox
    exact none q hm
  obtain ⟨hj, f, hf, h0, hsteps, -, hsat⟩ := Model.validate_sound hv
  refine ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw => ?_⟩
  have ok : ∀ i, StateOk M ι vars (lasso trace j hj i) := by
    intro i q hq
    have hp := List.all_eq_true.1 hpl _ (List.getElem_mem _ : lasso trace j hj i ∈ trace)
    simp only [State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := hp
    have g := hg q hq
    have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
    have gq := ground_of_canon _ cn g
    refine ⟨?_, gq, wf_of_apart hM hι gq (ha q hq)⟩
    rw [← hwv, ← tie_w (O := Oracle.exec) (w := w) (n := n), ← hc, ← hk]
    exact List.mem_map_of_mem hq
  have hm : ∀ i, M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)) =
      ⟨fun x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default,
       fun x => (((lasso trace j hj (i + 1)).lookup x).map (M.ofVal ι)).getD M.default, false⟩ := fun _ => rfl
  have hinit : ∀ {μ : Moment V}, μ.cur = (M.moment ι (lasso trace j hj 0) (lasso trace j hj 0)).cur →
      ∀ e' pos, Ltl.atom (e', ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e' μ) ↔ pos = true) := by
    intro μ hμ e' pos hat
    have h1 := allM_true h0 _ hat
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨bb, eb, hpos⟩ := bind_ok h1
    obtain ⟨e₀, pos₀, hf₀, ce⟩ := hi _ hat
    cases hf₀
    have hbp : bb = pos := by simpa [pure, Except.pure] using hpos
    subst hbp
    exact fragment_holds hM hι mo hΓw hwd hwv (stRep_init (ok 0) hμ) ce eb
  refine ⟨⟨fun x hx => by simp only; rw [stateOk_none (ok 0) hx]; rfl, hinit rfl,
      fun e he => (by rw [hcon] at he; cases he)⟩, hinit rfl,
    fun i => ⟨fun x hx => by simp only; rw [stateOk_none (ok (i + 1)) hx]; rfl, fun e' hbe => ?_,
      fun e he => (by rw [hcon] at he; cases he), fun e he => (by rw [hacon] at he; cases he)⟩, ?_, ?_⟩
  · have h1 := allM_true (hsteps i) _ hbe
    obtain ⟨-, hba⟩ := hb _ hbe
    exact (atom_holds mo hc hwd hwv hst hen hd₀ hv₀ hM hι hΓw (ok i) (ok (i + 1)) (a := (e', [])) ⟨⟨nofun, nofun⟩, hba⟩ (v := true) h1).2 rfl
  · intro ρ arms other hz hP k
    unfold Model.settledOn at hz
    have hI : ∀ a : Expr × Env, True → ∀ s ∈ trace, ∀ t ∈ trace, ∀ v, md.atom a s t = .ok v → ∀ pos,
        (evalAtoms md.atom a s t pos ↔ v = pos) := fun a _ s _ t _ v hv pos => by simp [evalAtoms, hv]
    have hsat := (holdsOnLasso_sat hj (I := evalAtoms md.atom) (P := fun _ => True) hI (.always (settledF md.c ρ other true arms))
      (Ltl.all_true _) (by omega) hz).2 rfl k
    simp only [Nat.zero_add] at hsat
    exact Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default) _
      ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)
      (fun a ha i pos hp => propAtom_holds mo hc hwd hwv hst hen hd₀ hv₀ hM hι hΓw (ok (k + i)) (ok (k + i + 1))
        ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp) hsat
  · refine Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default)
      _ hfc (fun a ha i pos hp => ?_) hsat
    show M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)))) ↔ _
    exact propAtom_holds mo hc hwd hwv hst hen hd₀ hv₀ hM hι hΓw (ok i) (ok (i + 1))
      ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp

/-- Where `ref model` reports a property violated, of a module and
specification of the fragment with no constraints and no universe, it
has a lasso of states that, in every model, draws a behavior of the specification, its first state
initial and each step one its actions allow, satisfying the formula `f`
ref searched for, the fairness and the property's negation as `toLtl`
writes them, where the atoms of `f` are of `PropAtom`, meaning what
`atomIn` has them mean in the model. -/
theorem property_violated_modelA {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ (opsOf defs S) Rs a.1)
    (hhd : ∀ a rest, md.box = a :: rest → Core θ (opsOf defs S) Rs a.1)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_model_initA mo hc hwd hwv hcon hacon hst hen hd₀ hv₀ hi hb hhd h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw =>
    let k := hn hfc V M hM ι hι hΓw; ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩

/-- `model_property_holds_model`, and the guards of each `CASE` the formula was written with
leave no value open at any moment of the behavior (`CalmIn`). Where `ref model` reports a property holds, of such a configuration
and the checkers find the module, what `ref model`
checks of it, and the atoms of the formula it searched for (the
fairness and the property's negation, as `toLtl` writes them) of
`PropAtom`: no behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them, satisfies that formula, its atoms meaning what
`atomIn` has them mean in the model. -/
theorem model_property_holds_calmA {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hhd, hk, hak⟩ := specOkA?_sound hspec
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := property_holds_modelA (modOk?_sound hok) hc hwd hv hu hk hak hst hen
    hd''.symm hv''.symm hi hb hhd h hx
  exact ⟨e, f, Z, hxe, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it, and the atoms of the formula it searched
for (the fairness and the property's negation, as `toLtl` writes them)
of `PropAtom`: it has a lasso of states that, in every model of TLAPS's
axioms where the constants are as ref has them, draws a behavior of the
specification satisfying that formula, its atoms meaning what `atomIn` has them mean
in the model. -/
theorem model_property_violated_modelA {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      CalmIn M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md.c
        (AtomOkP θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hhd, hk, hak⟩ := specOkA?_sound hspec
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_modelA (modOk?_sound hok) hc hwd hv hcon hacon hst hen
    hd''.symm hv''.symm hi hb hhd h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

/-- Where `ref model` reports a property holds, of such a configuration,
and the checkers find the module, what `ref model` checks of it and the
atoms of the formula it searched for of `PropAtom`, and `tsemOk?` covers
the property: each behavior of the specification in a model of TLAPS's
axioms, where the constants are as ref has them and the fairness holds
(its atoms meaning what `atomIn` has them mean), satisfies the property
as `tsem` reads it. -/
theorem model_property_holds_tsemA {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      (∀ g ∈ md.fairness, g.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_calmA h3 hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  refine ⟨e, f, Z, hxe, hf, fun ha hb V M hM ι hι b hb0 hbs hfair => Classical.byContradiction fun ht =>
    (hn ha V M hM ι hι b hb0 hbs).2 ((foldl_and_sat _ _).2 ⟨?_, hfair⟩)⟩
  have hcalm := (hn ha V M hM ι hι b hb0 hbs).1
  rw [hc] at hf hb hcalm
  exact (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hf hb b hcalm).2 (by simpa using ht)

/-- Where `ref model` reports a property holds, of a configuration with a
`SPECIFICATION` and as `model_property_holds_tsem` asks, and `tsemOk?`
covers the specification too: each behavior of the specification in a
model of TLAPS's axioms, where the constants are as ref has them and the
specification holds as `tsem` reads it, satisfies the property as `tsem`
reads it. -/
theorem model_property_holds_specA {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) true (.name s) = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) (.name s) b →
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, Z, hxe, hf, hn⟩ := model_property_holds_tsemA h3 hsub hw hmd hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨-, F, hF, hmem⟩ := mkModel_fairness hmd hs
  refine ⟨e, f, Z, hxe, hf, fun ha hb hS V M hM ι hι b hb0 hbs hsb => hn ha hb V M hM ι hι b hb0 hbs fun g hg => ?_⟩
  rw [hc] at hF hS
  have hFs := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hF hS b (CalmIn.never _ _ _ _ _ _ _)).2 (by simpa using hsb)
  exact conjuncts_sat F hFs g (hmem g hg)

/-- Where `ref model` reports a property violated, of such a
configuration with no constraints, and the checkers find the module,
what `ref model` checks of it and the atoms of the formula it searched
for of `PropAtom`, and `tsemOk?` covers the property: it has a lasso of
states that, in every model of TLAPS's axioms where the constants are as
ref has them, draws a behavior of the specification where the fairness
holds (its atoms meaning what `atomIn` has them mean) and the property,
as `tsem` reads it, does not. -/
theorem model_property_violated_tsemA {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      (∀ g ∈ md.fairness, g.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) ∧
      ¬ M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ :=
    model_property_violated_modelA h3 hsub hw hmd hcon hacon hord hok hspec h hx
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  refine ⟨e, f, hxe, trace, j, hj, hf, fun ha hb V M hM ι hι => ?_⟩
  obtain ⟨h0, hs, hcalm, hsat⟩ := hn ha V M hM ι hι
  rw [foldl_and_sat] at hsat
  refine ⟨h0, hs, hsat.2, fun ht => ?_⟩
  rw [hc] at hf hb hcalm
  have := (toLtl_tsem hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv hf hb _ hcalm).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at this
  exact this ht

/-- `model_property_violated_tsem` of a `SPECIFICATION` `tsemOk?` covers
too, its initial atoms and actions not `ENABLED` at their top
(`initPlain?`): the lasso draws a behavior of the specification as
`tsem` reads it, of which the property, as `tsem` reads it, does not
hold. -/
theorem model_property_violated_specA {θ : Kinds} {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOkA? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x} (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hx : (x, .ok false) ∈ r.properties) {s : _root_.String} (hs : cfg.spec = some s) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false e = true →
      tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) true (.name s) = true → initPlainA? md = true →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) (.name s) b ∧
      ¬ M.tsem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e b) := by
  obtain ⟨w', n, hc, hv, -, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hb, hhd, -, -⟩ := specOkA?_sound hspec
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_model_initA (modOk?_sound hok) hc hwd hv hcon hacon
    hst hen hd''.symm hv''.symm hi hb hhd h hx
  obtain ⟨F, hF, hinit, hbox, hfair⟩ := mkModel_spec hmd hs
  refine ⟨e, f, hxe, trace, j, hj, hf, fun ha he hS hpl V M hM ι hι => ?_⟩
  obtain ⟨h0, h0', hsteps, hcalm, hsat⟩ := hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)
  rw [foldl_and_sat] at hsat
  rw [hc] at hf he hF hS hcalm
  have bridge := fun {pos e f Z} (h : toLtl (tie Oracle.exec w' n) [] pos e 0 Z = .ok f) hb b hZ =>
    toLtl_tsem (pos := pos) (e := e) hM hι (modOk?_sound hok) ((modOk?_sound hok).wf hM hι) hwd hv h hb b hZ
  simp only [initPlainA?, Bool.and_eq_true, List.all_eq_true] at hpl
  -- an atom of the initial predicate or an action reads as `sem` does
  have plain : ∀ {e' : Expr}, marksFree e' = true → ∀ μ,
      atomIn M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) [] e' μ = M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e' μ := fun h' μ => by
    rw [atomIn_of_none fun y hy => by subst hy; simpa [marksFree] using h', semIn_nil]
  have hprop := (bridge hf he _ hcalm).1 hsat.1
  simp only [Bool.false_eq_true, iff_false] at hprop
  refine ⟨h0, hsteps, ((bridge hF hS _ (CalmIn.never _ _ _ _ _ _ _)).1 (sat_of_conjuncts F fun g hg => ?_)).mpr rfl, hprop⟩
  cases hip : Ltl.initPart g with
  | some a =>
    have hm : a ∈ md.init := by rw [hinit]; exact List.mem_filterMap.2 ⟨g, hg, hip⟩
    obtain ⟨e', pos, rfl, -⟩ := hi a hm
    have hpe := hpl.1 _ hm
    simp only at hpe
    have h1 := h0' e' pos hm
    rw [← plain hpe] at h1
    cases g with
    | atom a' p' =>
      simp only [Ltl.initPart, Option.some.injEq] at hip
      cases hip
      exact h1
    | ff =>
      simp only [Ltl.initPart, Option.some.injEq, Ltl.atom.injEq, Prod.mk.injEq] at hip
      obtain ⟨⟨rfl, -⟩, rfl⟩ := hip
      have := h1.2 rfl
      rw [plain hpe] at this
      simp [Model.sem, Model.den] at this
      exact absurd this M.falseE
    | _ => simp [Ltl.initPart] at hip
  | none =>
    cases hbp : Ltl.boxPart g with
    | some a =>
      have hm : a ∈ md.box := by rw [hbox]; exact List.mem_filterMap.2 ⟨g, hg, hbp⟩
      obtain ⟨ha2, -⟩ := hb a hm
      obtain ⟨e', ρ'⟩ := a
      simp only at ha2; subst ha2
      cases g with
      | always g' =>
        cases g' with
        | atom a' p' =>
          cases p' <;> simp only [Ltl.boxPart, Option.some.injEq, reduceCtorEq] at hbp
          subst hbp
          intro i
          have := (hsteps i).2.1 e' hm
          rw [← plain (hpl.2 _ hm)] at this
          simpa [Ltl.Sat, AtomSat] using this
        | _ => simp [Ltl.boxPart] at hbp
      | _ => simp [Ltl.boxPart] at hbp
    | none =>
      exact hsat.2 g (by rw [hfair]; exact List.mem_filter.2 ⟨hg, by simp [hip, hbp]⟩)

end Manyanlib.Ref.Spec.Model
