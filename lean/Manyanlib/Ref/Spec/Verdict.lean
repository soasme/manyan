import Manyanlib.Ref.Spec.Module
import Manyanlib.Ref.Graph

/-!
# Verdicts

What ref finds of a module of the fragment holds in every model of
TLAPS's axioms where the constants and the states are as ref has them
(`Wf`): an expression TRUE or FALSE at a state is so in the model
(`fragment_holds`), and a run of ref's search is a run of the
specification (`run_sound`). The verdicts are in `Manyanlib/Ref/Spec/Complete.lean`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

/-- The specification of `md`, as `sem` means it in the module: its
initial predicate's conjuncts true or false as they say, each step one
every action of `md.box` allows. -/
def specSys (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (md : Ref.Model) : Sys State where
  init s := ∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ pos = true)
  step s t := ∀ e, (e, ([] : Env)) ∈ md.box → M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t))

section
variable {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String}

/-- A state of the module's variables, its values as ref has them. -/
def StateOk (M : Model U) (ι : _root_.String → U) (vars : List _root_.String) (s : State) : Prop :=
  ∀ p ∈ s, p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2

theorem stateOk_lookup {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {x v} (e : s.lookup x = some v) :
    Rep M ι v (((s.lookup x).map (M.ofVal ι)).getD M.default) := by
  have := hs _ (mem_of_lookup e)
  rw [e]; exact ⟨this.2.1, this.2.2, rfl⟩

/-- A state's values, each standing for what a model's `c` gives its variable: what a moment's current values must be, of a
step from the state, for ref's answers to be the moment's. -/
def CurRep (M : Model U) (ι : _root_.String → U) (c : _root_.String → U) (s : State) : Prop :=
  ∀ x v, s.lookup x = some v → Rep M ι v (c x)

theorem StateOk.curRep {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) :
    CurRep M ι (M.moment ι s s).cur s := fun _ _ e => stateOk_lookup hs e

theorem stateOk_none {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {x} (hx : x ∉ vars) :
    s.lookup x = none := by
  rcases e : s.lookup x with _ | v
  · rfl
  · exact absurd (hs _ (mem_of_lookup e)).1 hx

theorem stRep_step {ι : _root_.String → U} {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) :
    StRep M ι (.mk s (some t) false) (M.moment ι s t) :=
  ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e),
    fun _ t' et _ _ e => by cases et; exact stateOk_lookup ht e⟩

theorem stRep_state {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) :
    StRep M ι (.mk s none false) (M.moment ι s s) :=
  ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e),
    fun _ t' (et : none = some t') => absurd et (by simp)⟩

/-- An initial state, as ref evaluates the initial predicate, stands for
every moment that has it current, primed or not, whatever the next. -/
theorem stRep_init {ι : _root_.String → U} {s : State} (hs : StateOk M ι vars s) {m : Moment U}
    (hm : m.cur = (M.moment ι s s).cur) : StRep M ι (.mk [] (some s) true) m :=
  ⟨fun _ => rfl, fun _ _ e => by rw [hm]; exact stateOk_lookup hs (by simpa using e), fun h => by cases h⟩

/-- The values `ρ` binds. -/
def vals : Env → List (_root_.String × Val)
  | [] => []
  | (x, .val v) :: ρ => (x, v) :: vals ρ
  | _ :: ρ => vals ρ

/-- `ρ` binds only values, each to a name the fragment may bind and a
value ref has whole. -/
def ValsOk (R : List _root_.String) (ρ : Env) : Prop :=
  ∀ p ∈ ρ, p.1 ∉ reserved ∧ p.1 ∉ R ∧ ∃ v, p.2 = .val v ∧ Ground v ∧ Canon v

/-- Each value `ρ` binds the model has: no function in it maps an element
of the model twice. -/
def ValsWf (M : Model U) (ι : _root_.String → U) (ρ : Env) : Prop :=
  ∀ p ∈ ρ, ∀ v, p.2 = .val v → M.Wf ι v

/-- Each function in each value `ρ` binds has arguments `=` finds apart:
so every model has the values (`ValsOk.wf`). -/
def ValsApart (ρ : Env) : Prop :=
  ∀ p ∈ ρ, ∀ v, p.2 = .val v → v.apart = true

/-- `ρ` binds only values, whole, to names the fragment may bind, each one
the model has. -/
def ValsIn (M : Model U) (ι : _root_.String → U) (R : List _root_.String) (ρ : Env) : Prop :=
  ValsOk R ρ ∧ ValsWf M ι ρ

/-- Every model has the constants' values. -/
theorem ModOk.wf {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (h : M.Axioms) {ι : _root_.String → U}
    (hι : M.Fresh ι) : ∀ p ∈ Γ, M.Wf ι p.2 := fun p hp =>
  wf_of_apart h hι (mo.hΓ p hp).2.2 (mo.hΓa p hp)

theorem ValsOk.wf (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {R : List _root_.String} {ρ : Env}
    (hρ : ValsOk R ρ) (ha : ValsApart ρ) : ValsWf M ι ρ := fun p hp v e => by
  obtain ⟨-, -, v', e', g, -⟩ := hρ p hp
  rw [e] at e'; cases e'
  exact wf_of_apart h hι g (ha p hp v e)

/-- What `e` means in the module with `ρ`'s values bound, as `sem` means
it with none. -/
noncomputable def semIn (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  M.den (M.constScope ι (vals ρ) ++ M.scopeRec (κ ++ M.preludeScope) defs) e

theorem semIn_nil {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {e : Expr} : semIn M ι κ defs [] e = M.sem κ defs e := rfl

/-- What an atom of a temporal formula means: as `semIn`, but `ENABLED A`
where an instance `I == INSTANCE N WITH x <- e` marks `A`
(`Expr.markEnabled`) is Specifying Systems' `I!(ENABLED A)` (§17.8):
`ENABLED` of `A`'s twin `T` (`enabledMarks`), whose `x^` is `e` in the
current state, its `x^'` as any next state has it. -/
noncomputable def atomIn (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  match e with
  | .op "ENABLED" [y] => match enabledMarks y with
    | some (xs, t) => fun m => M.ofProp (∃ n, M.holds (semIn M ι κ defs ρ t
        { cur := fun x => match xs.lookup x with
            | some z => semIn M ι κ defs [] (.name z) m
            | none => m.cur x,
          nxt := n }))
    | none => semIn M ι κ defs ρ e
  | _ => semIn M ι κ defs ρ e

theorem atomIn_of_none {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ : Env} {e : Expr} (h : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) :
    atomIn M ι κ defs ρ e = semIn M ι κ defs ρ e := by
  unfold atomIn
  split
  · rename_i y; rw [h y rfl]
  · rfl

theorem envRep_vals {ι : _root_.String → U} {Δ : Env} {Δ' : Scope U}
    {w : World} {N : _root_.Nat} {O R : List _root_.String} (h0 : EnvRep M ι θ Δ w N O R [] Δ') :
    ∀ {ρ : Env}, ValsIn M ι R ρ → EnvRep M ι θ Δ w N O R ρ (M.constScope ι (vals ρ) ++ Δ')
  | [], _ => h0
  | (x, b) :: ρ, ⟨hv, hw⟩ => by
    obtain ⟨hx, hxR, v, rfl, g, -⟩ := hv _ (.head _)
    exact .val hx hxR ⟨g, hw _ (.head _) v rfl, rfl⟩
      (envRep_vals h0 ⟨fun p hp => hv p (.tail _ hp), fun p hp => hw p (.tail _ hp)⟩)

/-- What ref gives an expression of the fragment in the module, with
values bound, at a moment its state stands for, every model gives it. -/
theorem fragment_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    Rep M ι v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv hE (N := n) hs
    (envRep_vals (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) ce ev

/-- What ref gives a set expression of the fragment, with values bound,
at a moment, stands for the set every model gives it. -/
theorem fragment_set_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (cs : SetE θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    SetRep M ι w n v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_set_sound h hι (w := w) rfl mo.hv hE (N := n) hs
    (envRep_vals (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) cs ev

/-- Where ref finds an expression of the fragment TRUE or FALSE, with
values bound, at a moment, every model does. -/
theorem fragment_holds_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ ρ e >>= asBool) = .ok b) :
    M.holds (semIn M ι (M.constScope ι Γ) defs ρ e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep_in h hι mo hw hwd hwv hE hs hρ ce ev)

/-- What ref gives an expression of the fragment in the module, at a
moment its state stands for, every model gives it. -/
theorem fragment_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv hE (N := n) hs (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) (Nat.le_refl _) ce ev

/-- Where ref finds an expression of the fragment TRUE or FALSE at a
moment, every model does. -/
theorem fragment_holds (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ [] e >>= asBool) = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep h hι mo hw hwd hwv hE hs ce ev)

end

/-- A run ref's search finds: a state ref finds initial, then steps ref
finds, to `s`. -/
theorem reach_run {md : Ref.Model} {init outside : List State} (hi : md.initial = .ok (init, outside)) :
    ∀ {k s}, (searched md.successors init).Reach k s → ∃ is, md.initStates = .ok is ∧
      ∃ p : _root_.Nat → State, p 0 ∈ is ∧ (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ p k = s := by
  unfold Model.initial at hi
  obtain ⟨is, his, hp⟩ := bind_ok hi
  intro k s r
  refine ⟨is, his, ?_⟩
  induction r with
  | init hs => exact ⟨fun _ => _, (partitionM_sub hp).1 _ hs, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩
  | @step n s t _ hst ih =>
    obtain ⟨p, h0, hstep, hn⟩ := ih
    obtain ⟨ts, x, hsx, ht⟩ := hst
    unfold Model.successors at hsx
    obtain ⟨ss, hss, hpart⟩ := bind_ok hsx
    refine ⟨fun i => if i ≤ n then p i else t, by simpa using h0, fun i hi => ?_, show (if n + 1 ≤ n then p (n + 1) else t) = t from if_neg (by omega)⟩
    by_cases e : i + 1 ≤ n
    · simp only [Nat.le_of_succ_le e, e, ↓reduceIte]; exact hstep i (by omega)
    · have : i = n := by omega
      subst this
      simp only [Nat.le_refl, ↓reduceIte, e, hn]
      exact ⟨ss, hss, (partitionM_sub hpart).1 _ ht⟩

theorem ordered_mem {vars : List _root_.String} {t : State} (h : State.Ordered vars t) {q : _root_.String × Val}
    (hq : q ∈ t) : q.1 ∈ vars := by
  rw [h] at hq
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hq
  cases hl : t.lookup y <;> simp [hl] at e
  subst e; exact hy


end Manyanlib.Ref.Spec.Model
