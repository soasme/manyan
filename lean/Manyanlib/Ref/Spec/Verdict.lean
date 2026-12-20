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
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    Rep M ι v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv (N := n) hs
    (envRep_vals (.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) ce ev

/-- What ref gives a set expression of the fragment, with values bound,
at a moment, stands for the set every model gives it. -/
theorem fragment_set_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (cs : SetE θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    SetRep M ι w n v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_set_sound h hι (w := w) rfl mo.hv (N := n) hs
    (envRep_vals (.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) cs ev

/-- Where ref finds an expression of the fragment TRUE or FALSE, with
values bound, at a moment, every model does. -/
theorem fragment_holds_in (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ ρ e >>= asBool) = .ok b) :
    M.holds (semIn M ι (M.constScope ι Γ) defs ρ e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep_in h hι mo hw hwd hwv hs hρ ce ev)

/-- What ref gives an expression of the fragment in the module, at a
moment its state stands for, every model gives it. -/
theorem fragment_rep (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv (N := n) hs (.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) (Nat.le_refl _) ce ev

/-- Where ref finds an expression of the fragment TRUE or FALSE at a
moment, every model does. -/
theorem fragment_holds (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2){w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ [] e >>= asBool) = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep h hι mo hw hwd hwv hs ce ev)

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

universe u in
/-- A run of states ref finds initial and steps, of a module, specification
and actions of the fragment, is a run of the specification in every
model where the constants and the run's states are as ref has them. -/
theorem run_sound {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1)
    {is} (his : md.initStates = .ok is) {k : _root_.Nat} {p : _root_.Nat → State} (h0 : p 0 ∈ is)
    (hs : ∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
      (∀ i ≤ k, StateOk M ι vars (p i)) ∧ (specSys M ι Γ defs md).init (p 0) ∧
      ∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1)) := by
  subst hwv
  have good : ∀ i ≤ k, State.Ordered w.vars (p i) ∧ (∀ q ∈ p i, q.2.ground) ∧ (∀ q ∈ p i, Canon q.2) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨a, b, c, -⟩ := (Model.initStates_iff mono_exec apart_exec hc hu his (p 0)).1 h0
      exact ⟨a, b, c⟩
    | succ i ih =>
      intro hik
      obtain ⟨ss, hss, hm⟩ := hs i (by omega)
      obtain ⟨a, b, c, -⟩ := (Model.steps_iff mono_exec apart_exec hc hu (ih (by omega)).2.1 hss _).1 hm
      exact ⟨a, b, c⟩
  intro V M hM ι hι hΓw hpw
  have ok : ∀ i ≤ k, StateOk M ι w.vars (p i) := fun i hik q hq =>
    ⟨ordered_mem (good i hik).1 hq, ground_of_canon _ ((good i hik).2.2 q hq) ((good i hik).2.1 q hq), hpw i hik q hq⟩
  refine ⟨ok, fun e' pos hat => ?_, fun i hik e' hbe => ?_⟩
  · obtain ⟨-, -, -, hall⟩ := (Model.initStates_iff mono_exec apart_exec hc hu his (p 0)).1 h0
    have h1 := allM_true hall _ hat
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨b, eb, hpos⟩ := bind_ok h1
    obtain ⟨e₀, pos₀, hf₀, ce⟩ := hi _ hat
    cases hf₀
    have hbp : b = pos := by simpa [pure, Except.pure] using hpos
    subst hbp
    exact fragment_holds hM hι mo hΓw hwd rfl (stRep_init (ok 0 (Nat.zero_le _)) rfl) ce eb
  · obtain ⟨ss, hss, hm⟩ := hs i hik
    obtain ⟨-, -, -, hst⟩ := (Model.steps_iff mono_exec apart_exec hc hu (good i (by omega)).2.1 hss _).1 hm
    have h1 := allM_true hst _ hbe
    simp only [Ref.holds, hc] at h1
    exact (fragment_holds hM hι mo hΓw hwd rfl (stRep_step (ok i (by omega)) (ok (i + 1) (by omega)))
      (hb _ hbe).2 h1).2 rfl


/-- A state `ref` checks, as it checks a counterexample's (`violatedIn`):
of the variables, each value whole and in canonical form, its functions'
arguments apart. Every model has such a state. -/
theorem stateOk_of_check (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {vars : List _root_.String}
    {s : State} (hp : (s.plain vars && s.canonical && s.apart) = true) : StateOk M ι vars s := by
  intro q hq
  simp only [State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := hp
  have g := hg q hq
  have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
  have gq := ground_of_canon _ cn g
  exact ⟨hk ▸ List.mem_map_of_mem hq, gq, wf_of_apart hM hι gq (ha q hq)⟩

/-- What `firstWrong` asks of state `k` of a trace `s0 :: rest`. -/
theorem firstWrong_bad {md : Ref.Model} {s0 : State} {rest : List State} {k : _root_.Nat} {b : Bool}
    (h : (fun k => if k == 1 then (! ·) <$> md.init.allM (·.holdsInit md.c s0)
      else match ((s0 :: rest).zip (s0 :: rest).tail).toArray[k - 2]? with
        | some (s, t) => (! ·) <$> md.step s t
        | none => pure false) k = .ok b) :
    (k = 1 → ∃ a, md.init.allM (·.holdsInit md.c s0) = .ok a ∧ b = !a) ∧
    ∀ i (hi : i + 1 < (s0 :: rest).length), k = i + 2 →
      ∃ a, md.step (s0 :: rest)[i] (s0 :: rest)[i + 1] = .ok a ∧ b = !a := by
  refine ⟨fun hk => ?_, fun i hi hk => ?_⟩
  · subst hk
    obtain ⟨a, ha, rfl⟩ := map_ok h
    exact ⟨a, ha, rfl⟩
  · subst hk
    have hz : ((s0 :: rest).zip (s0 :: rest).tail).toArray[i + 2 - 2]? =
        some ((s0 :: rest)[i], (s0 :: rest)[i + 1]) := by
      simp only [Nat.add_sub_cancel, List.getElem?_toArray, List.tail_cons]
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem _, by simpa using List.getElem?_eq_getElem (by simpa using hi)⟩
    simp only [show (i + 2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, hz] at h
    obtain ⟨a, ha, rfl⟩ := map_ok h
    exact ⟨a, ha, rfl⟩

section
variable {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
  (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
  (hwv : w.vars = vars)
  (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
  (hb : ∀ a ∈ md.box, a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1)
  {V : Type _} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
  (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
include mo hc hwd hwv hi hM hι hΓw

/-- Where ref finds each conjunct of the initial predicate as it is of
`s` (`holdsInit`), `s` is initial in every model, and where it finds one
not so, in none. -/
theorem init_iff {s : State} (hs : StateOk M ι vars s) {b : Bool}
    (h : md.init.allM (·.holdsInit md.c s) = .ok b) : (specSys M ι Γ defs md).init s ↔ b = true := by
  subst hwv
  have den : ∀ f ∈ md.init, ∀ b', f.holdsInit md.c s = .ok b' → ∃ e pos, f = .atom (e, []) pos ∧
      ((M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ pos = true) ↔ b' = true) := by
    intro f hf b' h1
    obtain ⟨e, pos, rfl, ce⟩ := hi f hf
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨b'', eb, hpos⟩ := bind_ok h1
    have hd := fragment_holds hM hι mo hΓw hwd rfl (stRep_init hs rfl) ce eb
    simp only [pure, Except.pure, Except.ok.injEq] at hpos
    subst hpos
    refine ⟨e, pos, rfl, ?_⟩
    rw [hd]; cases b'' <;> cases pos <;> simp
  have := allM_ok h
  cases b
  · obtain ⟨f, hf, hfb⟩ := this
    obtain ⟨e, pos, rfl, hd⟩ := den f hf false hfb
    simp only [Bool.false_eq_true, iff_false] at hd ⊢
    exact fun hinit => hd (hinit e pos hf)
  · simp only [iff_true]
    intro e pos hat
    obtain ⟨e', pos', he, hd⟩ := den _ hat true (this _ hat)
    cases he
    exact hd.2 rfl

include hb in
/-- Where ref finds each action under `[]` TRUE of a step (`Model.step`),
the specification allows the step in every model, and where it finds one
FALSE, in none. -/
theorem step_iff {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) {b : Bool}
    (h : md.step s t = .ok b) : (specSys M ι Γ defs md).step s t ↔ b = true := by
  subst hwv
  have den : ∀ a ∈ md.box, ∀ b', Ref.holds md.c s (some t) a.2 a.1 = .ok b' →
      (M.holds (M.sem (M.constScope ι Γ) defs a.1 (M.moment ι s t)) ↔ b' = true) := by
    intro a ha b' h1
    obtain ⟨h2, ca⟩ := hb a ha
    rw [h2] at h1
    simp only [Ref.holds, hc] at h1
    exact fragment_holds hM hι mo hΓw hwd rfl (stRep_step hs ht) ca h1
  unfold Model.step at h
  have := allM_ok h
  cases b
  · obtain ⟨a, ha, hab⟩ := this
    simp only [Bool.false_eq_true, iff_false]
    intro hstep
    have := (den a ha false hab).1 (hstep a.1 (by have := (hb a ha).1; rw [← this]; exact ha))
    cases this
  · simp only [iff_true]
    intro e he
    exact (den _ he true (this _ he)).2 rfl

include hb in
/-- Where `ref trace` says a trace is a behavior (`firstWrong`), its
first state is initial and each step one the specification allows, in
every model. The trace's states are as `ref` checks them. -/
theorem trace_behaves {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) :
    ∃ s0, trace.head? = some s0 ∧ (specSys M ι Γ defs md).init s0 ∧
      ∀ i (hi : i + 1 < trace.length), (specSys M ι Γ defs md).step trace[i] trace[i + 1] := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  unfold Model.firstWrong at h
  cases trace with
  | nil => simp [pure, Except.pure] at h
  | cons s0 rest =>
  simp only [List.head?_cons] at h
  have hn := firstAt_none h
  refine ⟨s0, rfl, ?_, fun i hl => ?_⟩
  · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hn 1 (Nat.le_refl _) (by simp))).1 rfl
    cases a <;> simp at hab
    exact (init_iff mo hc hwd hwv hi hM hι hΓw (ok s0 (.head _)) ha).2 rfl
  · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hn (i + 2) (by omega) (by simp at hl ⊢; omega))).2 i hl rfl
    cases a <;> simp at hab
    exact (step_iff mo hc hwd hwv hi hb hM hι hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) ha).2 rfl

include hb in
/-- Where `ref trace` says state `k` of a trace is the first that is
not of a behavior (`firstWrong`), in every model: the trace is empty, or
its first state is not initial (`k = 1`), or it is and each step before
state `k` is one the specification allows and the step to state `k` is
not. -/
theorem trace_wrong {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true) {k : _root_.Nat}
    (h : md.firstWrong trace = .ok (some k)) :
    trace = [] ∨ ∃ s0 rest, trace = s0 :: rest ∧ (k = 1 → ¬ (specSys M ι Γ defs md).init s0) ∧
      ((h2 : 2 ≤ k) → (specSys M ι Γ defs md).init s0 ∧ ∃ hk : k ≤ trace.length,
        (∀ i (hi : i + 2 < k), (specSys M ι Γ defs md).step trace[i] trace[i + 1]) ∧
        ¬ (specSys M ι Γ defs md).step trace[k - 2] trace[k - 1]) := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  unfold Model.firstWrong at h
  cases trace with
  | nil => exact .inl rfl
  | cons s0 rest =>
  right
  simp only [List.head?_cons] at h
  obtain ⟨h1, hkn, hk, hbefore⟩ := firstAt_some h
  have hstep : ∀ i (hl : i + 1 < (s0 :: rest).length) b, md.step (s0 :: rest)[i] (s0 :: rest)[i + 1] = .ok b →
      ((specSys M ι Γ defs md).step (s0 :: rest)[i] (s0 :: rest)[i + 1] ↔ b = true) := fun i hl b hsb =>
    step_iff mo hc hwd hwv hi hb hM hι hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) hsb
  have hinit : ∀ b, md.init.allM (·.holdsInit md.c s0) = .ok b → ((specSys M ι Γ defs md).init s0 ↔ b = true) :=
    fun b hb => init_iff mo hc hwd hwv hi hM hι hΓw (ok s0 (.head _)) hb
  refine ⟨s0, rest, rfl, fun hk1 => ?_, fun hk2 => ?_⟩
  · subst hk1
    obtain ⟨a, ha, hab⟩ := (firstWrong_bad hk).1 rfl
    cases a <;> simp at hab
    simp [hinit _ ha]
  · refine ⟨?_, hkn, fun i hi => ?_, ?_⟩
    · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hbefore 1 (Nat.le_refl _) (by omega))).1 rfl
      cases a <;> simp at hab
      exact (hinit _ ha).2 rfl
    · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hbefore (i + 2) (by omega) hi)).2 i (by omega) rfl
      cases a <;> simp at hab
      exact (hstep i (by omega) _ ha).2 rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨a, ha, hab⟩ := (firstWrong_bad hk).2 j (by omega) rfl
      cases a <;> simp at hab
      have h' := hstep j (by omega) _ ha
      intro hs
      have e1 : (s0 :: rest)[j + 2 - 2]'(by omega) = (s0 :: rest)[j]'(by omega) := by simp
      have e2 : (s0 :: rest)[j + 2 - 1]'(by omega) = (s0 :: rest)[j + 1]'(by omega) := by simp
      rw [e1, e2] at hs
      exact absurd (h'.1 hs) (by simp)


include hb in
/-- Where `ref trace` says a trace is a behavior (`firstWrong`) and
its last state steps back to state `j` (`md.step`, `loop`) or not (`not
a lasso`): in every model, the lasso it draws starts in an initial state,
and each of its steps is one the specification allows exactly where ref
says the step back is. The trace's states are as `ref` checks them. -/
theorem trace_lasso {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) {j : _root_.Nat} (hj : j < trace.length) {b : Bool}
    (hl : md.step (trace[trace.length - 1]'(by omega)) trace[j] = .ok b) :
    (specSys M ι Γ defs md).init (lasso trace j hj 0) ∧
      ((∀ i, (specSys M ι Γ defs md).step (lasso trace j hj i) (lasso trace j hj (i + 1))) ↔ b = true) := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  obtain ⟨s0, hs0, hinit, hsteps⟩ := trace_behaves mo hc hwd hwv hi hb hM hι hΓw hok h
  have get : ∀ a c (ha : a < trace.length) (hc : c < trace.length), a = c → trace[a] = trace[c] := by
    intro a c _ _ e; subst e; rfl
  have back := step_iff mo hc hwd hwv hi hb hM hι hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) hl
  refine ⟨?_, ⟨fun hall => ?_, fun hbt => fun i => ?_⟩⟩
  · have e0 : lasso trace j hj 0 = trace[0]'(by omega) := get _ _ _ _ (lassoAt_of_lt (by omega))
    have : trace[0]'(by omega) = s0 := by
      cases trace with
      | nil => simp at hj
      | cons a l => simpa using hs0
    rw [e0, this]; exact hinit
  · have e1 : lasso trace j hj (trace.length - 1) = trace[trace.length - 1]'(by omega) :=
      get _ _ _ _ (lassoAt_of_lt (by omega))
    have e2 : lasso trace j hj (trace.length - 1 + 1) = trace[j] := get _ _ _ _ (by
      unfold lassoAt
      rw [show trace.length - 1 + 1 = trace.length by omega]
      simp [show ¬ trace.length < j by omega])
    have := hall (trace.length - 1)
    rw [e1, e2] at this
    exact back.1 this
  · have hl' := lassoAt_lt hj i
    rcases lassoAt_succ hj i with e | ⟨e1, e2⟩
    · have hp : lassoAt trace.length j i + 1 < trace.length := by have := lassoAt_lt hj (i + 1); omega
      have := hsteps _ hp
      have e' : lasso trace j hj (i + 1) = trace[lassoAt trace.length j i + 1] := get _ _ _ _ e
      rw [e']; exact this
    · have a1 : lasso trace j hj i = trace[trace.length - 1]'(by omega) := get _ _ _ _ e1
      have a2 : lasso trace j hj (i + 1) = trace[j] := get _ _ _ _ e2
      rw [a1, a2]; exact back.2 hbt

end

end Manyanlib.Ref.Spec.Model
