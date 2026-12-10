import Ref.Spec.Module
import Ref.Graph

/-!
# Verdicts

What `ref model` reports of a module of the fragment, its specification
and invariants of the fragment too, holds in every model of TLAPS's
axioms where the constants and the states it reports are as ref has them
(`Wf`): an invariant it reports violated is false at a state a run of the
specification reaches (`invariant_violated`).
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {θ : _root_.String → List Bool}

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

/-- What `e` means in the module with `ρ`'s values bound, as `sem` means
it with none. -/
noncomputable def semIn (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Exp U :=
  M.den (M.constScope ι (vals ρ) ++ M.scopeOf (κ ++ M.preludeScope) defs) e

theorem semIn_nil {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {e : Expr} : semIn M ι κ defs [] e = M.sem κ defs e := rfl

theorem envRep_vals {ι : _root_.String → U} (hW : ∀ v, Ground v → Canon v → M.Wf ι v) {Δ : Env} {Δ' : Scope U}
    {w : World} {N : _root_.Nat} {O R : List _root_.String} (h0 : EnvRep M ι θ Δ Δ' w N O R [] Δ') :
    ∀ {ρ : Env}, ValsOk R ρ → EnvRep M ι θ Δ Δ' w N O R ρ (M.constScope ι (vals ρ) ++ Δ')
  | [], _ => h0
  | (x, b) :: ρ, hv => by
    obtain ⟨hx, hxR, v, rfl, g, c⟩ := hv _ (.head _)
    exact .val hx hxR ⟨g, hW v g c, rfl⟩ (envRep_vals hW h0 fun p hp => hv p (.tail _ hp))

/-- What ref gives an expression of the fragment in the module, with
values bound, at a moment its state stands for, every model gives it. -/
theorem fragment_rep_in (h : M.Axioms) {ι : _root_.String → U} (hι : ∀ x y, ι x = ι y → x = y)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m) (hW : ∀ v, Ground v → Canon v → M.Wf ι v)
    {ρ : Env} (hρ : ValsOk Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    Rep M ι v (semIn M ι (M.constScope ι Γ) defs ρ e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv (N := n) hs
    (envRep_vals hW (.nil ((mo.defsRep hw hsol).congr fun x => (hwd x).symm)) hρ) (Nat.le_refl _) ce ev

/-- Where ref finds an expression of the fragment TRUE or FALSE, with
values bound, at a moment, every model does. -/
theorem fragment_holds_in (h : M.Axioms) {ι : _root_.String → U} (hι : ∀ x y, ι x = ι y → x = y)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m) (hW : ∀ v, Ground v → Canon v → M.Wf ι v)
    {ρ : Env} (hρ : ValsOk Rs ρ)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ ρ e >>= asBool) = .ok b) :
    M.holds (semIn M ι (M.constScope ι Γ) defs ρ e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep_in h hι mo hw hsol hwd hwv hs hW hρ ce ev)

/-- What ref gives an expression of the fragment in the module, at a
moment its state stands for, every model gives it. -/
theorem fragment_rep (h : M.Axioms) {ι : _root_.String → U} (hι : ∀ x y, ι x = ι y → x = y)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact ev_sound h hι (w := w) rfl mo.hv (N := n) hs (.nil ((mo.defsRep hw hsol).congr fun x => (hwd x).symm)) (Nat.le_refl _) ce ev

/-- Where ref finds an expression of the fragment TRUE or FALSE at a
moment, every model does. -/
theorem fragment_holds (h : M.Axioms) {ι : _root_.String → U} (hι : ∀ x y, ι x = ι y → x = y)
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) (hsol : M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs) {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {b : Bool}
    (ev : ((tie Oracle.exec w n).ev σ [] e >>= asBool) = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e m) ↔ b = true := by
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  exact holds_of_rep (fragment_rep h hι mo hw hsol hwd hwv hs ce ev)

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
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) →
      (∀ q ∈ Γ, M.Wf ι q.2) → M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs → (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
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
  intro V M hM ι hι hΓw hsol hpw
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
    exact fragment_holds hM hι mo hΓw hsol hwd rfl (stRep_init (ok 0 (Nat.zero_le _)) rfl) ce eb
  · obtain ⟨ss, hss, hm⟩ := hs i hik
    obtain ⟨-, -, -, hst⟩ := (Model.steps_iff mono_exec apart_exec hc hu (good i (by omega)).2.1 hss _).1 hm
    have h1 := allM_true hst _ hbe
    simp only [Ref.holds, hc] at h1
    exact (fragment_holds hM hι mo hΓw hsol hwd rfl (stRep_step (ok i (by omega)) (ok (i + 1) (by omega)))
      (hb _ hbe).2 h1).2 rfl

universe u in
/-- Where `ref model` reports an invariant violated, by the whole search
or one cut short, a run of the specification ends at a state the invariant is false of, in every model
where the module's constants and the run's states are as ref has them.
The module, its initial predicate's conjuncts, its actions and the
invariants are of the fragment. -/
theorem invariant_violated {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : ∀ a ∈ md.box, a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1)
    (he : ∀ x e, (x, e) ∈ md.invariants → Core θ (opsOf defs S) Rs e)
    {x d} (h : md.ReportsInvariant x d) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, (∀ a b, ι a = ι b → a = b) → (∀ q ∈ Γ, M.Wf ι q.2) → M.Solvable (M.constScope ι Γ ++ M.preludeScope) defs →
      (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
      (specSys M ι Γ defs md).init (p 0) ∧ (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, init, outside, hxe, hin, hw⟩ := Model.reports_invariant h
  have run : ∃ is, md.initStates = .ok is ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), p 0 ∈ is ∧
      (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ Ref.holds md.c (p k) none [] e = .ok false := by
    rcases hw with ⟨k, s, -, hr, hf⟩ | ⟨-, t, is, his, ht, -, hf⟩ | ⟨k, s, ss, t, -, hr, hss, hts, -, -, hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      exact ⟨is, his, k, p, h0, hs, hk ▸ hf⟩
    · exact ⟨is, his, 0, fun _ => t, ht, fun _ h => absurd h (Nat.not_lt_zero _), hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      refine ⟨is, his, k + 1, fun i => if i ≤ k then p i else t, by simpa using h0, fun i hi => ?_,
        show Ref.holds md.c (if k + 1 ≤ k then p (k + 1) else t) none [] e = .ok false by rw [if_neg (by omega)]; exact hf⟩
      by_cases e' : i + 1 ≤ k
      · simp only [Nat.le_of_succ_le e', e', ↓reduceIte]; exact hs i (by omega)
      · have : i = k := by omega
        subst this
        simp only [Nat.le_refl, ↓reduceIte, e', hk]
        exact ⟨ss, hss, hts⟩
  obtain ⟨is, his, k, p, h0, hs, hf⟩ := run
  refine ⟨e, hxe, k, p, fun V M hM ι hι hΓw hsol hpw => ?_⟩
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw hsol hpw
  refine ⟨hinit, hstep, ?_⟩
  subst hwv
  simp only [Ref.holds, hc] at hf
  intro hh
  exact absurd ((fragment_holds hM hι mo hΓw hsol hwd rfl (stRep_state (ok k (Nat.le_refl _))) (he _ _ hxe) hf).1 hh)
    Bool.false_ne_true

end Ref.Spec.Model
