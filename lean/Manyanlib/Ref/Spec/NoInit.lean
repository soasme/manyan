import Manyanlib.Ref.Spec.LazyWalk

/-!
# No initial state, so no deadlock

Where ref finds no initial state, no model of TLAPS's axioms has one, whatever the specification's
next-state action, or that it has none: `ref model` computes the initial states `reached` reads each
initial state of a model as one of, and there is none.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

universe u in
/-- Where `ref model` finds no initial state, no model of TLAPS's axioms, where the constants are as ref has
them, has one. -/
theorem no_init {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) (hz : r.init = 0) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, ¬ modelInit M ι Γ defs vars md (b 0) := by
  obtain ⟨init, outside, hin, rfl⟩ := Manyanlib.Ref.Model.check_init_none h hz
  intro V M hM ι hι hΓw b hb0
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨hI0, -⟩ := reached mo hc hwd hwv hu hi hb hin hM hι hE hΓw hkM hakM
  obtain ⟨u, hu', -⟩ := hI0 _ hb0
  simp at hu'

universe u in
/-- Where `ref model` finds no initial state, of such a configuration, and the checkers find the module, what
`ref model` checks of it, no model of TLAPS's axioms, where the constants are as ref has them, has an initial
state: there is no state to deadlock, whatever its next-state action, or that it has none. -/
theorem model_no_init {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) (hz : r.init = 0) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, ¬ modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', hw₁, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => no_init (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hz V M hM ι hι ((modOk?_sound hok).wf hM hι)

end Manyanlib.Ref.Spec.Model
