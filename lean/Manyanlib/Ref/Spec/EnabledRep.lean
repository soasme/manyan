import Manyanlib.Ref.Spec.Complete
import Manyanlib.Ref.Blind

/-!
# `ENABLED`'s oracle, transferred

`ENABLED A` is answered by the world's `enabled` (`w.enabled`), which
`mkModel` sets to `enabledAt (tie Oracle.exec w₀ k)`: the search in a
different world, `w₀`, the oracle removed (`World.Blind`), at a constant
depth `k`. `eval_rep`'s induction on depth is in the one world `w`.
Here is what carries it over:

* `EnvRep.blind`: what `w` has names stand for, `w₀` has them stand for
  (`FcnRep`, the one part of `EnvRep` that reads the world, is `app`'s
  answers, which `app_blind_ok` carries from `w₀` to `w`).
* `enabled_rep`: where ref answers `ENABLED A` from `s` with no universe
  (`enabledBy`), `A` of the fragment with names bound as `EnvRep` has them,
  it answers as every model does: some next state, of any values, `A`
  allows from `s`.
* `enabled_oracle_rep`: where `w.enabled` is `enabledAt (tie Oracle.exec w₀ k)`,
  `sem`'s `ENABLED A` is what `den` has `ENABLED A` mean.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

omit M in
/-- A function ref keeps unevaluated stands for the same function in a
world with no oracle: it has fewer answers there. -/
theorem FcnRep.blind {M : Model U} {ι : _root_.String → U} {w₀ w : World} (hb : w₀.Blind w) {N : _root_.Nat} {L : Val} {F : U}
    (hf : FcnRep M ι w N L F) : FcnRep M ι w₀ N L F :=
  fun k hk a A r ca ra e => hf k hk a A r ca ra (app_blind_ok hb e)

/-- Names bound to what they stand for in `w` are bound to it in `w₀`, the
oracle removed. -/
theorem EnvRep.blind {M : Model U} {ι : _root_.String → U} {Δ : Env} {w₀ w : World} (hb : w₀.Blind w) {N : _root_.Nat}
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    EnvRep M ι θ Δ w₀ N O R ρ ρ' := by
  induction hr with
  | nil hD => exact .nil hD
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ ih0 ih => exact .expr hx hR cd ih0 ih
  | op hx hps hp hpR hks hfo hG cd _ _ ih0 ih => exact .op hx hps hp hpR hks hfo hG cd ih0 ih
  | setExpr hx hR cd _ _ ih0 ih => exact .setExpr hx hR cd ih0 ih
  | self _ ih => exact .self ih
  | fcn hf hfc hL hc hF _ ih => exact .fcn hf hfc hL hc (hF.blind hb) ih
  | recNat hn _ _ ih0 ih => exact .recNat hn ih0 ih
  | fcnLit hf hfc hR hl _ _ ih0 ih => exact .fcnLit hf hfc hR hl ih0 ih
  | hide hx hO _ ih => exact .hide hx hO ih

/-- An expression of the fragment is no instance's marked action
(`markEnabled`): `$in` is no operator of it, where the names bound are not
the reserved ones. -/
theorem enabledMarks_of_env {Δ : Env} {w : World} {ι : _root_.String → U} {N : _root_.Nat} {O R : List _root_.String}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {y : Expr} (cy : Core θ O R y) :
    enabledMarks y = none := by
  have hO : ∀ x ∈ reserved, x ∉ O := fun x hx hxO => hr.ops x hxO hx
  have hin : ∀ {args}, ¬ Core θ O R (.op "$in" args) := fun ce => by
    rcases ce.op_known (hO _ (by simp [reserved])) with h | h | h | h | h | h
    · exact absurd h (by decide)
    · have := List.mem_map_of_mem (f := Prod.fst) h
      simp [preOps] at this
    all_goals exact absurd h (by decide)
  rcases hy : enabledMarks y with _ | vs
  · rfl
  · unfold enabledMarks at hy
    split at hy
    next => exact absurd cy hin
    next => exact absurd (cy.act_inv (hO "<<A>>_" (by simp [reserved])) (.inr rfl)).1 hin
    next => cases hy

/-- Where ref answers `ENABLED A` from a state `s` with no universe
(`enabledBy`), `A` an action of the fragment, its names bound as `EnvRep`
has them (not only to values: definitions, operators, functions), it
answers as TLAPS has it, in every model: some next state, of any values,
`A` allows from `s`. The environment's depth `N` is at least the
enumeration's, `k + 1000`. -/
theorem enabled_rep (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {w : World} (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) {k N : _root_.Nat} {O R : List _root_.String}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : k + 1000 ≤ N) {e : Expr} (ce : Core θ O R e)
    {s : State} (hs : StateOk M ι w.vars s) {b : Bool} (hb : enabledBy (tie Oracle.exec w k) s ρ e = .ok b) :
    (∃ t, M.holds (M.den ρ' e { cur := (M.moment ι s s).cur, nxt := t })) ↔ b = true := by
  rw [enabledBy_twice] at hb
  obtain ⟨ts, hts, hb⟩ := bind_ok hb
  split at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  rename_i hpl
  obtain ⟨bb, hany, hb⟩ := bind_ok hb
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨us, hus, hb⟩ := bind_ok hb
    cases hb
    simp only [Bool.false_eq_true, iff_false, not_exists]
    intro t ht
    obtain ⟨u, hu, hok, hx⟩ := genStates_vars hM hι hw hv (s := some s) (m := t)
      (fun _ e => by cases e; exact hs) hN hr ce ht hus
    rw [genStates_any hus] at hts
    cases hts
    have hf := anyOf_false hany _ (List.mem_map_of_mem hu)
    obtain ⟨v, ev, eb⟩ := bind_ok hf
    cases asBool_ok eb
    have rep := ev_sound hM hι hw hv (n := k) (N := N) (σ := .mk s (some u) false)
      (m := { cur := (M.moment ι s s).cur, nxt := t })
      ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e), fun _ t' et x v e => by
        cases et; show M.Rep ι v (t x); rw [hx x (hok _ (mem_of_lookup e)).1]; exact stateOk_lookup hok e⟩
      hr (by omega) ce ev
    cases (holds_of_rep rep).1 ht
  · simp only [↓reduceIte] at hb
    cases hb
    simp only [iff_true]
    obtain ⟨q, hq, hqt⟩ := anyOf_true hany
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have hok : StateOk M ι w.vars u := genStates_ok hM hι hw hv (s := some s) (fun _ e => by cases e; exact hs)
      (hr.mono (by omega)) ce hts u hu
    obtain ⟨v, ev, eb⟩ := bind_ok hqt
    cases asBool_ok eb
    exact ⟨_, (holds_of_rep (ev_sound hM hι hw hv (n := k) (N := N) (σ := .mk s (some u) false)
      (stRep_step hs hok) hr (by omega) ce ev)).2 rfl⟩

/-- Where `w` answers `ENABLED A` with `enabledAt (tie Oracle.exec w₀ k)`,
`w₀` that world with no universe and no answer of its own (`World.Blind`),
and `sem` has `ENABLED A` a value, `A` of the fragment, its names bound as
`EnvRep` has them in `w`, the value is what `den` has `ENABLED A` mean, in
every model: ref's search in `w₀` at depth `k`, where its names are bound
as in `w` (`EnvRep.blind`), is what `ENABLED` asks of every model
(`enabled_rep`). The universe is none (`w.states`), as for the
model-checker's search with no universe of states. -/
theorem enabled_oracle_rep (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {w w₀ : World}
    (hb : w₀.Blind w) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars)
    (hst : w.states = none) {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)))
    {N : _root_.Nat} {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hN : k + 1000 ≤ N) {A : Expr} (ce : Core θ O R A) {s : State} {t : Option State}
    (hs : StateOk M ι w.vars s) {m : Moment U} (hmc : m.cur = (M.moment ι s s).cur) {n : _root_.Nat} {v : Val}
    (ev : (tie Oracle.exec w n).ev (.mk s t false) ρ (.op "ENABLED" [A]) = .ok v) :
    Rep M ι v (M.den ρ' (.op "ENABLED" [A]) m) := by
  have hl := hr.lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ n =>
    obtain ⟨u, eu, rfl⟩ := ok_map ev
    have hl' : (tie Oracle.exec w n).lookup ρ "ENABLED" = none := by rw [lookup_eq]; subst hw; exact hl.1
    unfold Ctx.eval Ctx.op at eu
    simp only [hl', tie_w, hst, hen, St.primed, Bool.false_eq_true, ↓reduceIte] at eu
    obtain ⟨b, hb', rfl⟩ := ok_map eu
    rw [enabledAt, enabledMarks_of_env hr ce] at hb'
    have hiff := enabled_rep hM hι (w := w₀) (hb.defs.trans hw)
      (fun x hx => by rw [hb.vars]; exact hv x hx) (hr.blind hb) hN ce
      (by rw [hb.vars]; exact hs) hb'
    have key : M.ofProp (∃ t, M.holds (M.den ρ' A { cur := m.cur, nxt := t })) = if b then M.TRUE else M.FALSE := by
      rw [hmc]
      unfold ofProp
      split <;> rename_i hP
      · cases hiff.1 hP; rfl
      · cases b
        · rfl
        · exact absurd (hiff.2 rfl) hP
    have : M.den ρ' (.op "ENABLED" [A]) m = M.ofProp (∃ t, M.holds (M.den ρ' A { cur := m.cur, nxt := t })) := by
      rw [den, hl.2]; rfl
    rw [this, key, show (Val.bool b).canon = .bool b by simp [Val.canon]]
    exact rep_bool b

end Manyanlib.Ref.Spec.Model
