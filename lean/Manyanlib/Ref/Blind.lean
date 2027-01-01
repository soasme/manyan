import Manyanlib.Ref.Mono

/-!
# Evaluation with the oracle removed

`ENABLED A` is answered, where a module has no universe of states, by the
world's `enabled` (`Manyanlib/Ref/Check.lean`'s `mkModel`: the search with
the universe removed, which runs in the world `w₀` that has neither a
universe nor an `enabled`). The evaluator reads the universe and `enabled`
nowhere but at `ENABLED`, and a world that has neither answers `unknown`
there. So wherever `sem` answers in `w₀`, it answers alike in any world
alike but for those two (`sem_blind`): the walk
(`Manyanlib/Ref/Walk.lean`) over worlds `WRel` reads alike, `Refines` for
the relation.
-/
namespace Manyanlib.Ref

/-- `w₀` is `w` with no universe of states and no `ENABLED` answer. -/
structure World.Blind (w₀ w : World) : Prop where
  defs : w₀.defs = w.defs
  vars : w₀.vars = w.vars
  states : w₀.states = none
  enabled : w₀.enabled = none
  cdot : w₀.cdot = none

theorem World.Blind.wrel {w₀ w : World} (hb : w₀.Blind w) : WRel Refines.rel w₀ w :=
  ⟨hb.defs, hb.vars, .inr ⟨hb.states, hb.enabled, hb.cdot, fun why b => Refines.unknown (why := why) (b := b)⟩⟩

/-- At every depth, evaluating with no oracle for `ENABLED` answers alike
where it answers. -/
theorem tie_blind (O) (hO : ORel Refines.rel O O) {w₀ w : World} (hb : w₀.Blind w) :
    ∀ n, CRel Refines.rel Eq (tie O w₀ n) (tie O w n)
  | 0 => ⟨hb.wrel, SRel.eq _ _, hO, fun _ _ _ _ _ => trivial, fun _ _ => trivial,
          fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 => (tie_blind O hO hb n).succ_world hO

/-- Where `sem` answers in a world with no oracle for `ENABLED`, it
answers alike in every world alike but for it. -/
theorem sem_blind (O) (hO : ORel Refines.rel O O) {w₀ w : World} (hb : w₀.Blind w) (n σ ρ e) :
    Refines (sem O w₀ n σ ρ e) (sem O w n σ ρ e) :=
  (tie_blind O hO hb n).ev σ σ rfl ρ e

/-- The value `sem Oracle.exec` finds with no oracle for `ENABLED`, it finds with one. -/
theorem sem_blind_ok {w₀ w : World} (hb : w₀.Blind w) {n σ ρ e v}
    (h : sem Oracle.exec w₀ n σ ρ e = .ok v) : sem Oracle.exec w n σ ρ e = .ok v := by
  have := sem_blind Oracle.exec mono_exec hb n σ ρ e
  rw [h] at this
  exact this

/-- So `app`, which `FcnRep` reads. -/
theorem app_blind_ok {w₀ w : World} (hb : w₀.Blind w) {n a b r}
    (h : (tie Oracle.exec w₀ n).app a b = .ok r) : (tie Oracle.exec w n).app a b = .ok r := by
  have := (tie_blind Oracle.exec mono_exec hb n).app a b
  rw [h] at this
  exact this

end Manyanlib.Ref
