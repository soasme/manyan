import Manyanlib.Ref.Spec.Induction

/-! # Liveness: WF1

*Specifying Systems* §8.9.1, as TLAPS has it: of an action `A` weakly
fair in a specification of next-state action `N`,

    P /\ [N]_v => P' \/ Q'
    P /\ <<N /\ A>>_v => Q'
    P => ENABLED <<A>>_v
    ------------------------------
    [][N]_v /\ WF_v(A) => (P ~> Q)

of the behaviors `b` of `[N]_v`'s steps: `WF_v(A)` of `b` being §8.4's
`[]<>~ENABLED <<A>>_v \/ []<><<A>>_v`, and `P ~> Q` that each state of `P`
has one of `Q` at or after it. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

/-- `WF_v(A)` of the behavior `b`: if `<<A>>_v` is enabled from some
state on, it is taken at or after each. -/
def WF (M : Model U) (A v : Exp U) (b : _root_.Nat → _root_.String → U) : Prop :=
  (∃ i, ∀ j, i ≤ j → M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j))) →
    ∀ i, ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j))

/-- **WF1.** -/
theorem wf1_rule {P Q N A v : Exp U} (hP : StatePred P) (hQ : StatePred Q)
    (h1 : ∀ s t, M.holds (P { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [N, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [P] { cur := s, nxt := t }) ∨ M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "<<A>>_" [fun m => M.conj (N m) (A m), v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.prim "[A]_" [N, v] (stepAt b i)))
    (hwf : M.WF A v b) :
    ∀ i, M.holds (P (stepAt b i)) → ∃ j, i ≤ j ∧ M.holds (Q (stepAt b j)) := by
  -- `e'` of a step is `e` of the next
  have next : ∀ {e : Exp U}, StatePred e → ∀ i, M.holds (M.prim "'" [e] (stepAt b i)) ↔ M.holds (e (stepAt b (i + 1))) :=
    fun {e} he i => by
      show M.holds (e { cur := b (i + 1), nxt := b (i + 1), primed := true }) ↔ _
      exact iff_of_eq (congrArg _ (he { cur := b (i + 1), nxt := b (i + 1), primed := true } (stepAt b (i + 1)) rfl))
  intro i hPi
  refine Classical.byContradiction fun hno => ?_
  have nq : ∀ j, i ≤ j → ¬ M.holds (Q (stepAt b j)) := fun j hj hq => hno ⟨j, hj, hq⟩
  have allP : ∀ k, M.holds (P (stepAt b (i + k))) := fun k => by
    induction k with
    | zero => exact hPi
    | succ k ih =>
      rcases h1 _ _ ih (hb (i + k)) with e | e
      · exact (next hP _).1 e
      · exact absurd ((next hQ _).1 e) (nq _ (by omega))
  have en : ∀ j, i ≤ j → M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j)) := fun j hj => by
    have := allP (j - i); rw [show i + (j - i) = j by omega] at this
    exact h3 _ _ this
  obtain ⟨j, hj, ha⟩ := hwf ⟨i, en⟩ i
  have hn := hb j
  simp only [prim, holds_conj, holds_disj, holds_not] at ha hn
  have hN : M.holds (N (stepAt b j)) := hn.resolve_right ha.2
  have hP' := allP (j - i); rw [show i + (j - i) = j by omega] at hP'
  have := h2 _ _ hP' (by simp only [prim, holds_conj, holds_not]; exact ⟨⟨hN, ha.1⟩, ha.2⟩)
  exact nq (j + 1) (by omega) ((next hQ _).1 this)

/-- WF1 of expressions, read in a scope `ρ` that gives none of the
operators it uses another meaning. -/
theorem wf1_den {ρ : Scope U} {P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"], ρ.lookup o = none)
    (hP : StatePred (M.den ρ P)) (hQ : StatePred (M.den ρ Q))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]], .op "\\/" [.op "'" [P], .op "'" [Q]]])
      { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]], .op "'" [Q]])
      { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (M.den ρ (.op "=>" [P, .op "ENABLED" [.op "<<A>>_" [A, v]]]) { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hwf : M.WF (M.den ρ A) (M.den ρ v) b) :
    ∀ i, M.holds (M.den ρ P (stepAt b i)) → ∃ j, i ≤ j ∧ M.holds (M.den ρ Q (stepAt b j)) := by
  have l1 : ∀ o, ρ.lookup o = none → ∀ a, M.den ρ (.op o [a]) = M.prim o [M.den ρ a] :=
    fun o ho a => by funext m; rw [den, ho]; rfl
  have l2 : ∀ o, ρ.lookup o = none → ∀ a b, M.den ρ (.op o [a, b]) = M.prim o [M.den ρ a, M.den ρ b] :=
    fun o ho a b => by funext m; rw [den, ho]; rfl
  have n : ∀ o, o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"] → ρ.lookup o = none := hρ
  simp only [l1 _ (n "'" (by decide)), l1 _ (n "ENABLED" (by decide)), l2 _ (n "=>" (by decide)),
    l2 _ (n "/\\" (by decide)), l2 _ (n "\\/" (by decide)), l2 _ (n "[A]_" (by decide)),
    l2 _ (n "<<A>>_" (by decide))] at h1 h2 h3 hb
  refine wf1_rule hP hQ (fun s t hp hn => ?_) (fun s t hp ha => ?_) (fun s t hp => ?_) b hb hwf
  · exact holds_disj.1 (holds_imp.1 (h1 s t) (holds_conj.2 ⟨hp, hn⟩))
  · exact holds_imp.1 (h2 s t) (holds_conj.2 ⟨hp, ha⟩)
  · exact holds_imp.1 (h3 s t) hp

end Manyanlib.Ref.Spec.Model
