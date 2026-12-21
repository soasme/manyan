import Manyanlib.Ref.Spec.Correct

/-!
# The rule of invariance

`Spec == Init /\ [][Next]_v` satisfies `[]Safe` where some `Inv` holds
initially (`Init => Inv`), is kept by each step (`Inv /\ [Next]_v =>
Inv'`) and gives `Safe` (`Inv => Safe`): *Specifying Systems* §8.9.1's
INV1 with §5.6's reading of `[]`. A behavior is a sequence of states,
and a formula without temporal operators is read of its first step
(`stepAt`). Each premise is valid: true of every two states, whatever
the constants mean (the scope `ρ`, a model of TLAPS's axioms `M`).

`Inv` is a state predicate: its value is of the current state alone
(`StatePred`). It must be: of an action, `Inv'` is not `Inv` at the
next step.
-/

namespace Manyanlib.Ref.Spec.Model

variable {U : Type _} {M : Model U}

/-- The `i`th step of the behavior `b`, at which a formula without
temporal operators is read. -/
def stepAt (b : _root_.Nat → _root_.String → U) (i : _root_.Nat) : Moment U :=
  { cur := b i, nxt := b (i + 1) }

/-- `e`'s value is of the current state alone. -/
def StatePred (e : Exp U) : Prop :=
  ∀ m m' : Moment U, m.cur = m'.cur → e m = e m'

/-- **INV1.** Where `Init => Inv`, `Inv /\ [Next]_v => Inv'` and
`Inv => Safe` hold of every two states, `Safe` holds at every step of
every behavior of `Init /\ [][Next]_v`. -/
theorem inv_rule {Init Next v Inv Safe : Exp U} (hI : StatePred Inv)
    (h1 : ∀ s t, M.holds (Init { cur := s, nxt := t }) → M.holds (Inv { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [Next, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Inv] { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (Safe { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.prim "[A]_" [Next, v] (stepAt b i))) :
    ∀ k, M.holds (Safe (stepAt b k)) := by
  have inv : ∀ k, M.holds (Inv (stepAt b k)) := fun k => by
    induction k with
    | zero => exact h1 _ _ hb0
    | succ k ih =>
      have := h2 _ _ ih (hb k)
      have e : M.prim "'" [Inv] { cur := b k, nxt := b (k + 1) } = Inv { cur := b (k + 1), nxt := b (k + 1), primed := true } := rfl
      rw [e, hI { cur := b (k + 1), nxt := b (k + 1), primed := true } (stepAt b (k + 1)) rfl] at this
      exact this
  exact fun k => h3 _ _ (inv k)

/-- INV1 of expressions, read in a scope `ρ` that gives none of the
operators it uses another meaning: where `Init => Inv`,
`Inv /\ [Next]_v => Inv'` and `Inv => Safe` are valid, so is
`Init /\ [][Next]_v => []Safe`. -/
theorem inv_rule_den {ρ : Scope U} {Init Next v Inv Safe : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], ρ.lookup o = none) (hI : StatePred (M.den ρ Inv))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [Init, Inv]) { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [Inv, .op "[A]_" [Next, v]], .op "'" [Inv]]) { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (M.den ρ (.op "=>" [Inv, Safe]) { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (M.den ρ Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b i))) :
    ∀ k, M.holds (M.den ρ Safe (stepAt b k)) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  have imp : ∀ a b m, M.holds (M.den ρ (.op "=>" [a, b]) m) → M.holds (M.den ρ a m) → M.holds (M.den ρ b m) :=
    fun a b m h => holds_imp.1 (by rw [l _ (hρ _ (by decide))] at h; exact h)
  have box : ∀ i, M.holds (M.prim "[A]_" [M.den ρ Next, M.den ρ v] (stepAt b i)) := fun i => by
    have := hb i; rwa [l _ (hρ _ (by decide))] at this
  refine inv_rule hI (fun s t h => imp _ _ _ (h1 s t) h) (fun s t hi hn => ?_) (fun s t h => imp _ _ _ (h3 s t) h) b hb0 box
  have h := imp _ _ _ (h2 s t) (by
    rw [l _ (hρ _ (by decide))]
    have hn' : M.holds (M.den ρ (.op "[A]_" [Next, v]) { cur := s, nxt := t }) := by rw [l _ (hρ _ (by decide))]; exact hn
    exact holds_conj.2 ⟨hi, hn'⟩)
  rwa [show M.den ρ (.op "'" [Inv]) { cur := s, nxt := t } = M.prim "'" [M.den ρ Inv] { cur := s, nxt := t } by
    rw [den, hρ _ (by decide)]; rfl] at h

end Manyanlib.Ref.Spec.Model
