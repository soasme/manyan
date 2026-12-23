import Manyanlib.Ref.Graph
import Manyanlib.Ref.Const

/-!
# What `toLtl`'s formulas and `ref model`'s fairness are made of

Lemmas of the formulas `toLtl` writes: their connectives, their folds,
and the conjuncts of a specification (`mkModel_fairness`). What a
temporal formula means is `tden` (`Manyanlib/Ref/Spec/Temporal.lean`).
-/
namespace Manyanlib.Ref

/-- An atom of a step, as `Model.atom` evaluates it. -/
def atomOf (c : Ctx) (a : Expr × Env) (s t : State) : M Bool := holds c s (some t) a.2 a.1

section
variable {α σ : Type _} {I : α → σ → σ → Bool → Prop} {b : Nat → σ}

theorem Ltl.conj_sat (f g : Ltl α) : (Ltl.conj f g).Sat I b ↔ f.Sat I b ∧ g.Sat I b := by
  unfold Ltl.conj; split <;> simp_all [Ltl.Sat]

theorem Ltl.disj_sat (f g : Ltl α) : (Ltl.disj f g).Sat I b ↔ f.Sat I b ∨ g.Sat I b := by
  unfold Ltl.disj; split <;> simp_all [Ltl.Sat]

end

/-- `R` of the lists' elements, one by one. -/
inductive Pairs {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop
  | nil : Pairs R [] []
  | cons {x y l r} : R x y → Pairs R l r → Pairs R (x :: l) (y :: r)

theorem bind_ok {β γ} {x : M β} {k : β → M γ} {r : γ} (h : (x >>= k) = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases hx : x with
  | error => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem pairs_of_mapM {β γ} {f : β → M γ} {R : β → γ → Prop} (hR : ∀ x y, f x = .ok y → R x y) :
    ∀ {l : List β} {r : List γ}, l.mapM f = .ok r → Pairs R l r
  | [], r, h => by simp [pure, Except.pure] at h; subst h; exact .nil
  | x :: l, r, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    next y hy =>
      split at h
      · cases h
      next ys hys =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .cons (hR x y hy) (pairs_of_mapM hR hys)

/-- `WF`, as `toLtl` writes it, `[]<>(~E \/ A)`, is `[]([]E => <>A)`. -/
theorem wf_logic (E A : Nat → Prop) :
    (∀ i, ∃ j, ¬ E (i + j) ∨ A (i + j)) ↔ ∀ i, (∀ j, E (i + j)) → ¬ ∀ j, ¬ A (i + j) := by
  constructor
  · intro h i hE hA
    obtain ⟨j, hj | hj⟩ := h i
    · exact hj (hE j)
    · exact hA j hj
  · intro h i
    refine Classical.byContradiction fun hn => h i (fun j => ?_) fun j hA => hn ⟨j, .inr hA⟩
    exact Classical.byContradiction fun hE => hn ⟨j, .inl hE⟩

/-- `SF`, as `toLtl` writes it, `<>[]~E \/ []<>A`, is `[]<>E => []<>A`. -/
theorem sf_logic (E A : Nat → Prop) :
    ((∃ i, ∀ j, ¬ E (i + j)) ∨ ∀ i, ∃ j, A (i + j)) ↔ ((∀ i, ¬ ∀ j, ¬ E (i + j)) → ∀ i, ¬ ∀ j, ¬ A (i + j)) := by
  constructor
  · rintro (⟨i, hi⟩ | h) hE k hA
    · exact hE i hi
    · obtain ⟨j, hj⟩ := h k; exact hA j hj
  · intro h
    by_cases hc : ∀ i, ¬ ∀ j, ¬ E (i + j)
    · right; intro i; exact Classical.not_forall_not.1 (h hc i)
    · left; obtain ⟨i, hi⟩ := Classical.not_forall.1 hc; exact ⟨i, Classical.not_not.1 hi⟩

theorem foldl_and_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (l : List (Ltl α)) (f : Ltl α), (l.foldl .and f).Sat I b ↔ f.Sat I b ∧ ∀ g ∈ l, g.Sat I b
  | [], f => by simp
  | g :: l, f => by rw [List.foldl_cons, foldl_and_sat l]; simp [Ltl.Sat, and_assoc]

theorem conjuncts_sat {σ} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (f : Formula), f.Sat I b → ∀ g ∈ f.conjuncts, g.Sat I b
  | .and f g, h, x, hx => by
    simp only [Ltl.conjuncts, List.mem_append] at hx
    rcases hx with hx | hx
    · exact conjuncts_sat f h.1 x hx
    · exact conjuncts_sat g h.2 x hx
  | .tt, _, x, hx => by simp [Ltl.conjuncts] at hx
  | .atom .., h, x, hx | .ff, h, x, hx | .or .., h, x, hx | .always _, h, x, hx
  | .eventually _, h, x, hx => by
    simp only [Ltl.conjuncts, List.mem_singleton] at hx; exact hx ▸ h

/-- The fairness of the model of a specification is of the conjuncts of
the formula `toLtl` writes of it, in the model's context, which is the
evaluator's. -/
theorem mkModel_fairness {m cfg univ md s} (h : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s) :
    (∃ w, md.c = world .exec w) ∧
      ∃ F, toLtl md.c [] true (.name s) = .ok F ∧ ∀ g ∈ md.fairness, g ∈ F.conjuncts := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    exact ⟨⟨_, rfl⟩, _, ‹toLtl _ _ _ _ _ = _›, fun g hg => (List.mem_filter.1 hg).1⟩

end Manyanlib.Ref
