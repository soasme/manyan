import Ref.Spec.Logic

/-!
# First facts of the object logic

Theorems Isabelle/TLA+ proves, proved again of the port: they check that
the axioms say what TLAPS's do.
-/
namespace Ref.Spec.Model
variable {M : Model}

theorem holds_eq {a b : M.U} : M.holds (M.eq a b) ↔ a = b :=
  ⟨M.eq_reflection a b, fun h => h ▸ M.refl a⟩

theorem eq_false {a b : M.U} (h : a ≠ b) : M.eq a b = M.FALSE :=
  M.eqBoolean a b fun e => h (M.eq_reflection a b e)

theorem cond_pos {A : M.U} (h : M.holds A) (t e : M.U) : M.cond A t e = t := (M.condI A t e).1 h
theorem cond_neg {A : M.U} (h : ¬ M.holds A) (t e : M.U) : M.cond A t e = e := (M.condI A t e).2 h

theorem true_ne_false : M.TRUE ≠ M.FALSE := fun h => M.falseE h.symm
theorem not_holds_false : ¬ M.holds M.FALSE := M.falseE

-- Each connective: case on whether its operands hold.
set_option hygiene false in
local macro "connective" : tactic => `(tactic|
  (by_cases ha : M.holds A <;> (try by_cases hb : M.holds B) <;>
    simp only [cond_pos, cond_neg, ha, hb, not_false_eq_true] <;>
    simp [ha, hb, holds, M.falseE]))

theorem holds_not {A : M.U} : M.holds (M.not A) ↔ ¬ M.holds A := by
  unfold not
  by_cases ha : M.holds A
  · rw [cond_pos ha]; simp [ha, not_holds_false]
  · rw [cond_neg ha]; exact ⟨fun _ => ha, fun _ => rfl⟩

theorem holds_conj {A B : M.U} : M.holds (M.conj A B) ↔ M.holds A ∧ M.holds B := by
  unfold conj; connective

theorem holds_disj {A B : M.U} : M.holds (M.disj A B) ↔ M.holds A ∨ M.holds B := by
  unfold disj; connective

theorem holds_imp {A B : M.U} : M.holds (M.imp A B) ↔ (M.holds A → M.holds B) := by
  unfold imp; connective

theorem holds_iff {A B : M.U} : M.holds (M.iff A B) ↔ (M.holds A ↔ M.holds B) := by
  unfold iff; rw [holds_conj, holds_imp, holds_imp]; exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem holds_Ex {P : M.U → M.U} : M.holds (M.Ex P) ↔ ∃ x, M.holds (P x) := by
  unfold Ex
  rw [holds_eq]
  refine ⟨fun h => ⟨_, h⟩, fun ⟨x, hx⟩ => ?_⟩
  have := M.chooseI (fun x => M.eq (P x) M.TRUE) x (holds_eq.2 hx)
  exact holds_eq.1 this

theorem holds_All {P : M.U → M.U} : M.holds (M.All P) ↔ ∀ x, M.holds (P x) := by
  unfold All; rw [holds_not, holds_Ex]; simp [holds_not]

/-- `~5` is `TRUE`: the connectives take any value not `TRUE` as false. -/
theorem not_of_not_holds {A : M.U} (h : ¬ M.holds A) : M.not A = M.TRUE := cond_neg h _ _

theorem mem_bool (h : M.Axioms) (x A : M.U) : M.mem x A = M.TRUE ∨ M.mem x A = M.FALSE := by
  have := holds_eq.1 (h.inIsBool x A)
  unfold boolify at this
  by_cases hm : M.holds (M.mem x A)
  · exact .inl hm
  · rw [cond_neg hm] at this; exact .inr this.symm

theorem holds_bAll {A : M.U} {P : M.U → M.U} : M.holds (M.bAll A P) ↔ ∀ x, M.holds (M.mem x A) → M.holds (P x) := by
  unfold bAll; rw [holds_All]; simp [holds_imp]

theorem holds_bEx {A : M.U} {P : M.U → M.U} : M.holds (M.bEx A P) ↔ ∃ x, M.holds (M.mem x A) ∧ M.holds (P x) := by
  unfold bEx; rw [holds_Ex]; simp [holds_conj]

theorem holds_subsetOf (h : M.Axioms) {y S : M.U} {P : M.U → M.U} :
    M.holds (M.mem y (M.subsetOf S P)) ↔ M.holds (M.mem y S) ∧ M.holds (P y) := by
  rw [← holds_conj, ← holds_iff]; exact h.subsetOf y S P

/-- Nothing is in `{}` (SetTheory.thy, `emptysetEmpty`): by foundation, of
`{x \in {} : FALSE}`. -/
theorem emptysetEmpty (h : M.Axioms) (a : M.U) : ¬ M.holds (M.mem a M.emptyset) := by
  intro ha
  let E := M.subsetOf M.emptyset fun _ => M.FALSE
  have hE : ∀ x, ¬ M.holds (M.mem x E) := fun x hx =>
    M.falseE ((holds_subsetOf h).1 hx).2
  rcases holds_disj.1 (h.foundation E) with he | he
  · have he := holds_eq.1 he
    apply hE a
    rw [he]; exact ha
  · obtain ⟨x, hx, -⟩ := holds_bEx.1 he
    exact hE x hx

end Ref.Spec.Model
