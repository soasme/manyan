import Ref.Spec.Arith
import Ref.Spec.Sets
import Ref.Spec.Tuples

/-!
# Cardinality, in every model

TLAPS's FiniteSets defines `Cardinality(S)` by a recursive function on
`SUBSET S`, `CHOOSE`n: `CS[T \in SUBSET S] == IF T = {} THEN 0 ELSE
1 + CS[T \ {CHOOSE x : x \in T}]`. Of a set of `n` distinct elements, every
model of the axioms gives it `n` (`card_enum`): a function counting the
elements of each subset satisfies the definition, so the one `CHOOSE`
picks does, and any that does counts.
-/
namespace Ref.Spec.Model

variable {U : Type _}

/-- `Cardinality(S)`, as FiniteSets defines it. -/
noncomputable def cardOf (M : Model U) (S : U) : U :=
  M.fapply (M.Choice fun f => M.eq f (M.Fcn (M.SUBSET S) fun T =>
    M.cond (M.eq T (M.enum [])) (M.ofInt 0)
      (M.addint (M.ofInt 1) (M.fapply f (M.setminus T (M.enum [M.Choice fun x => M.mem x T])))))) S

variable {M : Model U} (h : M.Axioms)
include h

attribute [local instance] Classical.propDecidable in
/-- Of `n` distinct elements, `Cardinality` is `n`. -/
theorem card_enum {xs : List U} (hn : xs.Nodup) : cardOf M (M.enum xs) = M.ofInt xs.length := by
  classical
  let S := M.enum xs
  let cnt : U → _root_.Nat := fun T => (xs.filter fun x => decide (M.holds (M.mem x T))).length
  let body : U → U → U := fun f T => M.cond (M.eq T (M.enum [])) (M.ofInt 0)
    (M.addint (M.ofInt 1) (M.fapply f (M.setminus T (M.enum [M.Choice fun x => M.mem x T]))))
  have inS : ∀ T, M.holds (M.mem T (M.SUBSET S)) → ∀ x, M.holds (M.mem x T) → x ∈ xs := fun T hT x hx =>
    (holds_mem_enum h).1 ((holds_mem_SUBSET h).1 hT x hx)
  -- A subset is empty just where it counts none.
  have zero : ∀ T, M.holds (M.mem T (M.SUBSET S)) → (T = M.enum [] ↔ cnt T = 0) := fun T hT => by
    constructor
    · rintro rfl
      simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro x _ hx; exact not_mem_empty h x hx
    · intro h0
      simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at h0
      exact ext h fun x => ⟨fun hx => absurd hx (h0 x (inS T hT x hx)), fun hx => absurd hx (not_mem_empty h x)⟩
  -- Taking out one of its elements counts one fewer.
  have less : ∀ T x, M.holds (M.mem T (M.SUBSET S)) → M.holds (M.mem x T) →
      M.holds (M.mem (M.setminus T (M.enum [x])) (M.SUBSET S)) ∧ cnt (M.setminus T (M.enum [x])) + 1 = cnt T := by
    intro T x hT hx
    have hmem : ∀ y, M.holds (M.mem y (M.setminus T (M.enum [x]))) ↔ M.holds (M.mem y T) ∧ y ≠ x := fun y => by
      unfold setminus notin
      rw [holds_mem_subsetOf h, holds_not, holds_mem_enum h, List.mem_singleton]
    refine ⟨(holds_mem_SUBSET h).2 fun y hy => (holds_mem_SUBSET h).1 hT y ((hmem y).1 hy).1, ?_⟩
    simp only [cnt, hmem]
    have hf : (xs.filter fun y => decide (M.holds (M.mem y T) ∧ y ≠ x)) =
        (xs.filter fun y => decide (M.holds (M.mem y T))).erase x := by
      rw [List.Nodup.erase_eq_filter (hn.filter _), List.filter_filter]
      congr 1; funext y; by_cases e : y = x <;> simp [e]
    rw [hf, List.length_erase_of_mem (a := x) (List.mem_filter.2 ⟨inS T hT x hx, by simpa using hx⟩)]
    have : 0 < (xs.filter fun y => decide (M.holds (M.mem y T))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨inS T hT x hx, by simpa using hx⟩)
    omega
  -- `CHOOSE x : x \in T` is in a set not empty.
  have pick : ∀ T, T ≠ M.enum [] → M.holds (M.mem (M.Choice fun x => M.mem x T) T) := fun T hne => by
    by_cases hx : ∃ x, M.holds (M.mem x T)
    · obtain ⟨x, hx⟩ := hx; exact M.chooseI (fun x => M.mem x T) x hx
    · exact absurd (ext h fun x => ⟨fun hx' => absurd ⟨x, hx'⟩ hx, fun hx' => absurd hx' (not_mem_empty h x)⟩) hne
  -- The function counting satisfies the definition.
  have hg : M.holds (M.eq (M.Fcn (M.SUBSET S) fun T => M.ofInt (cnt T))
      (M.Fcn (M.SUBSET S) (body (M.Fcn (M.SUBSET S) fun T => M.ofInt (cnt T))))) := by
    refine holds_eq.2 (Fcn_congr h fun T hT => ?_)
    by_cases he : T = M.enum []
    · simp only [body]; rw [cond_pos (holds_eq.2 he), (zero T hT).1 he]; rfl
    · simp only [body]
      rw [cond_neg (fun e => he (holds_eq.1 e))]
      obtain ⟨hT', hc⟩ := less T _ hT (pick T he)
      rw [Fcn_apply h hT', addint_ofInt h, ← hc]; congr 1; push_cast; omega
  -- So the one `CHOOSE` picks does, and counts.
  have hf := M.chooseI (fun f => M.eq f (M.Fcn (M.SUBSET S) (body f))) _ hg
  show M.fapply (M.Choice fun f => M.eq f (M.Fcn (M.SUBSET S) (body f))) S = _
  generalize M.Choice (fun f => M.eq f (M.Fcn (M.SUBSET S) (body f))) = f at hf ⊢
  replace hf := holds_eq.1 hf
  have counts : ∀ k T, M.holds (M.mem T (M.SUBSET S)) → cnt T = k → M.fapply f T = M.ofInt k := by
    intro k
    induction k with
    | zero =>
      intro T hT hk
      rw [hf, Fcn_apply h hT]; simp only [body]
      rw [cond_pos (holds_eq.2 ((zero T hT).2 hk))]; rfl
    | succ k ih =>
      intro T hT hk
      have he : T ≠ M.enum [] := fun e => by have := (zero T hT).1 e; omega
      rw [hf, Fcn_apply h hT]; simp only [body]
      rw [cond_neg (fun e => he (holds_eq.1 e))]
      obtain ⟨hT', hc⟩ := less T _ hT (pick T he)
      rw [ih _ hT' (by omega), addint_ofInt h]; congr 1; push_cast; omega
  refine counts _ S ((holds_mem_SUBSET h).2 fun _ hx => hx) ?_
  simp only [cnt, S]
  rw [List.filter_eq_self.2 fun x hx => by simp [holds_mem_enum h, hx]]

end Ref.Spec.Model
