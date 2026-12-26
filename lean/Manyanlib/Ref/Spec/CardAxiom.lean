import Manyanlib.Ref.Spec.Arith
import Manyanlib.Ref.Spec.Sets

/-!
# Sets.tla's `Cardinality`, from its axiom

Sets.tla (of TLAPS-Bench's Consensus) makes `Cardinality` an operator
constant with `CardinalityAxiom`: of a finite set, `Cardinality(S)` is the
`n` that a bijection from `1..n` to `S` has. `CardinalityZero` and
`CardinalityOne` follow from the axiom, with the bijections written out.
-/
namespace Manyanlib.Ref.Spec.Model

variable {U : Type _} {M : Model U}

/-- `IsBijection(f, A, B)`, as Sets.tla has it and `tla` unfolds it. -/
def IsBij (M : Model U) (f A B : U) : Prop :=
  ((M.holds (M.isAFcn f) ∧ M.DOMAIN f = A ∧ ∀ x, M.holds (M.mem x A) → M.holds (M.mem (M.fapply f x) B)) ∧
    ∀ x, M.holds (M.mem x A) → ∀ y, M.holds (M.mem y A) → ¬x = y → ¬M.fapply f x = M.fapply f y) ∧
  ∀ y, M.holds (M.mem y B) → ∃ x, M.holds (M.mem x A) ∧ M.fapply f x = y

/-- `IsFiniteSet(S)`: a bijection from `1..n` onto `S`. -/
def IsFin (M : Model U) (S : U) : Prop :=
  ∃ n, M.holds (M.mem n M.Nat) ∧ ∃ f, IsBij M f (M.intvl (M.ofInt 1) n) S

/-- `tla` reads `IsFiniteSet(S)` as an atom, not as the bijection, where `S` is a state
variable's value that a hypothesis equates to an enumerated set: its quantifiers
hide `S` from `grind`'s congruence. -/
theorem isFin_fold {S : U} :
    (∃ n, M.holds (M.mem n M.Nat) ∧ ∃ f,
      ((M.holds (M.isAFcn f) ∧ M.DOMAIN f = M.intvl (M.ofInt 1) n ∧
          ∀ x, M.holds (M.mem x (M.intvl (M.ofInt 1) n)) → M.holds (M.mem (M.fapply f x) S)) ∧
        ∀ x, M.holds (M.mem x (M.intvl (M.ofInt 1) n)) → ∀ y, M.holds (M.mem y (M.intvl (M.ofInt 1) n)) →
          ¬x = y → ¬M.fapply f x = M.fapply f y) ∧
      ∀ y, M.holds (M.mem y S) → ∃ x, M.holds (M.mem x (M.intvl (M.ofInt 1) n)) ∧ M.fapply f x = y) ↔
    IsFin M S := Iff.rfl

/-- `CardinalityAxiom` of `K` as `Cardinality`. -/
def CardAx (M : Model U) (K : U → U) : Prop :=
  ∀ S, IsFin M S → ∀ n, n = K S ↔ M.holds (M.mem n M.Nat) ∧ ∃ f, IsBij M f (M.intvl (M.ofInt 1) n) S

/-- `CardinalityAxiom` of `K` as `Cardinality`, as `den` has it. -/
def CardAxM (M : Model U) (K : U → U) : Prop :=
  M.holds (M.All fun S =>
    M.imp
      (M.bEx M.Nat fun n => M.Ex fun f =>
        M.conj
          (M.conj (M.mem f (M.FuncSet (M.intvl (M.ofInt 1) n) S))
            (M.bAll (M.intvl (M.ofInt 1) n) fun x => M.bAll (M.intvl (M.ofInt 1) n) fun y =>
              M.imp (M.not (M.eq x y)) (M.not (M.eq (M.fapply f x) (M.fapply f y)))))
          (M.bAll S fun y => M.bEx (M.intvl (M.ofInt 1) n) fun x => M.eq (M.fapply f x) y))
      (M.All fun n =>
        M.iff (M.eq n (K S))
          (M.conj (M.mem n M.Nat)
            (M.Ex fun f =>
              M.conj
                (M.conj (M.mem f (M.FuncSet (M.intvl (M.ofInt 1) n) S))
                  (M.bAll (M.intvl (M.ofInt 1) n) fun x => M.bAll (M.intvl (M.ofInt 1) n) fun y =>
                    M.imp (M.not (M.eq x y)) (M.not (M.eq (M.fapply f x) (M.fapply f y)))))
                (M.bAll S fun y => M.bEx (M.intvl (M.ofInt 1) n) fun x => M.eq (M.fapply f x) y)))))

variable (h : M.Axioms)
include h

theorem cardAx_of {K : U → U} (hK : CardAxM M K) : CardAx M K := by
  simp only [CardAxM, holds_All, holds_imp, holds_bEx, holds_Ex, holds_conj, holds_bAll, holds_iff, holds_eq,
    holds_not, holds_mem_FuncSet h] at hK
  exact hK

private theorem not_mem_zero {x : U} : ¬ M.holds (M.mem x (M.intvl (M.ofInt 1) (M.ofInt 0))) := fun hx => by
  obtain ⟨r, -, h1, h2⟩ := (holds_mem_intvl h).1 hx
  omega

/-- Nothing maps `1..0` to `{}`, and nothing is in either. -/
theorem bij_empty : IsBij M (M.Fcn (M.intvl (M.ofInt 1) (M.ofInt 0)) fun _ => M.ofInt 0)
    (M.intvl (M.ofInt 1) (M.ofInt 0)) (M.enum []) :=
  ⟨⟨⟨h.fcnIsAFcn _ _, DOMAIN_Fcn h _ _, fun x hx => (not_mem_zero h hx).elim⟩,
    fun x hx => (not_mem_zero h hx).elim⟩, fun y hy => absurd ((holds_mem_enum h).1 hy) (by simp)⟩

theorem bij_single (m : U) : IsBij M (M.Fcn (M.intvl (M.ofInt 1) (M.ofInt 1)) fun _ => m)
    (M.intvl (M.ofInt 1) (M.ofInt 1)) (M.enum [m]) :=
  have one : M.holds (M.mem (M.ofInt 1) (M.intvl (M.ofInt 1) (M.ofInt 1))) :=
    (holds_mem_intvl h).2 ⟨1, rfl, Int.le_refl _, Int.le_refl _⟩
  ⟨⟨⟨h.fcnIsAFcn _ _, DOMAIN_Fcn h _ _, fun x hx => by
      rw [Fcn_apply h hx]; exact (holds_mem_enum h).2 (by simp)⟩,
    fun x hx y hy hne _ => by
      obtain ⟨r, rfl, h1, h2⟩ := (holds_mem_intvl h).1 hx
      obtain ⟨q, rfl, h3, h4⟩ := (holds_mem_intvl h).1 hy
      exact hne (by rw [show r = q by omega])⟩,
    fun y hy => ⟨M.ofInt 1, one, by
      rw [Fcn_apply h one]
      have := (holds_mem_enum h).1 hy; simp at this; exact this.symm⟩⟩

theorem isFin_empty : IsFin M (M.enum []) :=
  ⟨_, (ofInt_mem_Nat h).2 (by decide), _, bij_empty h⟩

theorem isFin_single (m : U) : IsFin M (M.enum [m]) :=
  ⟨_, (ofInt_mem_Nat h).2 (by decide), _, bij_single h m⟩

variable {K : U → U} (hK : CardAxM M K)
include hK

/-- `CardinalityZero`: `{}` is finite of cardinality 0, and a finite set of it is `{}`. -/
theorem card_zero : (IsFin M (M.enum []) ∧ K (M.enum []) = M.ofInt 0) ∧
    ∀ S, IsFin M S ∧ K S = M.ofInt 0 → S = M.enum [] := by
  refine ⟨⟨isFin_empty h, ?_⟩, fun S ⟨hS, hz⟩ => ?_⟩
  · exact ((cardAx_of h hK _ (isFin_empty h) _).2 ⟨(ofInt_mem_Nat h).2 (by decide), _, bij_empty h⟩).symm
  · obtain ⟨-, f, -, hs⟩ := (cardAx_of h hK S hS _).1 hz.symm
    exact ext h fun x => ⟨fun hx => (not_mem_zero h (hs x hx).choose_spec.1).elim,
      fun hx => absurd ((holds_mem_enum h).1 hx) (by simp)⟩

/-- `CardinalityOne`: `{m}` is finite of cardinality 1. -/
theorem card_one (m : U) : IsFin M (M.enum [m]) ∧ K (M.enum [m]) = M.ofInt 1 := by
  exact ⟨isFin_single h m, ((cardAx_of h hK _ (isFin_single h m) _).2 ⟨(ofInt_mem_Nat h).2 (by decide), _, bij_single h m⟩).symm⟩

end Manyanlib.Ref.Spec.Model
