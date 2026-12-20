import Manyanlib.Ref.Spec.Facts

/-!
# Sets, in every model

What SetTheory.thy proves of `{}`, pairs, `\cup` and enumerated sets,
proved again from the axioms: the ground on which ref's sets are shown to
mean what `den` says.
-/
namespace Manyanlib.Ref.Spec.Model
variable {U : Type _}

/-- The value a function of graph `ps` takes at `x`: that of the first key `x` is. -/
def lookup (M : Model U) (ps : List (U × U)) (x : U) : U :=
  ps.foldr (fun p r => M.cond (M.eq x p.1) p.2 r) M.emptyset

theorem lookup_of_mem {M : Model U} {k v : U} : ∀ {ps : List (U × U)}, (ps.map Prod.fst).Nodup → (k, v) ∈ ps →
    M.lookup ps k = v
  | (k', v') :: ps, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold lookup; simp only [List.foldr_cons]
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact cond_pos (holds_eq.2 rfl) _ _
    · have hk : k ≠ k' := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      rw [cond_neg (fun e => hk (holds_eq.1 e))]
      exact lookup_of_mem hn.2 hm

variable {M : Model U} (h : M.Axioms)
include h

theorem holds_mem_subsetOf {y S : U} {P : U → U} :
    M.holds (M.mem y (M.subsetOf S P)) ↔ M.holds (M.mem y S) ∧ M.holds (P y) :=
  holds_subsetOf h

theorem holds_mem_setOfAll {y S : U} {e : U → U} :
    M.holds (M.mem y (M.setOfAll S e)) ↔ ∃ x, M.holds (M.mem x S) ∧ y = e x := by
  rw [holds_iff.1 (h.setOfAll y S e), holds_Ex]; simp [holds_conj, holds_eq]

theorem holds_mem_SUBSET {A S : U} :
    M.holds (M.mem A (M.SUBSET S)) ↔ ∀ x, M.holds (M.mem x A) → M.holds (M.mem x S) := by
  rw [holds_iff.1 (h.SUBSET A S), holds_bAll]

theorem holds_mem_UNION {A S : U} :
    M.holds (M.mem A (M.UNION S)) ↔ ∃ B, M.holds (M.mem B S) ∧ M.holds (M.mem A B) := by
  rw [holds_iff.1 (h.UNION A S), holds_bEx]

/-- Extensionality: sets with the same members are equal. -/
theorem ext {A B : U} (hm : ∀ x, M.holds (M.mem x A) ↔ M.holds (M.mem x B)) : A = B := by
  apply holds_eq.1
  rw [holds_iff.1 (h.extension A B), holds_All]
  exact fun x => holds_iff.2 (hm x)

theorem not_mem_empty (a : U) : ¬ M.holds (M.mem a M.emptyset) := emptysetEmpty h a

/-- `upair(a, b)` is `{a, b}`. -/
theorem holds_mem_upair {z a b : U} : M.holds (M.mem z (M.upair a b)) ↔ z = a ∨ z = b := by
  unfold upair
  rw [holds_mem_setOfAll h]
  have e0 : M.holds (M.mem M.emptyset (M.SUBSET (M.SUBSET M.emptyset))) :=
    (holds_mem_SUBSET h).2 fun x hx => absurd hx (not_mem_empty h x)
  have e1 : M.holds (M.mem (M.SUBSET M.emptyset) (M.SUBSET (M.SUBSET M.emptyset))) :=
    (holds_mem_SUBSET h).2 fun _ hx => hx
  have h0 : M.holds (M.mem M.emptyset (M.SUBSET M.emptyset)) :=
    (holds_mem_SUBSET h).2 fun x hx => absurd hx (not_mem_empty h x)
  have ne : M.SUBSET M.emptyset ≠ M.emptyset := fun e => not_mem_empty h _ (e ▸ h0)
  constructor
  · rintro ⟨x, -, rfl⟩
    by_cases hx : x = M.emptyset
    · left; rw [cond_pos (holds_eq.2 hx)]
    · right; rw [cond_neg (fun e => hx (holds_eq.1 e))]
  · rintro (rfl | rfl)
    · exact ⟨_, e0, (cond_pos (holds_eq.2 rfl) _ _).symm⟩
    · exact ⟨_, e1, (cond_neg (fun e => ne (holds_eq.1 e)) _ _).symm⟩

theorem holds_mem_union {z A B : U} :
    M.holds (M.mem z (M.union A B)) ↔ M.holds (M.mem z A) ∨ M.holds (M.mem z B) := by
  unfold union
  rw [holds_mem_UNION h]
  constructor
  · rintro ⟨C, hC, hz⟩
    rcases (holds_mem_upair h).1 hC with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · rintro (hz | hz)
    · exact ⟨A, (holds_mem_upair h).2 (.inl rfl), hz⟩
    · exact ⟨B, (holds_mem_upair h).2 (.inr rfl), hz⟩

theorem holds_mem_addElt {z a A : U} :
    M.holds (M.mem z (M.addElt a A)) ↔ z = a ∨ M.holds (M.mem z A) := by
  unfold addElt
  rw [holds_mem_union h, holds_mem_upair h, or_self]

/-- `{a1, ..., an}` has just those members. -/
theorem holds_mem_enum {z : U} : ∀ {l : List U}, M.holds (M.mem z (M.enum l)) ↔ z ∈ l
  | [] => by simp [enum, not_mem_empty h z]
  | a :: l => by simp [enum, holds_mem_addElt h, holds_mem_enum (l := l)]

/-- Two enumerated sets are equal just where each element of one is one of the other. -/
theorem enum_eq_iff {l l' : List U} : M.enum l = M.enum l' ↔ ∀ z, z ∈ l ↔ z ∈ l' := by
  constructor
  · intro e z; rw [← holds_mem_enum h, ← holds_mem_enum h, e]
  · intro e; exact ext h fun z => by rw [holds_mem_enum h, holds_mem_enum h]; exact e z

theorem Fcn_apply {S : U} {e : U → U} {x : U} (hx : M.holds (M.mem x S)) : M.fapply (M.Fcn S e) x = e x :=
  holds_eq.1 (h.fapply x S e hx)

theorem DOMAIN_Fcn (S : U) (e : U → U) : M.DOMAIN (M.Fcn S e) = S := holds_eq.1 (h.DOMAIN S e)

theorem holds_mem_FuncSet {f S T : U} : M.holds (M.mem f (M.FuncSet S T)) ↔
    M.holds (M.isAFcn f) ∧ M.DOMAIN f = S ∧ ∀ x, M.holds (M.mem x S) → M.holds (M.mem (M.fapply f x) T) := by
  rw [holds_iff.1 (h.FuncSet f S T), holds_conj, holds_conj, holds_eq, holds_bAll]

/-- `[x \in S |-> e] \in [S -> T]` where each value is in `T`. -/
theorem Fcn_mem_FuncSet {S T : U} {e : U → U} (he : ∀ x, M.holds (M.mem x S) → M.holds (M.mem (e x) T)) :
    M.holds (M.mem (M.Fcn S e) (M.FuncSet S T)) :=
  (holds_mem_FuncSet h).2 ⟨h.fcnIsAFcn S e, DOMAIN_Fcn h S e, fun x hx => by rw [Fcn_apply h hx]; exact he x hx⟩

end Manyanlib.Ref.Spec.Model
