import Ref.Spec.Sets
import Ref.Sem

/-!
# Ref's values in a model

`M.ofVal ι v` is the element of the model `M` a value `v` of ref's stands
for, a model value `m` for `ι m`: a Boolean, an integer, a string, the set
of its elements, the function of its graph. A value that keeps an
expression unevaluated is not one here yet.

Where ref finds two values equal (`Val.feq`), they are equal in every
model (`feq_sound`), of values whose functions map no element twice
(`Wf`): ref builds a function only after deciding its keys apart.
-/
namespace Ref.Spec.Model
variable {U : Type _} (M : Model U) (ι : _root_.String → U)

/-- The value a function of graph `ps` takes at `x`: that of the first key `x` is. -/
def lookup (ps : List (U × U)) (x : U) : U :=
  ps.foldr (fun p r => M.cond (M.eq x p.1) p.2 r) M.emptyset

def ofVal : Val → U
  | .bool b => if b then M.TRUE else M.FALSE
  | .int n => M.ofInt n
  | .str s => M.str s
  | .model m => ι m
  | .set l => M.enum (l.map ofVal)
  | .fcn g => M.Fcn (M.enum (g.map fun p => ofVal p.1)) (M.lookup (g.map fun p => (ofVal p.1, ofVal p.2)))
  | .lazy _ => M.emptyset
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ g›; rcases p with ⟨_, _⟩; simp at *; omega)

/-- Each function in the value maps no element of the model twice. -/
def Wf : Val → Prop
  | .set l => ∀ a, (h : a ∈ l) → Wf a
  | .fcn g => (∀ p, (h : p ∈ g) → Wf p.1 ∧ Wf p.2) ∧ (g.map fun p => M.ofVal ι p.1).Nodup
  | _ => True
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem h; omega)
    | (have := List.sizeOf_lt_of_mem h; rcases p with ⟨_, _⟩; simp at *; omega)

variable {M ι}

theorem lookup_of_mem {k v : U} : ∀ {ps : List (U × U)}, (ps.map Prod.fst).Nodup → (k, v) ∈ ps →
    M.lookup ps k = v
  | (k', v') :: ps, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold lookup; simp only [List.foldr_cons]
    rcases List.mem_cons.1 hm with he | hm
    · cases he; exact cond_pos (holds_eq.2 rfl) _ _
    · have hk : k ≠ k' := fun e => hn.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hm)
      rw [cond_neg (fun e => hk (holds_eq.1 e))]
      exact lookup_of_mem hn.2 hm

@[simp] theorem ofVal_set (l : List Val) : M.ofVal ι (.set l) = M.enum (l.map (M.ofVal ι)) := by
  rw [ofVal]
@[simp] theorem ofVal_fcn (g : List (Val × Val)) : M.ofVal ι (.fcn g) =
    M.Fcn (M.enum (g.map fun p => M.ofVal ι p.1)) (M.lookup (g.map fun p => (M.ofVal ι p.1, M.ofVal ι p.2))) := by
  rw [ofVal]
theorem wf_set {l : List Val} : M.Wf ι (.set l) ↔ ∀ a ∈ l, M.Wf ι a := by rw [Wf]
theorem wf_fcn {g : List (Val × Val)} : M.Wf ι (.fcn g) ↔
    (∀ p ∈ g, M.Wf ι p.1 ∧ M.Wf ι p.2) ∧ (g.map fun p => M.ofVal ι p.1).Nodup := by rw [Wf]

theorem lookup_ofVal {g : List (Val × Val)} {p : Val × Val} (hn : (g.map fun p => M.ofVal ι p.1).Nodup)
    (hp : p ∈ g) : M.lookup (g.map fun p => (M.ofVal ι p.1, M.ofVal ι p.2)) (M.ofVal ι p.1) = M.ofVal ι p.2 :=
  lookup_of_mem (by rw [List.map_map]; exact hn) (List.mem_map_of_mem (f := fun p => (M.ofVal ι p.1, M.ofVal ι p.2)) hp)

variable (h : M.Axioms)
include h

theorem Fcn_apply {S : U} {e : U → U} {x : U} (hx : M.holds (M.mem x S)) : M.fapply (M.Fcn S e) x = e x :=
  holds_eq.1 (h.fapply x S e hx)

theorem DOMAIN_Fcn (S : U) (e : U → U) : M.DOMAIN (M.Fcn S e) = S := holds_eq.1 (h.DOMAIN S e)

/-- What ref finds equal is equal in every model. -/
theorem feq_sound : ∀ {v w : Val}, M.Wf ι v → M.Wf ι w → v.feq w = true → M.ofVal ι v = M.ofVal ι w
  | .bool _, .bool _, _, _, e | .int _, .int _, _, _, e | .str _, .str _, _, _, e
  | .model _, .model _, _, _, e => by simp [Val.feq] at e; rw [e]
  | .set x, .set y, hv, hw, e => by
    simp [Val.feq] at e
    rw [wf_set] at hv hw
    rw [ofVal_set, ofVal_set, enum_eq_iff h]
    intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, e'⟩ := e.1 a ha
      exact ⟨b, hb, (feq_sound (hv a ha) (hw b hb) e').symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, ha, e'⟩ := e.2 b hb
      exact ⟨a, ha, feq_sound (hv a ha) (hw b hb) e'⟩
  | .fcn x, .fcn y, hv, hw, e => by
    simp [Val.feq] at e
    rw [wf_fcn] at hv hw
    have dom : M.enum (x.map fun p => M.ofVal ι p.1) = M.enum (y.map fun p => M.ofVal ι p.1) := by
      rw [enum_eq_iff h]
      intro z; simp only [List.mem_map]
      constructor
      · rintro ⟨⟨a, a'⟩, ha, rfl⟩
        obtain ⟨b, ⟨b', hb⟩, e'⟩ := e.1.1 a a' ha
        exact ⟨(b, b'), hb, (feq_sound (hv.1 _ ha).1 (hw.1 _ hb).1 e').symm⟩
      · rintro ⟨⟨b, b'⟩, hb, rfl⟩
        obtain ⟨a, ⟨a', ha⟩, e'⟩ := e.1.2 b b' hb
        exact ⟨(a, a'), ha, feq_sound (hv.1 _ ha).1 (hw.1 _ hb).1 e'⟩
    rw [ofVal_fcn, ofVal_fcn]
    apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) (h.fcnIsAFcn _ _)
    · rw [DOMAIN_Fcn h, DOMAIN_Fcn h, dom]; exact holds_eq.2 rfl
    · rw [holds_bAll, DOMAIN_Fcn h]
      intro z hz
      have hz' := hz
      rw [holds_mem_enum h, List.mem_map] at hz'
      obtain ⟨⟨b, b'⟩, hb, rfl⟩ := hz'
      obtain ⟨a, ⟨a', ha⟩, e1⟩ := e.1.2 b b' hb
      have k := feq_sound (hv.1 _ ha).1 (hw.1 _ hb).1 e1
      have e2 : a'.feq b' = true := (e.2 a a' ha b b' hb).resolve_left (by simp [e1])
      have v := feq_sound (hv.1 _ ha).2 (hw.1 _ hb).2 e2
      apply holds_eq.2
      rw [Fcn_apply h (dom ▸ hz), Fcn_apply h hz]
      simp only at k ⊢
      rw [← k, lookup_ofVal hv.2 ha, k, lookup_ofVal hw.2 hb]
      exact v
  | .bool _, .int _, _, _, e | .bool _, .str _, _, _, e | .bool _, .model _, _, _, e
  | .bool _, .set _, _, _, e | .bool _, .fcn _, _, _, e | .bool _, .lazy _, _, _, e
  | .int _, .bool _, _, _, e | .int _, .str _, _, _, e | .int _, .model _, _, _, e
  | .int _, .set _, _, _, e | .int _, .fcn _, _, _, e | .int _, .lazy _, _, _, e
  | .str _, .bool _, _, _, e | .str _, .int _, _, _, e | .str _, .model _, _, _, e
  | .str _, .set _, _, _, e | .str _, .fcn _, _, _, e | .str _, .lazy _, _, _, e
  | .model _, .bool _, _, _, e | .model _, .int _, _, _, e | .model _, .str _, _, _, e
  | .model _, .set _, _, _, e | .model _, .fcn _, _, _, e | .model _, .lazy _, _, _, e
  | .set _, .bool _, _, _, e | .set _, .int _, _, _, e | .set _, .str _, _, _, e
  | .set _, .model _, _, _, e | .set _, .fcn _, _, _, e | .set _, .lazy _, _, _, e
  | .fcn _, .bool _, _, _, e | .fcn _, .int _, _, _, e | .fcn _, .str _, _, _, e
  | .fcn _, .model _, _, _, e | .fcn _, .set _, _, _, e | .fcn _, .lazy _, _, _, e
  | .lazy _, .bool _, _, _, e | .lazy _, .int _, _, _, e | .lazy _, .str _, _, _, e
  | .lazy _, .model _, _, _, e | .lazy _, .set _, _, _, e | .lazy _, .fcn _, _, _, e
  | .lazy _, .lazy _, _, _, e => by simp [Val.feq] at e
termination_by v w => sizeOf v + sizeOf w
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ x›; have := List.sizeOf_lt_of_mem ‹_ ∈ y›; omega)
    | (have := List.sizeOf_lt_of_mem ‹(_, _) ∈ x›; have := List.sizeOf_lt_of_mem ‹(_, _) ∈ y›
       simp only [Prod.mk.sizeOf_spec] at *; omega)

end Ref.Spec.Model