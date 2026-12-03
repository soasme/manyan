import Ref.Lazy

/-!
# Values written differently

`Ref/Walk.lean` relates the evaluator's answers over two contexts for the
same values. Here the values differ: a set or a function enumerated, and
its twin kept unevaluated. Results are related as values are (`Lift`):
where both are values, the values are twins; `Agree` is `Lift Eq`, and
`Lift.bind` takes related values to related continuations, the walk's
`bind` for two values.

`Twin` is the relation, recursive over nesting: a value and itself; a
set of atoms and a set kept unevaluated with the same members; a
function from atoms and one kept unevaluated with the same domain and
values; and enumerated sets whose members are twins one by one. The
evaluator's answers are related operator by operator: `=` with a twin
on the right (`equal_lift`), `\in` a family of twins (`mem_lift`), `\A`,
`\E` and `CHOOSE` over one (`all_twins` … `choose_twins`), and `f[a]`
(`apply_twin`). What remains is listed in `lean/README.md`.
-/
namespace Ref

/-- Two results related as values are, where both are values. -/
def Lift {α} (E : α → α → Prop) (a b : M α) : Prop := ∀ x y, a = .ok x → b = .ok y → E x y

namespace Lift
variable {α β : Type} {E : α → α → Prop} {F : β → β → Prop}

theorem agree {a b : M α} : Lift Eq a b ↔ Agree a b := Iff.rfl

theorem pure {x y : α} (h : E x y) : Lift E (Pure.pure x) (Pure.pure y) := by
  intro _ _ h1 h2; cases h1; cases h2; exact h

theorem bind {a b : M α} {f g : α → M β} (h : Lift E a b) (hf : ∀ x y, E x y → Lift F (f x) (g y)) :
    Lift F (a >>= f) (b >>= g) := by
  intro u v h1 h2
  cases ha : a <;> cases hb : b <;> simp only [ha, hb, Bind.bind, Except.bind] at h1 h2
  all_goals first | cases h1 | cases h2 | exact hf _ _ (h _ _ ha hb) u v h1 h2

theorem map {a b : M α} {f g : α → β} (h : Lift E a b) (hf : ∀ x y, E x y → F (f x) (g y)) :
    Lift F (f <$> a) (g <$> b) := by
  have e : ∀ (c : M α) (k : α → β), k <$> c = c >>= fun x => Pure.pure (k x) := fun c k => by
    cases c <;> rfl
  rw [e, e]
  exact h.bind fun x y hxy => Lift.pure (hf x y hxy)

end Lift

section
variable (χ : (Val → Prop) → Val) (w : World) (m : Nat)

/-- Twins one level deep, as the definition at depth `m + 3` compares them:
a value and itself, a set of atoms and a set kept unevaluated with the
same members, a function from atoms and one kept unevaluated with the
same domain mapping each key alike. -/
inductive Twin0 : Val → Val → Prop
  | same (v) : Twin0 v v
  | set {y s} : (∀ u ∈ y, u.atom) → (Val.lazy s).isSet → s.infinite = false →
      SameMembers (tie (.classical χ) w (m + 3)) (.set y) (.lazy s) → Twin0 (.set y) (.lazy s)
  | fcn {g D x e ρ σ} : (∀ p ∈ g, p.1.atom) → (Val.lazy D).isSet → D.infinite = false →
      SameMembers (tie (.classical χ) w (m + 2)) (.set (g.map Prod.fst)) (.lazy D) →
      (∀ p ∈ g, (tie (.classical χ) w (m + 2)).apply (.lazy (.fcn (.lazy D) x e ρ σ)) p.1 = .ok p.2) →
      Twin0 (.fcn g) (.lazy (.fcn (.lazy D) x e ρ σ))

/-- Twins at any nesting: twins one level deep, and enumerated sets whose
members are twins one by one. -/
inductive Twin : Val → Val → Prop
  | base {a b} : Twin0 χ w m a b → Twin a b
  | family {ps : List (Val × Val)} : (∀ p ∈ ps, Twin p.1 p.2) → Twin (.set (ps.map (·.1))) (.set (ps.map (·.2)))

end

/-- The values `v = A` is proved to answer alike for twins `A`: those of
`Probe`, and functions enumerated with distinct atoms as keys. -/
def Probe' (v : Val) : Prop :=
  Probe v ∨ ∃ h : List (Val × Val), v = .fcn h ∧ (∀ p ∈ h, p.1.atom) ∧ (h.map Prod.fst).Nodup

section
variable {χ : (Val → Prop) → Val} {w : World} {m : Nat}

/-- `v = f` for values of different kinds, one a function. -/
theorem equal_apart (c : Ctx) {v f : Val} (hv : v.isFcn = false) (hf : f.isFcn = true) (hs : f.isSet = false) :
    c.equal v f = c.O.apart "= between values of different kinds" ∧
      c.equal f v = c.O.apart "= between values of different kinds" := by
  cases v <;> cases f <;> simp_all [Ctx.equal, Val.isFcn, Val.isSet]

/-- `v = A` and `v = B`, for twins `A` and `B` one level deep. -/
theorem equal_lift {A B : Val} (h : Twin0 χ w m A B) {v} (hv : Probe' v) :
    Agree ((tie (.classical χ) w (m + 3)).equal v A) ((tie (.classical χ) w (m + 3)).equal v B) := by
  cases h with
  | same => exact Agree.refl
  | set hy hs hi hm =>
    rcases hv with hv | ⟨h, rfl, -⟩
    · exact equal_twin (n := m + 1) hy hs hi hm hv
    · rw [(equal_apart _ rfl rfl rfl).2, (equal_apart _ (isFcn_of_isSet hs) rfl rfl).2]
      exact Agree.refl
  | fcn hk hD hi hm happ =>
    rcases hv with hv | ⟨h, rfl, hh, hn⟩
    · have hvf : v.isFcn = false := by
        rcases hv with hv | ⟨x, rfl, -⟩ | ⟨u, rfl, hu, -⟩ | ⟨x, rfl, -⟩
        · cases v <;> simp_all [Val.atom, Val.isFcn]
        · rfl
        · exact isFcn_of_isSet hu
        · rfl
      rw [(equal_apart _ hvf rfl rfl).1, (equal_apart _ hvf rfl rfl).1]
      exact Agree.refl
    · exact equal_fcn_twin (n := m) hk happ hD hi hm rfl hh hn


/-- `v \in {A1, ..., Ak}` and `v \in {B1, ..., Bk}`, for `Ai` and `Bi`
twins one level deep. -/
theorem mem_lift {ps : List (Val × Val)} (h : ∀ p ∈ ps, Twin0 χ w m p.1 p.2) {v} (hv : Probe' v) :
    Agree ((tie (.classical χ) w (m + 5)).mem v (.set (ps.map (·.1))))
      ((tie (.classical χ) w (m + 5)).mem v (.set (ps.map (·.2)))) := by
  show Agree (anyOf ((ps.map (·.1)).map ((tie (.classical χ) w (m + 3)).equal v)))
    (anyOf ((ps.map (·.2)).map ((tie (.classical χ) w (m + 3)).equal v)))
  rw [List.map_map, List.map_map]
  exact Agree.rel.anyOf (Agree.rel.forall₂_map fun p hp => equal_lift (h p hp) hv)

/-- `\A x \in S : P` over twins at any nesting, where `P` answers alike on
each pair of members. -/
theorem all_lift (c : Ctx) {ps : List (Val × Val)} {p : Val → M Bool}
    (hp : ∀ q ∈ ps, Agree (p q.1) (p q.2)) :
    Agree (c.all (.set (ps.map (·.1))) p) (c.all (.set (ps.map (·.2))) p) :=
  all_twins _ _ c hp

end

end Ref
