import Ref.Check

/-!
# The tableau's steps

`number` numbers a formula by its subformulas, each operand before the
formula it is of (`number_spec`). `expand` lists the ways a step can meet
obligations so numbered. Where a behavior satisfies the obligations, one
of the ways is met by its first step (`expand_complete`): its atoms hold
of the step, what it leaves to the next step holds from the next state on,
and each `<>` it puts off is not met now. So a behavior that satisfies a
formula meets one of its ways at each step (`tableau_first`,
`tableau_next`). This is the local half of the argument that the tableau
leaves out no behavior that violates a property; the other is its search
of the product with the state graph.
-/
namespace Ref

/-- Node `i` of `ns` is the formula `f`, its operands numbered before it. -/
inductive Rep (ns : Array Node) : Nat → Formula → Prop
  | atom {i a p} : ns[i]! = .atom a p → Rep ns i (.atom a p)
  | tt {i} : ns[i]! = .tt → Rep ns i .tt
  | ff {i} : ns[i]! = .ff → Rep ns i .ff
  | and {i a b f g} : ns[i]! = .and a b → a < i → b < i → Rep ns a f → Rep ns b g → Rep ns i (.and f g)
  | or {i a b f g} : ns[i]! = .or a b → a < i → b < i → Rep ns a f → Rep ns b g → Rep ns i (.or f g)
  | always {i a f} : ns[i]! = .always a → a < i → Rep ns a f → Rep ns i (.always f)
  | eventually {i a f} : ns[i]! = .eventually a → a < i → Rep ns a f → Rep ns i (.eventually f)

theorem push_lt {arr : Array Node} {x k} (h : k < arr.size) : (arr.push x)[k]! = arr[k]! := by
  rw [getElem!_pos (arr.push x) k (by simp; omega), getElem!_pos arr k h, Array.getElem_push_lt h]

theorem push_eq (arr : Array Node) (x) : (arr.push x)[arr.size]! = x := by
  rw [getElem!_pos (arr.push x) arr.size (by simp)]; simp

/-- A node reads only the nodes numbered up to it. -/
theorem rep_mono {ns ns' : Array Node} {j f} (hr : Rep ns j f) (h : ∀ k ≤ j, ns'[k]! = ns[k]!) :
    Rep ns' j f := by
  induction hr with
  | atom e => exact .atom (by rw [h _ (Nat.le_refl _), e])
  | tt e => exact .tt (by rw [h _ (Nat.le_refl _), e])
  | ff e => exact .ff (by rw [h _ (Nat.le_refl _), e])
  | and e ha hb _ _ iha ihb =>
    exact .and (by rw [h _ (Nat.le_refl _), e]) ha hb (iha fun k hk => h k (by omega))
      (ihb fun k hk => h k (by omega))
  | or e ha hb _ _ iha ihb =>
    exact .or (by rw [h _ (Nat.le_refl _), e]) ha hb (iha fun k hk => h k (by omega))
      (ihb fun k hk => h k (by omega))
  | always e ha _ ih => exact .always (by rw [h _ (Nat.le_refl _), e]) ha (ih fun k hk => h k (by omega))
  | eventually e ha _ ih =>
    exact .eventually (by rw [h _ (Nat.le_refl _), e]) ha (ih fun k hk => h k (by omega))

/-- What `number` gives: the formula's node, numbered after the nodes
before it, which it keeps. -/
theorem number_spec : ∀ (f : Formula) (arr : Array Node),
    Rep (number f arr).2 (number f arr).1 f ∧ (number f arr).1 < (number f arr).2.size ∧
    arr.size ≤ (number f arr).2.size ∧ ∀ k < arr.size, (number f arr).2[k]! = arr[k]!
  | .atom a p, arr => by
    unfold number
    simp only [bind, StateT.bind, pure, StateT.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    exact ⟨.atom (push_eq _ _), by simp, by simp, fun k hk => push_lt hk⟩
  | .tt, arr => by
    unfold number
    simp only [bind, StateT.bind, pure, StateT.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    exact ⟨.tt (push_eq _ _), by simp, by simp, fun k hk => push_lt hk⟩
  | .ff, arr => by
    unfold number
    simp only [bind, StateT.bind, pure, StateT.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
    exact ⟨.ff (push_eq _ _), by simp, by simp, fun k hk => push_lt hk⟩
  | .and f g, arr | .or f g, arr => by
    have hf := number_spec f arr
    rcases ef : number f arr with ⟨ra, a1⟩
    have hg := number_spec g a1
    rcases eg : number g a1 with ⟨rb, a2⟩
    rw [ef] at hf; rw [eg] at hg
    obtain ⟨r1, l1, p1, k1⟩ := hf
    obtain ⟨r2, l2, p2, k2⟩ := hg
    simp only at r1 l1 p1 k1 r2 l2 p2 k2
    all_goals
      unfold number
      simp only [bind, StateT.bind, pure, StateT.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        ef, eg]
      refine ⟨?_, by simp, by simp; omega, fun k hk => by rw [push_lt (by omega), k2 k (by omega), k1 k hk]⟩
    have m1 : ∀ x, Rep (a2.push x) ra f := fun _ =>
      rep_mono r1 fun k hk => by rw [push_lt (by omega), k2 k (by omega)]
    have m2 : ∀ x, Rep (a2.push x) rb g := fun _ => rep_mono r2 fun k hk => push_lt (by omega)
    first
    | exact .and (push_eq _ _) (by omega) l2 (m1 _) (m2 _)
    | exact .or (push_eq _ _) (by omega) l2 (m1 _) (m2 _)
  | .always f, arr | .eventually f, arr => by
    have hf := number_spec f arr
    rcases ef : number f arr with ⟨ra, a1⟩
    rw [ef] at hf
    obtain ⟨r1, l1, p1, k1⟩ := hf
    simp only at r1 l1 p1 k1
    all_goals
      unfold number
      simp only [bind, StateT.bind, pure, StateT.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ef]
      refine ⟨?_, by simp, by simp; omega, fun k hk => by rw [push_lt (by omega), k1 k hk]⟩
    have m1 : ∀ x, Rep (a1.push x) ra f := fun _ => rep_mono r1 fun k hk => push_lt (by omega)
    first
    | exact .always (push_eq _ _) l1 (m1 _)
    | exact .eventually (push_eq _ _) l1 (m1 _)

section
variable {σ : Type} (ns : Array Node) (I : Expr × Env → σ → σ → Bool → Prop) (b : Nat → σ)

/-- `j` is a formula `b` satisfies. -/
def HoldsAt (j : Nat) : Prop := ∃ f, Rep ns j f ∧ f.Sat I b

/-- A way `b`'s first step meets: its atoms hold of it, its obligations
for the next step hold from the next state on, and the `<>`s it puts off
are not met now. -/
structure Way.Met (w : Way) : Prop where
  atoms : ∀ j ∈ w.atoms, HoldsAt ns I b j
  next : ∀ j ∈ w.next, HoldsAt ns I (fun k => b (1 + k)) j
  deferred : ∀ j ∈ w.deferred, ∃ g, Rep ns j (.eventually g) ∧ ¬ g.Sat I b

theorem mem_insertSorted {x j : Nat} : ∀ {l : List Nat}, j ∈ insertSorted x l → j = x ∨ j ∈ l
  | [], h => by simp [insertSorted] at h; exact .inl h
  | y :: ys, h => by
    unfold insertSorted at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · exact .inl h
      · exact .inr h
    · split at h
      · exact .inr h
      · rcases List.mem_cons.1 h with h | h
        · exact .inr (h ▸ .head _)
        · rcases mem_insertSorted h with h | h
          · exact .inl h
          · exact .inr (.tail _ h)

/-- A node's operands are numbered before it. -/
theorem rep_lt {j f} (hr : Rep ns j f) : match ns[j]! with
    | .and a c | .or a c => a < j ∧ c < j
    | .always a | .eventually a => a < j
    | _ => True := by
  cases hr <;> simp_all

theorem rep_and {j a c f} (hr : Rep ns j f) (hy : ns[j]! = .and a c) :
    ∃ f1 f2, f = .and f1 f2 ∧ Rep ns a f1 ∧ Rep ns c f2 := by
  cases hr <;> simp_all <;> exact ⟨_, _, ⟨rfl, rfl⟩, by assumption, by assumption⟩

theorem rep_or {j a c f} (hr : Rep ns j f) (hy : ns[j]! = .or a c) :
    ∃ f1 f2, f = .or f1 f2 ∧ Rep ns a f1 ∧ Rep ns c f2 := by
  cases hr <;> simp_all <;> exact ⟨_, _, ⟨rfl, rfl⟩, by assumption, by assumption⟩

theorem rep_always {j a f} (hr : Rep ns j f) (hy : ns[j]! = .always a) :
    ∃ f1, f = .always f1 ∧ Rep ns a f1 := by
  cases hr <;> simp_all

theorem rep_eventually {j a f} (hr : Rep ns j f) (hy : ns[j]! = .eventually a) :
    ∃ f1, f = .eventually f1 ∧ Rep ns a f1 := by
  cases hr <;> simp_all

/-- Where `b` satisfies the obligations `todo`, `b`'s first step meets one
of the ways `expand` lists, from a way it meets. -/
theorem expand_complete : ∀ todo w, (∀ j ∈ todo, HoldsAt ns I b j) → Way.Met ns I b w →
    ∃ w' ∈ expand ns todo w, Way.Met ns I b w' := by
  intro todo w
  induction todo, w using expand.induct ns with
  | case1 w => intro _ hw; exact ⟨w, by simp [expand], hw⟩
  | case2 w y ys a pos hy ih =>
    intro ht hw
    rw [expand, hy]; simp only
    refine ih (fun j hj => ht j (.tail _ hj)) ⟨fun j hj => ?_, hw.next, hw.deferred⟩
    rcases mem_insertSorted hj with rfl | hj
    · exact ht j (.head _)
    · exact hw.atoms j hj
  | case3 w y ys hy ih =>
    intro ht hw
    rw [expand, hy]; simp only
    exact ih (fun j hj => ht j (.tail _ hj)) hw
  | case4 w y ys hy =>
    intro ht _
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    cases hr <;> simp_all [Ltl.Sat]
  | case5 w y ys a c hy hlt ih =>
    intro ht hw
    rw [expand, hy]; simp only [dite_eq_left hlt]
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    obtain ⟨f1, f2, rfl, h1, h2⟩ := rep_and ns hr hy
    refine ih (fun j hj => ?_) hw
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨f1, h1, hs.1⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨f2, h2, hs.2⟩
    · exact ht j (.tail _ hj)
  | case6 w y ys a c hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case7 w y ys a c hy hlt ih1 ih2 =>
    intro ht hw
    rw [expand, hy]; simp only [dite_eq_left hlt]
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    obtain ⟨f1, f2, rfl, h1, h2⟩ := rep_or ns hr hy
    rcases hs with hs | hs
    · obtain ⟨w', hw', hm⟩ := ih1 (fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨f1, h1, hs⟩
        · exact ht j (.tail _ hj)) hw
      exact ⟨w', List.mem_append_left _ hw', hm⟩
    · obtain ⟨w', hw', hm⟩ := ih2 (fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨f2, h2, hs⟩
        · exact ht j (.tail _ hj)) hw
      exact ⟨w', List.mem_append_right _ hw', hm⟩
  | case8 w y ys a c hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case9 w y ys a hy hlt ih =>
    intro ht hw
    rw [expand, hy]; simp only [dite_eq_left hlt]
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    obtain ⟨f1, rfl, h1⟩ := rep_always ns hr hy
    refine ih (fun j hj => ?_) ⟨hw.atoms, fun j hj => ?_, hw.deferred⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨f1, h1, by simpa using hs 0⟩
      · exact ht j (.tail _ hj)
    · rcases mem_insertSorted hj with rfl | hj
      · refine ⟨_, hr, fun i => ?_⟩
        have := hs (1 + i)
        simpa [Nat.add_assoc] using this
      · exact hw.next j hj
  | case10 w y ys a hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case11 w y ys a hy hlt ih1 ih2 =>
    intro ht hw
    rw [expand, hy]; simp only [dite_eq_left hlt]
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    obtain ⟨f1, rfl, h1⟩ := rep_eventually ns hr hy
    by_cases h0 : f1.Sat I b
    · obtain ⟨w', hw', hm⟩ := ih1 (fun j hj => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨f1, h1, h0⟩
        · exact ht j (.tail _ hj)) hw
      exact ⟨w', List.mem_append_left _ hw', hm⟩
    · obtain ⟨n, hn⟩ := hs
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        cases n with
        | zero => exact absurd (by simpa using hn) h0
        | succ n => omega⟩
      have hm0 : Way.Met ns I b
          { w with next := insertSorted y w.next, deferred := insertSorted y w.deferred } := by
        refine ⟨hw.atoms, fun j hj => ?_, fun j hj => ?_⟩
        · rcases mem_insertSorted hj with rfl | hj
          · exact ⟨_, hr, m, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hn⟩
          · exact hw.next j hj
        · rcases mem_insertSorted hj with rfl | hj
          · exact ⟨f1, hr, h0⟩
          · exact hw.deferred j hj
      obtain ⟨w', hw', hm⟩ := ih2 (fun j hj => ht j (.tail _ hj)) hm0
      exact ⟨w', List.mem_append_right _ hw', hm⟩
  | case12 w y ys a hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt

/-- Where a behavior satisfies `f`, its first step meets one of the ways
of `f`'s root, numbered as `satisfiable` numbers it; and the obligations
that way leaves hold from the next state on, so the same holds there, step
after step. -/
theorem tableau_first (f : Formula) (hs : f.Sat I b) :
    ∃ w ∈ expand (number f #[]).2 [(number f #[]).1] ⟨[], [], []⟩, Way.Met (number f #[]).2 I b w :=
  expand_complete _ I b _ _ (fun j hj => by
    rw [List.mem_singleton.1 hj]; exact ⟨f, (number_spec f #[]).1, hs⟩)
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-- The obligations a way met leaves to the next step are met there: one of
their ways is. -/
theorem tableau_next {w} (hw : Way.Met ns I b w) :
    ∃ w' ∈ expand ns w.next ⟨[], [], []⟩, Way.Met ns I (fun k => b (1 + k)) w' :=
  expand_complete ns I _ _ _ hw.next ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

end

end Ref
