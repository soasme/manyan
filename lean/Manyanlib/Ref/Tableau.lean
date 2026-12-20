import Manyanlib.Ref.Check

/-!
# The tableau's steps

`number` numbers a formula by its subformulas, each operand before the
formula it is of (`number_spec`). `expand` lists the ways a step can meet
obligations so numbered. Where a behavior satisfies the obligations, one
of the ways is met by its first step (`expand_complete`): its atoms hold
of the step, what it leaves to the next step holds from the next state on,
and each `<>` it puts off is not met now. So a behavior that satisfies a
formula meets one of its ways at each step (`tableau_first`,
`tableau_next`). Where the search of the product with the state graph
finds no fair cycle, and what it built checks, no behavior of the graph
satisfies the formula (`tableau_none`).
-/
namespace Manyanlib.Ref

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

theorem mem_insertSorted_of_mem {x j : Nat} : ∀ {l : List Nat}, j ∈ l → j ∈ insertSorted x l
  | [], h => nomatch h
  | y :: ys, h => by
    unfold insertSorted
    split
    · exact .tail _ h
    · split
      · exact h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .head _
        · exact .tail _ (mem_insertSorted_of_mem h)

/-- Where `val` says of each atom what holds of `b`'s first step, so does
`nowHolds`. -/
theorem nowHolds_sound {val : Nat → Option Bool} (hv : ∀ i, val i = some true → HoldsAt ns I b i) :
    ∀ i, nowHolds ns val i = true → ∀ f, Rep ns i f → f.Sat I b := by
  intro i
  induction i using nowHolds.induct ns with
  | case1 i a pos hy =>
    intro h f hr
    rw [nowHolds, hy] at h
    obtain ⟨f', r', s'⟩ := hv i (by simpa using h)
    have e1 : f' = .atom a pos := by cases r' <;> simp_all
    have e2 : f = .atom a pos := by cases hr <;> simp_all
    rwa [e1, ← e2] at s'
  | case2 i hy => intro _ f hr; cases hr <;> simp_all [Ltl.Sat]
  | case3 i a c hy hlt ih1 ih2 =>
    intro h f hr
    rw [nowHolds, hy] at h; simp only [dite_eq_left hlt, Bool.and_eq_true] at h
    obtain ⟨f1, f2, rfl, h1, h2⟩ := rep_and ns hr hy
    exact ⟨ih1 h.1 _ h1, ih2 h.2 _ h2⟩
  | case4 i a c hy hlt => intro h; rw [nowHolds, hy] at h; simp [hlt] at h
  | case5 i a c hy hlt ih1 ih2 =>
    intro h f hr
    rw [nowHolds, hy] at h; simp only [dite_eq_left hlt, Bool.or_eq_true] at h
    obtain ⟨f1, f2, rfl, h1, h2⟩ := rep_or ns hr hy
    exact h.elim (fun h => .inl (ih1 h _ h1)) fun h => .inr (ih2 h _ h2)
  | case6 i a c hy hlt => intro h; rw [nowHolds, hy] at h; simp [hlt] at h
  | case7 i h1 h2 h3 h4 =>
    intro h
    rw [nowHolds] at h
    split at h <;> simp_all

/-- Where `b` satisfies the obligations `todo`, and `val` says of each atom
what holds of `b`'s first step, that step meets one of the ways `expandAt`
lists, from a way it meets. -/
theorem expandAt_complete (val : Nat → Option Bool)
    (hv : ∀ i, (val i = some true → HoldsAt ns I b i) ∧ (val i = some false → ¬ HoldsAt ns I b i)) :
    ∀ todo w, (∀ j ∈ todo, HoldsAt ns I b j) → Way.Met ns I b w →
    ∃ w' ∈ expandAt ns val todo w, Way.Met ns I b w' := by
  intro todo w
  induction todo, w using expandAt.induct ns val with
  | case1 w => intro _ hw; exact ⟨w, by simp [expandAt], hw⟩
  | case2 w y ys a pos hy hf =>
    intro ht _
    exact absurd (ht y (.head _)) ((hv y).2 (by simpa using hf))
  | case3 w y ys a pos hy hf ih =>
    intro ht hw
    rw [expandAt, hy]; simp only [hf]
    refine ih (fun j hj => ht j (.tail _ hj)) ⟨fun j hj => ?_, hw.next, hw.deferred⟩
    rcases mem_insertSorted hj with rfl | hj
    · exact ht j (.head _)
    · exact hw.atoms j hj
  | case4 w y ys hy ih =>
    intro ht hw
    rw [expandAt, hy]; simp only
    exact ih (fun j hj => ht j (.tail _ hj)) hw
  | case5 w y ys hy =>
    intro ht _
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    cases hr <;> simp_all [Ltl.Sat]
  | case6 w y ys a c hy hlt ih =>
    intro ht hw
    rw [expandAt, hy]; simp only [dite_eq_left hlt]
    obtain ⟨f, hr, hs⟩ := ht y (.head _)
    obtain ⟨f1, f2, rfl, h1, h2⟩ := rep_and ns hr hy
    refine ih (fun j hj => ?_) hw
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨f1, h1, hs.1⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨f2, h2, hs.2⟩
    · exact ht j (.tail _ hj)
  | case7 w y ys a c hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case8 w y ys a c hy hlt ih1 ih2 =>
    intro ht hw
    rw [expandAt, hy]; simp only [dite_eq_left hlt]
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
  | case9 w y ys a c hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case10 w y ys a hy hlt ih =>
    intro ht hw
    rw [expandAt, hy]; simp only [dite_eq_left hlt]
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
  | case11 w y ys a hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt
  | case12 w y ys a hy hlt hn ih =>
    intro ht hw
    rw [expandAt, hy]; simp only [dite_eq_left hlt, hn, ite_true]
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    obtain ⟨f1, rfl, h1⟩ := rep_eventually ns hr hy
    refine ih (fun j hj => ?_) hw
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ⟨f1, h1, nowHolds_sound ns I b (fun i h => (hv i).1 h) j hn f1 h1⟩
    · exact ht j (.tail _ hj)
  | case13 w y ys a hy hlt hn ih1 ih2 =>
    intro ht hw
    rw [expandAt, hy]; simp only [dite_eq_left hlt, hn]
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
      obtain ⟨w', hw', hm⟩ := ih2 (fun j hj => ht j (.tail _ hj)) (by
        split
        · exact ⟨hm0.atoms, fun j hj => hm0.next j (mem_insertSorted_of_mem hj), hm0.deferred⟩
        · exact hm0)
      exact ⟨w', List.mem_append_right _ hw', hm⟩
  | case14 w y ys a hy hlt =>
    intro ht _
    obtain ⟨f, hr, _⟩ := ht y (.head _)
    have := rep_lt ns hr
    rw [hy] at this
    exact absurd this hlt

/-- Where `b` satisfies the obligations `todo`, `b`'s first step meets one
of the ways `expand` lists, from a way it meets. -/
theorem expand_complete (todo w) (ht : ∀ j ∈ todo, HoldsAt ns I b j) (hw : Way.Met ns I b w) :
    ∃ w' ∈ expand ns todo w, Way.Met ns I b w' :=
  expandAt_complete ns I b _ (fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩) todo w ht hw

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

/-! ## No behavior, checked

`satisfiable` searches the product of the state graph and the tableau
for a fair cycle. Where it finds none, `checkNone` checks what it built,
and `tableau_none` shows that then no behavior of the graph satisfies the
formula: a behavior that did would run through the product (by
`expand_complete`, step after step), keep from some step on to one rank
(no edge rises), and so put off the `<>` that rank's edges all put off at
every step from there, though the `<>` holds. -/

/-- A node is one formula. -/
theorem rep_unique {ns : Array Node} {j f f'} (h : Rep ns j f) (h' : Rep ns j f') : f = f' := by
  induction h generalizing f' with
  | atom e => cases h' <;> simp_all
  | tt e => cases h' <;> simp_all
  | ff e => cases h' <;> simp_all
  | and e _ _ _ _ ih1 ih2 =>
    cases h' with
    | and e' _ _ r1 r2 => rw [e] at e'; cases e'; rw [ih1 r1, ih2 r2]
    | _ => simp_all
  | or e _ _ _ _ ih1 ih2 =>
    cases h' with
    | or e' _ _ r1 r2 => rw [e] at e'; cases e'; rw [ih1 r1, ih2 r2]
    | _ => simp_all
  | always e _ _ ih =>
    cases h' with
    | always e' _ r1 => rw [e] at e'; cases e'; rw [ih r1]
    | _ => simp_all
  | eventually e _ _ ih =>
    cases h' with
    | eventually e' _ r1 => rw [e] at e'; cases e'; rw [ih r1]
    | _ => simp_all

theorem mem_insertSorted_self (x : Nat) : ∀ l, x ∈ insertSorted x l
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    split
    · exact .head _
    · split
      · next h => rw [beq_iff_eq.1 h]; exact .head _
      · exact .tail _ (mem_insertSorted_self x ys)

/-- `j` is left to the next step by `next`: itself, or a `[]` of it. -/
def Kept (ns : Array Node) (next : List Nat) (j : Nat) : Prop := j ∈ next ∨ ∃ i ∈ next, ns[i]!.always? = some j

theorem Kept.mono {ns : Array Node} {l l' : List Nat} {j} (h : Kept ns l j) (hl : ∀ x ∈ l, x ∈ l') : Kept ns l' j :=
  h.imp (hl j) fun ⟨i, hi, e⟩ => ⟨i, hl i hi, e⟩

/-- A `<>` a way puts off it also leaves to the next step, or a `[]` of it. -/
theorem expandAt_deferred (ns : Array Node) (val : Nat → Option Bool) : ∀ todo w, (∀ j ∈ w.deferred, Kept ns w.next j) →
    ∀ w' ∈ expandAt ns val todo w, ∀ j ∈ w'.deferred, Kept ns w'.next j := by
  intro todo w
  induction todo, w using expandAt.induct ns val with
  | case1 w => intro h w' hw'; simp [expandAt] at hw'; subst hw'; exact h
  | case2 w y ys a pos hy hf => intro _ w' hw'; rw [expandAt, hy] at hw'; simp [hf] at hw'
  | case3 w y ys a pos hy hf ih => intro h; rw [expandAt, hy]; simp only [hf]; exact ih h
  | case4 w y ys hy ih => intro h; rw [expandAt, hy]; exact ih h
  | case5 w y ys hy => intro _ w' hw'; rw [expandAt, hy] at hw'; cases hw'
  | case6 w y ys a c hy hlt ih => intro h; rw [expandAt, hy]; simp only [dite_eq_left hlt]; exact ih h
  | case7 w y ys a c hy hlt => intro _ w' hw'; rw [expandAt, hy] at hw'; simp [hlt] at hw'
  | case8 w y ys a c hy hlt ih1 ih2 =>
    intro h w' hw'
    rw [expandAt, hy] at hw'; simp only [dite_eq_left hlt] at hw'
    rcases List.mem_append.1 hw' with hw' | hw'
    · exact ih1 h w' hw'
    · exact ih2 h w' hw'
  | case9 w y ys a c hy hlt => intro _ w' hw'; rw [expandAt, hy] at hw'; simp [hlt] at hw'
  | case10 w y ys a hy hlt ih =>
    intro h; rw [expandAt, hy]; simp only [dite_eq_left hlt]
    exact ih fun j hj => (h j hj).mono fun _ h => mem_insertSorted_of_mem h
  | case11 w y ys a hy hlt => intro _ w' hw'; rw [expandAt, hy] at hw'; simp [hlt] at hw'
  | case12 w y ys a hy hlt hn ih =>
    intro h; rw [expandAt, hy]; simp only [dite_eq_left hlt, hn, ite_true]; exact ih h
  | case13 w y ys a hy hlt hn ih1 ih2 =>
    intro h w' hw'
    rw [expandAt, hy] at hw'; simp only [dite_eq_left hlt, hn] at hw'
    rcases List.mem_append.1 hw' with hw' | hw'
    · exact ih1 h w' hw'
    · refine ih2 (fun j hj => ?_) w' hw'
      dsimp only
      split
      · next hk =>
        rcases mem_insertSorted hj with rfl | hj
        · obtain ⟨i, hi, e⟩ := List.any_eq_true.1 hk
          exact .inr ⟨i, hi, beq_iff_eq.1 e⟩
        · exact h j hj
      · rcases mem_insertSorted hj with rfl | hj
        · exact .inl (mem_insertSorted_self _ _)
        · exact (h j hj).mono fun _ h => mem_insertSorted_of_mem h
  | case14 w y ys a hy hlt => intro _ w' hw'; rw [expandAt, hy] at hw'; simp [hlt] at hw'

theorem allM_true {α : Type} {f : α → M Bool} {l : List α} (h : l.allM f = .ok true) :
    ∀ x ∈ l, f x = .ok true := by
  simpa using allM_ok h

theorem allM_of {α} {f : α → M Bool} : ∀ {l : List α}, (∀ x ∈ l, f x = .ok true) → l.allM f = .ok true
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.allM, bind, Except.bind, h a (.head _)]
    exact allM_of fun x hx => h x (.tail _ hx)

/-- A sequence of numbers that never rises is constant from some point on. -/
theorem stable : ∀ v (r : Nat → Nat), r 0 = v → (∀ k, r (k + 1) ≤ r k) → ∃ K, ∀ k ≥ K, r k = r K := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro r h0 hr
    have mono : ∀ k m, r (k + m) ≤ r k := by
      intro k m
      induction m with
      | zero => exact Nat.le_refl _
      | succ m ihm => exact Nat.le_trans (hr _) ihm
    by_cases hc : ∀ k, r k = r 0
    · exact ⟨0, fun k _ => hc k⟩
    · simp only [Classical.not_forall] at hc
      obtain ⟨k, hk⟩ := hc
      have hlt : r k < v := by have := mono 0 k; simp at this; omega
      obtain ⟨K, hK⟩ := ih (r k) hlt (fun m => r (k + m)) rfl (fun m => by
        simpa [Nat.add_assoc] using hr (k + m))
      refine ⟨k + K, fun m hm => ?_⟩
      have := hK (m - k) (by omega)
      simpa [show k + (m - k) = m by omega] using this

section
variable (c : Ctx) (g : Graph) (ns : Array Node) (root : Nat) (find : Nat × List Nat → Option Nat)
  (nodes : Array (Nat × List Nat)) (edges : Array (List (Nat × List Nat))) (comp : Array Nat)
  (block : Array (Option Nat))

/-- What `checkNone` checks, as propositions. -/
theorem mapM_ok_mem {α β} {f : α → M β} : ∀ {l : List α} {r}, l.mapM f = .ok r → ∀ x ∈ l, ∃ v, f x = .ok v
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    rcases ea : f a with err | b
    · rw [ea] at h; cases h
    · rcases el : l.mapM f with err | r'
      · rw [ea, el] at h; cases h
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨b, ea⟩
        · exact mapM_ok_mem el x hx

/-- What `rowVal` says of a node, of the row of a step: an atom's answer there. -/
theorem rowVal_spec {s t i v} (h : rowVal ns (ns.map (nodeAt c g s t)) i = some v) :
    ∃ e pos, ns[i]! = .atom e pos ∧ ∃ u, g.atom c e s t = .ok u ∧ (u == pos) = v := by
  unfold rowVal at h
  split at h
  · next e pos hy =>
    split at h
    · next u hu =>
      cases h
      have hi : i < ns.size := by
        rcases Nat.lt_or_ge i ns.size with hi | hi
        · exact hi
        · rw [Array.getElem?_eq_none (by simpa using hi)] at hu; cases hu
      rw [Array.getElem?_map, Array.getElem?_eq_getElem hi] at hu
      simp only [Option.map_some, Option.some.injEq] at hu
      rw [← getElem!_pos ns i hi, hy] at hu
      unfold nodeAt at hu
      simp only [bind, Except.bind, pure, Except.pure] at hu
      split at hu
      · cases hu
      · next x hx => cases hu; exact ⟨e, pos, hy, x, hx, rfl⟩
    · cases h
  · cases h

theorem checkNone_facts (h : checkNone c g ns root find nodes edges comp block = .ok true) :
    (∀ v < nodes.size, ∀ p ∈ edges[v]!, p.1 < nodes.size ∧ comp[p.1]! ≤ comp[v]! ∧
      (comp[p.1]! = comp[v]! → ∃ e, block[comp[v]!]! = some e ∧ e ∈ p.2)) ∧
    (∀ s ∈ g.init, ∃ i < nodes.size, nodes[i]! = (s, [root])) ∧
    (∀ i < nodes.size, ∀ t ∈ g.succ[nodes[i]!.1]!,
      ∀ w ∈ expandAt ns (rowVal ns (ns.map (nodeAt c g nodes[i]!.1 t))) nodes[i]!.2 ⟨[], [], []⟩,
      (∀ a ∈ w.atoms, ∀ e pos, ns[a]! = .atom e pos → g.atom c e nodes[i]!.1 t = .ok pos) →
      ∃ j < nodes.size, (j, w.deferred) ∈ edges[i]! ∧ nodes[j]! = (t, w.next)) ∧
    (∀ s < g.succ.size, ∀ t ∈ g.succ[s]!, ∀ i < ns.size, ∃ v, nodeAt c g s t ns[i]! = .ok v) := by
  unfold checkNone checkNoneWith naiveRows at h
  dsimp only at h
  split at h
  · cases h
  next hb =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hb
  obtain ⟨⟨_, hr⟩, ho⟩ := hb
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  obtain ⟨_, hrows, h⟩ := peel h
  refine ⟨fun v hv p hp => ?_, fun s hs => ?_, fun i hi t ht w hw hm => ?_, fun s hs t ht i hi => ?_⟩
  · have := List.all_eq_true.1 hr v (List.mem_range.2 hv)
    have := List.all_eq_true.1 this p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, fun he => ?_⟩
    rcases h3 with h3 | h3
    · exact absurd he h3
    · cases hb : block[comp[v]!]! with
      | none => rw [hb] at h3; cases h3
      | some e => rw [hb] at h3; exact ⟨e, rfl, List.elem_iff.1 (by simpa using h3)⟩
  · have := List.all_eq_true.1 ho s hs
    cases hf : find (s, [root]) with
    | none => rw [hf] at this; cases this
    | some i =>
      rw [hf] at this
      simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact ⟨i, this.1, this.2⟩
  · have hrow : (t, ns.map (nodeAt c g nodes[i]!.1 t)) ∈
        (g.succ.mapIdx fun s ts => ts.map fun t => (t, ns.map (nodeAt c g s t))).getD nodes[i]!.1 [] := by
      by_cases hs : nodes[i]!.1 < g.succ.size
      · rw [getElem!_pos g.succ _ hs] at ht
        simp only [Array.getD, Array.size_mapIdx, hs, dite_true, Array.getInternal_eq_getElem,
          Array.getElem_mapIdx]
        exact List.mem_map.2 ⟨t, ht, rfl⟩
      · rw [getElem!_neg g.succ _ hs] at ht; cases ht
    have h1 := allM_true (allM_true (allM_true h i (List.mem_range.2 hi)) _ hrow) w hw
    have hd : ∀ a, (ns.map (nodeAt c g nodes[i]!.1 t)).getD a (nodeAt c g nodes[i]!.1 t ns[a]!) =
        nodeAt c g nodes[i]!.1 t ns[a]! := fun a => by
      by_cases ha : a < ns.size
      · rw [Array.getD, dif_pos (by simpa using ha), Array.getInternal_eq_getElem, Array.getElem_map,
          getElem!_pos ns a ha]
      · rw [Array.getD, dif_neg (by simpa using ha)]
    simp only [hd] at h1
    simp only [bind, Except.bind, pure, Except.pure] at h1
    split at h1
    · cases h1
    next v hv =>
    have : v = true := by
      cases v with
      | true => rfl
      | false =>
        obtain ⟨a, ha, hf⟩ := allM_ok hv
        revert hf
        unfold nodeAt
        split
        · next e pos hy => simp [hm a ha e pos hy, bind, Except.bind, pure, Except.pure]
        · simp [pure, Except.pure]
    subst this
    simp only [Bool.not_true, Bool.false_or, Except.ok.injEq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h1
    obtain ⟨⟨j, d⟩, hjd, ⟨hd, hj⟩, hn⟩ := h1
    exact ⟨j, hj, hd ▸ hjd, hn⟩
  · have hr : (g.succ[s]!.map fun t => (t, ns.map (nodeAt c g s t))) ∈
        (g.succ.mapIdx fun s ts => ts.map fun t => (t, ns.map (nodeAt c g s t))).toList := by
      rw [getElem!_pos g.succ s hs]
      exact Array.mem_toList_iff.2 (Array.mem_iff_getElem.2 ⟨s, by simpa using hs, by simp⟩)
    obtain ⟨_, hr⟩ := mapM_ok_mem hrows _ hr
    obtain ⟨_, hr⟩ := mapM_ok_mem hr _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    obtain ⟨v, hv⟩ := mapM_ok_mem hr (nodeAt c g s t ns[i]!) (by
      rw [getElem!_pos ns i hi]; simpa using ⟨_, Array.getElem_mem hi, rfl⟩)
    exact ⟨v, hv⟩

/-- Where `checkNone` accepts what `satisfiable` built for `f`, no
behavior of `g` satisfies `f`, its atoms meaning what evaluation gives. -/
theorem tableau_none {f : Formula} (hroot : Rep ns root f)
    (hc : checkNone c g ns root find nodes edges comp block = .ok true)
    {b : Nat → Nat} (h0 : b 0 ∈ g.init) (hstep : ∀ k, b (k + 1) ∈ g.succ[b k]!) :
    ¬ f.Sat (fun a s t pos => g.atom c a s t = .ok pos) b := by
  classical
  intro hs
  obtain ⟨ranked, rooted, closed, -⟩ := checkNone_facts c g ns root find nodes edges comp block hc
  let I : Expr × Env → Nat → Nat → Bool → Prop := fun a s t pos => g.atom c a s t = .ok pos
  -- what each step says of the atoms, as `checkNone` reads it
  let V : Nat → Nat → Option Bool := fun k => rowVal ns (ns.map (nodeAt c g (b k) (b (k + 1))))
  have hV : ∀ k i, (V k i = some true → HoldsAt ns I (fun m => b (k + m)) i) ∧
      (V k i = some false → ¬ HoldsAt ns I (fun m => b (k + m)) i) := by
    intro k i
    refine ⟨fun h => ?_, fun h hh => ?_⟩
    · obtain ⟨e, pos, hy, u, hu, he⟩ := rowVal_spec c g ns h
      refine ⟨.atom e pos, .atom hy, ?_⟩
      simp only [Ltl.Sat, I, Nat.add_zero]
      rw [hu]; simpa using he
    · obtain ⟨e, pos, hy, u, hu, he⟩ := rowVal_spec c g ns h
      obtain ⟨f', hr, hsat⟩ := hh
      have : f' = .atom e pos := by cases hr <;> simp_all
      subst this
      simp only [Ltl.Sat, I, Nat.add_zero] at hsat
      rw [hu] at hsat; cases hsat; simp at he
  have ways : ∀ k o, (∀ j ∈ o, HoldsAt ns I (fun m => b (k + m)) j) →
      ∃ w ∈ expandAt ns (V k) o ⟨[], [], []⟩, Way.Met ns I (fun m => b (k + m)) w := fun k o h =>
    expandAt_complete ns I _ (V k) (hV k) o _ h ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  -- the obligations at each step, and the way the behavior meets them
  let W : Nat → List Nat → Way := fun k o =>
    if h : ∀ j ∈ o, HoldsAt ns I (fun m => b (k + m)) j then Classical.choose (ways k o h) else ⟨[], [], []⟩
  let O : Nat → List Nat := fun k => Nat.rec [root] (fun k o => (W k o).next) k
  have hO : ∀ k, ∀ j ∈ O k, HoldsAt ns I (fun m => b (k + m)) j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [List.mem_singleton.1 hj]
      exact ⟨f, hroot, by simpa using hs⟩
    | succ k ih =>
      intro j hj
      have hW := Classical.choose_spec (ways k (O k) ih)
      have e : O (k + 1) = (Classical.choose (ways k (O k) ih)).next := by
        show (W k (O k)).next = _
        simp only [W]; rw [dite_eq_left ih]
      rw [e] at hj
      have := hW.2.next j hj
      have hfun : (fun m => b (k + (1 + m))) = (fun m => b (k + 1 + m)) := by
        funext m; congr 1; omega
      simpa only [hfun] using this
  have hW : ∀ k, W k (O k) ∈ expandAt ns (V k) (O k) ⟨[], [], []⟩ ∧ Way.Met ns I (fun m => b (k + m)) (W k (O k)) := by
    intro k
    simp only [W]; rw [dite_eq_left (hO k)]
    exact Classical.choose_spec (ways k (O k) (hO k))
  -- the behavior's run through the product
  have adv : ∀ k i, i < nodes.size → nodes[i]! = (b k, O k) →
      ∃ j < nodes.size, (j, (W k (O k)).deferred) ∈ edges[i]! ∧ nodes[j]! = (b (k + 1), O (k + 1)) := by
    intro k i hi hn
    obtain ⟨hmem, hmet⟩ := hW k
    have := closed i hi (b (k + 1)) (by rw [hn]; exact hstep k) (W k (O k)) (by rw [hn]; exact hmem)
      (fun a ha e pos hy => by
        obtain ⟨f', hr, hsat⟩ := hmet.atoms a ha
        have : f' = .atom e pos := by cases hr <;> simp_all
        subst this
        rw [hn]
        simpa [Ltl.Sat, I] using hsat)
    exact this
  obtain ⟨i0, hi0, hn0⟩ := rooted (b 0) h0
  let P : Nat → Nat := fun k => Nat.rec i0 (fun k i =>
    if h : i < nodes.size ∧ nodes[i]! = (b k, O k) then Classical.choose (adv k i h.1 h.2) else 0) k
  have hP : ∀ k, P k < nodes.size ∧ nodes[P k]! = (b k, O k) := by
    intro k
    induction k with
    | zero => exact ⟨hi0, hn0⟩
    | succ k ih =>
      have := Classical.choose_spec (adv k (P k) ih.1 ih.2)
      have e : P (k + 1) = Classical.choose (adv k (P k) ih.1 ih.2) := dite_eq_left ih
      rw [e]
      exact ⟨this.1, this.2.2⟩
  have hE : ∀ k, (P (k + 1), (W k (O k)).deferred) ∈ edges[P k]! := by
    intro k
    have := Classical.choose_spec (adv k (P k) (hP k).1 (hP k).2)
    have e : P (k + 1) = Classical.choose (adv k (P k) (hP k).1 (hP k).2) := dite_eq_left (hP k)
    rw [e]
    exact this.2.1
  -- the ranks along it never rise, so settle
  have hr : ∀ k, comp[P (k + 1)]! ≤ comp[P k]! := fun k => (ranked (P k) (hP k).1 _ (hE k)).2.1
  obtain ⟨K, hK⟩ := stable _ (fun k => comp[P k]!) rfl hr
  have blocked : ∀ k ≥ K, ∃ e, block[comp[P K]!]! = some e ∧ e ∈ (W k (O k)).deferred := by
    intro k hk
    obtain ⟨e, he, hd⟩ := (ranked (P k) (hP k).1 _ (hE k)).2.2 (by
      have := hK (k + 1) (by omega); have := hK k hk; simp only at *; omega)
    exact ⟨e, by rw [← hK k hk]; exact he, hd⟩
  obtain ⟨e, he, hdK⟩ := blocked K (Nat.le_refl _)
  have always : ∀ k ≥ K, e ∈ (W k (O k)).deferred := by
    intro k hk
    obtain ⟨e', he', hd⟩ := blocked k hk
    rw [he] at he'; cases he'; exact hd
  -- that <> holds from step K + 1, though put off at every step from K
  obtain ⟨g0, r0, -⟩ := (hW K).2.deferred e hdK
  have hn : Kept ns (W K (O K)).next e :=
    expandAt_deferred ns (V K) _ _ (fun _ h => by simp at h) _ (hW K).1 e hdK
  have s1 : g0.eventually.Sat I (fun m => b (K + 1 + m)) := by
    rcases hn with hn | ⟨i, hi, ha⟩
    · obtain ⟨f1, r1, s1⟩ := hO (K + 1) e hn
      rwa [rep_unique r1 r0] at s1
    · obtain ⟨f1, r1, s1⟩ := hO (K + 1) i hi
      have hy : ns[i]! = .always e := by
        revert ha; cases ns[i]! <;> simp [Node.always?]
      obtain ⟨f2, rfl, r2⟩ := rep_always ns r1 hy
      rw [rep_unique r2 r0] at s1
      simpa using s1 0
  obtain ⟨i, hi⟩ := s1
  obtain ⟨g2, r2, n2⟩ := (hW (K + 1 + i)).2.deferred e (always _ (by omega))
  have : Ltl.eventually g0 = .eventually g2 := rep_unique r0 r2
  cases this
  apply n2
  have hfun : (fun m => b (K + 1 + i + m)) = (fun m => b (K + 1 + (i + m))) := by
    funext m; congr 1; omega
  rw [hfun]; exact hi

end

/-- The atoms of the formula a node numbers are among the nodes. -/
theorem Rep.atoms {ns : Array Node} : ∀ {i f}, Rep ns i f → i < ns.size →
    f.All fun a => ∃ j < ns.size, ∃ p, ns[j]! = .atom a p
  | _, _, .atom h, hi => ⟨_, hi, _, h⟩
  | _, _, .tt _, _ | _, _, .ff _, _ => trivial
  | _, _, .and _ ha hb ra rb, hi | _, _, .or _ ha hb ra rb, hi => ⟨ra.atoms (by omega), rb.atoms (by omega)⟩
  | _, _, .always _ ha ra, hi | _, _, .eventually _ ha ra, hi => ra.atoms (by omega)

/-- An atom of the current state alone has the same answer on each step
from a state. -/
theorem stateAtom_nodeAt {c : Ctx} {g : Graph} {n : Node} (hc : StateOnly c)
    (hd : c.w.defs.lookup "ENABLED" = none) (h : stateAtom n = true) (s t t' : Nat) :
    nodeAt c g s t n = nodeAt c g s t' n := by
  unfold stateAtom at h
  split at h
  · next A ρ pos =>
    simp only [Option.isNone_iff_eq_none] at h
    simp only [nodeAt, Graph.atom]
    rw [hc ρ A _ _ _ h hd]
  · cases h

/-- Each atom evaluated once from each state where it reads the current
state alone, the rows are those `nodeAt` gives. -/
theorem stepRows_eq {c : Ctx} {g : Graph} {ns : Array Node} (hs : StateOnly c) :
    stepRows c g ns = naiveRows c g ns := by
  unfold stepRows naiveRows
  simp only
  congr 1
  funext s ts
  refine List.map_congr_left fun t _ => ?_
  congr 1
  apply Array.ext (by simp)
  intro i h1 h2
  simp only [Array.getElem_mapIdx, Array.getElem_map]
  split
  · next v hv =>
    cases ts with
    | nil => simp at hv
    | cons t0 _ =>
      simp only [Array.getElem?_map] at hv
      rw [Array.getElem?_eq_getElem (by simpa using h2)] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      split at hv
      · next hb =>
        cases hv
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
        exact stateAtom_nodeAt hs hb.1 hb.2 s t0 t
      · cases hv
  · rfl

/-- Where `satisfiable` finds no behavior of `g` that satisfies `f`, there
is none, and each atom of `f` has a value on each step of `g`; of an atom
of the current state alone evaluated once from each state, where `c`
evaluates it so (`StateOnly`). -/
theorem satisfiable_none {c : Ctx} {g : Graph} {f : Formula} (hs : StateOnly c)
    (h : satisfiable c g f = .ok none) :
    (f.All fun a => ∀ s < g.succ.size, ∀ t ∈ g.succ[s]!, ∃ v, g.atom c a s t = .ok v) ∧
    ∀ {b : Nat → Nat}, b 0 ∈ g.init → (∀ k, b (k + 1) ∈ g.succ[b k]!) →
      ¬ f.Sat (fun a s t pos => g.atom c a s t = .ok pos) b := by
  unfold satisfiable at h
  rcases e : (number f).run #[] with ⟨root, ns⟩
  have hroot : Rep ns root f := by
    have := (number_spec f #[]).1
    rw [show number f #[] = (root, ns) from e] at this
    exact this
  simp only [e, bind, Except.bind] at h
  split at h
  · cases h
  next r hr =>
  cases r with
  | lasso => cases h
  | none find nodes edges comp block =>
    dsimp only at h
    split at h
    · cases h
    next v hv =>
    rw [stepRows_eq hs] at hv
    cases v with
    | false => simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      obtain ⟨-, -, -, hval⟩ := checkNone_facts c g ns root find nodes edges comp block hv
      refine ⟨?_, fun h0 hstep => tableau_none c g ns root find nodes edges comp block hroot hv h0 hstep⟩
      have hs := (number_spec f #[]).2.1
      rw [show number f #[] = (root, ns) from e] at hs
      refine Ltl.All.imp ?_ (hroot.atoms hs)
      rintro a ⟨j, hj, p, hp⟩ s hs t ht
      obtain ⟨v, hv⟩ := hval s hs t ht j hj
      rw [hp] at hv
      unfold nodeAt at hv
      rcases hga : g.atom c a s t with _ | u
      · simp [hga, bind, Except.bind] at hv
      · exact ⟨u, rfl⟩

end Manyanlib.Ref
