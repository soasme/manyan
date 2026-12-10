import Ref.Tableau
import Ref.GenComplete

/-!
# The state graph

`graph` numbers the states of the search's levels by their places, and a
state reached, initial or a successor, by the number of the state found
with its key. Each run of the system the search explores is then a path
of the graph through the same states (`graph_path`), where keys tell
reachable states apart.
-/
namespace Ref

/-- The numbers `ids` gives: each the place of a state with the key, and
one for each key of a state numbered. -/
theorem ids_spec (vs : Array (Visit State (List State))) : ∀ (l : List Nat) (m : Std.HashMap (List (List Int)) Nat),
    (∀ k i, m[k]? = some i → i < vs.size ∧ stateKey vs[i]!.1 = k) → (∀ i ∈ l, i < vs.size) →
    (∀ k i, (l.foldl (fun m i => m.insert (stateKey vs[i]!.1) i) m)[k]? = some i →
      i < vs.size ∧ stateKey vs[i]!.1 = k) ∧
    (∀ j ∈ l, ∃ i, (l.foldl (fun m i => m.insert (stateKey vs[i]!.1) i) m)[stateKey vs[j]!.1]? = some i)
  | [], m, hm, _ => ⟨hm, fun _ h => nomatch h⟩
  | j :: l, m, hm, hl => by
    have hm' : ∀ k i, (m.insert (stateKey vs[j]!.1) j)[k]? = some i → i < vs.size ∧ stateKey vs[i]!.1 = k := by
      intro k i h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · next he => cases h; exact ⟨hl j (.head _), beq_iff_eq.1 he⟩
      · exact hm k i h
    obtain ⟨h1, h2⟩ := ids_spec vs l _ hm' fun i hi => hl i (.tail _ hi)
    refine ⟨h1, fun j' hj' => ?_⟩
    rcases List.mem_cons.1 hj' with rfl | hj'
    · -- the key stays numbered: inserting keeps every key
      have keep : ∀ (l : List Nat) (m : Std.HashMap (List (List Int)) Nat) (k : List (List Int)),
          (m[k]?).isSome → ((l.foldl (fun m i => m.insert (stateKey vs[i]!.1) i) m)[k]?).isSome := by
        intro l
        induction l with
        | nil => intro m k h; exact h
        | cons i l ih =>
          intro m k h
          refine ih _ k ?_
          rw [Std.HashMap.getElem?_insert]
          split
          · rfl
          · exact h
      simp only [List.foldl_cons]
      exact Option.isSome_iff_exists.1 (keep l _ _ (by rw [Std.HashMap.getElem?_insert_self]; rfl))
    · exact h2 j' hj'

/-- A run of the system `explore` searches, from an initial state and step
by step, is a path of the graph of its levels through the same states,
where keys tell reachable states apart. -/
theorem graph_path {next : State → M (List State × List State)} {fuel : Nat} {init : List State}
    {out : List (List (Visit State (List State)))}
    (h : explore stateKey next fuel init = .ok out) (hc : (searched next init).Cong stateKey)
    (hinj : ∀ s s', (searched next init).Reachable s → (searched next init).Reachable s' →
      stateKey s = stateKey s' → s = s')
    {run : Nat → State} (h0 : run 0 ∈ init) (hs : ∀ k, (searched next init).step (run k) (run (k + 1))) :
    ∃ b : Nat → Nat, b 0 ∈ (graph out).init ∧ (∀ k, b (k + 1) ∈ (graph out).succ[b k]!) ∧
      ∀ k, (graph out).states[b k]! = run k := by
  let vs := out.flatten.toArray
  let ids : Std.HashMap (List (List Int)) Nat :=
    (List.range vs.size).foldl (fun m i => m.insert (stateKey vs[i]!.1) i) {}
  let id (s : State) := ids.getD (stateKey s) 0
  have hg : graph out = Graph.mk (vs.map (·.1)) ((out.headD []).map (id ·.1)) (vs.map (·.2.1.map id)) := rfl
  obtain ⟨hids, hcov⟩ := ids_spec vs (List.range vs.size) {} (by simp) fun i hi => List.mem_range.1 hi
  -- each numbered state is a visit of some level
  have atOf : ∀ i < vs.size, ∃ k, At out k vs[i]! := by
    intro i hi
    have hv : vs[i]! ∈ out.flatten := by
      rw [getElem!_pos vs i hi]; simp [vs]
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact ⟨k, out[k], by simp [hk], hvl⟩
  have reach : ∀ k, (searched next init).Reach k (run k) := by
    intro k
    induction k with
    | zero => exact .init h0
    | succ k ih => exact .step ih (hs k)
  -- a reachable state's key is numbered, by a state it is
  have found : ∀ {s m}, (searched next init).Reach m s → ∀ {n v}, At out n v → stateKey v.1 = stateKey s →
      vs[id s]!.1 = s ∧ id s < vs.size := by
    intro s m hr n v hv e
    have hvf : v ∈ out.flatten := by
      obtain ⟨l, hl, hvl⟩ := hv
      exact List.mem_flatten.2 ⟨l, List.mem_of_getElem? hl, hvl⟩
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hvf
    have hj' : j < vs.size := by simpa [vs] using hj
    have hvj : vs[j]! = v := by rw [getElem!_pos vs j hj']; simpa [vs] using hjv
    obtain ⟨i, hi⟩ := hcov j (List.mem_range.2 hj')
    rw [hvj, e] at hi
    have hid : id s = i := by simp only [id, ids, Std.HashMap.getD_eq_getD_getElem?, hi, Option.getD_some]
    obtain ⟨hlt, hk⟩ := hids _ i hi
    rw [hid]
    refine ⟨?_, hlt⟩
    obtain ⟨k, hk'⟩ := atOf i hlt
    exact hinj _ _ ⟨k, (explore_sound h k _ hk').1⟩ ⟨m, hr⟩ hk
  have state : ∀ k, vs[id (run k)]!.1 = run k ∧ id (run k) < vs.size := by
    intro k
    obtain ⟨n, _, v, hv, e⟩ := explore_complete hc h (reach k)
    exact found (reach k) hv e
  refine ⟨fun k => id (run k), ?_, fun k => ?_, fun k => ?_⟩
  · -- initial: its key is in the first level
    obtain ⟨n, hn, v, hv, e⟩ := explore_complete hc h (reach 0)
    obtain rfl : n = 0 := by omega
    obtain ⟨l, hl, hvl⟩ := hv
    have : out.headD [] = l := by cases out with | nil => simp at hl | cons a _ => simpa using hl
    rw [hg]
    show id (run 0) ∈ (out.headD []).map (id ·.1)
    rw [this]
    have hid : id v.1 = id (run 0) := by simp only [id, e]
    exact hid ▸ List.mem_map_of_mem hvl
  · -- a step: its successor is among the visit's
    obtain ⟨hk, hlt⟩ := state k
    obtain ⟨lv, hlv⟩ := atOf _ hlt
    have hn := (explore_sound h lv _ hlv).2
    rw [hk] at hn
    obtain ⟨ts, x, hts, hmem⟩ := hs k
    rw [hts] at hn
    cases hn
    rw [hg]
    show id (run (k + 1)) ∈ (vs.map (·.2.1.map id))[id (run k)]!
    rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_map, ← getElem!_pos vs _ hlt]
    exact List.mem_map_of_mem hmem
  · rw [hg]
    show (vs.map (·.1))[id (run k)]! = run k
    obtain ⟨hk, hlt⟩ := state k
    rw [getElem!_pos _ _ (by simpa using hlt), Array.getElem_map, ← getElem!_pos vs _ hlt]
    exact hk

/-- The states `ref model` counts are the reachable states of the system
it searched, each once. -/
theorem Model.states_exact {md : Model} {levels outside} (hx : md.explore = .ok (levels, outside)) :
    ∃ init, md.initial = .ok (init, outside) ∧ (graph levels).states.toList.Nodup ∧
      ∀ s, s ∈ (graph levels).states.toList ↔ (searched md.successors init).Reachable s := by
  obtain ⟨init, fuel, hi, he, hc⟩ := Model.explore_eq hx
  have plain : ∀ {n s}, (searched md.successors init).Reach n s → s.plain md.c.w.vars := by
    intro n s r
    induction r with
    | init h => exact Model.initial_plain hi _ h
    | step _ hst _ => obtain ⟨ts, x, hts, ht⟩ := hst; exact Model.successors_plain hts _ ht
  have hs : (graph levels).states.toList = levels.flatten.map (·.1) := by simp [graph]
  have atOf : ∀ v ∈ levels.flatten, ∃ k, At levels k v := by
    intro v hv
    obtain ⟨l, hl, hvl⟩ := List.mem_flatten.1 hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact ⟨k, levels[k], by simp [hk], hvl⟩
  refine ⟨init, hi, ?_, fun s => ?_⟩
  · rw [hs]
    have := explore_nodup he
    rw [List.Nodup, List.pairwise_map] at this ⊢
    exact this.imp fun h e => h (congrArg stateKey e)
  · rw [hs]
    constructor
    · intro hm
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      obtain ⟨k, hk⟩ := atOf v hv
      exact ⟨k, (explore_sound he k v hk).1⟩
    · rintro ⟨n, r⟩
      obtain ⟨m, _, v, ⟨l, hl, hvl⟩, e⟩ := explore_complete hc he r
      have hvf : v ∈ levels.flatten := List.mem_flatten.2 ⟨l, List.mem_of_getElem? hl, hvl⟩
      obtain ⟨k, hk⟩ := atOf v hvf
      have := plain_inj (plain (explore_sound he k v hk).1) (plain r) e
      exact List.mem_map.2 ⟨v, hvf, this⟩

/-! ## The states outside the constraints -/

theorem partitionM_iff {α} {p : α → M Bool} : ∀ {l : List α} {y n}, partitionM p l = .ok (y, n) →
    ∀ x, (x ∈ y ↔ x ∈ l ∧ p x = .ok true) ∧ (x ∈ n ↔ x ∈ l ∧ p x = .ok false)
  | [], y, n, h, x => by cases h; simp
  | a :: l, y, n, h, x => by
    simp only [partitionM, bind, Except.bind] at h
    cases hb : p a with
    | error => rw [hb] at h; cases h
    | ok b =>
      cases hl : partitionM p l with
      | error => rw [hb] at h; simp only [hl] at h; cases h
      | ok r =>
        obtain ⟨y', n'⟩ := r
        rw [hb] at h; simp only [hl, pure, Except.pure] at h
        have ih := partitionM_iff hl x
        cases b <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> by_cases e : x = a <;> simp_all

/-- The initial states TLC keeps are those its constraints allow; the
others are found and checked, not explored. -/
theorem Model.initial_iff {md : Model} {init out} (h : md.initial = .ok (init, out)) :
    ∃ is, md.initStates = .ok is ∧ ∀ t,
      (t ∈ init ↔ t ∈ is ∧ md.inModel none t = .ok true) ∧
      (t ∈ out ↔ t ∈ is ∧ md.inModel none t = .ok false) := by
  unfold Model.initial at h
  cases hi : md.initStates with
  | error => rw [hi] at h; cases h
  | ok is => rw [hi] at h; exact ⟨is, rfl, partitionM_iff h⟩

/-- The successors TLC keeps are the steps its action constraints allow,
or stutters; the others are found and checked, not explored. -/
theorem Model.successors_iff {md : Model} {s ts out} (h : md.successors s = .ok (ts, out)) :
    ∃ ss, md.steps s = .ok ss ∧ ∀ t, t ∈ out ↔
      t ∈ ss ∧ stateKey t ≠ stateKey s ∧ md.inModel (some s) t = .ok false := by
  unfold Model.successors at h
  cases hs : md.steps s with
  | error => rw [hs] at h; cases h
  | ok ss =>
    rw [hs] at h
    refine ⟨ss, rfl, fun t => ?_⟩
    rw [((partitionM_iff h) t).2]
    cases md.inModel (some s) t <;> by_cases e : stateKey t = stateKey s <;>
      simp [e, bind, Except.bind, pure, Except.pure]

/-- The states `ref model` checks outside the constraints are exactly
the initial states they rule out, and the steps from each reachable
state they rule out. -/
theorem Model.outside_exact {md : Model} {levels outside} (hx : md.explore = .ok (levels, outside)) :
    (∃ is, md.initStates = .ok is ∧ ∀ t, t ∈ outside ↔ t ∈ is ∧ md.inModel none t = .ok false) ∧
    ∀ k v, At levels k v → ∃ init, md.initial = .ok (init, outside) ∧
      (searched md.successors init).Reach k v.1 ∧ ∃ ss, md.steps v.1 = .ok ss ∧ ∀ t, t ∈ v.2.2 ↔
        t ∈ ss ∧ stateKey t ≠ stateKey v.1 ∧ md.inModel (some v.1) t = .ok false := by
  obtain ⟨init, fuel, hi, he, _⟩ := Model.explore_eq hx
  obtain ⟨is, h1, h2⟩ := Model.initial_iff hi
  refine ⟨⟨is, h1, fun t => (h2 t).2⟩, fun k v hv => ?_⟩
  obtain ⟨r, hn⟩ := explore_sound he k v hv
  exact ⟨init, hi, r, Model.successors_iff hn⟩

/-! ## The invariants `ref model` reports violated -/

theorem filterMapM_mem {α β} {f : α → M (Option β)} : ∀ {l : List α} {r}, l.filterMapM f = .ok r →
    ∀ y ∈ r, ∃ x ∈ l, f x = .ok (some y)
  | [], r, h, y, hy => by simp [pure, Except.pure] at h; subst h; cases hy
  | a :: l, r, h, y, hy => by
    rw [List.filterMapM_cons] at h
    cases ha : f a with
    | error => rw [ha] at h; cases h
    | ok o =>
      rw [ha] at h
      cases o with
      | none =>
        obtain ⟨x, hx, e⟩ := filterMapM_mem h y hy
        exact ⟨x, .tail _ hx, e⟩
      | some b =>
        cases hl : l.filterMapM f with
        | error => simp [hl, bind, Except.bind] at h
        | ok r' =>
          simp [hl, bind, Except.bind, pure, Except.pure] at h; subst h
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨a, .head _, ha⟩
          · obtain ⟨x, hx, e⟩ := filterMapM_mem hl y hy
            exact ⟨x, .tail _ hx, e⟩

theorem filterMapM_ok {α β} {f : α → M (Option β)} : ∀ {l : List α} {r}, l.filterMapM f = .ok r →
    ∀ x ∈ l, ∃ o, f x = .ok o ∧ ∀ y, o = some y → y ∈ r
  | [], _, _, x, hx => by cases hx
  | a :: l, r, h, x, hx => by
    rw [List.filterMapM_cons] at h
    cases ha : f a with
    | error => rw [ha] at h; cases h
    | ok o =>
      rw [ha] at h
      cases o with
      | none =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨none, ha, fun _ e => by cases e⟩
        · exact filterMapM_ok h x hx
      | some b =>
        cases hl : l.filterMapM f with
        | error => simp [hl, bind, Except.bind] at h
        | ok r' =>
          simp [hl, bind, Except.bind, pure, Except.pure] at h; subst h
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨some b, ha, fun _ e => by cases e; exact .head _⟩
          · obtain ⟨o, ho, hy⟩ := filterMapM_ok hl x hx
            exact ⟨o, ho, fun y e => .tail _ (hy y e)⟩

/-- `leastBad` keeps a depth found. -/
theorem leastBad_none {bad : State → M Bool} : ∀ {o found}, leastBad o found bad = .ok none → found = none
  | [], found, h => by simpa [leastBad, List.foldlM, pure, Except.pure] using h
  | (p, t, d') :: o, found, h => by
    unfold leastBad at h
    rw [List.foldlM_cons] at h
    cases hb : bad t with
    | error => simp [hb, bind, Except.bind] at h
    | ok b =>
      simp only [hb, bind, Except.bind, pure, Except.pure] at h
      have := leastBad_none (o := o) h
      cases b
      · simpa using this
      · simp at this

/-- A depth `leastBad` gives is `found`'s, or that of a state outside
`bad` holds of. -/
theorem leastBad_some {bad : State → M Bool} : ∀ {o found d}, leastBad o found bad = .ok (some d) →
    found = some d ∨ ∃ p t, (p, t, d) ∈ o ∧ bad t = .ok true
  | [], found, d, h => by simp [leastBad, List.foldlM, pure, Except.pure] at h; exact .inl h
  | (p, t, d') :: o, found, d, h => by
    unfold leastBad at h
    rw [List.foldlM_cons] at h
    cases hb : bad t with
    | error => simp [hb, bind, Except.bind] at h
    | ok b =>
      simp only [hb, bind, Except.bind, pure, Except.pure] at h
      rcases leastBad_some (o := o) h with e | ⟨p', t', hm, ht⟩
      · cases b
        · exact .inl (by simpa using e)
        · simp only [ite_true, Option.some.injEq] at e
          cases found with
          | none => exact .inr ⟨p, t, by simp at e; rw [← e]; exact .head _, hb⟩
          | some f =>
            simp only [Option.getD_some] at e
            by_cases hle : d' ≤ f
            · rw [Nat.min_eq_left hle] at e; subst e; exact .inr ⟨p, t, .head _, hb⟩
            · rw [Nat.min_eq_right (by omega)] at e; subst e; exact .inl rfl
      · exact .inr ⟨p', t', .tail _ hm, ht⟩

/-- The states outside the constraints `ref model` checks: an initial
one at depth 1, or one a step from a state of level `k` gives, at `k + 2`. -/
theorem outsideOf_mem {levels init p t d} (h : (p, t, d) ∈ outsideOf levels init) :
    (p = none ∧ d = 1 ∧ t ∈ init) ∨ ∃ k v, At levels k v ∧ p = some v.1 ∧ t ∈ v.2.2 ∧ d = k + 2 := by
  unfold outsideOf at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨t', ht, e⟩ := List.mem_map.1 h
    cases e
    exact .inl ⟨rfl, rfl, ht⟩
  · obtain ⟨⟨l, k⟩, hlk, h⟩ := List.mem_flatMap.1 h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
    obtain ⟨t', ht, e⟩ := List.mem_map.1 h
    cases e
    rw [List.mem_zipIdx_iff_getElem?] at hlk
    exact .inr ⟨k, v, ⟨l, by simpa using hlk, hv⟩, rfl, ht, rfl⟩

/-- The states the search finds in the constraints, of level `k` at
`k + 1`, and the steps from them, at `k + 2`. -/
theorem insideOf_mem {levels p t d} (h : (p, t, d) ∈ insideOf levels) :
    ∃ k v, At levels k v ∧ (p = none ∧ t = v.1 ∧ d = k + 1 ∨ p = some v.1 ∧ t ∈ v.2.1 ∧ d = k + 2) := by
  unfold insideOf at h
  obtain ⟨⟨l, k⟩, hlk, h⟩ := List.mem_flatMap.1 h
  obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
  rw [List.mem_zipIdx_iff_getElem?] at hlk
  refine ⟨k, v, ⟨l, by simpa using hlk, hv⟩, ?_⟩
  rcases List.mem_cons.1 h with e | h
  · cases e; exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨t', ht, e⟩ := List.mem_map.1 h
    cases e
    exact .inr ⟨rfl, ht, rfl⟩

/-- An invariant `Model.errors` reports violated at depth `d` is false at
a state of the levels there: one of level `d - 1`, or one outside the
constraints found at `d`. -/
theorem Model.errors_invariant {md : Model} {levels init invs dl} (h : md.errors levels init = .ok (invs, dl))
    {x d} (hm : (x, d) ∈ invs) :
    ∃ e, (x, e) ∈ md.invariants ∧
      ((∃ k s, d = k + 1 ∧ At levels k s ∧ holds md.c s.1 none [] e = .ok false) ∨
       ∃ p t, (p, t, d) ∈ outsideOf levels init ∧ holds md.c t none [] e = .ok false) := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  unfold Model.errors at h
  obtain ⟨invs', hinv, h⟩ := peel h
  dsimp only at h
  have hv : invs = invs' := by
    split at h
    all_goals
      repeat (obtain ⟨_, _, h⟩ := peel h)
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1.symm
  rw [hv] at hm
  obtain ⟨⟨x', e⟩, hxe, hf⟩ := filterMapM_mem hinv _ hm
  obtain ⟨found, hfb, hf⟩ := peel hf
  obtain ⟨least, hl, hf⟩ := peel hf
  cases least with
  | none => cases hf
  | some d' =>
    simp only [pure, Except.pure, Option.map_some, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    refine ⟨e, hxe, ?_⟩
    have viol : ∀ {s}, (do pure !(← holds md.c s none [] e) : M Bool) = .ok true → holds md.c s none [] e = .ok false := by
      intro s hs
      cases hh : holds md.c s none [] e with
      | error => rw [hh] at hs; cases hs
      | ok b => rw [hh] at hs; cases b <;> simp_all [bind, Except.bind, pure, Except.pure]
    rcases leastBad_some hl with e1 | ⟨p, t, hmo, ht⟩
    · cases hfound : found with
      | none => rw [hfound] at e1; cases e1
      | some k =>
        rw [hfound] at e1
        simp only [Option.map_some, Option.some.injEq] at e1
        obtain ⟨s, hs, hb⟩ := ((firstBad_ok hfb) k).1 hfound
        exact .inl ⟨k, s, e1.symm, hs, viol hb⟩
    · exact .inr ⟨p, t, hmo, viol ht⟩

/-- `Model.check`'s invariants and deadlock are `Model.errors`' of its
levels. -/
theorem Model.check_errors {md : Model} {v} (h : md.check = .ok v) :
    ∃ levels init, md.explore = .ok (levels, init) ∧ md.errors levels init = .ok (v.invariants, v.deadlock) := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  unfold Model.check at h
  obtain ⟨⟨levels, init⟩, hx, h⟩ := peel (soft_ok h)
  obtain ⟨⟨invs, dl⟩, he, h⟩ := peel h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨levels, init, hx, he⟩

/-- An invariant `ref model` reports violated at depth `d` is false at a
state it found there: one of level `d - 1`, or one outside the
constraints found at `d`. -/
theorem Model.check_invariant {md : Model} {v} (h : md.check = .ok v) {x d} (hm : (x, d) ∈ v.invariants) :
    ∃ levels init e, md.explore = .ok (levels, init) ∧ (x, e) ∈ md.invariants ∧
      ((∃ k s, d = k + 1 ∧ At levels k s ∧ holds md.c s.1 none [] e = .ok false) ∨
       ∃ p t, (p, t, d) ∈ outsideOf levels init ∧ holds md.c t none [] e = .ok false) := by
  obtain ⟨levels, init, hx, he⟩ := Model.check_errors h
  obtain ⟨e, hxe, hw⟩ := Model.errors_invariant he hm
  exact ⟨levels, init, e, hx, hxe, hw⟩

/-- An invariant `ref model` reports violated at depth `d` is false at a
state reachable in `d - 1` steps, or at one TLC finds outside the
constraints at `d`: an initial state, or a step from a state reachable in
`d - 2` steps, the constraints rule out. -/
theorem Model.check_invariant_witness {md : Model} {v} (h : md.check = .ok v) {x d}
    (hm : (x, d) ∈ v.invariants) :
    ∃ e init outside, (x, e) ∈ md.invariants ∧ md.initial = .ok (init, outside) ∧
      ((∃ k s, d = k + 1 ∧ (searched md.successors init).Reach k s ∧ holds md.c s none [] e = .ok false) ∨
       (d = 1 ∧ ∃ t is, md.initStates = .ok is ∧ t ∈ is ∧ md.inModel none t = .ok false ∧
          holds md.c t none [] e = .ok false) ∨
       (∃ k s ss t, d = k + 2 ∧ (searched md.successors init).Reach k s ∧ md.steps s = .ok ss ∧ t ∈ ss ∧
          stateKey t ≠ stateKey s ∧ md.inModel (some s) t = .ok false ∧ holds md.c t none [] e = .ok false)) := by
  obtain ⟨levels, outside, e, hx, hxe, hw⟩ := Model.check_invariant h hm
  obtain ⟨init, _, hi, he, _⟩ := Model.explore_eq hx
  obtain ⟨⟨is, his, hout⟩, hstep⟩ := Model.outside_exact hx
  refine ⟨e, init, outside, hxe, hi, ?_⟩
  rcases hw with ⟨k, s, rfl, hs, hf⟩ | ⟨p, t, hmo, hf⟩
  · exact .inl ⟨k, s.1, rfl, (explore_sound he k s hs).1, hf⟩
  · rcases outsideOf_mem hmo with ⟨_, rfl, ht⟩ | ⟨k, s, hs, _, ht, rfl⟩
    · exact .inr (.inl ⟨rfl, t, is, his, ((hout t).1 ht).1, ((hout t).1 ht).2, hf⟩)
    · obtain ⟨init', hi', hr, ss, hss, hts⟩ := hstep k s hs
      rw [hi] at hi'
      cases hi'
      obtain ⟨h1, h2, h3⟩ := (hts t).1 ht
      exact .inr (.inr ⟨k, s.1, ss, t, rfl, hr, hss, h1, h2, h3, hf⟩)

/-- Each state reachable in the constraints is one of the levels `ref
model` searched, its steps found. -/
theorem Model.explore_reachable {md : Model} {levels outside} (hex : md.explore = .ok (levels, outside)) :
    ∃ init, md.initial = .ok (init, outside) ∧ ∀ s, (searched md.successors init).Reachable s →
      ∃ k vv, At levels k vv ∧ vv.1 = s ∧ md.successors s = .ok (vv.2.1, vv.2.2) := by
  obtain ⟨init, hi, -, hreach⟩ := Model.states_exact hex
  obtain ⟨init', fuel, hi', hexp, -⟩ := Model.explore_eq hex
  rw [hi] at hi'
  cases hi'
  refine ⟨init, hi, fun s hs => ?_⟩
  have hs' := (hreach s).2 hs
  simp only [graph, Array.toList_map, List.mem_map] at hs'
  obtain ⟨vv, hvv, rfl⟩ := hs'
  obtain ⟨ll, hll, hvl⟩ := List.mem_flatten.1 (by simpa using hvv)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hll
  have hat : At levels k vv := ⟨levels[k], by simp [hk], hvl⟩
  exact ⟨k, vv, hat, rfl, (explore_sound hexp k vv hat).2⟩

/-- An invariant `ref model` reports not violated holds at every state
reachable in the constraints, each of whose steps `ref model` found. -/
theorem Model.check_invariant_holds {md : Model} {v} (h : md.check = .ok v) {x e} (hxe : (x, e) ∈ md.invariants)
    (hx : ∀ d, (x, d) ∉ v.invariants) :
    ∃ init outside, md.initial = .ok (init, outside) ∧
      ∀ s, (searched md.successors init).Reachable s → holds md.c s none [] e = .ok true ∧
        ∃ r, md.successors s = .ok r := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  obtain ⟨levels, outside, hex, he⟩ := Model.check_errors h
  obtain ⟨init, hi, hreach⟩ := Model.explore_reachable hex
  refine ⟨init, outside, hi, fun s hs => ?_⟩
  unfold Model.errors at he
  obtain ⟨invs', hinv, he⟩ := peel he
  dsimp only at he
  have hv : v.invariants = invs' := by
    split at he
    all_goals
      repeat (obtain ⟨_, _, he⟩ := peel he)
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at he
      exact he.1.symm
  obtain ⟨o, hf, hin⟩ := filterMapM_ok hinv _ hxe
  obtain ⟨fb, hfb, hf⟩ := peel hf
  obtain ⟨l, hl, hf⟩ := peel hf
  have hl0 : l = none := by
    cases l with
    | none => rfl
    | some d =>
      simp only [pure, Except.pure, Option.map_some, Except.ok.injEq] at hf
      exact absurd (hv ▸ hin _ hf.symm) (hx d)
  subst hl0
  have hfb0 : fb = none := by
    have := leastBad_none hl
    cases fb with
    | none => rfl
    | some _ => cases this
  subst hfb0
  obtain ⟨k, vv, hat, rfl, hsucc⟩ := hreach s hs
  have hb := ((firstBad_ok hfb) 0).2 k vv (fun _ e => by cases e) hat
  dsimp only at hb
  refine ⟨?_, _, hsucc⟩
  cases hh : holds md.c vv.1 none [] e with
  | error => rw [hh] at hb; cases hb
  | ok b => rw [hh] at hb; cases b <;> simp_all [bind, Except.bind, pure, Except.pure]

/-- Where `ref model` checks deadlock and reports none, the next-state
action allows a step from every state reachable in the constraints. -/
theorem Model.check_no_deadlock {md : Model} {v} (h : md.check = .ok v) (hd : v.deadlock = none)
    (hdl : md.deadlock = true) {a} (hn : md.next = some a) :
    ∃ init outside, md.initial = .ok (init, outside) ∧
      ∀ s, (searched md.successors init).Reachable s → md.moves a s = .ok true ∧ ∃ r, md.successors s = .ok r := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  obtain ⟨levels, outside, hex, he⟩ := Model.check_errors h
  obtain ⟨init, hi, hreach⟩ := Model.explore_reachable hex
  refine ⟨init, outside, hi, fun s hs => ?_⟩
  rw [hd] at he
  unfold Model.errors at he
  obtain ⟨invs', -, he⟩ := peel he
  dsimp only at he
  rw [hdl, hn] at he
  obtain ⟨nx, ρ⟩ := a
  dsimp only at he
  obtain ⟨fb, hfb, he⟩ := peel he
  simp only [pure, Except.pure, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq, Option.map_eq_none_iff] at he
  obtain ⟨-, rfl⟩ := he
  obtain ⟨k, vv, hat, rfl, hsucc⟩ := hreach s hs
  have hb := ((firstBad_ok hfb) 0).2 k vv (fun _ e => by cases e) hat
  refine ⟨?_, _, hsucc⟩
  cases hm : md.moves (nx, ρ) vv.1 with
  | error => simp [hm, bind, Except.bind] at hb
  | ok b => cases b <;> simp_all [bind, Except.bind, pure, Except.pure]

/-- A deadlock `Model.errors` reports at depth `d` is a state of level
`d - 1` from which the next-state action allows no step. -/
theorem Model.errors_deadlock {md : Model} {levels init invs d} (h : md.errors levels init = .ok (invs, some d)) :
    ∃ n ρ, md.next = some (n, ρ) ∧ ∃ k s, d = k + 1 ∧ At levels k s ∧ md.moves (n, ρ) s.1 = .ok false := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  unfold Model.errors at h
  obtain ⟨_, _, h⟩ := peel h
  dsimp only at h
  split at h
  · rename_i n ρ _ hn
    obtain ⟨found, hfb, h⟩ := peel h
    obtain ⟨dl, hdl, h⟩ := peel h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h hdl
    obtain ⟨_, rfl⟩ := h
    obtain ⟨k, rfl, rfl⟩ := Option.map_eq_some_iff.1 hdl
    obtain ⟨s, hs, hb⟩ := (firstBad_ok hfb k).1 rfl
    refine ⟨n, ρ, hn, k, s, rfl, hs, ?_⟩
    cases hm : md.moves (n, ρ) s.1 with
    | error => simp [hm, bind, Except.bind] at hb
    | ok b => cases b <;> simp_all [bind, Except.bind, pure, Except.pure]
  · obtain ⟨dl, hdl, h⟩ := peel h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h hdl
    obtain ⟨_, rfl⟩ := h
    cases hdl

/-- A deadlock `ref model` reports at depth `d` is a state of level
`d - 1` from which the next-state action allows no step. -/
theorem Model.check_deadlock {md : Model} {v} (h : md.check = .ok v) {d} (hd : v.deadlock = some d) :
    ∃ levels init n ρ, md.explore = .ok (levels, init) ∧ md.next = some (n, ρ) ∧
      ∃ k s, d = k + 1 ∧ At levels k s ∧ md.moves (n, ρ) s.1 = .ok false := by
  obtain ⟨levels, init, hx, he⟩ := Model.check_errors h
  rw [hd] at he
  obtain ⟨n, ρ, hn, hw⟩ := Model.errors_deadlock he
  exact ⟨levels, init, n, ρ, hx, hn, hw⟩

/-! ## Errors of a search cut short

Where the state space has more levels than the search can go, `ref
model` reports the errors of the levels it found (`Model.exploreTo`),
each state of them reachable at its level (`exploreTo_sound`), at its
least depth (`exploreTo_least`). -/

theorem Model.exploreTo_ok {md : Model} {fuel levels cut outside}
    (h : md.exploreTo fuel = .ok (levels, cut, outside)) :
    ∃ init, md.initial = .ok (init, outside) ∧ Ref.exploreTo stateKey md.successors fuel init = .ok (levels, cut) := by
  unfold Model.exploreTo at h
  cases hr : md.initial with
  | error => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨init, out⟩ := r
    rw [hr] at h
    simp only [bind, Except.bind, exploreToFast_eq] at h
    split at h
    · cases h
    · next r he =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨init, rfl, he⟩

/-- An invariant reported violated at depth `d` of the levels of a cut
search is false at a state reachable in `d - 1` steps, or at one TLC
finds outside the constraints at `d`. -/
theorem Model.cut_invariant {md : Model} {fuel levels cut outside invs dl}
    (hx : md.exploreTo fuel = .ok (levels, cut, outside)) (he : md.errors levels outside = .ok (invs, dl))
    {x d} (hm : (x, d) ∈ invs) :
    ∃ e init, (x, e) ∈ md.invariants ∧ md.initial = .ok (init, outside) ∧
      ((∃ k s, d = k + 1 ∧ (searched md.successors init).Reach k s ∧ holds md.c s none [] e = .ok false) ∨
       (d = 1 ∧ ∃ t is, md.initStates = .ok is ∧ t ∈ is ∧ md.inModel none t = .ok false ∧
          holds md.c t none [] e = .ok false) ∨
       (∃ k s ss t, d = k + 2 ∧ (searched md.successors init).Reach k s ∧ md.steps s = .ok ss ∧ t ∈ ss ∧
          stateKey t ≠ stateKey s ∧ md.inModel (some s) t = .ok false ∧ holds md.c t none [] e = .ok false)) := by
  obtain ⟨e, hxe, hw⟩ := Model.errors_invariant he hm
  obtain ⟨init, hi, hs⟩ := Model.exploreTo_ok hx
  obtain ⟨is, his, hout⟩ := Model.initial_iff hi
  refine ⟨e, init, hxe, hi, ?_⟩
  rcases hw with ⟨k, s, rfl, hk, hf⟩ | ⟨p, t, hmo, hf⟩
  · exact .inl ⟨k, s.1, rfl, (exploreTo_sound hs k s hk).1, hf⟩
  · rcases outsideOf_mem hmo with ⟨_, rfl, ht⟩ | ⟨k, s, hk, _, ht, rfl⟩
    · exact .inr (.inl ⟨rfl, t, is, his, ((hout t).2.1 ht).1, ((hout t).2.1 ht).2, hf⟩)
    · obtain ⟨r, hn⟩ := exploreTo_sound hs k s hk
      obtain ⟨ss, hss, hts⟩ := Model.successors_iff hn
      obtain ⟨h1, h2, h3⟩ := (hts t).1 ht
      exact .inr (.inr ⟨k, s.1, ss, t, rfl, r, hss, h1, h2, h3, hf⟩)

/-- A deadlock reported at depth `d` of the levels of a cut search is a
state reachable in `d - 1` steps from which the next-state action
allows no step. -/
theorem Model.cut_deadlock {md : Model} {fuel levels cut outside invs d}
    (hx : md.exploreTo fuel = .ok (levels, cut, outside)) (he : md.errors levels outside = .ok (invs, some d)) :
    ∃ init n ρ, md.initial = .ok (init, outside) ∧ md.next = some (n, ρ) ∧
      ∃ k s, d = k + 1 ∧ (searched md.successors init).Reach k s ∧ md.moves (n, ρ) s = .ok false := by
  obtain ⟨n, ρ, hn, k, s, rfl, hk, hm⟩ := Model.errors_deadlock he
  obtain ⟨init, hi, hs⟩ := Model.exploreTo_ok hx
  exact ⟨init, n, ρ, hi, hn, k, s.1, rfl, (exploreTo_sound hs k s hk).1, hm⟩

/-- `ref model` reports the invariant `x` violated at depth `d`: by the
whole search, or by one it cut short. -/
def Model.ReportsInvariant (md : Model) (x : String) (d : Nat) : Prop :=
  (∃ r, md.check = .ok r ∧ (x, d) ∈ r.invariants) ∨
  ∃ fuel levels cut outside invs dl, md.exploreTo fuel = .ok (levels, cut, outside) ∧
    md.errors levels outside = .ok (invs, dl) ∧ (x, d) ∈ invs

/-- `ref model` reports a deadlock at depth `d`: by the whole search, or
by one it cut short. -/
def Model.ReportsDeadlock (md : Model) (d : Nat) : Prop :=
  (∃ r, md.check = .ok r ∧ r.deadlock = some d) ∨
  ∃ fuel levels cut outside invs, md.exploreTo fuel = .ok (levels, cut, outside) ∧
    md.errors levels outside = .ok (invs, some d)

/-- An invariant `ref model` reports violated is false at a state
reachable in `d - 1` steps, or at one TLC finds outside the constraints
at `d`. -/
theorem Model.reports_invariant {md : Model} {x d} (h : md.ReportsInvariant x d) :
    ∃ e init outside, (x, e) ∈ md.invariants ∧ md.initial = .ok (init, outside) ∧
      ((∃ k s, d = k + 1 ∧ (searched md.successors init).Reach k s ∧ holds md.c s none [] e = .ok false) ∨
       (d = 1 ∧ ∃ t is, md.initStates = .ok is ∧ t ∈ is ∧ md.inModel none t = .ok false ∧
          holds md.c t none [] e = .ok false) ∨
       (∃ k s ss t, d = k + 2 ∧ (searched md.successors init).Reach k s ∧ md.steps s = .ok ss ∧ t ∈ ss ∧
          stateKey t ≠ stateKey s ∧ md.inModel (some s) t = .ok false ∧ holds md.c t none [] e = .ok false)) := by
  rcases h with ⟨r, h, hm⟩ | ⟨fuel, levels, cut, outside, invs, dl, hx, he, hm⟩
  · exact Model.check_invariant_witness h hm
  · obtain ⟨e, init, hxe, hi, hw⟩ := Model.cut_invariant hx he hm
    exact ⟨e, init, outside, hxe, hi, hw⟩

/-- A deadlock `ref model` reports is a state reachable in `d - 1` steps
from which the next-state action allows no step. -/
theorem Model.reports_deadlock {md : Model} {d} (h : md.ReportsDeadlock d) :
    ∃ init outside n ρ, md.initial = .ok (init, outside) ∧ md.next = some (n, ρ) ∧
      ∃ k s, d = k + 1 ∧ (searched md.successors init).Reach k s ∧ md.moves (n, ρ) s = .ok false := by
  rcases h with ⟨r, h, hd⟩ | ⟨fuel, levels, cut, outside, invs, hx, he⟩
  · obtain ⟨levels, outside, n, ρ, hex, hn, k, s, hk, hat, hm⟩ := Model.check_deadlock h hd
    obtain ⟨init, fuel, hi, he, -⟩ := Model.explore_eq hex
    exact ⟨init, outside, n, ρ, hi, hn, k, s.1, hk, (explore_sound he k s hat).1, hm⟩
  · obtain ⟨init, n, ρ, hi, hn, k, s, hk, hr, hm⟩ := Model.cut_deadlock hx he
    exact ⟨init, outside, n, ρ, hi, hn, k, s, hk, hr, hm⟩

theorem mapM_mem {α β} {f : α → M β} : ∀ {l : List α} {r}, l.mapM f = .ok r → ∀ y ∈ r, ∃ x ∈ l, f x = .ok y
  | [], r, h, y, hy => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; cases hy
  | a :: l, r, h, y, hy => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases hl : l.mapM f with
      | error => simp [ha, hl, bind, Except.bind] at h
      | ok r' =>
        simp [ha, hl, bind, Except.bind, pure, Except.pure] at h; subst h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨a, .head _, ha⟩
        · obtain ⟨x, hx, e⟩ := mapM_mem hl y hy
          exact ⟨x, .tail _ hx, e⟩

/-- Each property's verdict `ref model` prints: violated where a state or
step TLC checks as it finds it violates it (`boxViolates`), else where the
search of the product finds a fair violation (`Model.violatedIn`). -/
theorem Model.check_prop {md : Model} {v} (h : md.check = .ok v) {x b} (hm : (x, .ok b) ∈ v.properties) :
    ∃ levels init e, md.explore = .ok (levels, init) ∧ (x, e) ∈ md.properties ∧
      (boxViolates md.c (md.found levels init) e = .ok true ∧ b = false ∨
       boxViolates md.c (md.found levels init) e = .ok false ∧
         md.violatedIn (graph levels) e = .ok !b) := by
  have peel : ∀ {α β} {x : M α} {f : α → M β} {r}, x >>= f = .ok r → ∃ a, x = .ok a ∧ f a = .ok r := by
    intro α β x f r h
    cases hx : x with
    | error => rw [hx] at h; cases h
    | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩
  unfold Model.check at h
  obtain ⟨⟨levels, init⟩, hx, h⟩ := peel (soft_ok h)
  obtain ⟨_, _, h⟩ := peel h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨⟨x', e⟩, hxe, hf⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at hf
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨ov, hov, hf⟩ := peel (soft_ok hf)
  cases ov
  · simp only [Bool.false_eq_true, ite_false] at hf
    obtain ⟨r, hr, hf⟩ := peel hf
    simp only [Except.ok.injEq] at hf
    subst hf
    exact ⟨levels, init, e, hx, hxe, .inr ⟨hov, by simpa using hr⟩⟩
  · simp only [ite_true] at hf
    obtain ⟨r, hr, hf⟩ := peel hf
    simp only [Except.ok.injEq] at hf hr
    subst hr
    exact ⟨levels, init, e, hx, hxe, .inl ⟨hov, hf.symm⟩⟩

/-- A property `ref model` says holds is one the search of the product
finds no fair violation of (`Model.violatedIn_false`). -/
theorem Model.check_property {md : Model} {v} (h : md.check = .ok v) {x} (hm : (x, .ok true) ∈ v.properties) :
    ∃ levels init e, md.explore = .ok (levels, init) ∧ (x, e) ∈ md.properties ∧
      md.violatedIn (graph levels) e = .ok false := by
  obtain ⟨levels, init, e, hx, hxe, ⟨_, hb⟩ | ⟨_, hv⟩⟩ := Model.check_prop h hm
  · cases hb
  · exact ⟨levels, init, e, hx, hxe, hv⟩

/-- A formula's meaning on the images of a behavior's states is its
meaning on the behavior of the images. -/
theorem Ltl.sat_comp {α σ τ : Type} (I : α → τ → τ → Bool → Prop) (h : σ → τ) :
    ∀ (f : Ltl α) (b : Nat → σ), f.Sat (fun a s t pos => I a (h s) (h t) pos) b ↔ f.Sat I (fun k => h (b k))
  | .atom _ _, _ => Iff.rfl
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .and f g, b => by simp only [Ltl.Sat, sat_comp I h f b, sat_comp I h g b]
  | .or f g, b => by simp only [Ltl.Sat, sat_comp I h f b, sat_comp I h g b]
  | .always f, b => by simp only [Ltl.Sat]; exact forall_congr' fun i => sat_comp I h f _
  | .eventually f, b => by simp only [Ltl.Sat]; exact exists_congr fun i => sat_comp I h f _

/-- Where `ref model` finds no fair behavior that violates the property
`e`, there is none in the system it searched: no run from its initial
states, step by step, satisfies the fairness and violates `e`. -/
theorem Model.violatedIn_false {md : Model} {levels outside} {e : Expr}
    (hx : md.explore = .ok (levels, outside)) (hv : md.violatedIn (graph levels) e = .ok false) :
    ∃ init f, md.initial = .ok (init, outside) ∧ toLtl md.c [] false e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (md.fairness.foldl .and f).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧
        ¬ (md.fairness.foldl .and f).Sat (evalAtoms md.atom) run := by
  obtain ⟨init, fuel, hi, he, hc⟩ := Model.explore_eq hx
  unfold Model.violatedIn at hv
  simp only [bind, Except.bind] at hv
  split at hv
  · cases hv
  next f hf =>
  refine ⟨init, f, hi, hf, fun run h0 hs => ?_⟩
  split at hv
  · cases hv
  next r hr =>
  cases r with
  | some p =>
    obtain ⟨run', j⟩ := p
    simp only at hv
    split at hv
    · cases hv
    next v _ =>
    cases v with
    | true => revert hv; split <;> simp [unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
    | false => simp [unknown, throw, throwThe, MonadExceptOf.throw] at hv
  | none =>
  -- the states the search reaches are plain, so their keys tell them apart
  have plain : ∀ {n s}, (searched md.successors init).Reach n s → s.plain md.c.w.vars := by
    intro n s r
    induction r with
    | init h => exact Model.initial_plain hi _ h
    | step _ hst _ => obtain ⟨ts, x, hts, ht⟩ := hst; exact Model.successors_plain hts _ ht
  obtain ⟨b, hb0, hbs, hbst⟩ := graph_path he hc
    (fun s s' ⟨_, r⟩ ⟨_, r'⟩ e => plain_inj (plain r) (plain r') e) h0 hs
  have hrun : run = fun k => (graph levels).states[b k]! := funext fun k => (hbst k).symm
  refine ⟨?_, fun hsat => (satisfiable_none hr).2 hb0 hbs ?_⟩
  · refine Ltl.All.imp ?_ (satisfiable_none hr).1
    intro a ha k
    have hk : b k < (graph levels).succ.size := Classical.byContradiction fun hk => by
      have := hbs k
      rw [getElem!_neg (graph levels).succ (b k) hk] at this
      cases this
    rw [hrun]
    exact ha (b k) hk (b (k + 1)) (hbs k)
  · rw [hrun] at hsat
    exact (Ltl.sat_comp (evalAtoms md.atom) (fun i => (graph levels).states[i]!) _ b).2 hsat

/-- Where `ref model` says a property holds, no run of the system it
searched, from an initial state and step by step, satisfies the fairness
and violates the property. -/
theorem Model.check_holds {md : Model} {v} (h : md.check = .ok v) {x} (hm : (x, .ok true) ∈ v.properties) :
    ∃ e init outside f, (x, e) ∈ md.properties ∧ md.initial = .ok (init, outside) ∧
      toLtl md.c [] false e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (md.fairness.foldl .and f).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧
        ¬ (md.fairness.foldl .and f).Sat (evalAtoms md.atom) run := by
  obtain ⟨levels, outside, e, hx, hxe, hv⟩ := Model.check_property h hm
  obtain ⟨init, f, hi, hf, hn⟩ := Model.violatedIn_false hx hv
  exact ⟨e, init, outside, f, hxe, hi, hf, hn⟩

/-- A state or step of `found` violates `[]P` or `[][A]_v`: `P` is false
at a state, or `A` at a step. -/
theorem boxViolates_true {c : Ctx} {found e} (h : boxViolates c found e = .ok true) :
    (∃ p ρ, boxOf c e = .ok (some (p, ρ, false)) ∧ ∃ q t d, (q, t, d) ∈ found ∧ holds c t none ρ p = .ok false) ∨
    (∃ a ρ, boxOf c e = .ok (some (a, ρ, true)) ∧ ∃ s t d, (some s, t, d) ∈ found ∧
      holds c s (some t) ρ a = .ok false) := by
  have neg : ∀ {x : M Bool}, (do pure !(← x) : M Bool) = .ok true → x = .ok false := by
    intro x hx
    cases x with
    | error => cases hx
    | ok b => cases b <;> simp_all [bind, Except.bind, pure, Except.pure]
  unfold boxViolates at h
  cases hb : boxOf c e with
  | error => simp [hb, bind, Except.bind] at h
  | ok r =>
    simp only [hb, bind, Except.bind] at h
    split at h
    · rename_i p ρ
      have := anyM_ok h
      simp only [ite_true] at this
      obtain ⟨⟨q, t, d⟩, hm, ht⟩ := this
      exact .inl ⟨p, ρ, rfl, q, t, d, hm, neg ht⟩
    · rename_i a ρ
      have := anyM_ok h
      simp only [ite_true] at this
      obtain ⟨⟨q, t, d⟩, hm, ht⟩ := this
      cases q with
      | none => simp [pure, Except.pure] at ht
      | some s => exact .inr ⟨a, ρ, rfl, s, t, d, hm, neg ht⟩
    · simp [pure, Except.pure] at h

/-- Where `violatedIn` finds a violation, the counterexample passed
`validate`: `Model.validate_sound` says what it is. -/
theorem Model.violatedIn_true {md : Model} {g e} (h : md.violatedIn g e = .ok true) :
    ∃ trace j, trace.all (fun s => s.plain md.c.w.vars && s.canonical) = true ∧ md.validate trace (some j) (some e) true = .ok true := by
  unfold Model.violatedIn at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · simp [pure, Except.pure] at h
  rename_i run j _
  cases hv : md.validate (run.map (g.states[·]!)) (some j) (some e) true with
  | error => simp [hv] at h
  | ok b =>
    by_cases hp : (run.map (g.states[·]!)).all (fun s => s.plain md.c.w.vars && s.canonical) = true
    · cases b
      · simp [hv, hp, unknown, throw, throwThe, MonadExceptOf.throw] at h
      · exact ⟨_, j, hp, hv⟩
    · simp [hv, hp, unknown, throw, throwThe, MonadExceptOf.throw] at h

/-- Where `ref model` says a property is violated, a state or step TLC
checks as it finds it (`insideOf_mem`, `outsideOf_mem`) violates its `[]P`
or `[][A]_v`, or a fair behavior of the
specification violates it: a lasso `validate` accepts
(`Model.validate_sound`). -/
theorem Model.check_violated {md : Model} {v} (h : md.check = .ok v) {x} (hm : (x, .ok false) ∈ v.properties) :
    ∃ levels init e, md.explore = .ok (levels, init) ∧ (x, e) ∈ md.properties ∧
      (boxViolates md.c (md.found levels init) e = .ok true ∨
       ∃ trace j, trace.all (fun s => s.plain md.c.w.vars && s.canonical) = true ∧
         md.validate trace (some j) (some e) true = .ok true) := by
  obtain ⟨levels, init, e, hx, hxe, ⟨ho, _⟩ | ⟨_, hv⟩⟩ := Model.check_prop h hm
  · exact ⟨levels, init, e, hx, hxe, .inl ho⟩
  · exact ⟨levels, init, e, hx, hxe, .inr (Model.violatedIn_true hv)⟩

end Ref
