import Manyanlib.Ref.Tableau
import Manyanlib.Ref.GenComplete

/-!
# The state graph

`graph` numbers the states of the search's levels by their places, and a
state reached, initial or a successor, by the number of the state found
with its key. Each run of the system the search explores is then a path
of the graph through the same states (`graph_path`), where keys tell
reachable states apart.
-/
namespace Manyanlib.Ref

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
  unfold Model.check Model.verdict at h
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

/-- Where the levels of `Model.exploreTo` are not cut and there is no
universe, they are the whole search, and `ref model` reads its verdict off
them: `Model.check` is `Model.verdict` of them. -/
theorem Model.check_of_exploreTo {md : Model} {fuel levels outside} (hu : md.univ = none)
    (hf : fuel ≤ 1000000) (h : md.exploreTo fuel = .ok (levels, false, outside)) :
    md.check = outcome (md.verdict levels outside) := by
  obtain ⟨init, hi, hs⟩ := Model.exploreTo_ok h
  have hx : md.explore = .ok (levels, outside) := by
    simp only [Model.explore, hi, hu, bind, Except.bind, exploreFast_eq, explore, pure, Except.pure]
    unfold Ref.exploreTo at hs
    unfold Ref.explore
    rw [levels_of_levelsTo hf hs]
  simp only [Model.check, hx, bind, Except.bind]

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

/-- What `ref model` answers of a model with no universe: the verdict of
its whole search, or the errors of one cut short that shows an error
within its levels, and how many levels it has. -/
inductive Answer where
  | whole (v : Verdict)
  | cut (depth : Nat) (invariants : List (String × Nat)) (deadlock : Option Nat)

/-- `ref model`'s search with no universe, whose levels may never end:
deepened to each fuel of `fs` in turn, until it is whole or its levels
show an error; past the last, the whole search (`Model.check`). -/
def Model.answer (md : Model) : List Nat → M Answer
  | [] => .whole <$> md.check
  | fuel :: fs => do
    let (levels, cut, outside) ← md.exploreTo fuel
    if !cut then return .whole (← outcome (md.verdict levels outside))
    let (invariants, deadlock) ← md.errors levels outside
    if ((invariants.map (·.2) ++ deadlock.toList).min?).any (· ≤ levels.length) then
      return .cut levels.length invariants deadlock
    md.answer fs

/-- A verdict `Model.answer` gives is the whole search's. -/
theorem Model.answer_whole {md : Model} (hu : md.univ = none) :
    ∀ {fs : List Nat}, (∀ f ∈ fs, f ≤ 1000000) → ∀ {v}, md.answer fs = .ok (.whole v) → md.check = .ok v
  | [], _, v, h => by
    simp only [Model.answer, Functor.map, Except.map] at h
    split at h <;> simp_all
  | fuel :: fs, hf, v, h => by
    simp only [Model.answer, bind, Except.bind] at h
    rcases hx : md.exploreTo fuel with _ | ⟨levels, cut, outside⟩
    · rw [hx] at h; cases h
    rw [hx] at h
    cases cut
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure] at h
      rw [Model.check_of_exploreTo hu (hf fuel (.head _)) hx]
      split at h
      · cases h
      · rename_i r hr; simp only [Except.ok.injEq, Answer.whole.injEq] at h; rw [hr, h]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases he : md.errors levels outside with _ | ⟨invs, dl⟩
      · rw [he] at h; cases h
      rw [he] at h
      dsimp only at h
      split at h
      · cases h
      · exact Model.answer_whole hu (fun f hm => hf f (.tail _ hm)) h

/-- The errors `Model.answer` gives of a search cut short are those
`ref model` reports (`Model.reports_invariant`, `Model.reports_deadlock`). -/
theorem Model.answer_cut {md : Model} :
    ∀ {fs : List Nat} {n invs dl}, md.answer fs = .ok (.cut n invs dl) →
      (∀ x d, (x, d) ∈ invs → md.ReportsInvariant x d) ∧ (∀ d, dl = some d → md.ReportsDeadlock d)
  | [], n, invs, dl, h => by
    simp only [Model.answer, Functor.map, Except.map] at h
    split at h <;> simp_all
  | fuel :: fs, n, invs, dl, h => by
    simp only [Model.answer, bind, Except.bind] at h
    rcases hx : md.exploreTo fuel with _ | ⟨levels, cut, outside⟩
    · rw [hx] at h; cases h
    rw [hx] at h
    cases cut
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure] at h
      split at h <;> cases h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      rcases he : md.errors levels outside with _ | ⟨invs', dl'⟩
      · rw [he] at h; cases h
      rw [he] at h
      dsimp only at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq, Answer.cut.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        exact ⟨fun x d hm => .inr ⟨fuel, levels, true, outside, invs', dl', hx, he, hm⟩,
          fun d hd => .inr ⟨fuel, levels, true, outside, invs', hx, hd ▸ he⟩⟩
      · exact Model.answer_cut h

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
  unfold Model.check Model.verdict at h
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

/-- Where the search of `g`, the graph of the levels of `ref model`'s
search, finds no run that satisfies `f`, there is none in the system it
searched: no run from its initial states, step by step, satisfies `f`, which
evaluates at each step. -/
theorem Model.unsat_run {md : Model} {levels outside} {f : Formula}
    (hx : md.explore = .ok (levels, outside)) (hr : satisfiable md.c (graph levels) f = .ok none) :
    ∃ init, md.initial = .ok (init, outside) ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        f.All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧ ¬ f.Sat (evalAtoms md.atom) run := by
  obtain ⟨init, fuel, hi, he, hc⟩ := Model.explore_eq hx
  refine ⟨init, hi, fun run h0 hs => ?_⟩
  -- the states the search reaches are plain, so their keys tell them apart
  have plain : ∀ {n s}, (searched md.successors init).Reach n s → s.plain md.c.w.vars := by
    intro n s r
    induction r with
    | init h => exact Model.initial_plain hi _ h
    | step _ hst _ => obtain ⟨ts, x, hts, ht⟩ := hst; exact Model.successors_plain hts _ ht
  obtain ⟨b, hb0, hbs, hbst⟩ := graph_path he hc
    (fun s s' ⟨_, r⟩ ⟨_, r'⟩ e => plain_inj (plain r) (plain r') e) h0 hs
  have hrun : run = fun k => (graph levels).states[b k]! := funext fun k => (hbst k).symm
  refine ⟨?_, fun hsat => (satisfiable_none md.stateOnly hr).2 hb0 hbs ?_⟩
  · refine Ltl.All.imp ?_ (satisfiable_none md.stateOnly hr).1
    intro a ha k
    have hk : b k < (graph levels).succ.size := Classical.byContradiction fun hk => by
      have := hbs k
      rw [getElem!_neg (graph levels).succ (b k) hk] at this
      cases this
    rw [hrun]
    exact ha (b k) hk (b (k + 1)) (hbs k)
  · rw [hrun] at hsat
    exact (Ltl.sat_comp (evalAtoms md.atom) (fun i => (graph levels).states[i]!) _ b).2 hsat

/-- The formula of `Model.negated` is written by `toLtl`, with no `CASE` open or with those
the search checks. -/
theorem Model.negated_ok {md : Model} {g e f} (h : md.negated g e = .ok f) :
    toLtl md.c [] false e = .ok f ∨ toLtl md.c [] false e 0 (Graph.settledAt md.c g) = .ok f := by
  unfold Model.negated at h
  split at h
  · next f' hf' => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inl hf'
  · exact .inr h

/-- Where `ref model` finds no fair behavior that violates the property
`e`, there is none in the system it searched: no run from its initial
states, step by step, satisfies the fairness and violates `e`, which `toLtl`
reads where its `CASE`s leave no value open at a step of the search. -/
theorem Model.violatedIn_false {md : Model} {levels outside} {e : Expr}
    (hx : md.explore = .ok (levels, outside)) (hv : md.violatedIn (graph levels) e = .ok false) :
    ∃ init f, md.initial = .ok (init, outside) ∧ md.negated (graph levels) e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (md.fairness.foldl .and f).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧
        ¬ (md.fairness.foldl .and f).Sat (evalAtoms md.atom) run := by
  unfold Model.violatedIn at hv
  simp only [bind, Except.bind] at hv
  split at hv
  · cases hv
  next f hf =>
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
  obtain ⟨init, hi, hn⟩ := Model.unsat_run hx hr
  exact ⟨init, f, hi, hf, hn⟩

/-- Where `ref model` says a property holds, no run of the system it
searched, from an initial state and step by step, satisfies the fairness
and violates the property. -/
theorem Model.check_holds {md : Model} {v} (h : md.check = .ok v) {x} (hm : (x, .ok true) ∈ v.properties) :
    ∃ levels e init outside f, md.explore = .ok (levels, outside) ∧ (x, e) ∈ md.properties ∧ md.initial = .ok (init, outside) ∧
      md.negated (graph levels) e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (md.fairness.foldl .and f).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧
        ¬ (md.fairness.foldl .and f).Sat (evalAtoms md.atom) run := by
  obtain ⟨levels, outside, e, hx, hxe, hv⟩ := Model.check_property h hm
  obtain ⟨init, f, hi, hf, hn⟩ := Model.violatedIn_false hx hv
  exact ⟨levels, e, init, outside, f, hx, hxe, hi, hf, hn⟩

theorem Ltl.conj_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} (f g : Ltl α) :
    (Ltl.conj f g).Sat I b ↔ f.Sat I b ∧ g.Sat I b := by
  unfold Ltl.conj; split <;> simp_all [Ltl.Sat]

theorem foldl_conj_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (l : List (Ltl α)) (f : Ltl α), (l.foldl .conj f).Sat I b → f.Sat I b ∧ ∀ q ∈ l, q.Sat I b
  | [], _, h => ⟨h, by simp⟩
  | q :: l, f, h => by
    obtain ⟨h1, h2⟩ := foldl_conj_sat l _ h
    obtain ⟨hf, hq⟩ := (Ltl.conj_sat f q).1 h1
    exact ⟨hf, List.forall_mem_cons.2 ⟨hq, h2⟩⟩

/-- A behavior that satisfies a property satisfies each part of it TLC
checks (`tlcParts`), as `toLtl` reads the part. -/
theorem tlcParts_sat {σ : Type _} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} {c : Ctx}
    (ρ : Env) (e : Expr) (d : Nat) {ps f} (hp : tlcParts c ρ e d = .ok ps) (hf : toLtl c ρ true e d = .ok f)
    (hs : f.Sat I b) : ∀ q ∈ ps, ∀ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g → g.Sat I b := by
  intro q hq g hg
  have hf0 := hf
  -- the part is the property itself
  have whole : ps = [(e, ρ, d)] → g.Sat I b := by
    intro h; subst h
    simp only [List.mem_singleton] at hq; subst hq
    rw [hf0] at hg; cases hg; exact hs
  unfold tlcParts at hp
  by_cases ht : temporal c ρ 64 e = false
  · simp only [ht, Bool.not_false, ite_true, pure, Except.pure, Except.ok.injEq] at hp
    exact whole hp.symm
  simp only [Bool.not_eq_false] at ht
  by_cases hd : d > 1000
  · simp [ht, hd, unknown, throw, throwThe, MonadExceptOf.throw] at hp
  unfold toLtl at hf
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false] at hp hf
  generalize he : e = e0 at hp hf whole
  split at hp
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
    | skip
  · -- a /\ b
    rename_i a b'
    simp only [ite_true] at hf
    cases ha : tlcParts c ρ a d <;> simp only [ha, bind, Except.bind, reduceCtorEq] at hp
    cases hb : tlcParts c ρ b' d <;> simp only [hb, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at hp
    cases fa : toLtl c ρ true a d <;> simp only [fa, bind, Except.bind, reduceCtorEq] at hf
    cases fb : toLtl c ρ true b' d <;> simp only [fb, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at hf
    subst hp hf
    obtain ⟨sa, sb⟩ := (Ltl.conj_sat _ _).1 hs
    rcases List.mem_append.1 hq with hq | hq
    · exact tlcParts_sat ρ a d ha fa sa q hq g hg
    · exact tlcParts_sat ρ b' d hb fb sb q hq g hg
  · -- LET
    exact tlcParts_sat _ _ d hp hf hs q hq g hg
  · -- \A x \in s : b
    rename_i x s b'
    cases hv : c.ev .empty ρ s <;> simp only [hv, bind, Except.bind, reduceCtorEq] at hp hf
    rename_i v0
    cases hs' : asSet v0 <;> simp only [hs', reduceCtorEq] at hp hf
    rename_i vs
    cases hr : vs.mapM (fun v => tlcParts c ((x, .val v) :: ρ) b' d) <;>
      simp only [hr, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at hp
    cases hl : vs.mapM (fun v => toLtl c ((x, .val v) :: ρ) true b' d) <;>
      simp only [hl, pure, Except.pure, Except.ok.injEq, beq_self_eq_true, ite_true] at hf
    all_goals first | (cases hf; done) | skip
    subst hp hf
    rename_i R L
    obtain ⟨-, hL⟩ := foldl_conj_sat L _ hs
    obtain ⟨eR, gR⟩ := mapM_ok_get hr
    obtain ⟨eL, gL⟩ := mapM_ok_get hl
    obtain ⟨r, hrR, hqr⟩ := List.mem_flatten.1 hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrR
    have hi' : i < vs.length := eR ▸ hi
    exact tlcParts_sat _ b' d (gR i hi') (gL i hi') (hL _ (List.getElem_mem (eL ▸ hi'))) q hqr g hg
  · -- a name
    split at hp
    all_goals first
      | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
      | skip
    all_goals
      rename_i hx
      simp only [hx] at hf
      exact tlcParts_sat _ _ _ hp hf hs q hq g hg
  · -- an operator
    split at hp
    all_goals first
      | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
      | skip
    rename_i hx
    split at hp
    · simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm
    rename_i hx hl
    split at hf
    all_goals first
      | (obtain ⟨h1, h2⟩ := Expr.op.inj ‹Expr.op _ _ = Expr.op _ _›; subst h1 h2; exfalso; solve_by_elim)
      | (cases ‹Expr.op _ _ = _›; done)
      | (simp [unknown, throw, throwThe, MonadExceptOf.throw] at hf; done)
      | skip
    obtain ⟨h1, h2⟩ := Expr.op.inj ‹Expr.op _ _ = Expr.op _ _›; subst h1 h2
    simp only [hx, hl] at hf
    exact tlcParts_sat _ _ _ hp hf hs q hq g hg
termination_by (1001 - d, sizeOf e)
decreasing_by all_goals subst he; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; simp; omega)

theorem mapM_ok_intro {α β ε} {f : α → Except ε β} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) →
    ∃ r, l.mapM f = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (.head _)
    obtain ⟨r, hr⟩ := mapM_ok_intro fun x hx => h x (.tail _ hx)
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr, bind, Except.bind, pure, Except.pure]⟩

theorem foldl_conj_sat_of {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (l : List (Ltl α)) (f : Ltl α), f.Sat I b → (∀ q ∈ l, q.Sat I b) → (l.foldl .conj f).Sat I b
  | [], _, hf, _ => hf
  | q :: l, f, hf, h => foldl_conj_sat_of l _ ((Ltl.conj_sat f q).2 ⟨hf, h q (.head _)⟩) fun x hx => h x (.tail _ hx)

/-- The converse of `tlcParts_sat`: where each part TLC checks (`tlcParts`) has a formula
`toLtl` writes and it holds of a behavior, the formula of the whole does, and `toLtl` writes it. -/
theorem tlcParts_toLtl {σ : Type _} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} {c : Ctx}
    (ρ : Env) (e : Expr) (d : Nat) {ps} (hp : tlcParts c ρ e d = .ok ps)
    (hok : ∀ q ∈ ps, ∃ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g) :
    ∃ f, toLtl c ρ true e d = .ok f ∧
      ((∀ q ∈ ps, ∀ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g → g.Sat I b) → f.Sat I b) := by
  have whole : ps = [(e, ρ, d)] → ∃ f, toLtl c ρ true e d = .ok f ∧
      ((∀ q ∈ ps, ∀ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g → g.Sat I b) → f.Sat I b) := by
    intro h; subst h
    obtain ⟨g, hg⟩ := hok _ (.head _)
    exact ⟨g, hg, fun hs => hs _ (.head _) g hg⟩
  unfold tlcParts at hp
  by_cases ht : temporal c ρ 64 e = false
  · simp only [ht, Bool.not_false, ite_true, pure, Except.pure, Except.ok.injEq] at hp
    exact whole hp.symm
  simp only [Bool.not_eq_false] at ht
  by_cases hd : d > 1000
  · simp [ht, hd, unknown, throw, throwThe, MonadExceptOf.throw] at hp
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false] at hp
  generalize he : e = e0 at hp whole
  split at hp
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
    | skip
  · -- a /\ b
    rename_i a b'
    rw [toLtl.eq_def]; rw [he] at ht
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
    cases ha : tlcParts c ρ a d <;> simp only [ha, bind, Except.bind, reduceCtorEq] at hp
    cases hb : tlcParts c ρ b' d <;> simp only [hb, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at hp
    subst hp
    obtain ⟨fa, hfa, sa⟩ := tlcParts_toLtl ρ a d ha (fun q hq => hok q (List.mem_append_left _ hq))
    obtain ⟨fb, hfb, sb⟩ := tlcParts_toLtl ρ b' d hb (fun q hq => hok q (List.mem_append_right _ hq))
    exact ⟨_, by simp [hfa, hfb, bind, Except.bind, pure, Except.pure], fun hs => (Ltl.conj_sat _ _).2
      ⟨sa fun q hq => hs q (List.mem_append_left _ hq), sb fun q hq => hs q (List.mem_append_right _ hq)⟩⟩
  · -- LET
    rw [toLtl.eq_def]; rw [he] at ht
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
    exact tlcParts_toLtl _ _ d hp hok
  · -- \A x \in s : b
    rename_i x s b'
    rw [toLtl.eq_def]; rw [he] at ht
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
    cases hv : c.ev .empty ρ s <;> simp only [hv, bind, Except.bind, reduceCtorEq] at hp ⊢
    rename_i v0
    cases hs' : asSet v0 <;> simp only [hs', reduceCtorEq] at hp ⊢
    rename_i vs
    cases hr : vs.mapM (fun v => tlcParts c ((x, .val v) :: ρ) b' d) <;>
      simp only [hr, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at hp
    rename_i R
    subst hp
    obtain ⟨eR, gR⟩ := mapM_ok_get hr
    have hi : ∀ v ∈ vs, ∃ L, toLtl c ((x, .val v) :: ρ) true b' d = .ok L ∧
        ((∀ q ∈ R.flatten, ∀ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g → g.Sat I b) → L.Sat I b) := by
      intro v hv'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
      obtain ⟨L, hL, sL⟩ := tlcParts_toLtl _ b' d (gR i (by omega))
        fun q hq => hok q (List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hq⟩)
      exact ⟨L, hL, fun hs => sL fun q hq => hs q (List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hq⟩)⟩
    obtain ⟨L, hL⟩ := mapM_ok_intro fun v hv' => (hi v hv').imp fun _ h => h.1
    refine ⟨L.foldl .conj .tt, by simp [hL, pure, Except.pure], fun hs => foldl_conj_sat_of L .tt trivial fun q hq => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨eL, gL⟩ := mapM_ok_get hL
    obtain ⟨L', hL', hs''⟩ := hi vs[j] (List.getElem_mem (by omega))
    have := gL j (by omega)
    rw [hL'] at this; cases this; exact hs'' hs
  · -- a name
    rename_i x
    split at hp
    all_goals first
      | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
      | skip
    all_goals
      rename_i hx
      rw [toLtl.eq_def]; rw [he] at ht
      simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
      simp only [hx]
      exact tlcParts_toLtl _ _ _ hp hok
  · -- an operator
    rename_i f args
    split at hp
    all_goals first
      | (simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm)
      | skip
    rename_i hx
    split at hp
    · simp only [pure, Except.pure, Except.ok.injEq] at hp; exact whole hp.symm
    rename_i hx hl
    rw [toLtl.eq_def]; rw [he] at ht
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
    simp only [hx, hl]
    exact tlcParts_toLtl _ _ _ hp hok
termination_by (1001 - d, sizeOf e)
decreasing_by all_goals subst he; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; simp; omega)

/-- Where `toLtl` writes a formula of each part TLC checks (`tlcParts`), it writes one of the whole. -/
theorem tlcParts_ok {c : Ctx} (ρ : Env) (e : Expr) (d : Nat) {ps} (hp : tlcParts c ρ e d = .ok ps)
    (hok : ∀ q ∈ ps, ∃ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g) : ∃ f, toLtl c ρ true e d = .ok f := by
  obtain ⟨f, hf, -⟩ := tlcParts_toLtl (I := fun _ _ _ _ => True) (b := fun _ => ()) ρ e d hp hok
  exact ⟨f, hf⟩

/-- Where each part TLC checks (`tlcParts`) of a property has a formula `toLtl` writes and it holds
of a behavior, the formula `toLtl` writes of the property does. -/
theorem tlcParts_sat_rev {σ : Type _} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} {c : Ctx}
    (ρ : Env) (e : Expr) (d : Nat) {ps f} (hp : tlcParts c ρ e d = .ok ps)
    (hok : ∀ q ∈ ps, ∃ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g) (hf : toLtl c ρ true e d = .ok f)
    (hs : ∀ q ∈ ps, ∀ g, toLtl c q.2.1 true q.1 q.2.2 = .ok g → g.Sat I b) : f.Sat I b := by
  obtain ⟨f', hf', h⟩ := tlcParts_toLtl (I := I) (b := b) ρ e d hp hok
  rw [hf] at hf'; cases hf'; exact h hs

/-- The conjuncts of a specification, as `mkModel` reads them: of the formula `toLtl` writes of each
part TLC splits it into (`tlcParts`), each with whether its part is temporal. -/
theorem specConjuncts_spec {c : Ctx} {s : String} {gs} (h : specConjuncts c s = .ok gs) :
    ∃ ps, tlcParts c [] (.name s) = .ok ps ∧ (∀ q ∈ ps, ∃ F, toLtl c q.2.1 true q.1 q.2.2 = .ok F) ∧
      ∀ x, x ∈ gs ↔ ∃ q ∈ ps, ∃ F, toLtl c q.2.1 true q.1 q.2.2 = .ok F ∧ x.1 ∈ F.conjuncts ∧
        x.2 = temporal c q.2.1 64 q.1 := by
  unfold specConjuncts at h
  cases hp : tlcParts c [] (.name s) with
  | error => simp [hp, bind, Except.bind] at h
  | ok ps =>
    simp only [hp, bind, Except.bind] at h
    cases hm : ps.mapM (partConjuncts c) with
    | error => simp [hm] at h
    | ok r =>
      simp only [hm, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨hlen, hr⟩ := mapM_ok_get hm
      have hpc : ∀ q l, partConjuncts c q = .ok l → ∃ F, toLtl c q.2.1 true q.1 q.2.2 = .ok F ∧
          l = F.conjuncts.map (·, temporal c q.2.1 64 q.1) := by
        intro q l h
        unfold partConjuncts at h
        cases hF : toLtl c q.2.1 true q.1 q.2.2 <;> simp [hF, bind, Except.bind, pure, Except.pure] at h
        exact ⟨_, rfl, h.symm⟩
      refine ⟨ps, rfl, fun q hq => ?_, fun x => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        obtain ⟨F, hF, -⟩ := hpc _ _ (hr i hi)
        exact ⟨F, hF⟩
      · constructor
        · intro hx
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          have hj' : j < ps.length := hlen ▸ hj
          obtain ⟨F, hF, hl'⟩ := hpc _ _ (hr j hj')
          rw [hl'] at hxl
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hxl
          exact ⟨ps[j], List.getElem_mem hj', F, hF, hg, rfl⟩
        · rintro ⟨q, hq, F, hF, hg, ht⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
          obtain ⟨F', hF', hl'⟩ := hpc _ _ (hr i hi)
          rw [hF] at hF'; cases hF'
          refine List.mem_flatten.2 ⟨r[i]'(hlen ▸ hi), List.getElem_mem _, ?_⟩
          rw [hl']
          exact List.mem_map.2 ⟨x.1, hg, by rw [← ht]⟩

/-- Of a `SPECIFICATION`, the model's initial atoms, actions and fairness are the conjuncts
`specConjuncts` gives, in the model's context, which is the evaluator's. -/
theorem mkModel_spec_arm {m cfg univ md s} (h : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s) :
    (∃ w, md.c = world .exec w) ∧ ∃ gs, specConjuncts md.c s = .ok gs ∧
      md.init = gs.filterMap (fun (g, t) => if Ltl.fair g t then none else Ltl.initPart g) ∧
      md.box = gs.filterMap (fun (g, _) => Ltl.boxPart g) ∧
      md.fairness = (gs.filter fun (g, t) => Ltl.fair g t).map (·.1) := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    exact ⟨⟨_, rfl⟩, _, ‹specConjuncts _ _ = _›, rfl, rfl, rfl⟩

/-- The parts of a formula a behavior satisfies hold where TLC checks
them, on it: at its first state, at each, or on each step. So a part
false there is a violation. -/
theorem Ltl.boxes_sat {σ : Type _} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ {f : Formula}, f.Sat I b → ∀ {p ρ k}, (p, ρ, k) ∈ f.boxes →
      match k with
      | .init => I (p, ρ) (b 0) (b 1) true
      | _ => ∀ i, I (p, ρ) (b i) (b (i + 1)) true := by
  intro f h p ρ k hm
  induction f with
  | and f g hf hg =>
    rcases List.mem_append.1 (by simpa only [boxes] using hm) with hm | hm
    · exact hf h.1 hm
    · exact hg h.2 hm
  | ff => exact h.elim
  | atom a pos =>
    obtain ⟨q, ρ'⟩ := a
    cases pos <;> simp [boxes] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm; exact h
  | always f =>
    unfold boxes at hm
    split at hm <;> simp_all [Sat]
  | _ => simp [boxes] at hm

/-- Where `boxViolates`, a part of the property TLC checks as it finds
states (`tlcParts`, `tlcBoxed`) is false at a state or step of `found`:
one of its boxes, which `tlcParts_sat` and `Ltl.boxes_sat` say each
behavior satisfying the property satisfies. -/
theorem boxViolates_true {c : Ctx} {found e} (h : boxViolates c found e = .ok true) :
    ∃ ps, tlcParts c [] e = .ok ps ∧ ∃ p ∈ ps, tlcBoxed c p.2.1 p.1 = true ∧
      ∃ f, toLtl c p.2.1 true p.1 p.2.2 = .ok f ∧
        ∃ b ∈ f.boxes, ∃ q ∈ found, boxFalse c b q = .ok true := by
  unfold boxViolates at h
  cases hps : tlcParts c [] e with
  | error => simp [hps, bind, Except.bind] at h
  | ok ps =>
    simp only [hps, bind, Except.bind] at h
    have := anyM_ok h
    simp only [ite_true] at this
    obtain ⟨⟨p, ρ, d⟩, hm, hp⟩ := this
    by_cases hb : tlcBoxed c ρ p = true
    · simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false] at hp
      cases hf : toLtl c ρ true p d with
      | error => simp [hf] at hp
      | ok f =>
        simp only [hf] at hp
        have := anyM_ok hp
        simp only [ite_true] at this
        obtain ⟨b, hb', hq⟩ := this
        have := anyM_ok hq
        simp only [ite_true] at this
        obtain ⟨q, hq, hfalse⟩ := this
        exact ⟨ps, rfl, (p, ρ, d), hm, hb, f, hf, b, hb', q, hq, hfalse⟩
    · simp [hb, pure, Except.pure] at hp

/-- Where `violatedIn` finds a violation, the counterexample passed
`validate`: `Model.validate_sound` says what it is. -/
theorem Model.violatedIn_true {md : Model} {g e} (h : md.violatedIn g e = .ok true) :
    ∃ trace j, trace.all (fun s => s.plain md.c.w.vars && s.canonical && s.apart) = true ∧ md.validate trace (some j) (some e) true = .ok true := by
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
    by_cases hp : (run.map (g.states[·]!)).all (fun s => s.plain md.c.w.vars && s.canonical && s.apart) = true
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
       ∃ trace j, trace.all (fun s => s.plain md.c.w.vars && s.canonical && s.apart) = true ∧
         md.validate trace (some j) (some e) true = .ok true) := by
  obtain ⟨levels, init, e, hx, hxe, ⟨ho, _⟩ | ⟨_, hv⟩⟩ := Model.check_prop h hm
  · exact ⟨levels, init, e, hx, hxe, .inl ho⟩
  · exact ⟨levels, init, e, hx, hxe, .inr (Model.violatedIn_true hv)⟩

/-! ## What `ref trace` says of a trace -/

/-- `r`, its error saying it came from state `k` (from 1). -/
def atState (k : Nat) (r : M α) : M α :=
  match r with
  | .error (.undef why) => undef s!"{why}, at state {k}"
  | .error (.undefBool why) => .error (.undefBool s!"{why}, at state {k}")
  | .error (.unknown why) => unknown s!"{why}, at state {k}"
  | ok => ok

/-- The first `k` (from 1) of `n` that `bad` holds of, if any. Where
TLA⁺ leaves it open at one, a later one it holds of shows it holds of
some, but not which is first: `unknown`, not `undef`. -/
def firstAt (n : Nat) (bad : Nat → M Bool) : M (Option Nat) := go 1 none (n + 1)
where
  go (k : Nat) (opened : Option Err) : Nat → M (Option Nat)
    | 0 => pure none
    | fuel + 1 => if k > n then (match opened with | some e => .error e | none => pure none) else
      match atState k (bad k) with
      | .ok true => match opened with
        | none => pure (some k)
        | some (.undef why) | some (.undefBool why) | some (.unknown why) =>
          unknown s!"which is first, as TLA⁺ leaves one before {k} open: {why}"
      | .ok false => go (k + 1) opened fuel
      | .error (.unknown why) => unknown why
      | .error e => go (k + 1) (opened <|> some e) fuel

/-- The first state (from 1) that is not initial, or the step to it not
allowed, if any. -/
def Model.firstWrong (md : Model) (trace : List State) : M (Option Nat) := do
  let some s0 := trace.head? | pure (some 1)
  let steps := (trace.zip trace.tail).toArray
  firstAt trace.length fun k => if k == 1 then (! ·) <$> md.init.allM (·.holdsInit md.c s0)
    else match steps[k - 2]? with
      | some (s, t) => (! ·) <$> md.step s t
      | none => pure false

/-- The first state (from 1) of `trace` that the invariant `e` is false of, if any. -/
def Model.firstViolation (md : Model) (trace : List State) (e : Expr) : M (Option Nat) :=
  firstAt trace.length fun k => match trace[k - 1]? with
    | some s => (! ·) <$> holds md.c s none [] e
    | none => pure false

/-- Once a state is left open, `firstAt` answers no state, nor none. -/
theorem firstAt.go_opened {n : Nat} {bad : Nat → M Bool} : ∀ {fuel k e} {r : Option Nat},
    fuel + k = n + 2 → k ≤ n + 1 → firstAt.go n bad k (some e) fuel = .ok r → False
  | 0, _, _, _, hf, hk, _ => by omega
  | fuel + 1, k, e, r, hf, hk, h => by
    unfold firstAt.go at h
    split at h
    · cases h
    rename_i hkn
    rcases hb : bad k with e' | b
    · rw [hb] at h
      cases e' <;> simp only [atState, undef, unknown, throw, throwThe, MonadExceptOf.throw, Option.orElse] at h
      all_goals first | cases h | exact firstAt.go_opened (by omega) (by omega) h
    · rw [hb] at h
      cases b <;> simp only [atState] at h
      · exact firstAt.go_opened (by omega) (by omega) h
      · cases e <;> simp [unknown, throw, throwThe, MonadExceptOf.throw] at h

/-- Where `firstAt` finds `r`, `bad` holds of it and of none before it. -/
theorem firstAt.go_some {n : Nat} {bad : Nat → M Bool} : ∀ {fuel k opened r},
    fuel + k = n + 2 → k ≤ n + 1 → firstAt.go n bad k opened fuel = .ok (some r) →
      k ≤ r ∧ r ≤ n ∧ bad r = .ok true ∧ ∀ k', k ≤ k' → k' < r → bad k' = .ok false
  | 0, _, _, _, hf, hk, _ => by omega
  | fuel + 1, k, opened, r, hf, hk, h => by
    cases opened with
    | some e => exact (firstAt.go_opened hf hk h).elim
    | none =>
    unfold firstAt.go at h
    split at h
    · simp [pure, Except.pure] at h
    rename_i hkn
    rcases hb : bad k with e' | b
    · rw [hb] at h
      cases e' <;> simp only [atState, undef, unknown, throw, throwThe, MonadExceptOf.throw, Option.orElse] at h
      all_goals first | cases h | exact (firstAt.go_opened (by omega) (by omega) h).elim
    · rw [hb] at h
      cases b <;> simp only [atState] at h
      · obtain ⟨hkr, hrn, hr, hbefore⟩ := firstAt.go_some (by omega) (by omega) h
        refine ⟨by omega, hrn, hr, fun k' h1 h2 => ?_⟩
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact hb
        · exact hbefore k' h1 h2
      · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, by omega, hb, fun k' h1 h2 => by omega⟩

/-- Where `firstAt` finds none, `bad` holds of none of `k` to `n`. -/
theorem firstAt.go_none {n : Nat} {bad : Nat → M Bool} : ∀ {fuel k opened},
    fuel + k = n + 2 → k ≤ n + 1 → firstAt.go n bad k opened fuel = .ok none →
      ∀ k', k ≤ k' → k' ≤ n → bad k' = .ok false
  | 0, _, _, hf, hk, _ => by omega
  | fuel + 1, k, opened, hf, hk, h => by
    cases opened with
    | some e => exact (firstAt.go_opened hf hk h).elim
    | none =>
    intro k' h1 h2
    unfold firstAt.go at h
    split at h
    · omega
    rename_i hkn
    rcases hb : bad k with e' | b
    · rw [hb] at h
      cases e' <;> simp only [atState, undef, unknown, throw, throwThe, MonadExceptOf.throw, Option.orElse] at h
      all_goals first | cases h | exact (firstAt.go_opened (by omega) (by omega) h).elim
    · rw [hb] at h
      cases b <;> simp only [atState] at h
      · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
        · exact hb
        · exact firstAt.go_none (by omega) (by omega) h k' h1 h2
      · simp [pure, Except.pure] at h

theorem firstAt_some {n : Nat} {bad : Nat → M Bool} {r : Nat} (h : firstAt n bad = .ok (some r)) :
    1 ≤ r ∧ r ≤ n ∧ bad r = .ok true ∧ ∀ k', 1 ≤ k' → k' < r → bad k' = .ok false :=
  firstAt.go_some (by omega) (by omega) h

theorem firstAt_none {n : Nat} {bad : Nat → M Bool} (h : firstAt n bad = .ok none) :
    ∀ k', 1 ≤ k' → k' ≤ n → bad k' = .ok false :=
  firstAt.go_none (by omega) (by omega) h

end Manyanlib.Ref
