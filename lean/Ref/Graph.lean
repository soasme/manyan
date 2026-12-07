import Ref.Check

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

end Ref
