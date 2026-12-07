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
        ¬ (md.fairness.foldl .and f).Sat (evalAtoms md.atom) run := by
  obtain ⟨init, fuel, hi, he, hc⟩ := Model.explore_eq hx
  unfold Model.violatedIn at hv
  simp only [bind, Except.bind] at hv
  split at hv
  · cases hv
  next f hf =>
  refine ⟨init, f, hi, hf, fun run h0 hs hsat => ?_⟩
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
    | true => cases hv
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
  apply satisfiable_none hr hb0 hbs
  have hrun : run = fun k => (graph levels).states[b k]! := funext fun k => (hbst k).symm
  rw [hrun] at hsat
  exact (Ltl.sat_comp (evalAtoms md.atom) (fun i => (graph levels).states[i]!) _ b).2 hsat

end Ref
