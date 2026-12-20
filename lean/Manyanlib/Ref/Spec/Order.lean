import Manyanlib.Ref.Spec.Sequential

/-!
# The order of a module's definitions

Of definitions each mentioning only those before it (`Later`), every
order gives each name the same meaning (`scopeOf_reorder`, `sem_reorder`):
the order ref finds them in (`reorder`) means what the module as written
does.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}


/-- A definition means alike in scopes that agree on what else it mentions
but its parameters. -/
theorem meaningOf_congr_but {ρ ρ' : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (h : ∀ y, Mentions y d → y ≠ x → y ∉ ps → ρ.lookup y = ρ'.lookup y) (hx : ps = [] → ¬ Mentions x d) :
    M.meaningOf ρ x ps d = M.meaningOf ρ' x ps d := by
  by_cases hp : ps = []
  · subst hp
    unfold meaningOf
    simp only [List.isEmpty_nil, if_true]
    rw [den_agree d fun y hy => h y hy (fun e => hx rfl (e ▸ hy)) (List.not_mem_nil)]
  · have hc : ∀ (G : List (Arg U) → Exp U) as,
        M.den (M.bindParams ps as ++ (x, .op G) :: ρ) d = M.den (M.bindParams ps as ++ (x, .op G) :: ρ') d :=
      fun G as => den_agree d fun y hy => lookup_append_of (by
        by_cases hk : y ∈ (M.bindParams ps as).map (·.1)
        · exact .inl hk
        · refine .inr ?_
          simp only [List.lookup]
          split
          · rfl
          · next hne => exact h y hy (by simpa using hne) (by rwa [bindParams_keys] at hk))
    unfold meaningOf
    rw [M.opOf_ext hc]
    simp only [List.isEmpty_iff, hp, if_false]

omit M in
theorem names_split {defs pre post : List (_root_.String × List _root_.String × Expr)} {q}
    (hd : defs = pre ++ q :: post) (hn : (defs.map (·.1)).Nodup) :
    q.1 ∉ pre.map (·.1) ∧ q.1 ∉ post.map (·.1) ∧ ∀ y ∈ pre.map (·.1), y ∉ post.map (·.1) := by
  subst hd
  simp only [List.map_append, List.map_cons] at hn
  have h := List.nodup_append.1 hn
  have h2 := List.nodup_cons.1 h.2.1
  refine ⟨fun hm => h.2.2 _ hm _ (.head _) rfl, h2.1, fun y hy hy' => h.2.2 _ hy _ (.tail _ hy') rfl⟩

theorem scopeOf_at {ρ0 : Scope U} {defs pre post : List (_root_.String × List _root_.String × Expr)} {x ps d}
    (hd : defs = pre ++ (x, ps, d) :: post) (hx : x ∉ post.map (·.1)) :
    (M.scopeOf ρ0 defs).lookup x = some (M.meaningOf (M.scopeOf ρ0 pre) x ps d) := by
  rw [hd, scopeOf_append, scopeOf_cons, scopeOf_lookup hx]
  simp only [List.lookup, beq_self_eq_true]

/-- In the scope of definitions each mentioning only those before it, a
definition's name means what it does in the scope of all of them. -/
theorem scopeOf_fixed {ρ0 : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hn : (defs.map (·.1)).Nodup) (hl : Later defs) :
    ∀ pre x ps d post, defs = pre ++ (x, ps, d) :: post →
      (M.scopeOf ρ0 defs).lookup x = some (M.meaningOf (M.scopeOf ρ0 defs) x ps d) := by
  intro pre x ps d post hd
  obtain ⟨hxpre, hxpost, hpp⟩ := names_split hd hn
  have hl' := hl pre _ post hd
  rw [hd, scopeOf_append, scopeOf_cons, scopeOf_lookup hxpost]
  simp only [List.lookup, beq_self_eq_true]
  congr 1
  refine meaningOf_congr_but (fun y hy hyx hyps => ?_) hl'.2
  have hyp : y ∉ post.map (·.1) := fun hm => hl'.1 y hm ⟨hy, hyps⟩
  rw [scopeOf_lookup hyp]
  simp only [List.lookup, beq_false_of_ne hyx]

/-- Two orders of the same definitions, each mentioning only those before
it: in each, each name means the same. -/
theorem scopeOf_reorder {ρ0 : Scope U} {defs defs' : List (_root_.String × List _root_.String × Expr)}
    (hn : (defs.map (·.1)).Nodup) (hn' : (defs'.map (·.1)).Nodup) (hp : ∀ q, q ∈ defs ↔ q ∈ defs')
    (hl : Later defs) (hl' : Later defs') :
    ∀ y, (M.scopeOf ρ0 defs).lookup y = (M.scopeOf ρ0 defs').lookup y := by
  have hnames : ∀ y, y ∈ defs.map (·.1) ↔ y ∈ defs'.map (·.1) := fun y => by
    simp only [List.mem_map]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, (hp q).1 hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, (hp q).2 hq, e⟩⟩
  -- the first `k` of `defs`, and every name neither defines, look up alike
  have step : ∀ k, ∀ y, (y ∈ (defs.take k).map (·.1) ∨ y ∉ defs.map (·.1)) →
      (M.scopeOf ρ0 defs).lookup y = (M.scopeOf ρ0 defs').lookup y := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simp only [List.take_zero, List.map_nil, List.not_mem_nil, false_or] at hy
      rw [scopeOf_lookup hy, scopeOf_lookup fun h => hy ((hnames y).2 h)]
    | succ k ih =>
      intro y hy
      rcases hy with hy | hy
      · by_cases hk : y ∈ (defs.take k).map (·.1)
        · exact ih y (.inl hk)
        · -- `y` is the `k`th
          obtain ⟨q, hq⟩ : ∃ q, defs[k]? = some q := by
            cases h : defs[k]? with
            | none =>
              rw [List.take_add_one, h] at hy; simp only [Option.toList_none, List.append_nil] at hy
              exact absurd hy hk
            | some q => exact ⟨q, rfl⟩
          obtain ⟨x, ps, d⟩ := q
          have hyx : y = x := by
            rw [List.take_add_one, hq] at hy
            simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton] at hy
            exact hy.resolve_left hk
          subst hyx
          have hkl : k < defs.length := by
            rcases Nat.lt_or_ge k defs.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hq; cases hq
          have hd : defs = defs.take k ++ (y, ps, d) :: defs.drop (k + 1) := by
            have e1 := (List.take_append_drop k defs).symm
            have he : defs[k] = (y, ps, d) := by rw [List.getElem?_eq_getElem hkl] at hq; exact Option.some.inj hq
            rw [List.drop_eq_getElem_cons hkl, he] at e1
            exact e1
          have hm' : (y, ps, d) ∈ defs' := (hp _).1 (by rw [hd]; simp)
          obtain ⟨pre', post', hd'⟩ := List.append_of_mem hm'
          obtain ⟨-, hypost, -⟩ := names_split hd hn
          rw [scopeOf_at hd hypost, scopeOf_fixed hn' hl' _ y ps d _ hd']
          congr 1
          have hl0 := hl _ _ _ hd
          refine meaningOf_congr_but (fun z hz hzy hzps => ?_) hl0.2
          have hzpost : z ∉ (defs.drop (k + 1)).map (·.1) := fun h => hl0.1 z h ⟨hz, hzps⟩
          have hzl : z ∉ ((y, ps, d) :: defs.drop (k + 1)).map (·.1) := by
            simp only [List.map_cons, List.mem_cons, not_or]
            exact ⟨hzy, hzpost⟩
          have e1 : (M.scopeOf ρ0 (defs.take k)).lookup z = (M.scopeOf ρ0 defs).lookup z := by
            conv => rhs; rw [hd, scopeOf_append]
            rw [scopeOf_lookup hzl]
          rw [e1]
          refine ih z ?_
          by_cases hz' : z ∈ defs.map (·.1)
          · left
            rw [hd] at hz'
            simp only [List.map_append, List.mem_append] at hz'
            exact hz'.resolve_right hzl
          · exact .inr hz'
      · exact ih y (.inr hy)
  intro y
  by_cases hy : y ∈ defs.map (·.1)
  · exact step defs.length y (.inl (by rw [List.take_length]; exact hy))
  · exact step 0 y (.inr hy)

/-- So, of every expression, `sem` of either order. -/
theorem sem_reorder {κ : Scope U} {defs defs' : List (_root_.String × List _root_.String × Expr)}
    (hn : (defs.map (·.1)).Nodup) (hn' : (defs'.map (·.1)).Nodup) (hp : ∀ q, q ∈ defs ↔ q ∈ defs')
    (hl : Later defs) (hl' : Later defs') (e : Expr) : M.sem κ defs e = M.sem κ defs' e :=
  by unfold sem; rw [scopeRec_flat hl, scopeRec_flat hl']; exact den_agree e fun y _ => scopeOf_reorder hn hn' hp hl hl' y

end Manyanlib.Ref.Spec.Model
