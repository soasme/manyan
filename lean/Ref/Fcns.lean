import Ref.Sets

/-!
# Functions, as TLA⁺ defines them

`[x \in S |-> e][a]` is `e` with `x` the element of `S` equal to `a`,
where the evaluator answers, for an enumerated `S` of values with nothing
kept unevaluated (`fcn_app`); so `[x \in S |-> e][u]` is `e[u/x]` for
each element `u` of `S` (`fcn_app_elem`). The function it builds maps
no value twice (`mkFcn_sound`).
-/
namespace Ref

/-- In a list no two elements of which are equal, two equal members are
the same element. -/
theorem apart_eq : ∀ {l : List Val}, l.Pairwise (fun u w => ¬Feq u w) →
    ∀ {u u'}, u ∈ l → u' ∈ l → Feq u u' → u = u'
  | k :: l, hp, u, u', hu, hu', e => by
    have ⟨hk, hl⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hu with ku | lu <;> rcases List.mem_cons.1 hu' with ku' | lu'
    · rw [ku, ku']
    · subst ku; exact absurd e (hk u' lu')
    · subst ku'; exact absurd (feq_symm e) (hk u lu)
    · exact apart_eq hl lu lu' e

theorem mapM_graph {f : Val → M Val} : ∀ {l : List Val} {g : List (Val × Val)},
    l.mapM (fun v => do pure (v, ← f v)) = .ok g → g.map Prod.fst = l ∧ ∀ p ∈ g, f p.1 = .ok p.2
  | [], g, h => by cases h; simp
  | v :: l, g, h => by
    rw [List.mapM_cons] at h
    rcases e : f v with err | r
    · rw [e] at h; cases h
    · rcases e' : l.mapM (fun v => do pure (v, ← f v)) with err | g'
      · rw [e, e'] at h; cases h
      · rw [e, e'] at h; cases h
        obtain ⟨h1, h2⟩ := mapM_graph e'
        refine ⟨by simp [h1], fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact e
        · exact h2 p hp

namespace Ctx
variable {c : Ctx} (hc : EqSound c)
include hc

theorem mkFcn_fold : ∀ (g out out' : List (Val × Val)), (∀ p ∈ out ++ g, Ground p.1) →
    (out.map Prod.fst).Pairwise (fun u w => ¬Feq u w) →
    g.foldlM (fun out (k, v) => do
      if ← anyOf (out.map fun ((k', _) : Val × Val) => c.eq k k') then undef "a function that maps a value twice"
      pure (out ++ [(k, v)])) out = .ok out' →
    out' = out ++ g ∧ (out'.map Prod.fst).Pairwise (fun u w => ¬Feq u w)
  | [], out, out', _, hp, h => by cases h; simpa using hp
  | (k, v) :: g, out, out', hg, hp, h => by
    rw [List.foldlM_cons] at h
    rcases e : anyOf (out.map fun ((k', _) : Val × Val) => c.eq k k') with err | b
    · simp [e, bind, Except.bind] at h
    · cases b
      · simp only [e, bind, Except.bind, pure, Except.pure] at h
        have hk : Ground k := hg (k, v) (by simp)
        have hap : ∀ p ∈ out, ¬Feq k p.1 := fun p hp e' => by
          have := hc.eq k p.1 false hk (hg p (by simp [hp]))
            (anyOf_false e _ (List.mem_map_of_mem (f := fun (q : Val × Val) => c.eq k q.1) hp))
          rw [Feq] at e'; simp_all
        have hl : out ++ [(k, v)] ++ g = out ++ (k, v) :: g := by simp
        have := mkFcn_fold g (out ++ [(k, v)]) out' (hl ▸ hg)
          (by
            rw [List.map_append]
            exact List.pairwise_append.2 ⟨hp, by simp, fun a ha b hb => by
              simp at hb; subst hb
              obtain ⟨p, hp', rfl⟩ := List.mem_map.1 ha
              exact fun e' => hap p hp' (feq_symm e')⟩) h
        rwa [hl] at this
      · simp [e, bind, Except.bind] at h

/-- The evaluator's function is its graph as given, which maps no value
twice. -/
theorem mkFcn_sound {g : List (Val × Val)} {F : Val} (hg : ∀ p ∈ g, Ground p.1) (h : c.mkFcn g = .ok F) :
    F = .fcn g ∧ (g.map Prod.fst).Pairwise (fun u w => ¬Feq u w) := by
  unfold mkFcn at h
  rcases e : g.foldlM (fun out (k, v) => do
      if ← anyOf (out.map fun ((k', _) : Val × Val) => c.eq k k') then undef "a function that maps a value twice"
      pure (out ++ [(k, v)])) [] with err | out
  · rw [e] at h; cases h
  · rw [e] at h; cases h
    obtain ⟨rfl, hp⟩ := mkFcn_fold hc g [] out (by simpa using hg) .nil e
    exact ⟨by simp, by simpa using hp⟩

end Ctx

variable {O : Oracle} {w : World} {n : Nat} (hO : O.Apart) {σ : St} {ρ : Env} {x : String} {body : Expr}
  {l : List Val} (hl : ∀ u ∈ l, Ground u) {F : Val}
  (h : (tie O w (n + 1)).binder σ ρ .fcn x (.set l) body = .ok F)
include hO hl h

/-- `[x \in S |-> e][a]` is `e` with `x` the element of `S` equal to `a`,
where the evaluator answers. -/
theorem fcn_app {a : Val} (ha : Ground a) {r : Val} (hr : (tie O w (n + 1)).app F a = .ok r) :
    ∃ u ∈ l, Feq a u ∧ (tie O w (n + 1)).ev σ ((x, .val u) :: ρ) body = .ok r := by
  have h : (do (tie O w (n + 1)).mkFcn (← l.mapM fun v => do
      pure (v, ← (tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body))) = .ok F := h
  rcases e : l.mapM (fun v => do pure (v, ← (tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body)) with err | g
  · rw [e] at h; cases h
  · rw [e] at h
    obtain ⟨h1, h2⟩ := mapM_graph e
    have hg : ∀ p ∈ g, Ground p.1 := fun p hp => hl p.1 (h1 ▸ List.mem_map_of_mem hp)
    obtain ⟨rfl, -⟩ := Ctx.mkFcn_sound (eqSound_tie O w hO (n + 1)) hg (show (tie O w (n + 1)).mkFcn g = .ok F from h)
    obtain ⟨p, hp, e', rfl⟩ := Ctx.lookupIn_sound (eqSound_tie O w hO n) a g r hg ha hr
    exact ⟨p.1, h1 ▸ List.mem_map_of_mem hp, e', h2 p hp⟩

/-- `[x \in S |-> e][u] = e[u/x]`, for each element `u` of `S`, where the
evaluator answers. -/
theorem fcn_app_elem {u : Val} (hu : u ∈ l) {r : Val} (hr : (tie O w (n + 1)).app F u = .ok r) :
    (tie O w (n + 1)).ev σ ((x, .val u) :: ρ) body = .ok r := by
  obtain ⟨u', hu', e, hev⟩ := fcn_app hO hl h (hl u hu) hr
  have h : (do (tie O w (n + 1)).mkFcn (← l.mapM fun v => do
      pure (v, ← (tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body))) = .ok F := h
  rcases e' : l.mapM (fun v => do pure (v, ← (tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body)) with err | g
  · rw [e'] at h; cases h
  · rw [e'] at h
    obtain ⟨h1, -⟩ := mapM_graph e'
    have hg : ∀ p ∈ g, Ground p.1 := fun p hp => hl p.1 (h1 ▸ List.mem_map_of_mem hp)
    obtain ⟨-, hp⟩ := Ctx.mkFcn_sound (eqSound_tie O w hO (n + 1)) hg (show (tie O w (n + 1)).mkFcn g = .ok F from h)
    rw [h1] at hp
    rwa [apart_eq hp hu hu' e]

end Ref
