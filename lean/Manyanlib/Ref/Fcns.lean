import Manyanlib.Ref.Sets

/-!
# Functions, as TLA⁺ defines them

`[x \in S |-> e][a]` is `e` with `x` the element of `S` equal to `a`,
where the evaluator answers, for an enumerated `S` of values with nothing
kept unevaluated (`fcn_app`); so `[x \in S |-> e][u]` is `e[u/x]` for
each element `u` of `S` (`fcn_app_elem`). The function it builds maps
no value twice (`mkFcn_sound`). `[f EXCEPT ![k] = e]` has `f`'s domain,
and maps `k` to `e` with `@` the value `f` maps it to, and every other
value as `f` does (`except_domain`, `except_app`).
-/
namespace Manyanlib.Ref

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

section
variable {O : Oracle} {w : World} {n : Nat} (hO : O.Apart) {σ : St} {ρ : Env} {x : String} {body : Expr}
  {l : List Val} (hl : ∀ u ∈ l, Ground u) {F : Val}
  (h : (tie O w (n + 1)).binder σ ρ .fcn x (.set l) body = .ok F)
include hO hl h

/-- `[x \in S |-> e][a]` is `e` with `x` the element of `S` equal to `a`,
where the evaluator answers. -/
theorem fcn_app {a : Val} (ha : Ground a) {r : Val} (hr : (tie O w (n + 1)).app F a = .ok r) :
    ∃ u ∈ l, Feq a u ∧ (tie O w (n + 1)).ev σ ((x, .val u) :: ρ) body = .ok r := by
  have h : (do (tie O w (n + 1)).mkFcn (← l.mapM fun v => do
      pure (v, ← part ((tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body)))) = .ok F := h
  rcases e : l.mapM (fun v => do pure (v, ← part ((tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body))) with err | g
  · rw [e] at h; cases h
  · rw [e] at h
    obtain ⟨h1, h2⟩ := mapM_graph e
    have hg : ∀ p ∈ g, Ground p.1 := fun p hp => hl p.1 (h1 ▸ List.mem_map_of_mem hp)
    obtain ⟨rfl, -⟩ := Ctx.mkFcn_sound (eqSound_tie O w hO (n + 1)) hg (show (tie O w (n + 1)).mkFcn g = .ok F from h)
    obtain ⟨p, hp, e', rfl⟩ := Ctx.lookupIn_sound (eqSound_tie O w hO n) a g r hg ha hr
    exact ⟨p.1, h1 ▸ List.mem_map_of_mem hp, e', soft_ok (h2 p hp)⟩

/-- `[x \in S |-> e][u] = e[u/x]`, for each element `u` of `S`, where the
evaluator answers. -/
theorem fcn_app_elem {u : Val} (hu : u ∈ l) {r : Val} (hr : (tie O w (n + 1)).app F u = .ok r) :
    (tie O w (n + 1)).ev σ ((x, .val u) :: ρ) body = .ok r := by
  obtain ⟨u', hu', e, hev⟩ := fcn_app hO hl h (hl u hu) hr
  have h : (do (tie O w (n + 1)).mkFcn (← l.mapM fun v => do
      pure (v, ← part ((tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body)))) = .ok F := h
  rcases e' : l.mapM (fun v => do pure (v, ← part ((tie O w (n + 1)).ev σ ((x, .val v) :: ρ) body))) with err | g
  · rw [e'] at h; cases h
  · rw [e'] at h
    obtain ⟨h1, -⟩ := mapM_graph e'
    have hg : ∀ p ∈ g, Ground p.1 := fun p hp => hl p.1 (h1 ▸ List.mem_map_of_mem hp)
    obtain ⟨-, hp⟩ := Ctx.mkFcn_sound (eqSound_tie O w hO (n + 1)) hg (show (tie O w (n + 1)).mkFcn g = .ok F from h)
    rw [h1] at hp
    rwa [apart_eq hp hu hu' e]
end

/-! ## `EXCEPT` -/

section
variable {O : Oracle} {w : World} {n : Nat} {σ : St} {ρ : Env} {k : Val} {e : Expr}

/-- What `EXCEPT` makes of each pair of the graph: the same key, and the
value `e` gives with `@` the old one where the key is `k`, else the old. -/
def Excepted (c : Ctx) (σ : St) (ρ : Env) (k : Val) (e : Expr) (p p' : Val × Val) : Prop :=
  p'.1 = p.1 ∧ ∃ t, c.eq k p.1 = .ok t ∧ (t = true → c.ev σ (("@", .val p.2) :: ρ) e = .ok p'.2) ∧
    (t = false → p'.2 = p.2)

theorem mapM_each {α β} {f : α → M β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' →
    ∀ b ∈ l', ∃ a ∈ l, f a = .ok b
  | [], l', h, b, hb => by cases h; cases hb
  | a :: l, l', h, b, hb => by
    rw [List.mapM_cons] at h
    rcases ea : f a with err | b'
    · rw [ea] at h; cases h
    · rcases el : l.mapM f with err | l''
      · rw [ea, el] at h; cases h
      · rw [ea, el] at h; cases h
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨a, .head _, ea⟩
        · obtain ⟨a', ha', e'⟩ := mapM_each el b hb; exact ⟨a', .tail _ ha', e'⟩

theorem mapM_keys {f : Val × Val → M (Val × Val)} (hf : ∀ a b, f a = .ok b → b.1 = a.1) :
    ∀ {l l' : List (Val × Val)}, l.mapM f = .ok l' → l'.map Prod.fst = l.map Prod.fst
  | [], l', h => by cases h; rfl
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    rcases ea : f a with err | b
    · rw [ea] at h; cases h
    · rcases el : l.mapM f with err | l''
      · rw [ea, el] at h; cases h
      · rw [ea, el] at h; cases h
        simp [hf a b ea, mapM_keys hf el]

/-- One step of `EXCEPT`, as the evaluator takes it. -/
theorem except_step (c : Ctx) (g : List (Val × Val)) (path : List Val) :
    c.update σ ρ (.fcn g) (k :: path) e = .fcn <$> g.mapM (fun (p : Val × Val) => do
      if ← c.eq k p.1 then pure (p.1, ← c.update σ ρ p.2 path e) else pure (p.1, p.2)) := rfl

theorem update_pair (c : Ctx) {p p' : Val × Val}
    (h : (do if ← c.eq k p.1 then pure (p.1, ← c.update σ ρ p.2 [] e) else pure (p.1, p.2) : M (Val × Val)) = .ok p') :
    Excepted c σ ρ k e p p' := by
  rcases et : c.eq k p.1 with err | t
  · rw [et] at h; cases h
  · rw [et] at h
    cases t
    · cases h; exact ⟨rfl, false, et, by simp, fun _ => rfl⟩
    · rcases eu : c.ev σ (("@", .val p.2) :: ρ) e with ((_ | _ | _) | v')
      all_goals simp only [Ctx.update, eu, soft] at h; cases h
      exact ⟨rfl, true, et, fun _ => eu, by simp⟩

theorem update_graph (c : Ctx) {g g' : List (Val × Val)}
    (h : g.mapM (fun (p : Val × Val) => do
      if ← c.eq k p.1 then pure (p.1, ← c.update σ ρ p.2 [] e) else pure (p.1, p.2)) = .ok g') :
    g'.map Prod.fst = g.map Prod.fst ∧ ∀ p' ∈ g', ∃ p ∈ g, Excepted c σ ρ k e p p' :=
  ⟨mapM_keys (fun _ _ h => (update_pair c h).1) h,
   fun p' hp' => let ⟨p, hp, hr⟩ := mapM_each h p' hp'; ⟨p, hp, update_pair c hr⟩⟩

/-- `DOMAIN [f EXCEPT ![k] = e] = DOMAIN f`. -/
theorem except_domain {g : List (Val × Val)} {F : Val}
    (h : (tie O w (n + 1)).update σ ρ (.fcn g) [k] e = .ok F) :
    ∃ g', F = .fcn g' ∧ g'.map Prod.fst = g.map Prod.fst := by
  rw [except_step] at h
  rcases e' : g.mapM (fun (p : Val × Val) => do
      if ← (tie O w (n + 1)).eq k p.1 then pure (p.1, ← (tie O w (n + 1)).update σ ρ p.2 [] e)
      else pure (p.1, p.2)) with err | g'
  · rw [e'] at h; cases h
  · rw [e'] at h; cases h
    exact ⟨g', rfl, (update_graph _ e').1⟩

/-- `[f EXCEPT ![k] = e][b]` is `e` with `@` the value `f` maps `b` to where
`b = k`, else that value, where the evaluator answers. -/
theorem except_app (hO : O.Apart) {g : List (Val × Val)} (hg : ∀ p ∈ g, Ground p.1) (hk : Ground k)
    {F : Val} (h : (tie O w (n + 1)).update σ ρ (.fcn g) [k] e = .ok F)
    {b : Val} (hb : Ground b) {r : Val} (hr : (tie O w (n + 1)).app F b = .ok r) :
    ∃ p ∈ g, Feq b p.1 ∧ (Feq b k → (tie O w (n + 1)).ev σ (("@", .val p.2) :: ρ) e = .ok r) ∧
      (¬Feq b k → r = p.2) := by
  rw [except_step] at h
  rcases e' : g.mapM (fun (p : Val × Val) => do
      if ← (tie O w (n + 1)).eq k p.1 then pure (p.1, ← (tie O w (n + 1)).update σ ρ p.2 [] e)
      else pure (p.1, p.2)) with err | g'
  · rw [e'] at h; cases h
  · rw [e'] at h; cases h
    obtain ⟨hkeys, hp⟩ := update_graph _ e'
    have hg' : ∀ p ∈ g', Ground p.1 := fun p hp => by
      have : p.1 ∈ g.map Prod.fst := hkeys ▸ List.mem_map_of_mem hp
      obtain ⟨q, hq, e⟩ := List.mem_map.1 this
      exact e ▸ hg q hq
    obtain ⟨p', hp', ebp, rfl⟩ := Ctx.lookupIn_sound (eqSound_tie O w hO n) b g' r hg' hb hr
    obtain ⟨p, hpg, hkey, t, et, h1, h2⟩ := hp p' hp'
    rw [hkey] at ebp
    have ht := (eqSound_tie O w hO (n + 1)).eq k p.1 t hk (hg p hpg) et
    refine ⟨p, hpg, ebp, fun ebk => h1 ?_, fun nbk => h2 ?_⟩
    · rw [ht]; exact feq_trans (feq_symm ebk) ebp
    · rw [ht]; cases hf : k.feq p.1
      · rfl
      · exact absurd (feq_trans ebp (feq_symm hf)) nbk
end

end Manyanlib.Ref
