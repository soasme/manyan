import Ref.Spec.Eval

/-!
# Binders over a set, in every model

`\A`, `\E`, `CHOOSE`, `{x \in S : P}`, `{e : x \in S}` and
`[x \in S |-> e]` over an enumerated set, given that the body is sound
for each member (`hB`): what ref answers, every model of TLAPS's axioms
gives.
-/
namespace Ref.Spec.Model
open Ref
variable {U : Type _} {M : Model U} {ι : _root_.String → U}

theorem bind_ok {α β} {x : Ref.M α} {f : α → Ref.M β} {r : β} (e : x >>= f = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  rcases x with _ | a
  · cases e
  · exact ⟨a, rfl, e⟩

theorem filterAuxM_total {α} {p : α → Ref.M Bool} : ∀ {l acc : List α} {r}, List.filterAuxM p l acc = .ok r →
    ∀ v ∈ l, ∃ b, p v = .ok b
  | [], _, _, _, v, hv => nomatch hv
  | a :: l, acc, r, e, v, hv => by
    unfold List.filterAuxM at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨b, eb⟩
    · exact filterAuxM_total e v hv

theorem filterM_total {α} {p : α → Ref.M Bool} {l r : List α} (e : l.filterM p = .ok r) :
    ∀ v ∈ l, ∃ b, p v = .ok b := by
  unfold List.filterM at e
  obtain ⟨r', e1, -⟩ := bind_ok e
  exact filterAuxM_total e1

theorem exec_choose_ok {p : Val → Ref.M Bool} {sat : List Val} {r : Val}
    (e : Oracle.exec.choose p (some sat) = .ok r) : sat = [r] := by
  simp only [Oracle.exec] at e
  split at e <;> simp_all [pure, Except.pure, undef, unknown, throw, throwThe, MonadExceptOf.throw]

/-- A step of `Ctx.mkFcn`. -/
def fcnStep (c : Ctx) : List (Val × Val) → Val × Val → Ref.M (List (Val × Val)) := fun out (k, v) => do
  if ← anyOf (out.map fun (k', _) => c.eq k k') then undef "a function that maps a value twice"
  pure (out ++ [(k, v)])

theorem mkFcn_eq (c : Ctx) (g : List (Val × Val)) : c.mkFcn g = .fcn <$> g.foldlM (fcnStep c) [] := rfl

variable (h : M.Axioms) {w : World} {n : _root_.Nat} (hι : ∀ x y, ι x = ι y → x = y)
include h hι

theorem fcn_fold {c : Ctx} (hc : c = tie Oracle.exec w n) : ∀ (g out out' : List (Val × Val)),
    (∀ p ∈ out ++ g, Ground p.1 ∧ M.Wf ι p.1) → (out.map fun p => M.ofVal ι p.1).Nodup →
    g.foldlM (fcnStep c) out = .ok out' → out' = out ++ g ∧ (out'.map fun p => M.ofVal ι p.1).Nodup
  | [], out, out', _, hn, e => by cases e; simpa using hn
  | (k, v) :: g, out, out', hg, hn, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨out₁, e1, e⟩ := bind_ok e
    unfold fcnStep at e1
    obtain ⟨b, eb, e1⟩ := bind_ok e1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at e1
      cases e1
      have gk := hg (k, v) (by simp)
      have hap : ∀ p ∈ out, M.ofVal ι k ≠ M.ofVal ι p.1 := fun p hp => by
        have gp := hg p (by simp [hp])
        have := anyOf_false eb _ (List.mem_map_of_mem (f := fun (q : Val × Val) => c.eq k q.1) hp)
        intro e'
        have := (eq_sound h hι w n gk.1 gp.1 gk.2 gp.2 (hc ▸ this)).2 e'
        cases this
      have := fcn_fold hc g (out ++ [(k, v)]) out' (fun p hp' => hg p (by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp' ⊢
          rcases hp' with (h1 | h1) | h1
          · exact .inl h1
          · exact .inr (.inl h1)
          · exact .inr (.inr h1)))
        (by
          rw [List.map_append, List.nodup_append]
          refine ⟨hn, by simp, fun a ha b hb => ?_⟩
          simp at hb; subst hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
          exact fun e' => hap p hp e'.symm) e
      simpa using this
    · simp [undef, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at e1

omit h hι in
theorem mapM_pair {f : Val → Ref.M Val} : ∀ {l : List Val} {g : List (Val × Val)},
    l.mapM (fun v => do pure (v, ← f v)) = .ok g → g.map Prod.fst = l ∧ ∀ p ∈ g, f p.1 = .ok p.2
  | [], g, e => by cases e; simp
  | v :: l, g, e => by
    rw [List.mapM_cons] at e
    obtain ⟨p, e1, e⟩ := bind_ok e
    obtain ⟨r, er, e1⟩ := bind_ok e1
    cases e1
    obtain ⟨g', e2, e⟩ := bind_ok e
    cases e
    have ⟨h1, h2⟩ := mapM_pair e2
    refine ⟨by simp [h1], fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact er
    · exact h2 q hq

/-- A function ref builds from a graph, its values standing for what `F`
gives at its keys, stands for `F` on its keys: ref answers only where
no two keys are equal, which in every model they are not. -/
theorem mkFcn_rep {c : Ctx} (hc : c = tie Oracle.exec w n) {F : U → U} {g : List (Val × Val)} {r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : (g.map fun p => M.ofVal ι p.1).Nodup → ∀ p ∈ g, Rep M ι p.2 (F (M.ofVal ι p.1)))
    (e : c.mkFcn g = .ok r) : Rep M ι r (M.Fcn (M.enum (g.map fun p => M.ofVal ι p.1)) F) := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', e⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  cases e
  obtain ⟨e', nd⟩ := fcn_fold h hι hc g [] g' (fun p hp => hk p (by simpa using hp)) (by simp) eg'
  simp only [List.nil_append] at e'
  subst e'
  have rv := hv nd
  refine ⟨.fcn (fun p hp => (hk p hp).1) (fun p hp => (rv p hp).1) (fun p hp q hq ef => ?_),
    wf_fcn.2 ⟨fun p hp => ⟨(hk p hp).2, (rv p hp).2.1⟩, nd⟩, ?_⟩
  · have := feq_sound h (hk p hp).2 (hk q hq).2 ef
    cases inj_of_nodup_map nd hp hq this
    exact feq_refl (rv p hp).1
  · rw [ofVal_fcn]
    apply Fcn_congr h
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
    rw [lookup_ofVal nd hp, (rv p hp).2.2]

omit h hι in
theorem mapM_keyed {α} {k : α → Val} {f : α → Ref.M Val} : ∀ {l : List α} {g : List (Val × Val)},
    l.mapM (fun a => do pure (k a, ← f a)) = .ok g → ∃ vs, l.mapM f = .ok vs ∧ g = (l.map k).zip vs
  | [], g, e => by cases e; exact ⟨[], rfl, rfl⟩
  | a :: l, g, e => by
    rw [List.mapM_cons] at e
    obtain ⟨p, e1, e⟩ := bind_ok e
    obtain ⟨r, er, e1⟩ := bind_ok e1
    cases e1
    obtain ⟨g', e2, e⟩ := bind_ok e
    cases e
    obtain ⟨vs, ev, rfl⟩ := mapM_keyed e2
    exact ⟨r :: vs, by rw [List.mapM_cons, er, ev]; rfl, rfl⟩

omit h hι in
theorem mapM_getElem {α β} {f : α → Ref.M β} : ∀ {l : List α} {r : List β}, l.mapM f = .ok r →
    ∃ hl : r.length = l.length, ∀ i (hi : i < l.length), f l[i] = .ok (r[i]'(hl ▸ hi))
  | [], r, e => by cases e; exact ⟨rfl, fun _ hi => nomatch hi⟩
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    obtain ⟨hl, hr⟩ := mapM_getElem er
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact eb
    | succ i => exact hr i (by simpa using hi)

section binders
variable {c : Ctx} (hc : c = tie Oracle.exec w n) {σ : St} {ρ : Env} {x : _root_.String} {body : Expr}
  {B : U → U}
  (hB : ∀ u, Ground u → M.Wf ι u → ∀ r, c.ev σ ((x, .val u) :: ρ) body = .ok r → Rep M ι r (B (M.ofVal ι u)))
  {l : List Val} (hl : ∀ u ∈ l, Ground u ∧ M.Wf ι u)
include hB hl

omit h hι in
theorem test_holds {u : Val} (hu : u ∈ l) {b : Bool}
    (e : (c.ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok b) : M.holds (B (M.ofVal ι u)) ↔ b = true := by
  obtain ⟨r, er, eb⟩ := bind_ok e
  cases asBool_ok eb
  exact holds_of_rep (hB u (hl u hu).1 (hl u hu).2 _ er)

omit hι in
theorem all_holds {r : Bool} (e : allOf (l.map fun u => c.ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok r) :
    M.holds (M.bAll (M.enum (l.map (M.ofVal ι))) B) ↔ r = true := by
  rw [holds_bAll]
  cases r
  · obtain ⟨mm, hm, em⟩ := allOf_false e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    simp only [Bool.false_eq_true, iff_false]
    intro hall
    have := hall (M.ofVal ι u) ((holds_mem_enum h).2 (List.mem_map_of_mem hu))
    rw [test_holds hB hl hu em] at this; simp at this
  · have hall := allOf_true e
    simp only [iff_true]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
    exact (test_holds hB hl hu (hall _ (List.mem_map_of_mem hu))).2 rfl

omit hι in
theorem ex_holds {r : Bool} (e : anyOf (l.map fun u => c.ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok r) :
    M.holds (M.bEx (M.enum (l.map (M.ofVal ι))) B) ↔ r = true := by
  rw [holds_bEx]
  cases r
  · have hall := anyOf_false e
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
    rw [test_holds hB hl hu (hall _ (List.mem_map_of_mem hu))]; simp
  · obtain ⟨mm, hm, em⟩ := anyOf_true e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    simp only [iff_true]
    exact ⟨M.ofVal ι u, (holds_mem_enum h).2 (List.mem_map_of_mem hu), (test_holds hB hl hu em).2 rfl⟩

omit hι in
include hc in
theorem choose_rep {p : Val → Ref.M Bool} {r : Val}
    (e : (do let sat ← l.filterM (fun u => c.ev σ ((x, .val u) :: ρ) body >>= asBool)
             c.O.choose p (some sat)) = .ok r) :
    Rep M ι r (M.bChoose (M.enum (l.map (M.ofVal ι))) B) := by
  obtain ⟨sat, es, e⟩ := bind_ok e
  rw [hc, tie_O] at e
  cases exec_choose_ok e
  have hr := (filterM_ok es r).1 (.head _)
  have gr := hl r hr.1
  refine ⟨gr.1, gr.2, bChoose_eq h ((holds_mem_enum h).2 (List.mem_map_of_mem hr.1))
    ((test_holds hB hl hr.1 hr.2).2 rfl) fun z hz hp => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
  obtain ⟨b, eb⟩ := filterM_total es u hu
  have := (test_holds hB hl hu eb).1 hp
  subst this
  have := (filterM_ok es u).2 ⟨hu, eb⟩
  simp at this; rw [this]

include hc in
theorem filter_rep {why : _root_.String} {r : Val}
    (e : (do c.mkSet (← l.filterM fun v => soft why (c.ev σ ((x, .val v) :: ρ) body >>= asBool))) = .ok r) :
    Rep M ι r (M.subsetOf (M.enum (l.map (M.ofVal ι))) B) := by
  obtain ⟨l', el, e⟩ := bind_ok e
  have hl' : ∀ v ∈ l', v ∈ l ∧ (c.ev σ ((x, .val v) :: ρ) body >>= asBool) = .ok true := fun v hv =>
    have := (filterM_ok el v).1 hv; ⟨this.1, soft_ok this.2⟩
  have := mkSet_rep h hι (fun v hv => hl v (hl' v hv).1) (hc ▸ e)
  refine ⟨this.1, this.2.1, ?_⟩
  rw [← this.2.2]
  apply ext h; intro z
  rw [holds_mem_enum h, holds_mem_subsetOf h, holds_mem_enum h]
  refine Iff.symm ⟨?_, ?_⟩
  · intro hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    exact ⟨List.mem_map_of_mem (hl' u hu).1, (test_holds hB hl (hl' u hu).1 (hl' u hu).2).2 rfl⟩
  · rintro ⟨hz, hp⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, eb⟩ := filterM_total el u hu
    have eb' := soft_ok eb
    have := (test_holds hB hl hu eb').1 hp
    subst this
    exact List.mem_map_of_mem ((filterM_ok el u).2 ⟨hu, eb⟩)

include hc in
theorem map_rep {r : Val}
    (e : (do c.mkSet (← l.mapM fun v => part (c.ev σ ((x, .val v) :: ρ) body))) = .ok r) :
    Rep M ι r (M.setOfAll (M.enum (l.map (M.ofVal ι))) B) := by
  obtain ⟨vs, ev, e⟩ := bind_ok e
  have ⟨hg, hm⟩ := mapM_rep (g := fun v => B (M.ofVal ι v))
    (fun u hu r er => hB u (hl u hu).1 (hl u hu).2 r (soft_ok er)) ev
  have := mkSet_rep h hι hg (hc ▸ e)
  refine ⟨this.1, this.2.1, ?_⟩
  rw [← this.2.2, ← hm]
  apply ext h; intro z
  rw [holds_mem_enum h, holds_mem_setOfAll h]
  refine Iff.symm ⟨?_, ?_⟩
  · intro hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    exact ⟨M.ofVal ι u, (holds_mem_enum h).2 (List.mem_map_of_mem hu), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hy)
    exact List.mem_map_of_mem (f := fun v => B (M.ofVal ι v)) hu

include hc in
theorem fcn_rep {r : Val}
    (e : (do c.mkFcn (← l.mapM fun v => do pure (v, ← part (c.ev σ ((x, .val v) :: ρ) body)))) = .ok r) :
    Rep M ι r (M.Fcn (M.enum (l.map (M.ofVal ι))) B) := by
  obtain ⟨g, eg, e⟩ := bind_ok e
  have ⟨hk, hv⟩ := mapM_pair eg
  have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
  have := mkFcn_rep h hι hc (F := B) (fun p hp => hl _ (hkl p hp))
    (fun _ p hp => hB p.1 (hl _ (hkl p hp)).1 (hl _ (hkl p hp)).2 p.2 (soft_ok (hv p hp))) e
  rwa [show g.map (fun p => M.ofVal ι p.1) = l.map (M.ofVal ι) by rw [← hk, List.map_map]; rfl] at this

end binders

end Ref.Spec.Model
