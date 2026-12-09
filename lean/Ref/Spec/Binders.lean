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

/-- A step of `[f EXCEPT ![k]... = e]` over `f`'s graph. -/
def updStep (c : Ctx) (σ : St) (ρ : Env) (k : Val) (ks : List Val) (e : Expr) : Val × Val → Ref.M (Val × Val) :=
  fun (k', v) => do if ← c.eq k k' then pure (k', ← c.update σ ρ v ks e) else pure (k', v)

section updates
variable {c : Ctx} (hc : c = tie Oracle.exec w n) {σ : St} {ρ : Env} {e : Expr} {E : U → U}
  (hE : ∀ old u, Rep M ι old u → ∀ r, part (c.ev σ (("@", .val old) :: ρ) e) = .ok r → Rep M ι r (E u))
include hc hE

/-- `[f EXCEPT ![k1]...[kn] = e]`, of a function and keys that stand for
their elements: what ref answers, every model gives. -/
theorem update_rep : ∀ (ks : List Val) (f r : Val) (u : U), (∀ k ∈ ks, Ground k ∧ M.Wf ι k) →
    Rep M ι f u → c.update σ ρ f ks e = .ok r → Rep M ι r (M.update u (ks.map (M.ofVal ι)) E)
  | [], f, r, u, _, rf, ev => by
    rw [Ctx.update] at ev
    rw [List.map_nil, update]; exact hE f u rf r ev
  | k :: ks, f, r, u, hk, rf, ev => by
    obtain ⟨gf, wf, rfl⟩ := rf
    have gk := hk k (.head _)
    cases gf with
    | @fcn g g1 g2 _ =>
      rw [Ctx.update] at ev
      change Val.fcn <$> g.mapM (updStep c σ ρ k ks e) = .ok r at ev
      obtain ⟨g', eg', ev⟩ := bind_ok (show (g.mapM (updStep c σ ρ k ks e) >>= fun g' => pure (Val.fcn g')) = .ok r
        from ev)
      cases ev
      obtain ⟨hlen, hst⟩ := mapM_getElem eg'
      obtain ⟨wk, nd⟩ := wf_fcn.1 wf
      -- each pair: its key kept, its value the update's where the key is `k`
      have step : ∀ i (hi : i < g.length), (g'[i]'(hlen ▸ hi)).1 = g[i].1 ∧
          Rep M ι (g'[i]'(hlen ▸ hi)).2 (M.cond (M.eq (M.ofVal ι g[i].1) (M.ofVal ι k))
            (M.update (M.fapply (M.ofVal ι (.fcn g)) (M.ofVal ι k)) (ks.map (M.ofVal ι)) E)
            (M.fapply (M.ofVal ι (.fcn g)) (M.ofVal ι g[i].1))) := fun i hi => by
        have hgi := hst i hi
        unfold updStep at hgi
        obtain ⟨b, eb, hgi⟩ := bind_ok hgi
        have gq := g1 _ (List.getElem_mem hi)
        have vq := g2 _ (List.getElem_mem hi)
        have wq := wk _ (List.getElem_mem hi)
        have hb := eq_sound h hι w n gk.1 gq gk.2 wq.1 (hc ▸ eb)
        have hap : M.fapply (M.ofVal ι (.fcn g)) (M.ofVal ι g[i].1) = M.ofVal ι g[i].2 := by
          rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (List.getElem_mem hi))),
            lookup_ofVal nd (List.getElem_mem hi)]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgi
          rw [← hgi]
          refine ⟨rfl, vq, wq.2, ?_⟩
          rw [cond_neg (fun e' => absurd (hb.2 (holds_eq.1 e').symm) Bool.false_ne_true), hap]
          rfl
        · simp only [↓reduceIte] at hgi
          obtain ⟨r', er', hgi⟩ := bind_ok hgi
          simp only [pure, Except.pure, Except.ok.injEq] at hgi
          rw [← hgi]
          have ek : M.ofVal ι k = M.ofVal ι g[i].1 := hb.1 rfl
          refine ⟨rfl, ?_⟩
          rw [cond_pos (holds_eq.2 ek.symm), ek, hap]
          exact update_rep ks g[i].2 r' _ (fun k' hk' => hk k' (.tail _ hk')) ⟨vq, wq.2, rfl⟩ er'
      have hkeys : g'.map Prod.fst = g.map Prod.fst :=
        List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simpa using (step i (by simpa using h2)).1
      have hkeys' : (g'.map fun p => M.ofVal ι p.1) = g.map fun p => M.ofVal ι p.1 := by
        rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
          hkeys, List.map_map]
      have mem' : ∀ p ∈ g', ∃ i, ∃ hi : i < g.length, p = g'[i]'(hlen ▸ hi) := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        exact ⟨i, hlen ▸ hi, rfl⟩
      have nd' : (g'.map fun p => M.ofVal ι p.1).Nodup := hkeys' ▸ nd
      have kg : ∀ p ∈ g', Ground p.1 ∧ M.Wf ι p.1 ∧ Rep M ι p.2 (M.ofVal ι p.2) := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := mem' p hp
        obtain ⟨e1, r1⟩ := step i hi
        rw [e1]
        exact ⟨g1 _ (List.getElem_mem hi), (wk _ (List.getElem_mem hi)).1, r1.1, r1.2.1, rfl⟩
      refine ⟨.fcn (fun p hp => (kg p hp).1) (fun p hp => (kg p hp).2.2.1) (fun p hp q hq ef => ?_),
        wf_fcn.2 ⟨fun p hp => ⟨(kg p hp).2.1, (kg p hp).2.2.2.1⟩, nd'⟩, ?_⟩
      · have := feq_sound h (kg p hp).2.1 (kg q hq).2.1 ef
        cases inj_of_nodup_map nd' hp hq this
        exact feq_refl (kg p hp).2.2.1
      · rw [List.map_cons, update, except, ofVal_fcn (g := g), DOMAIN_Fcn h, ← ofVal_fcn, ofVal_fcn (g := g'), hkeys']
        apply Fcn_congr h
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((holds_mem_enum h).1 hx)
        have hi' : i < g.length := by simpa using hi
        rw [List.getElem_map]
        have := lookup_ofVal nd' (List.getElem_mem (hlen ▸ hi'))
        rw [(step i hi').1] at this
        rw [this, (step i hi').2.2.2]
    | _ => simp [Ctx.update, unknown, throw, throwThe, MonadExceptOf.throw] at ev

end updates

end Ref.Spec.Model
