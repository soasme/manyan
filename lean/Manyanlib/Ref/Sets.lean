import Manyanlib.Ref.Lazy

/-!
# Sets, as TLA⁺ defines them

Where the evaluator answers, `v \in A \cup B` is `v \in A \/ v \in B`,
`v \in A \cap B` is `v \in A /\ v \in B` and `v \in A \ B` is
`v \in A /\ v \notin B`, for enumerated sets of values with nothing kept
unevaluated, in any context whose `=` is `Val.feq` where it answers
(`EqSound`, as `tie O w n` is for each `n`). An enumerated set the
evaluator builds lists each of its members once (`mkSet_sound`), so
`Cardinality` of it is the number of its members, as FiniteSets
defines it (`card_mkSet`, `card_cup_single`). `A \subseteq B` is
each member of `A` a member of `B` (`subseteq_iff`), `X \in SUBSET S` is
`X \subseteq S` (`subset_mem`), and `v \in UNION S` is `v` a member of a
member of `S` (`union_mem`).
-/
namespace Manyanlib.Ref
theorem filterAuxM_total {f : Val → M Bool} : ∀ {l acc out : List Val}, l.filterAuxM f acc = .ok out →
    ∀ u ∈ l, ∃ t, f u = .ok t
  | [], _, _, _, _, hu => by cases hu
  | a :: l, acc, out, h, u, hu => by
    simp only [List.filterAuxM] at h
    rcases e : f a with err | b
    · rw [e] at h; cases h
    · rw [e] at h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨b, e⟩
      · exact filterAuxM_total h u hu

/-- Filtering by a test that is `p` where it answers, `p` the same of
equal values, keeps the members of the set that `p` holds of. -/
theorem filter_any {f : Val → M Bool} {p : Val → Bool} {a kept : List Val}
    (hp : ∀ u w, Feq u w → p u = p w) (hf : ∀ u ∈ a, ∀ t, f u = .ok t → t = p u)
    (h : a.filterM f = .ok kept) (v : Val) : kept.any v.feq = (a.any v.feq && p v) := by
  have total : ∀ u ∈ a, ∃ t, f u = .ok t := by
    simp only [List.filterM] at h
    rcases e : a.filterAuxM f [] with err | out'
    · rw [e] at h; cases h
    · exact filterAuxM_total e
  apply bool_of_iff
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨u, hu, e⟩
    obtain ⟨hua, hfu⟩ := (filterM_ok h u).1 hu
    exact ⟨⟨u, hua, e⟩, (hp v u e).trans (hf u hua true hfu).symm⟩
  · rintro ⟨⟨u, hua, e⟩, hpv⟩
    obtain ⟨t, ht⟩ := total u hua
    have : t = true := (hf u hua t ht).trans ((hp v u e).symm.trans hpv)
    subst this
    exact ⟨u, (filterM_ok h u).2 ⟨hua, ht⟩, e⟩

theorem any_mkSet {vs out : List Val} (h1 : ∀ u ∈ out, u ∈ vs) (h2 : ∀ v ∈ vs, ∃ u ∈ out, Feq v u)
    (w : Val) : out.any w.feq = vs.any w.feq := by
  apply bool_of_iff
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨u, hu, e⟩; exact ⟨u, h1 u hu, e⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨u', hu', e'⟩ := h2 u hu
    exact ⟨u', hu', feq_trans e e'⟩

theorem feq_any {b : List Val} (u w : Val) (e : Feq u w) : b.any u.feq = b.any w.feq := by
  apply bool_of_iff
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, e'⟩ => ⟨x, hx, feq_trans (feq_symm e) e'⟩,
    fun ⟨x, hx, e'⟩ => ⟨x, hx, feq_trans e e'⟩⟩

theorem card_cover {vs vs' : List Val} (hg' : ∀ u ∈ vs', Ground u)
    (same : ∀ u ∈ vs, ∃ u' ∈ vs', Feq u u') {out out' : List Val}
    (h1 : ∀ u ∈ out, u ∈ vs) (h1' : ∀ u ∈ out', u ∈ vs') (h2' : ∀ v ∈ vs', ∃ u ∈ out', Feq v u)
    (h3 : out.Pairwise (fun u w => ¬Feq u w)) : out.length ≤ out'.length :=
  card_le (fun u hu => hg' u (h1' u hu)) (h3.imp fun h => by simpa [Feq] using h) fun u hu => by
    obtain ⟨u', hu', e⟩ := same u (h1 u hu)
    obtain ⟨u'', hu'', e'⟩ := h2' u' hu'
    exact ⟨u'', hu'', feq_trans e e'⟩

theorem strictAll_total {p : Val → M Bool} : ∀ {l : List Val} {x}, strictAll (l.map p) = .ok x →
    ∀ u ∈ l, ∃ t, p u = .ok t
  | [], _, _, _, hu => by cases hu
  | a :: l, x, h, u, hu => by
    rw [List.map_cons, strictAll_cons] at h
    rcases hp : p a with err | b
    · rw [hp] at h; cases h
    · rcases hr : strictAll (l.map p) with err | r
      · rw [hp, hr] at h; cases h
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨b, hp⟩
        · exact strictAll_total hr u hu

/-- The subsets `SUBSET` enumerates. -/
def pow (l : List Val) : List Val :=
  l.foldr (fun v acc => acc ++ acc.map (fun s => match s with | .set m => .set (v :: m) | s => s)) [.set []]

/-- `SUBSET` enumerates the sublists of the set's list. -/
theorem pow_mem : ∀ (l : List Val) (X : Val), X ∈ pow l ↔ ∃ m, X = .set m ∧ m.Sublist l
  | [], X => by simp [pow]
  | v :: l, X => by
    have ih := pow_mem l
    show X ∈ pow l ++ (pow l).map _ ↔ _
    simp only [List.mem_append, List.mem_map, List.sublist_cons_iff]
    constructor
    · rintro (hx | ⟨Y, hY, rfl⟩)
      · obtain ⟨m, rfl, hm⟩ := (ih X).1 hx; exact ⟨m, rfl, .inl hm⟩
      · obtain ⟨m, rfl, hm⟩ := (ih Y).1 hY; exact ⟨v :: m, rfl, .inr ⟨m, rfl, hm⟩⟩
    · rintro ⟨m, rfl, hm | ⟨r, rfl, hr⟩⟩
      · exact .inl ((ih _).2 ⟨m, rfl, hm⟩)
      · exact .inr ⟨.set r, (ih _).2 ⟨r, rfl, hr⟩, rfl⟩

namespace Ctx
variable {c : Ctx} (hc : EqSound c)
include hc

theorem anyOf_eq_true {v : Val} {out : List Val} (hv : Ground v) (ho : ∀ u ∈ out, Ground u)
    (h : anyOf (out.map (c.eq v)) = .ok true) : ∃ u ∈ out, Feq v u := by
  obtain ⟨m, hm, e⟩ := anyOf_true h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
  exact ⟨u, hu, (hc.eq v u true hv (ho u hu) e).symm⟩

theorem anyOf_eq_false {v : Val} {out : List Val} (hv : Ground v) (ho : ∀ u ∈ out, Ground u)
    (h : anyOf (out.map (c.eq v)) = .ok false) : ∀ u ∈ out, ¬Feq v u := by
  intro u hu e
  have := hc.eq v u false hv (ho u hu) (anyOf_false h _ (List.mem_map_of_mem hu))
  rw [Feq] at e; simp_all

theorem mkSet_fold : ∀ (vs out out' : List Val), (∀ u ∈ out ++ vs, Ground u) →
    out.Pairwise (fun u w => ¬Feq u w) →
    vs.foldlM (fun out v => do pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])) out = .ok out' →
    (∀ u ∈ out', u ∈ out ++ vs) ∧ (∀ v ∈ out ++ vs, ∃ u ∈ out', Feq v u) ∧
      out'.Pairwise (fun u w => ¬Feq u w)
  | [], out, out', hg, hp, h => by
    cases h
    exact ⟨fun u hu => by simpa using hu,
      fun v hv => ⟨v, by simpa using hv, feq_refl (hg v hv)⟩, hp⟩
  | v :: vs, out, out', hg, hp, h => by
    have hv : Ground v := hg v (by simp)
    have ho : ∀ u ∈ out, Ground u := fun u hu => hg u (by simp [hu])
    rw [List.foldlM_cons] at h
    rcases e : settle (anyOf (out.map (c.eq v))) with err | b
    · rw [e] at h; cases h
    · rw [e] at h
      cases b
      · -- `v` is apart from what is kept so far: kept
        have hap := anyOf_eq_false hc hv ho (settle_ok e)
        have hl : out ++ [v] ++ vs = out ++ v :: vs := by simp
        have := mkSet_fold vs (out ++ [v]) out' (hl ▸ hg)
          (List.pairwise_append.2 ⟨hp, by simp, fun a ha b hb => by
            simp at hb; subst hb; exact fun e => hap a ha (feq_symm e)⟩) h
        rwa [hl] at this
      · -- `v` equals one kept: dropped
        obtain ⟨u, hu, hvu⟩ := anyOf_eq_true hc hv ho (settle_ok e)
        have sub : ∀ w ∈ out ++ vs, w ∈ out ++ v :: vs := fun w hw => by
          rcases List.mem_append.1 hw with hw | hw <;> simp [hw]
        obtain ⟨h1, h2, h3⟩ := mkSet_fold vs out out' (fun u hu => hg u (sub u hu)) hp h
        refine ⟨fun u hu => sub u (h1 u hu), fun w hw => ?_, h3⟩
        rcases List.mem_append.1 hw with hw | hw
        · exact h2 w (by simp [hw])
        · rcases List.mem_cons.1 hw with rfl | hw
          · obtain ⟨u', hu', e'⟩ := h2 u (by simp [hu]); exact ⟨u', hu', feq_trans hvu e'⟩
          · exact h2 w (by simp [hw])

/-- The evaluator's enumerated set lists each of its members once: each
of its elements is one of those it is built from, each of those equals
one of its elements, and no two of its elements are equal. -/
theorem mkSet_sound {vs : List Val} {R : Val} (hg : ∀ u ∈ vs, Ground u) (h : c.mkSet vs = .ok R) :
    ∃ out, R = .set out ∧ (∀ u ∈ out, u ∈ vs) ∧ (∀ v ∈ vs, ∃ u ∈ out, Feq v u) ∧
      out.Pairwise (fun u w => ¬Feq u w) := by
  unfold mkSet distinct at h
  split at h
  · cases h
  · rcases e : vs.foldlM (fun out v => do pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])) [] with err | out
    · rw [e] at h; cases h
    · rw [e] at h; cases h
      obtain ⟨h1, h2, h3⟩ := mkSet_fold hc vs [] out (by simpa using hg) .nil e
      exact ⟨out, rfl, by simpa using h1, by simpa using h2, h3⟩

/-- Membership in a set the evaluator builds from `vs`, filtered or not:
`vs`'s. -/
theorem mem_mkSet {vs : List Val} {R : Val} (hg : ∀ u ∈ vs, Ground u) (h : c.mkSet vs = .ok R)
    {v : Val} (hv : Ground v) {r : Bool} (hr : c.mem v R = .ok r) : r = vs.any v.feq := by
  obtain ⟨out, rfl, h1, h2, _⟩ := mkSet_sound hc hg h
  rw [hc.mem v out r hv (fun u hu => hg u (h1 u hu)) hr, any_mkSet h1 h2]

/-- The distinct values of a list of values no two equal: the list. -/
theorem distinct_apart_sound {l : List Val} (hg : ∀ u ∈ l, Ground u) (hp : l.Pairwise (fun u w => ¬Feq u w))
    {m : List Val} (h : c.distinct l = .ok m) : m = l := by
  have : ∀ (l out : List Val) {m}, (∀ u ∈ l, Ground u) → (∀ u ∈ out, Ground u) →
      (∀ v ∈ l, ∀ u ∈ out, ¬Feq v u) → l.Pairwise (fun u w => ¬Feq u w) →
      l.foldlM (fun out v => do pure (if ← settle (anyOf (out.map (c.eq v))) then out else out ++ [v])) out = .ok m →
      m = out ++ l := by
    intro l
    induction l with
    | nil => intro out m _ _ _ _ h; simp [pure, Except.pure] at h; simp [h]
    | cons a l ih =>
      intro out m hl ho hd hp h
      rw [List.foldlM_cons] at h
      rcases e : settle (anyOf (out.map (c.eq a))) with err | b
      · rw [e] at h; cases h
      · have hb : b = false := by
          cases b
          · rfl
          · obtain ⟨r, hr, rt⟩ := anyOf_true (settle_ok e)
            obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
            exact absurd (hc.eq a u true (hl a (.head _)) (ho u hu) rt).symm (hd a (.head _) u hu)
        subst hb
        rw [e] at h
        simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false] at h
        have := ih (out ++ [a]) (fun u hu => hl u (.tail _ hu)) (fun u hu => by
            rcases List.mem_append.1 hu with hu | hu
            · exact ho u hu
            · rw [List.mem_singleton.1 hu]; exact hl a (.head _))
          (fun v hv u hu => by
            rcases List.mem_append.1 hu with hu | hu
            · exact hd v (.tail _ hv) u hu
            · rw [List.mem_singleton.1 hu]; exact fun e => (List.pairwise_cons.1 hp).1 v hv (feq_symm e))
          (List.pairwise_cons.1 hp).2 h
        simpa using this
  unfold distinct at h
  simpa using this l [] hg (fun _ h => nomatch h) (fun _ _ _ h => nomatch h) hp h

/-- `Cardinality` of a list of values no two equal, where it answers: its length. -/
theorem card_apart {l : List Val} (hg : ∀ u ∈ l, Ground u) (hp : l.Pairwise (fun u w => ¬Feq u w))
    {v : Val} (h : c.strict1 "Cardinality" (.set l) = .ok v) : v = .int l.length := by
  simp only [strict1] at h
  rcases e : c.distinct l with err | m
  · rw [e] at h; cases h
  · rw [e] at h
    obtain rfl := distinct_apart_sound hc hg hp e
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · cases h; rfl

/-- `Cardinality` is of the set, not of how it is written: two sets the
evaluator builds from lists with the same members have one, where it
answers. -/
theorem card_mkSet {vs vs' : List Val} (hg : ∀ u ∈ vs, Ground u) (hg' : ∀ u ∈ vs', Ground u)
    (same : (∀ u ∈ vs, ∃ u' ∈ vs', Feq u u') ∧ (∀ u ∈ vs', ∃ u' ∈ vs, Feq u u'))
    {R R' v v' : Val} (h : c.mkSet vs = .ok R) (h' : c.mkSet vs' = .ok R')
    (hv : c.strict1 "Cardinality" R = .ok v) (hv' : c.strict1 "Cardinality" R' = .ok v') : v = v' := by
  obtain ⟨out, rfl, h1, h2, h3⟩ := mkSet_sound hc hg h
  obtain ⟨out', rfl, h1', h2', h3'⟩ := mkSet_sound hc hg' h'
  rw [card_apart hc (fun u hu => hg u (h1 u hu)) h3 hv, card_apart hc (fun u hu => hg' u (h1' u hu)) h3' hv',
    Nat.le_antisymm (card_cover hg' same.1 h1 h1' h2' h3) (card_cover hg same.2 h1' h1 h2 h3')]

/-- `Cardinality({}) = 0`, and `Cardinality(S \cup {x}) = Cardinality(S) + 1`
for `x \notin S`, `S` listing each member once, where they answer:
FiniteSets' definition, by induction. -/
theorem card_cup_single {a : List Val} (ha : ∀ u ∈ a, Ground u) (hp : a.Pairwise (fun u w => ¬Feq u w))
    {x : Val} (hx : Ground x) (hout : a.any x.feq = false) {R : Val}
    (h : c.strict2 "\\cup" (.set a) (.set [x]) = .ok R) :
    c.strict1 "Cardinality" (.set []) = .ok (.int 0) ∧
    (∀ v, c.strict1 "Cardinality" (.set a) = .ok v → v = .int a.length) ∧
    (∀ v, c.strict1 "Cardinality" R = .ok v → v = .int (a.length + 1)) := by
  refine ⟨rfl, fun v hv => card_apart hc ha hp hv, fun v hv => ?_⟩
  have hg : ∀ u ∈ a ++ [x], Ground u := fun u hu => by
    rcases List.mem_append.1 hu with hu | hu
    · exact ha u hu
    · rw [List.mem_singleton.1 hu]; exact hx
  have hp' : (a ++ [x]).Pairwise (fun u w => ¬Feq u w) :=
    List.pairwise_append.2 ⟨hp, by simp, fun u hu w hw => by
      rw [List.mem_singleton.1 hw]
      intro e
      have : a.any x.feq = true := List.any_eq_true.2 ⟨u, hu, feq_symm e⟩
      rw [hout] at this; cases this⟩
  obtain ⟨out, rfl, h1, h2, h3⟩ := mkSet_sound hc hg (show c.mkSet (a ++ [x]) = .ok R from h)
  have self : ∀ v ∈ a ++ [x], ∃ u ∈ a ++ [x], Feq v u := fun v hv => ⟨v, hv, feq_refl (hg v hv)⟩
  have le1 := card_cover hg self h1 (fun _ h => h) self h3
  have le2 := card_cover hg self (fun _ h => h) h1 h2 hp'
  rw [card_apart hc (fun u hu => hg u (h1 u hu)) h3 hv]
  simp only [List.length_append, List.length_singleton] at le1 le2
  rw [show out.length = a.length + 1 by omega]; simp

/-- `A \subseteq B` is each member of `A` a member of `B`, where it answers. -/
theorem subseteq_iff {a b : List Val} (ha : ∀ u ∈ a, Ground u) (hb : ∀ u ∈ b, Ground u) {r : Bool}
    (h : c.strict2 "\\subseteq" (.set a) (.set b) = .ok (.bool r)) :
    r = true ↔ ∀ u ∈ a, b.any u.feq := by
  rcases e : c.subseteq (.set a) (.set b) with err | t
  · have : c.strict2 "\\subseteq" (.set a) (.set b) = .bool <$> c.subseteq (.set a) (.set b) := rfl
    rw [this, e] at h; cases h
  · have : c.strict2 "\\subseteq" (.set a) (.set b) = .bool <$> c.subseteq (.set a) (.set b) := rfl
    rw [this, e] at h; cases h
    have e : strictAll (a.map (c.mem · (.set b))) = .ok r := e
    rw [strictAll_ok e]
    constructor
    · intro hall u hu
      rw [← hc.mem u b true (ha u hu) hb (hall u hu)]
    · intro hall u hu
      obtain ⟨t, ht⟩ := strictAll_total e u hu
      rw [ht, hc.mem u b t (ha u hu) hb ht, hall u hu]

/-- `X \in SUBSET S` is `X \subseteq S`, where it answers, for a set of up
to 16 elements, whose subsets the evaluator enumerates. -/
theorem subset_mem {l : List Val} (hl : ∀ u ∈ l, Ground u) (h16 : l.length ≤ 16) {xs : List Val}
    (hx : ∀ u ∈ xs, Ground u) {R : Val} (hR : c.strict1 "SUBSET" (.set l) = .ok R) {r : Bool}
    (hr : c.mem (.set xs) R = .ok r) : r = true ↔ ∀ x ∈ xs, l.any x.feq := by
  have : c.strict1 "SUBSET" (.set l) = if l.length > 16 then pure (.lazy (.subset (.set l))) else pure (.set (pow l)) := rfl
  rw [this, ite_eq_right_iff.2 (fun h => absurd h (by omega))] at hR
  cases hR
  have hg : ∀ Y ∈ pow l, Ground Y := fun Y hY => by
    obtain ⟨m, rfl, hm⟩ := (pow_mem l Y).1 hY
    exact .set fun u hu => hl u (hm.subset hu)
  rw [hc.mem _ _ r (.set hx) hg hr, List.any_eq_true]
  constructor
  · rintro ⟨Y, hY, e⟩ x hxs
    obtain ⟨m, rfl, hm⟩ := (pow_mem l Y).1 hY
    obtain ⟨u, hu, e'⟩ := ((feq_set xs m).1 e).1 x hxs
    exact List.any_eq_true.2 ⟨u, hm.subset hu, e'⟩
  · intro hall
    refine ⟨.set (l.filter fun u => xs.any u.feq), (pow_mem l _).2 ⟨_, rfl, List.filter_sublist⟩, ?_⟩
    refine (feq_set _ _).2 ⟨fun x hxs => ?_, fun u hu => ?_⟩
    · obtain ⟨u, hu, e⟩ := List.any_eq_true.1 (hall x hxs)
      exact ⟨u, List.mem_filter.2 ⟨hu, List.any_eq_true.2 ⟨x, hxs, feq_symm e⟩⟩, e⟩
    · obtain ⟨-, h⟩ := List.mem_filter.1 hu
      obtain ⟨x, hxs, e⟩ := List.any_eq_true.1 h
      exact ⟨x, hxs, feq_symm e⟩

/-- `v \in UNION S` is `v` a member of a member of `S`, where it answers. -/
theorem union_mem {ls : List (List Val)} (hg : ∀ l ∈ ls, ∀ u ∈ l, Ground u) {R : Val}
    (h : c.strict1 "UNION" (.set (ls.map .set)) = .ok R) {v : Val} (hv : Ground v) {r : Bool}
    (hr : c.mem v R = .ok r) : r = true ↔ ∃ l ∈ ls, l.any v.feq := by
  have hsome : (ls.map Val.set).mapM (fun m => match m with | .set l => some l | _ => none) = some ls := by
    clear h hg; induction ls with
    | nil => rfl
    | cons l ls ih => simp [List.mapM_cons, ih]
  have h : c.mkSet ls.flatten = .ok R := by
    have : c.strict1 "UNION" (.set (ls.map .set)) = (do
        let members ← (pure (ls.map Val.set) : M (List Val))
        if !members.all Val.isSet then unknown "UNION of values whose elements TLA⁺ leaves open" else
        match members.mapM (fun m => match m with | .set l => some l | _ => none) with
        | some ls => c.mkSet ls.flatten
        | none => pure (.lazy (.union members))) := rfl
    rw [this] at h
    simp only [pure, Except.pure, bind, Except.bind, hsome] at h
    split at h
    · rename_i hc'
      simp at hc'
      obtain ⟨l, -, e⟩ := hc'
      cases e
    · exact h
  rw [mem_mkSet hc (fun u hu => by
    obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu; exact hg l hl u hu) h hv hr]
  simp [List.any_eq_true]

variable {a b : List Val} (ha : ∀ u ∈ a, Ground u) (hb : ∀ u ∈ b, Ground u)
  {R : Val} {v : Val} (hv : Ground v) {r x y : Bool}
  (hx : c.mem v (.set a) = .ok x) (hy : c.mem v (.set b) = .ok y)
include ha hb hv hx hy

/-- `v \in A \cup B = (v \in A \/ v \in B)`. -/
theorem cup_mem (h : c.strict2 "\\cup" (.set a) (.set b) = .ok R) (hr : c.mem v R = .ok r) :
    r = (x || y) := by
  have h : c.mkSet (a ++ b) = .ok R := h
  rw [mem_mkSet hc (fun u hu => (List.mem_append.1 hu).elim (ha u) (hb u)) h hv hr,
    hc.mem v a x hv ha hx, hc.mem v b y hv hb hy, List.any_append]

/-- `v \in A \cap B = (v \in A /\ v \in B)`. -/
theorem cap_mem (h : c.strict2 "\\cap" (.set a) (.set b) = .ok R) (hr : c.mem v R = .ok r) :
    r = (x && y) := by
  have h : (do c.mkSet (← a.filterM (c.mem · (.set b)))) = .ok R := h
  rcases e : a.filterM (c.mem · (.set b)) with err | kept
  · rw [e] at h; cases h
  · rw [e] at h
    have hk : ∀ u ∈ kept, Ground u := fun u hu => ha u ((filterM_ok e u).1 hu).1
    rw [mem_mkSet hc hk h hv hr, hc.mem v a x hv ha hx, hc.mem v b y hv hb hy,
      filter_any (p := fun u => b.any u.feq) (fun u w e => feq_any u w e)
        (fun u hu t ht => hc.mem u b t (ha u hu) hb ht) e]

/-- `v \in A \ B = (v \in A /\ v \notin B)`. -/
theorem diff_mem (h : c.strict2 "\\" (.set a) (.set b) = .ok R) (hr : c.mem v R = .ok r) :
    r = (x && !y) := by
  have h : (do c.mkSet (← a.filterM fun u => (! ·) <$> c.mem u (.set b))) = .ok R := h
  rcases e : a.filterM (fun u => (! ·) <$> c.mem u (.set b)) with err | kept
  · rw [e] at h; cases h
  · rw [e] at h
    have hk : ∀ u ∈ kept, Ground u := fun u hu => ha u ((filterM_ok e u).1 hu).1
    rw [mem_mkSet hc hk h hv hr, hc.mem v a x hv ha hx, hc.mem v b y hv hb hy,
      filter_any (p := fun u => !b.any u.feq) (fun u w e => by simp only [feq_any u w e])
        (fun u hu t ht => ?_) e]
    rcases e' : c.mem u (.set b) with err | t'
    · rw [e'] at ht; cases ht
    · rw [e'] at ht; cases ht
      rw [hc.mem u b t' (ha u hu) hb e']

end Ctx
end Manyanlib.Ref
