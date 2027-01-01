import Manyanlib.Ref.Ext
import Manyanlib.Ref.Gen
import Manyanlib.Ref.Canon
import Manyanlib.Ref.Unbind
import Manyanlib.Ref.Fragment
import Manyanlib.Ref.Behavior
import Manyanlib.Ref.Check

/-!
# Enumeration gives exactly the states allowed

`Gen.states` lists, from a state `t` enumeration has given so far, the
states an action allows. Each it lists, `sem` checks; this proves the
other half: every whole state the action allows, and that extends `t`,
extends one it lists (`states_complete`), so `genStates` lists it
(`genStates_complete`). Each it lists is in order (`states_canon`), so
the model's steps and initial states are exactly those allowed
(`Model.steps_iff`, `Model.initStates_iff`). The tools are `sem_ext` (an answer at `t` is the
answer at each state completing it), `sem_mono` (and at every depth),
`computed_eq_eval` (two values `=` finds equal, each with nothing kept
unevaluated, are one) and `canon_idem` (a value in order is its own
order).
-/
namespace Manyanlib.Ref

/-- `t` gives the variables it gives in their order, each once. -/
def State.Ordered (vars : List String) (t : State) : Prop :=
  t = vars.filterMap fun y => (t.lookup y).map (y, ·)

/-- `t` gives every variable. -/
def State.Whole (vars : List String) (t : State) : Prop := ∀ y ∈ vars, (t.lookup y).isSome

theorem lookup_filterMap (f : String → Option Val) (x : String) : ∀ vars : List String,
    (vars.filterMap fun y => (f y).map (y, ·)).lookup x = if x ∈ vars then f x else none
  | [] => by simp
  | y :: vars => by
    rw [List.filterMap_cons]
    cases hf : f y with
    | none =>
      simp only [Option.map_none, lookup_filterMap f x vars, List.mem_cons]
      by_cases hx : x = y
      · subst hx; simp [hf]
      · simp [hx]
    | some v =>
      simp only [Option.map_some, List.lookup, lookup_filterMap f x vars, List.mem_cons]
      by_cases hx : x = y
      · subst hx; simp [hf]
      · rw [show (x == y) = false from beq_false_of_ne hx]; simp [hx]

theorem State.Ordered.lookup {vars} {t : State} (h : State.Ordered vars t) (x) :
    t.lookup x = if x ∈ vars then t.lookup x else none := by
  conv => lhs; rw [h]
  exact lookup_filterMap _ x vars

theorem filterMap_congr {α β} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x (.head _), filterMap_congr fun y hy => h y (.tail _ hy)]

/-- An ordered state that gives every variable is the one any ordered
state extending it is. -/
theorem State.Ordered.eq {vars} {t t' : State} (h : State.Ordered vars t) (h' : State.Ordered vars t')
    (hs : State.Sub t t') (hw : State.Whole vars t) : t = t' := by
  rw [h, h']
  apply filterMap_congr
  intro y hy
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hw y hy)
  rw [hv, hs y v hv]

theorem State.Sub.refl (t : State) : State.Sub t t := fun _ _ h => h

theorem State.Sub.trans {t1 t2 t3 : State} (h1 : State.Sub t1 t2) (h2 : State.Sub t2 t3) : State.Sub t1 t3 :=
  fun x v h => h2 x v (h1 x v h)

/-- The next state of an action enumerated from `s`. -/
abbrev nextAt (cur : Option State) (t : State) : St := .mk (cur.getD []) (some t) cur.isNone

/-- An ordered state extending another: the same, or the first unfinished. -/
theorem ext_of_sub {vars s} {t t' : State} (h : State.Ordered vars t) (h' : State.Ordered vars t')
    (hs : State.Sub t t') : St.Ext vars (nextAt s t) (nextAt s t') := by
  by_cases hw : State.Whole vars t
  · exact .inl (by rw [State.Ordered.eq h h' hs hw])
  · refine .inr ⟨rfl, rfl, t, t', rfl, rfl, hs, ?_⟩
    apply Classical.byContradiction
    intro hn
    apply hw
    intro y hy
    cases hl : t.lookup y with
    | none => exact absurd (List.any_eq_true.2 ⟨y, hy, by simp [hl]⟩) hn
    | some _ => rfl

theorem ordered_filterMap (vars : List String) (f : String → Option Val) :
    State.Ordered vars (vars.filterMap fun y => (f y).map (y, ·)) :=
  filterMap_congr fun y hy => by rw [lookup_filterMap, ite_eq_left hy]

theorem Gen.put_eq (g : Gen) (t x v) : g.put t x v =
    g.c.w.vars.filterMap fun y => (if y == x then some v else t.lookup y).map (y, ·) :=
  filterMap_congr fun y _ => by split <;> rfl

theorem Gen.put_ordered (g : Gen) (t x v) : State.Ordered g.c.w.vars (g.put t x v) := by
  rw [g.put_eq]; exact ordered_filterMap _ _

theorem Gen.put_lookup (g : Gen) (t x v y) : (g.put t x v).lookup y =
    if y ∈ g.c.w.vars then (if y == x then some v else t.lookup y) else none := by
  rw [g.put_eq, lookup_filterMap]

theorem Gen.sub_put (g : Gen) {t : State} (h : State.Ordered g.c.w.vars t) {x} (hx : t.lookup x = none) (v) :
    State.Sub t (g.put t x v) := by
  intro y u hy
  rw [g.put_lookup]
  have hm : y ∈ g.c.w.vars := by
    rw [h.lookup] at hy; split at hy; assumption; cases hy
  have hne : (y == x) = false := beq_false_of_ne fun e => by subst e; rw [hx] at hy; cases hy
  rw [ite_eq_left hm, hne]; exact hy

theorem Gen.put_sub (g : Gen) {t t' : State} (hs : State.Sub t t') {x v} (hx : t'.lookup x = some v) :
    State.Sub (g.put t x v) t' := by
  intro y u hy
  rw [g.put_lookup] at hy
  split at hy
  · split at hy
    · rename_i e; cases hy; rw [eq_of_beq e]; exact hx
    · exact hs y u hy
  · cases hy

/-! ## TRUE, taken apart -/

theorem bind_asBool {r : M Val} {b} (h : (r >>= asBool) = .ok b) : r = .ok (.bool b) := by
  rcases r with e | v
  · cases h
  · cases v <;> first | (simp [bind, Except.bind, asBool, pure, Except.pure] at h; subst h; rfl) | cases h

/-- What answers where `g` does answers as `f` does, `f` where `g` does. -/
theorem mapM_of_ok {α β} {g f : α → M β} (hfg : ∀ a b, g a = .ok b → f a = .ok b) :
    ∀ {l : List α} {bs}, l.mapM g = .ok bs → l.mapM f = .ok bs
  | [], _, h => h
  | a :: l, bs, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h ⊢
    cases e : g a with
    | error => rw [e] at h; cases h
    | ok b =>
      rw [e] at h; rw [hfg a b e]
      cases e' : l.mapM g with
      | error => rw [e'] at h; cases h
      | ok bs' => rw [e'] at h; rw [mapM_of_ok hfg e']; exact h

theorem guard_ok {r : M Val} {b} (h : guard r = .ok b) : (r >>= asBool) = .ok b := soft_ok h

theorem connective_and {x y : M Bool} (h : connective "/\\" x y = .ok true) :
    x = .ok true ∧ y = .ok true := by
  rcases x with (_ | _ | _) | ⟨_ | _⟩ <;> rcases y with (_ | _ | _) | ⟨_ | _⟩ <;>
    simp_all [connective, boolean, allOf, anyOf, bind, Except.bind, pure, Except.pure, Functor.map,
      Except.map]

theorem connective_or {x y : M Bool} (h : connective "\\/" x y = .ok true) :
    x = .ok true ∨ y = .ok true := by
  rcases x with (_ | _ | _) | ⟨_ | _⟩ <;> rcases y with (_ | _ | _) | ⟨_ | _⟩ <;>
    simp_all [connective, boolean, anyOf, bind, Except.bind, pure, Except.pure]

theorem flatMapM_ok {α β} {f : α → M (List β)} : ∀ {l : List α} {r}, l.flatMapM f = .ok r →
    ∀ x ∈ l, ∃ r', f x = .ok r' ∧ ∀ y ∈ r', y ∈ r
  | [], _, _, _, hx => nomatch hx
  | a :: l, r, h, x, hx => by
    rw [List.flatMapM_cons] at h
    cases ha : f a with
    | error => rw [ha] at h; cases h
    | ok ra =>
      cases hl : l.flatMapM f with
      | error => rw [ha, hl] at h; cases h
      | ok rl =>
        rw [ha, hl] at h; cases h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨ra, ha, fun y hy => List.mem_append_left _ hy⟩
        · obtain ⟨r', hr', hsub⟩ := flatMapM_ok hl x hx
          exact ⟨r', hr', fun y hy => List.mem_append_right _ (hsub y hy)⟩

theorem strictAll_false {q : Val → M Bool} : ∀ {l : List Val},
    strictAll (l.map q) = .ok false → ∃ v ∈ l, q v = .ok false
  | [], h => by simp [strictAll, bind, Except.bind, pure, Except.pure] at h
  | a :: l, h => by
    rw [List.map_cons, strictAll_cons] at h
    cases hq : q a with
    | error => simp [hq, bind, Except.bind] at h
    | ok b =>
      cases b
      · exact ⟨a, .head _, hq⟩
      · cases hr : strictAll (l.map q) with
        | error => simp [hq, hr, bind, Except.bind] at h
        | ok r =>
          simp [hq, hr, bind, Except.bind, pure, Except.pure] at h
          subst h
          obtain ⟨v, hv, h'⟩ := strictAll_false hr
          exact ⟨v, .tail _ hv, h'⟩

theorem strictAll_neg_true {p : Val → M Bool} {l : List Val}
    (h : ((! ·) <$> strictAll (l.map fun v => (! ·) <$> p v)) = .ok true) : ∃ v ∈ l, p v = .ok true := by
  cases hr : strictAll (l.map fun v => (! ·) <$> p v) with
  | error => rw [hr] at h; cases h
  | ok r =>
    rw [hr] at h
    simp only [Functor.map, Except.map, Except.ok.injEq, Bool.not_eq_true'] at h
    subst h
    obtain ⟨v, hv, h'⟩ := strictAll_false hr
    refine ⟨v, hv, ?_⟩
    cases hp : p v with
    | error => rw [hp] at h'; cases h'
    | ok b => rw [hp] at h'; simp [Functor.map, Except.map] at h'; rw [h']

theorem any_set_true (c : Ctx) {l : List Val} {p : Val → M Bool} (h : c.any (.set l) p = .ok true) :
    ∃ v ∈ l, p v = .ok true := by
  unfold Ctx.any Ctx.all at h
  exact strictAll_neg_true h

/-! ## Tuples -/

theorem mem_tuple_graph {l : List Val} {p : Val × Val} :
    p ∈ ((List.range l.length).map fun i => Val.int (i + 1 : Nat)).zip l ↔
      ∃ j, ∃ hj : j < l.length, p = (.int (j + 1 : Nat), l[j]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at hj
    exact ⟨j, hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simp [hj], by simp⟩

theorem mem_canon_graph {l : List Val} {p : Val × Val} :
    p ∈ (((List.range l.length).map fun i => Val.int (i + 1 : Nat)).zip l).attach.map
      (fun ⟨q, _⟩ => (q.1.canon, q.2.canon)) ↔
      ∃ j, ∃ hj : j < l.length, p = (.int (j + 1 : Nat), l[j].canon) := by
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_tuple_graph.1 hq
    exact ⟨j, hj, by simp [Val.canon]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, mem_tuple_graph.2 ⟨j, hj, rfl⟩, by simp [Val.canon]⟩

theorem mapM_ok_get {α β ε} {f : α → Except ε β} : ∀ {l : List α} {r}, l.mapM f = .ok r →
    ∃ h : r.length = l.length, ∀ i (hi : i < l.length), f l[i] = .ok r[i]
  | [], r, h => by
    simp [pure, Except.pure] at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error => rw [ha] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error => rw [ha, hl] at h; cases h
      | ok bs =>
        rw [ha, hl] at h; cases h
        obtain ⟨hlen, hi⟩ := mapM_ok_get hl
        refine ⟨by simp [hlen], fun i hi' => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using hi i (by simpa using hi')

theorem mapM_some_get {α β} {f : α → Option β} : ∀ {l : List α} {r}, l.mapM f = some r →
    ∃ h : r.length = l.length, ∀ i (hi : i < l.length), f l[i] = some r[i]
  | [], r, h => by
    simp [pure] at h; subst h; exact ⟨rfl, fun i hi => by simp at hi⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => rw [ha] at h; cases h
    | some b =>
      cases hl : l.mapM f with
      | none => rw [ha, hl] at h; cases h
      | some bs =>
        rw [ha, hl] at h; cases h
        obtain ⟨hlen, hi⟩ := mapM_some_get hl
        refine ⟨by simp [hlen], fun i hi' => ?_⟩
        cases i with
        | zero => simpa using ha
        | succ i => simpa using hi i (by simpa using hi')

theorem filter_mem_sublists (p : Val → Bool) : ∀ l : List Val, l.filter p ∈ sublists l
  | [] => by simp [sublists]
  | v :: l => by
    have ih := filter_mem_sublists p l
    have hs : sublists (v :: l) = sublists l ++ (sublists l).map (v :: ·) := by simp [sublists]
    rw [hs, List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

/-- Two lists in order, of values with nothing kept unevaluated, with
the same members are one. -/
theorem sorted_eq : ∀ {l1 l2 : List Val}, (∀ a ∈ l1, a.ground) →
    l1.Pairwise (fun a b => Before a.code b.code) → l2.Pairwise (fun a b => Before a.code b.code) →
    (∀ a, a ∈ l1 ↔ a ∈ l2) → l1 = l2
  | [], [], _, _, _, _ => rfl
  | [], b :: _, _, _, _, h => absurd ((h b).2 (.head _)) (by simp)
  | a :: _, [], _, _, _, h => absurd ((h a).1 (.head _)) (by simp)
  | a :: r1, b :: r2, hg, h1, h2, h => by
    have gb : b.ground := hg b ((h b).2 (.head _))
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (.head _)) with e | ha
      · exact e
      · rcases List.mem_cons.1 ((h b).2 (.head _)) with e | hb
        · exact e.symm
        · have x1 := lt_of_before gb (List.rel_of_pairwise_cons h2 ha)
          have x2 := lt_of_before (hg a (.head _)) (List.rel_of_pairwise_cons h1 hb)
          exact absurd (List.lt_trans x1 x2) (List.lt_irrefl _)
    subst hab
    have ga := hg a (.head _)
    congr 1
    refine sorted_eq (fun x hx => hg x (.tail _ hx)) (List.Pairwise.of_cons h1) (List.Pairwise.of_cons h2)
      fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.1 ((h z).1 (.tail _ hz)) with e | e
      · subst e; exact absurd (lt_of_before ga (List.rel_of_pairwise_cons h1 hz)) (List.lt_irrefl _)
      · exact e
    · rcases List.mem_cons.1 ((h z).2 (.tail _ hz)) with e | e
      · subst e; exact absurd (lt_of_before ga (List.rel_of_pairwise_cons h2 hz)) (List.lt_irrefl _)
      · exact e

theorem int_ground (m : Int) : (Val.int m).ground = true := by simp [Val.ground]

/-- A tuple in order gives each component in order. -/
theorem canon_tuple {l1 l2 : List Val} (h : (tuple l1).canon = (tuple l2).canon) :
    ∀ i (h1 : i < l1.length), ∃ h2 : i < l2.length, l1[i].canon = l2[i].canon := by
  intro i h1
  unfold tuple at h
  rw [canon_fcn, canon_fcn] at h
  simp only [Val.fcn.injEq] at h
  have hm : ((Val.int (i + 1 : Nat)), l1[i].canon) ∈
      (((List.range l1.length).map fun i => Val.int (i + 1 : Nat)).zip l1).attach.map
        (fun ⟨q, _⟩ => (q.1.canon, q.2.canon)) := mem_canon_graph.2 ⟨i, h1, rfl⟩
  obtain ⟨b, hb, hk⟩ := sortBy_complete (k := fun p : Val × Val => p.1.code) hm
  obtain ⟨j, hj, rfl⟩ := mem_canon_graph.1 (mem_sortBy _ hb)
  have hji : j = i := by
    have := code_inj (int_ground _) (int_ground _) hk
    simp only [Val.int.injEq] at this; omega
  subst hji
  rw [h] at hb
  obtain ⟨j', hj', he⟩ := mem_canon_graph.1 (mem_sortBy _ hb)
  simp only [Prod.mk.injEq, Val.int.injEq] at he
  obtain ⟨hj'j, hv⟩ := he
  have : j' = j := by omega
  subst this
  exact ⟨hj', hv⟩

section
variable {O : Oracle} {w : World}

/-- Two answers known, at related states and any depths, are one. -/
theorem ok_ext (hO : ORel Refines.rel O O) {n k σ1 σ2 ρ e a b} (he : St.Ext w.vars σ1 σ2)
    (ha : sem O w n σ1 ρ e = .ok a) (hb : sem O w k σ2 ρ e = .ok b) : a = b := by
  have h2 : sem O w n σ2 ρ e = .ok a := by
    have := sem_ext O w hO n he ρ e
    rw [ha] at this; exact this
  rcases Nat.le_total n k with hnk | hkn
  · have := sem_mono O w hO hnk σ2 ρ e
    rw [h2, hb] at this; cases this; rfl
  · have := sem_mono O w hO hkn σ2 ρ e
    rw [hb, h2] at this; cases this; rfl

/-- What `e` allows from `s` holds at `t'`: at some depth `sem` has it `TRUE`. -/
def Allows (s : Option State) (t' : State) (ρ : Env) (e : Expr) : Prop := ∃ k, sem O w k (nextAt s t') ρ e = .ok (.bool true)

/-- A condition false at `t` is false at each state completing it. -/
theorem cond_false (hO : ORel Refines.rel O O) {n s t t' ρ e} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hc : (Gen.mk (tie O w n) s).cond t ρ e = .ok (some false)) (ha : Allows (O := O) (w := w) s t' ρ e) :
    False := by
  obtain ⟨k, hk⟩ := ha
  unfold Gen.cond at hc
  split at hc
  · rename_i b hb
    cases hc
    have := ok_ext hO hext (bind_asBool hb) hk
    cases this
  · cases hc
  · cases hc

/-- A condition keeps `t` where what it guards holds at a state completing `t`. -/
theorem guard_complete (hO : ORel Refines.rel O O) {n s t t' ρ e ts} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hts : (do pure (if (← (Gen.mk (tie O w n) s).cond t ρ e) == some false then [] else [t]) :
      M (List State)) = .ok ts)
    (ha : Allows (O := O) (w := w) s t' ρ e) : t ∈ ts := by
  cases hc : (Gen.mk (tie O w n) s).cond t ρ e with
  | error => rw [hc] at hts; cases hts
  | ok b =>
    rw [hc] at hts
    cases hts
    by_cases hb : b = some false
    · subst hb; exact (cond_false hO hext hc ha).elim
    · simp [hb]

theorem canon_bool {v b} (h : Val.canon v = .bool b) : v = .bool b := by
  unfold Val.canon at h; split at h <;> simp_all

/-- `TRUE` at some depth is `TRUE` one level down, as the evaluator has it. -/
theorem allows_eval {s t' ρ e} (ha : Allows (O := O) (w := w) s t' ρ e) :
    ∃ k, (tie O w k).eval (nextAt s t') ρ e = .ok (.bool true) := by
  obtain ⟨k, hk⟩ := ha
  cases k with
  | zero => cases hk
  | succ k =>
    refine ⟨k, ?_⟩
    simp only [sem, tie] at hk
    cases he : (tie O w k).eval (nextAt s t') ρ e with
    | error => rw [he] at hk; cases hk
    | ok v =>
      rw [he] at hk
      simp only [Functor.map, Except.map, Except.ok.injEq] at hk
      rw [canon_bool hk]

theorem map_bool {r : M Bool} {b} (h : (Val.bool <$> r) = .ok (.bool b)) : r = .ok b := by
  rcases r with _ | _ <;> simp [Functor.map, Except.map] at h ⊢; exact h

/-- `\E x \in S : body` an action allows, at a set enumerated: some
element allows `body`. -/
theorem allows_ex (hO : ORel Refines.rel O O) {k0 s t t' ρ x S body vs} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hS : sem O w k0 (nextAt s t) ρ S = .ok (.set vs))
    (ha : Allows (O := O) (w := w) s t' ρ (.bind .ex x S body)) :
    ∃ v ∈ vs, Allows (O := O) (w := w) s t' ((x, .val v) :: ρ) body := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval at hk
  dsimp only at hk
  rw [tie_unbind O w k k0, tie_unbind_of_ev_ok hS] at hk
  cases hb : (tie O w k).ev (nextAt s t') ρ S with
  | error => simp [hb, bind, Except.bind] at hk
  | ok b =>
    have hb' : b = .set vs := (ok_ext hO hext hS hb).symm
    subst hb'
    have hf : (tie O w k).force (.set vs) = pure (.set vs) := by unfold Ctx.force; rfl
    simp only [hb, hf, bind, Except.bind, pure, Except.pure] at hk
    unfold Ctx.binder at hk
    dsimp only at hk
    obtain ⟨m, hm, ht⟩ := anyOf_true (boolean_ok (map_bool hk))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
    exact ⟨v, hv, k, bind_asBool ht⟩

/-- A condition enumeration decides, it decides as at a state completing `t`. -/
theorem cond_agree (hO : ORel Refines.rel O O) {n k s t t' ρ p gb b} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hc : (Gen.mk (tie O w n) s).cond t ρ p = .ok gb)
    (hb : ((tie O w k).ev (nextAt s t') ρ p >>= asBool) = .ok b) : gb = some b ∨ gb = none := by
  unfold Gen.cond at hc
  split at hc
  · rename_i b' hb'
    cases hc
    have := ok_ext hO hext (bind_asBool hb') (bind_asBool hb)
    cases this; exact .inl rfl
  · cases hc; exact .inr rfl
  · cases hc

/-- The arms a CASE takes at a state completing `t`, enumeration takes;
and where it surely takes one, so does the CASE. -/
theorem case_agree (hO : ORel Refines.rel O O) {n k s t t' ρ} (hext : St.Ext w.vars (nextAt s t) (nextAt s t')) :
    ∀ {arms : List (Expr × Expr)} {gens gs},
    arms.mapM (fun (p, _) => (Gen.mk (tie O w n) s).cond t ρ p) = .ok gens →
    arms.mapM (fun x => (tie O w k).ev (nextAt s t') ρ x.1 >>= asBool) = .ok gs →
    (∀ a ∈ ((arms.zip gs).filter (·.2)).map (·.1.2),
      a ∈ (arms.zip gens).filterMap fun ((_, a), b) => if b == some false then none else some a) ∧
    (gens.contains (some true) = true → (arms.zip gs).filter (·.2) ≠ [])
  | [], gens, gs, h1, h2 => by
    simp [pure, Except.pure] at h1 h2; subst h1; subst h2; simp
  | (p, a) :: arms, gens, gs, h1, h2 => by
    rw [List.mapM_cons] at h1 h2
    dsimp only at h1 h2
    cases hc : (Gen.mk (tie O w n) s).cond t ρ p with
    | error => rw [hc] at h1; cases h1
    | ok gb =>
      cases hr1 : arms.mapM (fun (p, _) => (Gen.mk (tie O w n) s).cond t ρ p) with
      | error => rw [hc, hr1] at h1; cases h1
      | ok gens' =>
        rw [hc, hr1] at h1
        cases h1
        cases hb : ((tie O w k).ev (nextAt s t') ρ p >>= asBool) with
        | error => rw [hb] at h2; cases h2
        | ok b =>
          cases hr2 : arms.mapM (fun x => (tie O w k).ev (nextAt s t') ρ x.1 >>= asBool) with
          | error => rw [hb, hr2] at h2; cases h2
          | ok gs' =>
            rw [hb, hr2] at h2
            cases h2
            obtain ⟨ih1, ih2⟩ := case_agree hO hext hr1 hr2
            have hag := cond_agree hO hext hc hb
            constructor
            · intro x hx
              cases b
              · simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ite_false] at hx
                have := ih1 x hx
                simp only [List.zip_cons_cons, List.filterMap_cons]
                split <;> simp_all
              · simp only [List.zip_cons_cons, List.filter_cons, ite_true, List.map_cons,
                  List.mem_cons] at hx
                have hgb : (gb == some false) = false := by rcases hag with rfl | rfl <;> rfl
                simp only [List.zip_cons_cons, List.filterMap_cons, hgb]
                rcases hx with rfl | hx
                · exact .head _
                · exact .tail _ (ih1 x hx)
            · intro ht
              cases b
              · simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ite_false]
                apply ih2
                simp only [List.contains_cons, Bool.or_eq_true] at ht
                rcases ht with ht | ht
                · rcases hag with rfl | rfl <;> simp at ht
                · exact ht
              · simp

/-- A CASE an action allows: an arm it takes allows its expression, or
none is taken and OTHER allows. -/
theorem allows_case {s t' ρ arms other}
    (ha : Allows (O := O) (w := w) s t' ρ (.case arms other)) : ∃ k gs,
    arms.mapM (fun x => (tie O w k).ev (nextAt s t') ρ x.1 >>= asBool) = .ok gs ∧
    ((∃ a ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), Allows (O := O) (w := w) s t' ρ a) ∨
     ((arms.zip gs).filter (·.2) = [] ∧ ∃ o, other = some o ∧ Allows (O := O) (w := w) s t' ρ o)) := by
  obtain ⟨k, hk⟩ := allows_eval ha
  refine ⟨k, ?_⟩
  unfold Ctx.eval at hk
  dsimp only at hk
  cases hg : arms.mapM (fun x => guard ((tie O w k).ev (nextAt s t') ρ x.1)) with
  | error => rw [hg] at hk; cases hk
  | ok gs =>
    rw [hg] at hk
    refine ⟨gs, mapM_of_ok (fun _ _ => guard_ok) hg, ?_⟩
    simp only [bind, Except.bind] at hk
    generalize htk : ((arms.zip gs).filter (·.2)).map (·.1.2) = taken at hk
    have hnil : taken = [] → (arms.zip gs).filter (·.2) = [] := fun h => by
      rw [h] at htk; exact List.map_eq_nil_iff.1 htk
    split at hk
    · exact .inr ⟨hnil rfl, _, rfl, k, hk⟩
    · cases hk
    · exact .inl ⟨_, by simp, k, hk⟩
    · rename_i e es _
      refine .inl ⟨e, by simp, k, ?_⟩
      cases he : (tie O w k).ev (nextAt s t') ρ e with
      | error => rw [he] at hk; cases hk
      | ok v =>
        rw [he] at hk
        simp only at hk
        cases hes : es.mapM ((tie O w k).ev (nextAt s t') ρ) with
        | error => rw [hes] at hk; cases hk
        | ok vs =>
          rw [hes] at hk
          simp only at hk
          cases hall : allOf (vs.map ((tie O w k).eq v)) with
          | error => rw [hall] at hk; cases hk
          | ok b =>
            rw [hall] at hk
            cases b
            · cases hk
            · cases hk; exact he

theorem allows_and {n s t' ρ a b} (hl : (tie O w n).lookup ρ "/\\" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "/\\" [a, b])) :
    Allows (O := O) (w := w) s t' ρ a ∧ Allows (O := O) (w := w) s t' ρ b := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  obtain ⟨h1, h2⟩ := connective_and (map_bool hk)
  exact ⟨⟨k, bind_asBool h1⟩, ⟨k, bind_asBool h2⟩⟩

theorem allows_or {n s t' ρ a b} (hl : (tie O w n).lookup ρ "\\/" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "\\/" [a, b])) :
    Allows (O := O) (w := w) s t' ρ a ∨ Allows (O := O) (w := w) s t' ρ b := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  rcases connective_or (map_bool hk) with h1 | h2
  · exact .inl ⟨k, bind_asBool h1⟩
  · exact .inr ⟨k, bind_asBool h2⟩

theorem allows_angle {n s t' ρ a v} (hl : (tie O w n).lookup ρ "<<A>>_" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "<<A>>_" [a, v])) : Allows (O := O) (w := w) s t' ρ a := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  exact ⟨k, bind_asBool (connective_and (map_bool hk)).1⟩

theorem allows_if {n s t' ρ p a b} (hl : (tie O w n).lookup ρ "IF" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "IF" [p, a, b])) :
    ∃ k bp, sem O w k (nextAt s t') ρ p = .ok (.bool bp) ∧
      Allows (O := O) (w := w) s t' ρ (if bp then a else b) := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  cases hp : guard ((tie O w k).ev (nextAt s t') ρ p) with
  | error => rw [hp] at hk; cases hk
  | ok bp =>
    rw [hp] at hk
    exact ⟨k, bp, bind_asBool (guard_ok hp), k, hk⟩

/-- The world's search for `A \cdot B`, where it answers `TRUE` of a step from `s` to `u`: a state of every
variable, in order, canonical, is one `A` allows from `s` and `B` allows to `u`. -/
def CdotOk (O : Oracle) (w : World) : Prop :=
  ∀ f, w.cdot = some f → ∀ s u ρ a b, f s u ρ a b = .ok true →
    ∃ m, State.Ordered w.vars m ∧ State.Whole w.vars m ∧ (∀ p ∈ m, p.2.ground) ∧ (∀ p ∈ m, Canon p.2) ∧
      Allows (O := O) (w := w) (some s) m ρ a ∧ Allows (O := O) (w := w) (some m) u ρ b

/-- `A \cdot B` an action allows: from a state `s0`, through a state `A` allows from it and `B` allows to `t'`. -/
theorem allows_cdot {n s t' ρ a b} (hcd : CdotOk O w) (hl : (tie O w n).lookup ρ "\\cdot" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "\\cdot" [a, b])) :
    ∃ s0, s = some s0 ∧ ∃ m, State.Ordered w.vars m ∧ State.Whole w.vars m ∧ (∀ p ∈ m, p.2.ground) ∧
      (∀ p ∈ m, Canon p.2) ∧ Allows (O := O) (w := w) (some s0) m ρ a ∧ Allows (O := O) (w := w) (some m) t' ρ b := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only [Ctx.cdot, tie_w] at hk
  cases s with
  | none =>
    have hp : (nextAt none t').primed = true := rfl
    simp only [hp, ↓reduceIte] at hk
    cases hk
  | some s0 =>
    have hp : (nextAt (some s0) t').primed = false := rfl
    simp only [hp, Bool.false_eq_true, ↓reduceIte] at hk
    refine ⟨s0, rfl, ?_⟩
    cases hf : w.cdot with
    | none => rw [hf] at hk; cases hk
    | some f =>
      rw [hf] at hk
      unfold Ctx.whole at hk
      cases hu : (tie O w k).unfinished (nextAt (some s0) t')
      · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hk
        exact hcd f hf s0 t' ρ a b (map_bool hk)
      · simp only [hu, ↓reduceIte] at hk
        cases hk

/-- What `var` names, `sem` reads at a primed state: the next state's
value, the same where it is in order. -/
theorem var_sem (n s) : ∀ fuel ρ e x, (Gen.mk (tie O w n) s).var fuel ρ e = some x →
    ∀ k σ v, σ.primed = true → sem O w k σ ρ e = .ok v →
      ∃ t u, σ.nxt = some t ∧ t.lookup x = some u ∧ (Canon u → v = u)
  | 0, _, _, _, h, _, _, _, _, _ => by cases h
  | fuel + 1, ρ, e, x, h, k, σ, v, hp, hv => by
    cases k with
    | zero => cases hv
    | succ k =>
      simp only [sem, tie] at hv
      obtain ⟨r, hr, rfl⟩ : ∃ r, (tie O w k).eval σ ρ e = .ok r ∧ v = r.canon := by
        cases he : (tie O w k).eval σ ρ e with
        | error => rw [he] at hv; cases hv
        | ok r =>
          rw [he] at hv
          simp only [Functor.map, Except.map, Except.ok.injEq] at hv
          exact ⟨r, rfl, hv.symm⟩
      cases e with
      | name y =>
        simp only [Gen.var] at h
        unfold Ctx.eval at hr
        dsimp only at hr
        rw [tie_lookup O w k n] at hr
        cases hl : (tie O w n).lookup ρ y with
        | none =>
          rw [hl] at h hr
          dsimp only at h hr
          rw [tie_w] at h hr
          split at h
          · cases h
            rename_i hc
            simp only [hc, ite_true] at hr
            unfold Ctx.var at hr
            simp only [hp, ite_true] at hr
            cases hn : σ.nxt with
            | none => rw [hn] at hr; cases hr
            | some t =>
              rw [hn] at hr
              dsimp only at hr
              cases hu : t.lookup x with
              | none => rw [hu] at hr; cases hr
              | some u =>
                rw [hu] at hr
                cases hr
                exact ⟨t, _, rfl, hu, fun hc => canon_idem _ hc⟩
          · cases h
        | some d =>
          rw [hl] at h hr
          cases d with
          | val => cases h
          | expr d ρ' =>
            obtain ⟨t, u, h1, h2, h3⟩ := var_sem n s fuel ρ' d x h k σ r hp hr
            exact ⟨t, u, h1, h2, fun hc => by rw [h3 hc, canon_idem _ hc]⟩
          | op ps d ρ' =>
            cases ps with
            | nil =>
              obtain ⟨t, u, h1, h2, h3⟩ := var_sem n s fuel ρ' d x h k σ r hp hr
              exact ⟨t, u, h1, h2, fun hc => by rw [h3 hc, canon_idem _ hc]⟩
            | cons => cases h
      | op f args =>
        simp only [Gen.var] at h
        unfold Ctx.eval Ctx.op at hr
        dsimp only at hr
        rw [tie_lookup O w k n] at hr
        cases hl : (tie O w n).lookup ρ f with
        | none => rw [hl] at h; cases h
        | some d =>
          rw [hl] at h hr
          cases d with
          | op ps d ρ' =>
            dsimp only at h hr
            split at h
            · rename_i hlen
              simp only [show (ps.length != args.length) = false by simpa using hlen] at hr
              rw [tie_arg O w k n] at hr
              obtain ⟨t, u, h1, h2, h3⟩ := var_sem n s fuel _ d x h k σ r hp hr
              exact ⟨t, u, h1, h2, fun hc => by rw [h3 hc, canon_idem _ hc]⟩
            · cases h
          | val => cases h
          | expr => cases h
      | _ => cases h

/-- What `target` names, `sem` reads at the next state: its value there,
the same where it is in order. -/
theorem target_sem (n s t) : ∀ fuel ρ l x, (Gen.mk (tie O w n) s).target fuel ρ l = some x →
    ∀ k v, sem O w k (nextAt s t) ρ l = .ok v → ∃ u, t.lookup x = some u ∧ (Canon u → v = u)
  | 0, _, _, _, h, _, _, _ => by cases h
  | fuel + 1, ρ, l, x, h, k, v, hv => by
    cases k with
    | zero => cases hv
    | succ k =>
      simp only [sem, tie] at hv
      obtain ⟨r, hr, rfl⟩ : ∃ r, (tie O w k).eval (nextAt s t) ρ l = .ok r ∧ v = r.canon := by
        cases he : (tie O w k).eval (nextAt s t) ρ l with
        | error => rw [he] at hv; cases hv
        | ok r =>
          rw [he] at hv
          simp only [Functor.map, Except.map, Except.ok.injEq] at hv
          exact ⟨r, rfl, hv.symm⟩
      have done : ∀ u, t.lookup x = some u → (Canon u → r = u) →
          ∃ u, t.lookup x = some u ∧ (Canon u → r.canon = u) :=
        fun u hu h3 => ⟨u, hu, fun hc => by rw [h3 hc, canon_idem _ hc]⟩
      cases l with
      | op f args =>
        unfold Gen.target at h
        split at h
        all_goals try cases h
        all_goals first
          | (cases ‹Expr.op _ _ = Expr.letIn _ _ _ _›)
          | (cases ‹Expr.op _ _ = Expr.name _›)
          | skip
        case h_5 =>   -- an initial predicate: `I!x(p)` names the variable
          rename_i ρ' _ _ _ _ _ _ _ hfuel hop
          cases hop; cases hfuel
          dsimp only at h
          split at h
          · rename_i hn
            obtain rfl : s = none := by simpa using hn
            obtain ⟨t2, u, h1, h2, h3⟩ := var_sem n none fuel ρ' (.op f args) x h (k + 1) (nextAt none t)
              r.canon rfl (show sem O w (k + 1) _ ρ' (.op f args) = .ok r.canon from hv)
            cases h1
            exact ⟨u, h2, h3⟩
          · cases h
        rename_i e hfuel hop
        cases hop
        cases hfuel
        dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          obtain ⟨s0, rfl⟩ := Option.isSome_iff_exists.1 hc.1
          unfold Ctx.eval Ctx.op at hr
          dsimp only at hr
          rw [tie_lookup O w k n, hc.2] at hr
          simp only at hr
          rw [ite_eq_right (by simp [St.primed])] at hr
          obtain ⟨t2, u, h1, h2, h3⟩ := var_sem n _ fuel _ e x h k _ r rfl hr
          cases h1
          exact done u h2 h3
        · cases h
      | letIn y ps d body =>
        simp only [Gen.target] at h
        exact (target_sem n s t fuel _ body x h k r hr).elim fun u ⟨hu, h3⟩ => done u hu h3
      | name y =>
        simp only [Gen.target] at h
        unfold Ctx.eval at hr
        dsimp only at hr
        rw [tie_lookup O w k n] at hr
        have through : ∀ d ρ', (Gen.mk (tie O w n) s).target fuel ρ' d = some x →
            (tie O w k).ev (nextAt s t) ρ' d = .ok r → ∃ u, t.lookup x = some u ∧ (Canon u → r.canon = u) :=
          fun d ρ' ht he => (target_sem n s t fuel ρ' d x ht k r he).elim fun u ⟨hu, h3⟩ => done u hu h3
        -- an initial predicate: `y` itself names the variable
        have viaVar : (Gen.mk (tie O w n) s).var fuel ρ (.name y) = some x → s.isNone = true →
            ∃ u, t.lookup x = some u ∧ (Canon u → r.canon = u) := fun hx hn => by
          obtain rfl : s = none := by simpa using hn
          obtain ⟨t2, u, h1, h2, h3⟩ := var_sem n none fuel ρ (.name y) x hx (k + 1) (nextAt none t)
            r.canon rfl (show sem O w (k + 1) _ ρ (.name y) = .ok r.canon from hv)
          cases h1
          exact ⟨u, h2, h3⟩
        cases hl : (tie O w n).lookup ρ y with
        | none =>
          rw [hl] at h
          dsimp only at h
          split at h
          · exact viaVar h ‹_›
          · cases h
        | some df =>
          rw [hl] at h hr
          have other : (if s.isNone = true then (Gen.mk (tie O w n) s).var fuel ρ (.name y) else none) = some x →
              ∃ u, t.lookup x = some u ∧ (Canon u → r.canon = u) := fun h => by
            split at h
            · exact viaVar h ‹_›
            · cases h
          cases df with
          | val => exact other h
          | expr d ρ' =>
            dsimp only at h hr
            split at h <;> first | exact through _ ρ' h hr | exact other h
          | op ps d ρ' =>
            cases ps with
            | nil =>
              dsimp only at h hr
              split at h <;> first | exact through _ ρ' h hr | exact other h
            | cons => exact other h
      | _ => simp [Gen.target] at h

theorem put_ordered_tie (n s t x v) : State.Ordered w.vars ((Gen.mk (tie O w n) s).put t x v) := by
  have := Gen.put_ordered (Gen.mk (tie O w n) s) t x v
  rwa [show (Gen.mk (tie O w n) s).c.w = w from tie_w] at this

/-- Arguments evaluated through `operand`, each a value, are so plainly. -/
theorem mapM_operand {o} (f : Expr → M Val) (vs : List Expr) {as}
    (h : vs.mapM (fun a => operand o (f a)) = .ok as) : vs.mapM f = .ok as :=
  mapM_of_ok (fun _ _ e => operand_ok_iff.1 e) h

/-- `<<v1, ..., vn>>`, its components evaluated. -/
theorem eval_tuple {k σ ρ vs r} (hl : (tie O w k).lookup ρ "<<>>" = none)
    (he : (tie O w k).eval σ ρ (.op "<<>>" vs) = .ok r) : ∃ as fs,
    vs.mapM ((tie O w k).ev σ ρ) = .ok as ∧ as.mapM (tie O w k).force = .ok fs ∧ r = tuple fs := by
  unfold Ctx.eval at he
  dsimp only at he
  rw [op_strict _ hl (by simp [special])] at he
  unfold Ctx.op.strictOp at he
  simp only [Ctx.strictOps, List.contains, List.elem] at he
  cases hm : vs.mapM fun a => operand "<<>>" ((tie O w k).ev σ ρ a) with
  | error => rw [hm] at he; cases he
  | ok as =>
    rw [hm] at he
    simp only [bind, Except.bind] at he
    cases hf : as.mapM (tie O w k).force with
    | error => simp [hf, predicate, boolean] at he
    | ok fs =>
      simp [hf, Ctx.strict, pure, Except.pure, predicate, boolean] at he
      exact ⟨as, fs, mapM_operand _ _ hm, hf, he.symm⟩

theorem force_ground (c : Ctx) {v : Val} (h : v.ground) : c.force v = pure v := by
  unfold Ctx.force; split
  · simp [Val.ground] at h
  · rfl

theorem strict_eq (c : Ctx) (a b : Val) : c.strict "=" [a, b] = .bool <$> c.eq a b := by
  unfold Ctx.strict Ctx.strict2; simp

theorem strict_in (c : Ctx) (a b : Val) : c.strict "\\in" [a, b] = .bool <$> c.mem a b := by
  unfold Ctx.strict Ctx.strict2; simp

theorem strict_sub (c : Ctx) (a b : Val) : c.strict "\\subseteq" [a, b] = .bool <$> c.subseteq a b := by
  unfold Ctx.strict Ctx.strict2; simp

theorem subseteq_true (c : Ctx) {u : Val} {l} (hu : u.ground) (h : c.subseteq u (.set l) = .ok true) :
    ∃ la, u = .set la ∧ ∀ y ∈ la, c.mem y (.set l) = .ok true := by
  unfold Ctx.subseteq Ctx.all at h
  cases u with
  | set la => exact ⟨la, rfl, (strictAll_ok h).1 rfl⟩
  | lazy z => simp [Val.ground] at hu
  | _ => simp at h

theorem asSet_ok {v : Val} {l} (h : asSet v = .ok l) : v = .set l := by
  unfold asSet at h; split at h <;> cases h; rfl

theorem lookup_mem {x : String} {u : Val} : ∀ {t : State}, t.lookup x = some u → (x, u) ∈ t
  | [], h => by cases h
  | (y, v) :: t, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)

theorem append_ok {R F : M (List State)} {ts} (h : (do let r ← R; pure ((← F) ++ r)) = .ok ts) :
    ∃ f r, F = .ok f ∧ R = .ok r ∧ ts = f ++ r := by
  cases hR : R with
  | error => rw [hR] at h; cases h
  | ok r =>
    cases hF : F with
    | error => rw [hR, hF] at h; cases h
    | ok f => rw [hR, hF] at h; cases h; exact ⟨f, r, rfl, rfl, rfl⟩

theorem tuple_ground {l : List Val} (h : ∀ a ∈ l, a.ground) : (tuple l).ground := by
  unfold tuple
  rw [ground_fcn]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := mem_tuple_graph.1 hp
  exact ⟨int_ground _, h _ (List.getElem_mem hj)⟩

theorem mapM_force_ground (c : Ctx) : ∀ {l : List Val} {r}, (∀ a ∈ l, a.ground) → l.mapM c.force = .ok r → r = l
  | [], r, _, h => by simp [pure, Except.pure] at h; exact h
  | a :: l, r, hg, h => by
    rw [List.mapM_cons, force_ground c (hg a (.head _))] at h
    cases hl : l.mapM c.force with
    | error => simp [hl, bind, Except.bind, pure, Except.pure] at h
    | ok bs =>
      simp [hl, bind, Except.bind, pure, Except.pure] at h
      rw [← h, mapM_force_ground c (fun x hx => hg x (.tail _ hx)) hl]

/-- What `UNCHANGED v` keeps: its value at two states, each reading
variables ground, is ground; and where the two are one, each variable it
keeps has one value at both, in order. -/
theorem leaves_same (n s) : ∀ fuel ρ v xs, (Gen.mk (tie O w n) s).leaves fuel ρ v = some xs →
    ∀ k σ1 σ2 a b, (tie O w k).ev σ1 ρ v = .ok a → (tie O w k).ev σ2 ρ v = .ok b →
    (∀ x u, Ctx.var σ1 x = .ok u → u.ground) → (∀ x u, Ctx.var σ2 x = .ok u → u.ground) →
    a.ground ∧ b.ground ∧ (a = b → ∀ x ∈ xs, ∃ u1 u2, Ctx.var σ1 x = .ok u1 ∧ Ctx.var σ2 x = .ok u2 ∧
      u1.canon = u2.canon)
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => by cases h
  | fuel + 1, ρ, v, xs, h, k, σ1, σ2, a, b, ha, hb, hg1, hg2 => by
    cases k with
    | zero => cases ha
    | succ k =>
      simp only [tie] at ha hb
      cases ha' : (tie O w k).eval σ1 ρ v with
      | error => rw [ha'] at ha; cases ha
      | ok a' =>
      cases hb' : (tie O w k).eval σ2 ρ v with
      | error => rw [hb'] at hb; cases hb
      | ok b' =>
      rw [ha'] at ha; rw [hb'] at hb
      simp only [Functor.map, Except.map, Except.ok.injEq] at ha hb
      subst ha hb
      cases v with
      | name x =>
        simp only [Gen.leaves] at h
        unfold Ctx.eval at ha' hb'
        dsimp only at ha' hb'
        rw [tie_lookup O w k n] at ha' hb'
        cases hl : (tie O w n).lookup ρ x with
        | none =>
          rw [hl] at h ha' hb'
          dsimp only at h ha' hb'
          rw [tie_w] at ha' hb'
          split at h
          · rename_i hc
            cases h
            rw [tie_w] at hc
            rw [ite_eq_left hc] at ha' hb'
            refine ⟨ground_canon _ (hg1 _ _ ha'), ground_canon _ (hg2 _ _ hb'), fun e y hy => ?_⟩
            simp only [List.mem_singleton] at hy
            subst hy
            exact ⟨_, _, ha', hb', e⟩
          · cases h
        | some d =>
          rw [hl] at h ha' hb'
          have go : ∀ d ρ', (Gen.mk (tie O w n) s).leaves fuel ρ' d = some xs →
              (tie O w k).ev σ1 ρ' d = .ok a' → (tie O w k).ev σ2 ρ' d = .ok b' →
              a'.canon.ground ∧ b'.canon.ground ∧ (a'.canon = b'.canon → ∀ x ∈ xs, ∃ u1 u2,
                Ctx.var σ1 x = .ok u1 ∧ Ctx.var σ2 x = .ok u2 ∧ u1.canon = u2.canon) := by
            intro d ρ' hd h1 h2
            obtain ⟨g1, g2, hsame⟩ := leaves_same n s fuel ρ' d xs hd k σ1 σ2 a' b' h1 h2 hg1 hg2
            refine ⟨ground_canon _ g1, ground_canon _ g2, fun e => hsame ?_⟩
            rwa [canon_idem _ (sem_canon (show sem O w k σ1 ρ' d = .ok a' from h1)),
              canon_idem _ (sem_canon (show sem O w k σ2 ρ' d = .ok b' from h2))] at e
          cases d with
          | val => cases h
          | expr d ρ' => exact go d ρ' h ha' hb'
          | op ps d ρ' =>
            cases ps with
            | nil => exact go d ρ' h ha' hb'
            | cons => cases h
      | op o vs =>
        by_cases ho : o ≠ "<<>>"
        · -- a definition with parameters, `I!vars(p)`
          unfold Ctx.eval Ctx.op at ha' hb'
          dsimp only at ha' hb'
          rw [tie_lookup O w k n] at ha' hb'
          cases hl : (tie O w n).lookup ρ o with
          | none => simp [Gen.leaves, hl] at h
          | some d =>
            rw [hl] at ha' hb'
            cases d with
            | op ps d ρ' =>
              simp only [Gen.leaves, hl] at h
              dsimp only at ha' hb'
              split at h
              · rename_i hlen
                simp only [show (ps.length != vs.length) = false by simpa using hlen] at ha' hb'
                rw [tie_arg O w k n] at ha' hb'
                obtain ⟨g1, g2, hsame⟩ := leaves_same n s fuel _ d xs h k σ1 σ2 a' b' ha' hb' hg1 hg2
                refine ⟨ground_canon _ g1, ground_canon _ g2, fun e => hsame ?_⟩
                rwa [canon_idem _ (sem_canon (show sem O w k σ1 _ d = .ok a' from ha')),
                  canon_idem _ (sem_canon (show sem O w k σ2 _ d = .ok b' from hb'))] at e
              · cases h
            | val => simp [Gen.leaves, hl] at h
            | expr => simp [Gen.leaves, hl] at h
        obtain rfl : o = "<<>>" := Classical.byContradiction ho
        simp only [Gen.leaves] at h
        split at h
        · rename_i hl
          simp only [Option.isNone_iff_eq_none] at hl
          cases hm : vs.mapM ((Gen.mk (tie O w n) s).leaves fuel ρ) with
          | none => rw [hm] at h; cases h
          | some xss =>
          rw [hm] at h
          simp only [Functor.map, Option.map, Option.some.injEq] at h
          subst h
          have hl' : (tie O w k).lookup ρ "<<>>" = none := by rw [tie_lookup O w k n]; exact hl
          obtain ⟨as1, fs1, hm1, hf1, rfl⟩ := eval_tuple hl' ha'
          obtain ⟨as2, fs2, hm2, hf2, rfl⟩ := eval_tuple hl' hb'
          obtain ⟨hlen1, hi1⟩ := mapM_ok_get hm1
          obtain ⟨hlen2, hi2⟩ := mapM_ok_get hm2
          obtain ⟨hlenx, hix⟩ := mapM_some_get hm
          have IH : ∀ i (hi : i < vs.length), _ := fun i hi =>
            leaves_same n s fuel ρ vs[i] (xss[i]'(by omega)) (hix i hi) k σ1 σ2 (as1[i]'(by omega))
              (as2[i]'(by omega)) (hi1 i hi) (hi2 i hi) hg1 hg2
          have gr : ∀ {l : List Val} (hl : l.length = vs.length), (∀ i (hi : i < vs.length), (l[i]'(by omega)).ground) →
              ∀ a ∈ l, a.ground := fun hl h a ha => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
            exact h i (by omega)
          have g1 := gr hlen1 fun i hi => (IH i hi).1
          have g2 := gr hlen2 fun i hi => (IH i hi).2.1
          rw [mapM_force_ground _ g1 hf1, mapM_force_ground _ g2 hf2]
          refine ⟨ground_canon _ (tuple_ground g1), ground_canon _ (tuple_ground g2), fun e x hx => ?_⟩
          obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
          have hiv : i < vs.length := by omega
          obtain ⟨_, hc⟩ := canon_tuple e i (by omega)
          refine (IH i hiv).2.2 ?_ x hxl
          rwa [canon_idem _ (sem_canon (show sem O w k σ1 ρ vs[i] = .ok _ from hi1 i hiv)),
            canon_idem _ (sem_canon (show sem O w k σ2 ρ vs[i] = .ok _ from hi2 i hiv))] at hc
        · cases h
      | _ => simp [Gen.leaves] at h

/-- `UNCHANGED v` an action allows. -/
theorem allows_unchanged {n s t' ρ v} (hl : (tie O w n).lookup ρ "UNCHANGED" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "UNCHANGED" [v])) :
    ∃ k, (tie O w k).unchanged (nextAt s t') ρ v = .ok true := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  exact ⟨k, map_bool hk⟩

/-- `[A]_v` an action allows: `A`, or `UNCHANGED v`. -/
theorem allows_box {n s t' ρ a v} (hl : (tie O w n).lookup ρ "[A]_" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "[A]_" [a, v])) :
    Allows (O := O) (w := w) s t' ρ a ∨ ∃ k, (tie O w k).unchanged (nextAt s t') ρ v = .ok true := by
  obtain ⟨k, hk⟩ := allows_eval ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  rcases connective_or (map_bool hk) with h1 | h2
  · exact .inl ⟨k, bind_asBool h1⟩
  · exact .inr ⟨k, h2⟩

theorem var_primed_ok {s t' : State} {x u} (h : Ctx.var (St.mk s (some t') true) x = .ok u) :
    t'.lookup x = some u := by
  unfold Ctx.var at h
  rw [ite_eq_left (show (St.mk s (some t') true).primed = true from rfl)] at h
  simp only [St.nxt] at h
  cases hx : t'.lookup x with
  | none => rw [hx] at h; cases h
  | some v => rw [hx] at h; cases h; rfl

theorem var_cur_ok {s : State} {nx x u} (h : Ctx.var (St.mk s nx false) x = .ok u) :
    s.lookup x = some u := by
  unfold Ctx.var at h
  rw [ite_eq_right (show ¬(St.mk s nx false).primed = true from Bool.false_ne_true)] at h
  simp only [St.cur] at h
  cases hx : s.lookup x with
  | none => rw [hx] at h; cases h
  | some v => rw [hx] at h; cases h; rfl

/-- A constant names no variable `UNCHANGED` keeps. -/
theorem constLevel_leaves {n k s} : ∀ fuel m ρ e xs, (tie O w k).constLevel m ρ e = true →
    (Gen.mk (tie O w n) s).leaves fuel ρ e = some xs → xs = []
  | 0, _, _, _, _, _, hl => by simp [Gen.leaves] at hl
  | _ + 1, 0, _, _, _, hc, _ => by simp [Ctx.constLevel] at hc
  | fuel + 1, m + 1, ρ, e, xs, hc, hl => by
    have hk := tie_lookup O w n k
    cases e with
    | name x =>
      simp only [Gen.leaves, hk] at hl
      simp only [Ctx.constLevel] at hc
      cases hx : (tie O w k).lookup ρ x with
      | none => simp only [hx] at hl hc; split at hl <;> simp_all [tie_w]
      | some d => cases d with
        | val v => simp [hx] at hl
        | expr d ρ' => simp only [hx] at hl hc; exact constLevel_leaves fuel m _ _ xs hc hl
        | op ps d ρ' => cases ps with
          | nil => simp only [hx] at hl hc; exact constLevel_leaves fuel m _ _ xs hc hl
          | cons => simp [hx] at hl
    | op o args =>
      simp only [Ctx.constLevel] at hc
      by_cases ho : o = "<<>>"
      · subst ho
        simp only [Gen.leaves, hk] at hl
        cases hx : (tie O w k).lookup ρ "<<>>" with
        | some d => simp [hx] at hl
        | none =>
          simp only [hx, Option.isNone_none, ite_true] at hl
          simp only [hx, Bool.and_eq_true, List.all_eq_true] at hc
          have each : ∀ (as : List Expr) ys, (∀ a ∈ as, (tie O w k).constLevel m ρ a = true) →
              as.mapM ((Gen.mk (tie O w n) s).leaves fuel ρ) = some ys → ∀ l ∈ ys, l = [] := by
            intro as
            induction as with
            | nil => intro ys _ h; simp at h; subst h; simp
            | cons a as ih =>
              intro ys hs h
              simp only [List.mapM_cons] at h
              cases ha : (Gen.mk (tie O w n) s).leaves fuel ρ a with
              | none => simp [ha] at h
              | some la =>
                cases hr : as.mapM ((Gen.mk (tie O w n) s).leaves fuel ρ) with
                | none => simp [ha, hr] at h
                | some lr =>
                  simp [ha, hr] at h; subst h
                  intro l hl
                  rcases List.mem_cons.mp hl with rfl | hl
                  · exact constLevel_leaves fuel m ρ a l (hs a (List.mem_cons_self ..)) ha
                  · exact ih lr (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hr l hl
          cases hm : args.mapM ((Gen.mk (tie O w n) s).leaves fuel ρ) with
          | none => simp [hm] at hl
          | some ys =>
            simp only [hm, Option.map_some, Option.some.injEq, Functor.map] at hl
            subst hl
            exact List.flatten_eq_nil_iff.mpr (each args ys hc.2 hm)
      · simp only [Gen.leaves, hk, tie_arg O w n k] at hl
        cases hx : (tie O w k).lookup ρ o with
        | none => simp [hx] at hl
        | some d => cases d with
          | op ps d ρ' =>
            simp only [hx, Bool.and_eq_true] at hl hc
            split at hl
            · exact constLevel_leaves fuel m _ _ xs hc.1.2 hl
            · cases hl
          | _ => simp [hx] at hl
    | _ => simp [Gen.leaves] at hl

/-- Each variable an `UNCHANGED v` that holds keeps, a state completing
`t` gives the value of the current state. -/
theorem unchanged_keeps (hA : O.Apart) {n s t' ρ v fuel xs k}
    (hl : (Gen.mk (tie O w n) (some s)).leaves fuel ρ v = some xs)
    (hgs : ∀ p ∈ s, p.2.ground) (hg' : ∀ p ∈ t', p.2.ground) (hc' : ∀ p ∈ t', Canon p.2)
    (hu : (tie O w k).unchanged (nextAt (some s) t') ρ v = .ok true) :
    ∀ x ∈ xs, ∀ u, s.lookup x = some u → t'.lookup x = some u.canon := by
  unfold Ctx.unchanged at hu
  have hp : (nextAt (some s) t').primed = false := rfl
  simp only [hp, Bool.false_eq_true, ite_false, bind, Except.bind] at hu
  split at hu
  · rename_i hc; intro x hx; rw [constLevel_leaves fuel 100 ρ v xs hc hl] at hx; cases hx
  cases ha : (tie O w k).ev (St.mk (nextAt (some s) t').cur (nextAt (some s) t').nxt true) ρ v with
  | error => rw [ha] at hu; cases hu
  | ok a =>
  cases hb : (tie O w k).ev (nextAt (some s) t') ρ v with
  | error => rw [ha, hb] at hu; cases hu
  | ok b =>
  rw [ha, hb] at hu
  have hg1 : ∀ x u, Ctx.var (.mk s (some t') true) x = .ok u → u.ground := fun x u h =>
    hg' _ (lookup_mem (var_primed_ok h))
  have hg2 : ∀ x u, Ctx.var (nextAt (some s) t') x = .ok u → u.ground := fun x u h =>
    hgs _ (lookup_mem (var_cur_ok h))
  obtain ⟨ga, gb, same⟩ := leaves_same n (some s) fuel ρ v xs hl k _ _ a b ha hb hg1 hg2
  have hab := computed_eq_eval hA (show sem O w k _ ρ v = .ok a from ha) (show sem O w k _ ρ v = .ok b from hb)
    ga gb hu
  intro x hx u hsu
  obtain ⟨u1, u2, h1, h2, hc⟩ := same hab x hx
  have h1 := var_primed_ok h1
  have h2 : s.lookup x = some u2 := var_cur_ok h2
  rw [hsu] at h2; cases h2
  rw [h1, ← hc, canon_idem _ (hc' _ (lookup_mem h1))]

/-- What `keep` gives, where each variable it may give has its current
value in a state extending `t`, that state extends too. -/
theorem keep_sub (n s t' xs) (hk : ∀ x ∈ xs, ∀ u, s.lookup x = some u → t'.lookup x = some u.canon) :
    ∀ t t1, State.Ordered w.vars t → t.Sub t' → (Gen.mk (tie O w n) (some s)).keep s t xs = some t1 →
      State.Ordered w.vars t1 ∧ t.Sub t1 ∧ t1.Sub t' := by
  induction xs with
  | nil => intro t t1 ho hs h; simp [Gen.keep, pure] at h; subst h; exact ⟨ho, .refl _, hs⟩
  | cons x xs ih =>
    intro t t1 ho hs h
    unfold Gen.keep at h
    rw [List.foldlM_cons] at h
    have ih' := ih (fun y hy => hk y (.tail _ hy))
    by_cases hx : (t.lookup x).isSome
    · simp only [hx, ite_true] at h
      exact ih' t t1 ho hs h
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      have hxn : t.lookup x = none := by
        cases hq : t.lookup x with
        | none => rfl
        | some _ => simp [hq] at hx
      cases hu : s.lookup x with
      | none => rw [hu] at h; cases h
      | some u =>
        rw [hu] at h
        simp only [Option.bind_some] at h
        split at h
        · have hu' := hk x (.head _) u hu
          have ho2 := put_ordered_tie (O := O) (w := w) n (some s) t x u.canon
          obtain ⟨a1, a2, a3⟩ := ih' _ t1 ho2 (Gen.put_sub _ hs hu') (by unfold Gen.keep; exact h)
          refine ⟨a1, State.Sub.trans (Gen.sub_put _ ?_ hxn _) a2, a3⟩
          rw [show (Gen.mk (tie O w n) (some s)).c.w = w from tie_w]; exact ho
        · cases h

theorem append2_ok {F R : M (List State)} {ts} (h : (do let f ← F; let r ← R; pure (f ++ r)) = .ok ts) :
    ∃ f r, F = .ok f ∧ R = .ok r ∧ ts = f ++ r := by
  cases hF : F with
  | error => rw [hF] at h; cases h
  | ok f =>
    cases hR : R with
    | error => rw [hF, hR] at h; cases h
    | ok r => rw [hF, hR] at h; cases h; exact ⟨f, r, rfl, rfl, rfl⟩

/-- What `keep` gives, `e` checked there, keeps a state extending it
that `e` allows. -/
theorem keeps_complete (hO : ORel Refines.rel O O) {n s t t' ρ e xs r} (ho : State.Ordered w.vars t) (ho' : State.Ordered w.vars t')
    (hs : t.Sub t') (hk : ∀ x ∈ xs, ∀ u, s.lookup x = some u → t'.lookup x = some u.canon)
    (hr : (do pure (if (← (Gen.mk (tie O w n) (some s)).cond (((Gen.mk (tie O w n) (some s)).keep s t xs).getD t) ρ e)
      == some false then [] else [((Gen.mk (tie O w n) (some s)).keep s t xs).getD t]) : M (List State)) = .ok r)
    (ha : Allows (O := O) (w := w) (some s) t' ρ e) :
    ∃ u ∈ r, u.Sub t' ∧ t.Sub u ∧ State.Ordered w.vars u := by
  cases hkp : (Gen.mk (tie O w n) (some s)).keep s t xs with
  | none =>
    rw [hkp] at hr
    exact ⟨t, guard_complete hO (ext_of_sub ho ho' hs) hr ha, hs, .refl _, ho⟩
  | some t1 =>
    rw [hkp] at hr
    obtain ⟨ho1, hs1, h1s⟩ := keep_sub n s t' xs hk t t1 ho hs hkp
    exact ⟨t1, guard_complete hO (ext_of_sub ho1 ho' h1s) hr ha, h1s, hs1, ho1⟩

theorem ordered_nil : State.Ordered w.vars [] := by
  unfold State.Ordered; simp

/-- Each variable's value, read from `u`: `u`'s variables in order, and
`u` gives each. -/
theorem mapM_lookup {u : State} {f : String → M (String × Val)}
    (hf : ∀ x y, f x = .ok y → u.lookup x = some y.2 ∧ y.1 = x) : ∀ {vars : List String} {r},
    vars.mapM f = .ok r → r = vars.filterMap (fun y => (u.lookup y).map (y, ·)) ∧ ∀ x ∈ vars, (u.lookup x).isSome
  | [], r, h => by simp [pure, Except.pure] at h; subst h; simp
  | x :: vars, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error => rw [hx] at h; cases h
    | ok y =>
      cases hl : vars.mapM f with
      | error => rw [hx, hl] at h; cases h
      | ok ys =>
        rw [hx, hl] at h; cases h
        obtain ⟨hy1, hy2⟩ := hf x y hx
        obtain ⟨ih1, ih2⟩ := mapM_lookup hf hl
        refine ⟨?_, ?_⟩
        · rw [List.filterMap_cons, hy1, ih1]
          obtain ⟨a, b⟩ := y
          simp only at hy2; subst hy2; rfl
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · rw [hy1]; rfl
          · exact ih2 z hz

/-- The values a state `fillStates` gives are the state's it fills, and each state it fills is one of them. -/
theorem fillStates_lookup {c : Ctx} {s : Option State} {ts us : List State} (h : fillStates c s false ts = .ok us) :
    (∀ m ∈ us, ∃ u ∈ ts, ∀ x v, m.lookup x = some v → u.lookup x = some v) ∧
    (∀ u ∈ ts, ∃ m ∈ us, ∀ x v, m.lookup x = some v → u.lookup x = some v) := by
  unfold fillStates at h
  obtain ⟨hlen, hi⟩ := mapM_ok_get h
  have key : ∀ i (hi' : i < us.length), ∀ x v, (us[i]'hi').lookup x = some v →
      (ts[i]'(by omega)).lookup x = some v := by
    intro i hi' x v hx
    have hr := hi i (by omega)
    unfold fillState at hr
    obtain ⟨hr1, -⟩ := mapM_lookup (u := ts[i]'(by omega)) (fun x y hf => by
      split at hf
      · cases hf; exact ⟨by assumption, rfl⟩
      · simp at hf
      · cases hf) hr
    rw [hr1, lookup_filterMap] at hx
    split at hx
    · exact hx
    · cases hx
  refine ⟨fun m hm => ?_, fun u hu => ?_⟩
  · obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hm
    exact ⟨_, List.getElem_mem _, key i hi'⟩
  · obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hu
    exact ⟨us[i]'(by omega), List.getElem_mem _, key i (by omega)⟩

/-- Where a state an action allows extends `t`, enumeration from `t`
lists one it extends. -/
theorem states_complete (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) (n : Nat) (s : Option State)
    (hgs : ∀ s0, s = some s0 → ∀ p ∈ s0, p.2.ground) : ∀ fuel t ρ e ts, State.Ordered w.vars t →
    (Gen.mk (tie O w n) s).states fuel t ρ e = .ok ts →
    ∀ t', State.Ordered w.vars t' → (∀ p ∈ t', p.2.ground) → (∀ p ∈ t', Canon p.2) → State.Sub t t' →
    Allows (O := O) (w := w) s t' ρ e →
    ∃ u ∈ ts, State.Sub u t' ∧ State.Sub t u ∧ State.Ordered w.vars u
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | fuel + 1, t, ρ, e, ts, ho, h, t', ho', hg', hc', hs, ha => by
    have hext := ext_of_sub (s := s) ho ho' hs
    have guard : (do pure (if (← (Gen.mk (tie O w n) s).cond t ρ e) == some false then [] else [t]) :
        M (List State)) = .ok ts → ∃ u ∈ ts, State.Sub u t' ∧ State.Sub t u ∧ State.Ordered w.vars u :=
      fun hts => ⟨t, guard_complete hO hext hts ha, hs, State.Sub.refl t, ho⟩
    unfold Gen.states at h
    split at h
    next f args =>
      split at h
      next ps body ρ' hl =>
        split at h
        next hlen =>
          obtain ⟨k, hk⟩ := allows_eval ha
          unfold Ctx.eval Ctx.op at hk
          dsimp only at hl hk
          rw [tie_lookup O w k n, hl] at hk
          simp only [show (ps.length != args.length) = false by simpa using hlen] at hk
          rw [tie_arg O w k n] at hk
          exact states_complete hO hA hcd n s hgs fuel t _ body ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
        next => exact guard h
      next => exact guard h
      next hl =>
        dsimp only at hl
        split at h
        next a b =>
          dsimp only at h
          obtain ⟨haa, hab⟩ := allows_and hl ha
          cases ha1 : (Gen.mk (tie O w n) s).states fuel t ρ a with
          | error => rw [ha1] at h; cases h
          | ok la =>
            rw [ha1] at h
            obtain ⟨u1, hu1, hs1, ht1, ho1⟩ := states_complete hO hA hcd n s hgs fuel t ρ a la ho ha1 t' ho' hg' hc' hs haa
            obtain ⟨lb, hlb, hsub⟩ := flatMapM_ok h u1 hu1
            obtain ⟨u2, hu2, hs2, ht2, ho2⟩ := states_complete hO hA hcd n s hgs fuel u1 ρ b lb ho1 hlb t' ho' hg' hc' hs1 hab
            exact ⟨u2, hsub u2 hu2, hs2, ht1.trans ht2, ho2⟩
        next a b =>
          dsimp only at h
          cases ha1 : (Gen.mk (tie O w n) s).states fuel t ρ a with
          | error => rw [ha1] at h; cases h
          | ok la =>
            cases hb1 : (Gen.mk (tie O w n) s).states fuel t ρ b with
            | error => rw [ha1, hb1] at h; cases h
            | ok lb =>
              rw [ha1, hb1] at h; cases h
              rcases allows_or hl ha with haa | hab
              · obtain ⟨u, hu, h'⟩ := states_complete hO hA hcd n s hgs fuel t ρ a la ho ha1 t' ho' hg' hc' hs haa
                exact ⟨u, List.mem_append_left _ hu, h'⟩
              · obtain ⟨u, hu, h'⟩ := states_complete hO hA hcd n s hgs fuel t ρ b lb ho hb1 t' ho' hg' hc' hs hab
                exact ⟨u, List.mem_append_right _ hu, h'⟩
        next a v =>
          dsimp only at h
          obtain ⟨f, r, hf, hr, rfl⟩ := append2_ok h
          rcases allows_box hl ha with haa | ⟨k, hu⟩
          · obtain ⟨u, hu, h'⟩ := states_complete hO hA hcd n s hgs fuel t ρ a f ho hf t' ho' hg' hc' hs haa
            exact ⟨u, List.mem_append_left _ hu, h'⟩
          · cases s with
            | none => exact ⟨t, List.mem_append_right _ (guard_complete hO hext hr ha), hs, .refl _, ho⟩
            | some s0 =>
            cases hlv : (Gen.mk (tie O w n) (some s0)).leaves fuel ρ v with
            | none =>
              rw [hlv] at hr
              exact ⟨t, List.mem_append_right _ (guard_complete hO hext hr ha), hs, .refl _, ho⟩
            | some xs =>
              rw [hlv] at hr
              obtain ⟨u, hu', h'⟩ := keeps_complete hO ho ho' hs
                (unchanged_keeps hA hlv (hgs s0 rfl) hg' hc' hu) hr ha
              exact ⟨u, List.mem_append_right _ hu', h'⟩
        next a v => exact states_complete hO hA hcd n s hgs fuel t ρ a ts ho h t' ho' hg' hc' hs (allows_angle hl ha)
        next p a b =>
          dsimp only at h
          obtain ⟨k, bp, hp, hab⟩ := allows_if hl ha
          cases hc : (Gen.mk (tie O w n) s).cond t ρ p with
          | error => rw [hc] at h; cases h
          | ok c =>
            rw [hc] at h
            have agree : ∀ b, c = some b → b = bp := fun b e => by
              subst e
              unfold Gen.cond at hc
              split at hc
              · rename_i b' hb; cases hc
                have := ok_ext hO hext (bind_asBool hb) hp
                cases this; rfl
              all_goals cases hc
            cases c with
            | none =>
              cases ha1 : (Gen.mk (tie O w n) s).states fuel t ρ a with
              | error => rw [ha1] at h; cases h
              | ok la =>
                cases hb1 : (Gen.mk (tie O w n) s).states fuel t ρ b with
                | error => rw [ha1, hb1] at h; cases h
                | ok lb =>
                  rw [ha1, hb1] at h; cases h
                  cases bp
                  · obtain ⟨u, hu, h'⟩ := states_complete hO hA hcd n s hgs fuel t ρ b lb ho hb1 t' ho' hg' hc' hs hab
                    exact ⟨u, List.mem_append_right _ hu, h'⟩
                  · obtain ⟨u, hu, h'⟩ := states_complete hO hA hcd n s hgs fuel t ρ a la ho ha1 t' ho' hg' hc' hs hab
                    exact ⟨u, List.mem_append_left _ hu, h'⟩
            | some c =>
              have := agree c rfl
              subst this
              cases c
              · exact states_complete hO hA hcd n s hgs fuel t ρ b ts ho h t' ho' hg' hc' hs hab
              · exact states_complete hO hA hcd n s hgs fuel t ρ a ts ho h t' ho' hg' hc' hs hab
        next l r =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie O w n) s).eval t ρ r with
              | error => rw [he] at h; cases h
              | ok rv =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                split at h
                next hgr =>
                  cases h
                  obtain ⟨k, hk⟩ := allows_eval ha
                  unfold Ctx.eval at hk
                  dsimp only at hk
                  rw [op_eq_same _ (by rw [tie_lookup O w k n]; exact hl)] at hk
                  split at hk
                  next hsame =>
                    rw [← Expr.eq_of_same l hsame] at he
                    obtain ⟨u, hu, _⟩ := target_sem n s t fuel ρ l x hx n rv he
                    rw [hxn] at hu; cases hu
                  next =>
                    unfold eqOp at hk
                    have e : bothOpen (operand "=" ((tie O w k).ev (nextAt s t') ρ l))
                        (operand "=" ((tie O w k).ev (nextAt s t') ρ r))
                        (fun x y => do (tie O w k).strict "=" (← [x, y].mapM (tie O w k).force)) =
                        (do (tie O w k).strict "=" (← [← operand "=" ((tie O w k).ev (nextAt s t') ρ l),
                          ← operand "=" ((tie O w k).ev (nextAt s t') ρ r)].mapM (tie O w k).force)) := by
                      rcases bothOpen_eq (operand "=" ((tie O w k).ev (nextAt s t') ρ l))
                        (operand "=" ((tie O w k).ev (nextAt s t') ρ r))
                        (fun x y => do (tie O w k).strict "=" (← [x, y].mapM (tie O w k).force)) with e | ⟨_, e⟩
                      · exact e
                      · rw [e] at hk; simp [predicate, boolean] at hk
                    rw [e] at hk
                    cases hla : (tie O w k).ev (nextAt s t') ρ l with
                    | error e => cases e <;> simp [hla, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                    | ok a =>
                      cases hrb : (tie O w k).ev (nextAt s t') ρ r with
                      | error e => cases e <;> simp [hla, hrb, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                      | ok b =>
                        have hb : b = rv := (ok_ext hO hext he hrb).symm
                        subst hb
                        obtain ⟨u, hu, hau⟩ := target_sem n s t' fuel ρ l x hx k a hla
                        have hmem := lookup_mem hu
                        have hau := hau (hc' _ hmem)
                        subst hau
                        simp [hla, hrb, bind, Except.bind, force_ground _ hgr, force_ground _ (hg' _ hmem),
                          strict_eq, pure, Except.pure, predicate] at hk
                        have heq := computed_eq_eval hA hla hrb (hg' _ hmem) hgr (map_bool (boolean_ok hk))
                        subst heq
                        refine ⟨_, .head _, Gen.put_sub _ hs hu, Gen.sub_put _ ?_ hxn _, ?_⟩
                        · rw [show (Gen.mk (tie O w n) s).c.w = w from tie_w]; exact ho
                        · exact put_ordered_tie _ _ _ _ _
                next => cases h
          next => exact guard h
        next l S =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie O w n) s).eval t ρ S with
              | error => rw [he] at h; cases h
              | ok SV =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                cases SV with
                | set vs =>
                  dsimp only at h
                  split at h
                  next hgr =>
                    cases h
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgr
                    have gvs := (ground_set vs).1 hgr.1
                    have cvs : Canon (.set vs) := sem_canon (show sem O w n _ ρ S = .ok _ from he)
                    obtain ⟨k, hk⟩ := allows_eval ha
                    unfold Ctx.eval at hk
                    dsimp only at hk
                    rw [op_strict _ (by rw [tie_lookup O w k n]; exact hl) (by simp [special])] at hk
                    unfold Ctx.op.strictOp at hk
                    simp only [Ctx.strictOps, List.contains, List.elem] at hk
                    cases hla : (tie O w k).ev (nextAt s t') ρ l with
                    | error e => cases e <;> simp [hla, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                    | ok a =>
                      cases hrb : (tie O w k).ev (nextAt s t') ρ S with
                      | error e => cases e <;> simp [hla, hrb, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                      | ok b =>
                        have hb : b = .set vs := (ok_ext hO hext he hrb).symm
                        subst hb
                        obtain ⟨u, hu, hau⟩ := target_sem n s t' fuel ρ l x hx k a hla
                        have hmem := lookup_mem hu
                        have hau := hau (hc' _ hmem)
                        subst hau
                        have hfs : (tie O w k).force (.set vs) = pure (.set vs) := by unfold Ctx.force; rfl
                        simp [hla, hrb, bind, Except.bind, force_ground _ (hg' _ hmem), hfs,
                          strict_sub, pure, Except.pure, predicate] at hk
                        obtain ⟨la, rfl, hall⟩ := subseteq_true _ (hg' _ hmem) (map_bool (boolean_ok hk))
                        have hcla := hc' _ hmem
                        have gla := (ground_set la).1 (hg' _ hmem)
                        cases hcla with
                        | set cla pla =>
                        cases cvs with
                        | set cv pv =>
                        -- each element of the subset is one of `vs`
                        have hin : ∀ y ∈ la, y ∈ vs := fun y hy => by
                          have hc := (eqSound_tie O w hA k).mem y vs true
                            (ground_of_canon y (cla y hy) (gla y hy))
                            (fun z hz => ground_of_canon z (cv z hz) (gvs z hz)) (hall y hy)
                          obtain ⟨z, hz, hfz⟩ := List.any_eq_true.1 hc.symm
                          rw [canon_eq (cla y hy) (cv z hz) (gla y hy) (gvs z hz) hfz]; exact hz
                        classical
                        let m := vs.filter fun z => decide (z ∈ la)
                        have hm : m = la := by
                          refine sorted_eq (fun z hz => gvs z (List.mem_filter.1 hz).1) (pv.filter _) pla
                            fun z => ⟨fun hz => by simpa using (List.mem_filter.1 hz).2,
                              fun hz => List.mem_filter.2 ⟨hin z hz, by simpa using hz⟩⟩
                        have hcm : (Val.set m).canon = .set la := by
                          rw [canon_idem _ (.set (fun z hz => cv z (List.mem_filter.1 hz).1) (pv.filter _))]
                          exact congrArg Val.set hm
                        refine ⟨_, List.mem_map.2 ⟨m, filter_mem_sublists _ vs, by rw [hcm]⟩,
                          Gen.put_sub _ hs hu, Gen.sub_put _ ?_ hxn _, put_ordered_tie _ _ _ _ _⟩
                        rw [show (Gen.mk (tie O w n) s).c.w = w from tie_w]; exact ho
                  next => cases h
                | _ => cases h
          next => exact guard h
        next l S =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie O w n) s).eval t ρ S with
              | error => rw [he] at h; cases h
              | ok SV =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                cases hset : asSet SV with
                | error => rw [hset] at h; cases h
                | ok vs =>
                  rw [hset] at h
                  simp only at h
                  have hSV := asSet_ok hset
                  subst hSV
                  split at h
                  next hgr =>
                    cases h
                    obtain ⟨k, hk⟩ := allows_eval ha
                    unfold Ctx.eval Ctx.op Ctx.op.strictOp at hk
                    dsimp only at hk
                    rw [tie_lookup O w k n, hl] at hk
                    simp only [Ctx.strictOps, List.contains, List.elem] at hk
                    cases hla : (tie O w k).ev (nextAt s t') ρ l with
                    | error e => cases e <;> simp [hla, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                    | ok a =>
                      cases hrb : (tie O w k).ev (nextAt s t') ρ S with
                      | error e => cases e <;> simp [hla, hrb, bind, Except.bind, operand, openBool, predicate, boolean] at hk
                      | ok b =>
                        have hb : b = .set vs := (ok_ext hO hext he hrb).symm
                        subst hb
                        obtain ⟨u, hu, hau⟩ := target_sem n s t' fuel ρ l x hx k a hla
                        have hmem := lookup_mem hu
                        have hau := hau (hc' _ hmem)
                        subst hau
                        have hvs : ∀ y ∈ vs, y.ground := fun y hy => List.all_eq_true.1 hgr y hy
                        have hfs : (tie O w k).force (.set vs) = pure (.set vs) := by unfold Ctx.force; rfl
                        simp [hla, hrb, bind, Except.bind, force_ground _ (hg' _ hmem), hfs,
                          strict_in, pure, Except.pure, predicate] at hk
                        have hc := (eqSound_tie O w hA k).mem a vs true
                          (ground_of_canon a (hc' _ hmem) (hg' _ hmem))
                          (fun y hy => ground_of_canon y (by
                            have := sem_canon hrb
                            cases this; rename_i h1 _; exact h1 y hy) (hvs y hy))
                          (map_bool (boolean_ok hk))
                        obtain ⟨y, hy, hfy⟩ := List.any_eq_true.1 hc.symm
                        have hcy : Canon y := by
                          have := sem_canon hrb
                          cases this; rename_i h1 _; exact h1 y hy
                        have hay := canon_eq (hc' _ hmem) hcy (hg' _ hmem) (hvs y hy) hfy
                        subst hay
                        refine ⟨_, List.mem_map_of_mem hy, Gen.put_sub _ hs hu, Gen.sub_put _ ?_ hxn _,
                          put_ordered_tie _ _ _ _ _⟩
                        rw [show (Gen.mk (tie O w n) s).c.w = w from tie_w]; exact ho
                  next => cases h
          next => exact guard h
        all_goals first | exact guard h | skip
        · rename_i v
          dsimp only at h
          obtain ⟨k, hu⟩ := allows_unchanged hl ha
          cases s with
          | none => exact guard h
          | some s0 =>
          cases hlv : (Gen.mk (tie O w n) (some s0)).leaves fuel ρ v with
          | none => rw [hlv] at h; exact guard h
          | some xs =>
            rw [hlv] at h
            exact keeps_complete hO ho ho' hs (unchanged_keeps hA hlv (hgs s0 rfl) hg' hc' hu) h ha
        · rename_i a b
          dsimp only at h
          obtain ⟨s0, rfl, m, hom, hwm, hgm, hcm, hAm, hBm⟩ := allows_cdot hcd hl ha
          unfold Gen.cdotStates at h
          dsimp only at h
          cases hla : (Gen.mk (tie O w n) (some s0)).states fuel [] ρ a with
          | error => simp only [hla, bind, Except.bind] at h; cases h
          | ok la =>
            cases hms : fillStates (tie O w n) (some s0) false la with
            | error => simp only [hla, hms, bind, Except.bind] at h; cases h
            | ok ms =>
              simp only [hla, hms, bind, Except.bind] at h
              obtain ⟨u1, hu1, hsu1, -, hou1⟩ := states_complete hO hA hcd n (some s0) hgs fuel [] ρ a la ordered_nil hla
                m hom hgm hcm (fun _ _ h => by cases h) hAm
              obtain ⟨hlen, hi⟩ := mapM_ok_get hms
              obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hu1
              have hr := hi i hi'
              unfold fillState at hr
              rw [tie_w] at hr
              obtain ⟨hr1, hr2⟩ := mapM_lookup (u := la[i]) (fun x y hf => by
                split at hf
                · cases hf; exact ⟨by assumption, rfl⟩
                · simp at hf
                · cases hf) hr
              have hus : ms[i]'(by omega) = la[i] := by rw [hr1]; exact hou1.symm
              have hmi : la[i] = m := State.Ordered.eq hou1 hom hsu1 hr2
              have hmem : m ∈ ms := by rw [← hmi, ← hus]; exact List.getElem_mem _
              obtain ⟨lb, hlb, hsub⟩ := flatMapM_ok h m hmem
              obtain ⟨u, hu, h1, h2, h3⟩ := states_complete hO hA hcd n (some m) (fun _ e => by cases e; exact hgm) fuel t ρ b lb
                ho hlb t' ho' hg' hc' hs hBm
              exact ⟨u, hsub u hu, h1, h2, h3⟩
    next x S body =>
      cases he : (Gen.mk (tie O w n) s).eval t ρ S with
      | error => simp [he, bind, Except.bind] at h
      | ok SV =>
        cases hset : asSet SV with
        | error => simp [he, hset, bind, Except.bind] at h
        | ok vs =>
          simp only [he, hset, bind, Except.bind] at h
          have hSV := asSet_ok hset
          subst hSV
          obtain ⟨v, hv, hav⟩ := allows_ex hO hext he ha
          obtain ⟨r', hr', hsub⟩ := flatMapM_ok h v hv
          obtain ⟨u, hu, h1, h2, h3⟩ :=
            states_complete hO hA hcd n s hgs fuel t _ body r' ho hr' t' ho' hg' hc' hs hav
          exact ⟨u, hsub u hu, h1, h2, h3⟩
    next arms other =>
      obtain ⟨k, gs, hgsem, hcase⟩ := allows_case ha
      cases hg : arms.mapM (fun (p, _) => (Gen.mk (tie O w n) s).cond t ρ p) with
      | error => rw [hg] at h; cases h
      | ok gens =>
        rw [hg] at h
        obtain ⟨hin, htrue⟩ := case_agree hO hext hg hgsem
        obtain ⟨f, r, hf, hr, rfl⟩ := append_ok h
        rcases hcase with ⟨a, ha', haa⟩ | ⟨hnil, o, rfl, hao⟩
        · obtain ⟨r', hr', hsub⟩ := flatMapM_ok hf a (hin a ha')
          obtain ⟨u, hu, h1, h2, h3⟩ := states_complete hO hA hcd n s hgs fuel t ρ a r' ho hr' t' ho' hg' hc' hs haa
          exact ⟨u, List.mem_append_left _ (hsub u hu), h1, h2, h3⟩
        · have hnt : gens.contains (some true) = false := by
            cases hc : gens.contains (some true)
            · rfl
            · exact absurd hnil (htrue hc)
          simp only [hnt, Bool.false_eq_true, ite_false] at hr
          obtain ⟨u, hu, h1, h2, h3⟩ := states_complete hO hA hcd n s hgs fuel t ρ o r ho hr t' ho' hg' hc' hs hao
          exact ⟨u, List.mem_append_right _ hu, h1, h2, h3⟩
    next x ps d body =>
      obtain ⟨k, hk⟩ := allows_eval ha
      exact states_complete hO hA hcd n s hgs fuel t _ body ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
    next x =>
      split at h
      all_goals first | exact guard h | skip
      all_goals
        rename_i d ρ' hl
        obtain ⟨k, hk⟩ := allows_eval ha
        unfold Ctx.eval at hk
        dsimp only at hl hk
        rw [tie_lookup O w k n, hl] at hk
        exact states_complete hO hA hcd n s hgs fuel t _ d ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
    all_goals exact guard h

/-- Every next state an action allows from `s`, each variable given a
value with nothing kept unevaluated, in order, is one enumeration gives. -/
theorem genStates_complete (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) (n : Nat) (s : Option State)
    (hgs : ∀ s0, s = some s0 → ∀ p ∈ s0, p.2.ground) {ρ e us}
    (h : genStates (tie O w n) s ρ e = .ok us) (t' : State) (ho' : State.Ordered w.vars t')
    (hg' : ∀ p ∈ t', p.2.ground) (hc' : ∀ p ∈ t', Canon p.2)
    (ha : Allows (O := O) (w := w) s t' ρ e) : t' ∈ us := by
  unfold genStates at h
  cases hts : (Gen.mk (tie O w n) s).states 1000 [] ρ e with
  | error => rw [hts] at h; cases h
  | ok ts =>
    rw [hts] at h
    obtain ⟨u, hu, hut, _, hou⟩ :=
      states_complete hO hA hcd n s hgs 1000 [] ρ e ts ordered_nil hts t' ho' hg' hc' (fun _ _ h => by cases h) ha
    obtain ⟨hlen, hi⟩ := mapM_ok_get h
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hu
    have hr := hi i hi'
    unfold fillState at hr
    rw [tie_w] at hr
    obtain ⟨hr1, hr2⟩ := mapM_lookup (u := ts[i]) (fun x y hf => by
      split at hf
      · cases hf; exact ⟨by assumption, rfl⟩
      · simp at hf
      · cases hf) hr
    have hus : us[i]'(by omega) = ts[i] := by rw [hr1]; exact hou.symm
    have := State.Ordered.eq hou ho' hut hr2
    rw [← this, ← hus]
    exact List.getElem_mem _

/-- Every state the action `a` allows from `s`, each variable given a
value with nothing kept unevaluated, in order, is a candidate. -/
theorem Model.candidates_complete (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n}
    (hc : md.c = tie O w n) (hu : md.univ = none) {s : State} (hgs : ∀ p ∈ s, p.2.ground) {a cs}
    (h : md.candidates (some s) a = .ok cs) (t' : State) (ho' : State.Ordered w.vars t')
    (hg' : ∀ p ∈ t', p.2.ground) (hc' : ∀ p ∈ t', Canon p.2)
    (ha : Allows (O := O) (w := w) s t' a.2 a.1) : t' ∈ cs := by
  unfold Model.candidates at h
  rw [hu] at h
  simp only [bind, Except.bind] at h
  cases hg : genStates md.c (some s) a.2 a.1 with
  | error e => rw [hg] at h; cases e <;> cases h
  | ok gs =>
    rw [hg] at h
    rw [hc] at hg
    have hin := genStates_complete hO hA hcd n (some s) (fun _ e => by cases e; exact hgs) hg t' ho' hg' hc' ha
    by_cases hp : (!gs.all (State.plain md.c.w.vars)) = true
    · simp [hp, unknown] at h
    · simp [hp, pure, Except.pure] at h
      subst h
      exact hin

/-- Every state a step of the specification may go to from `s`, each
variable given a value with nothing kept unevaluated, in order, is one
`Model.steps` gives, wherever it answers: enumerated, without a universe. -/
theorem Model.steps_complete (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n} (hc : md.c = tie O w n) (hu : md.univ = none)
    {s : State} (hgs : ∀ p ∈ s, p.2.ground) {ts} (h : md.steps s = .ok ts) (t' : State)
    (ho' : State.Ordered w.vars t') (hg' : ∀ p ∈ t', p.2.ground)
    (hc' : ∀ p ∈ t', Canon p.2) (hst : md.step s t' = .ok true) : t' ∈ ts := by
  unfold Model.steps at h
  simp only [bind, Except.bind] at h
  cases hcs : md.candidates (some s) md.stepAtom with
  | error => rw [hcs] at h; cases h
  | ok cs =>
    rw [hcs] at h
    have ha : Allows (O := O) (w := w) s t' md.stepAtom.2 md.stepAtom.1 := by
      unfold Model.stepAtom
      cases hb : md.box with
      | nil => exact ⟨1, by simp [sem, tie, Ctx.eval, Val.canon, Functor.map, Except.map, pure, Except.pure]⟩
      | cons a rest =>
        have hall := allM_ok hst
        simp only [ite_true] at hall
        rw [hb] at hall
        have := hall a (.head _)
        exact ⟨n, by unfold holds at this; rw [hc] at this; exact bind_asBool this⟩
    exact (filterM_ok h t').2 ⟨Model.candidates_complete hO hA hcd hc hu hgs hcs t' ho' hg' hc' ha, hst⟩

/-- Every state the initial predicate allows, each variable given a value
with nothing kept unevaluated, in order, is one `Model.initStates` gives,
wherever it answers: enumerated, without a universe. -/
theorem Model.initStates_complete (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n} (hc : md.c = tie O w n)
    (hu : md.univ = none) {ts} (h : md.initStates = .ok ts) (t' : State)
    (ho' : State.Ordered w.vars t') (hg' : ∀ p ∈ t', p.2.ground)
    (hc' : ∀ p ∈ t', Canon p.2) (hi : md.init.allM (·.holdsInit md.c t') = .ok true) : t' ∈ ts := by
  unfold Model.initStates at h
  simp only [bind, Except.bind] at h
  have ha : Allows (O := O) (w := w) none t' md.initAtom.2 md.initAtom.1 := by
    unfold Model.initAtom
    split
    next a hf =>
      have hmem := List.mem_of_find?_eq_some hf
      have hall := allM_ok hi
      simp only [ite_true] at hall
      refine ⟨n, ?_⟩
      have := hall _ hmem
      simp only [Ltl.holdsInit] at this
      rw [hc] at this
      cases hx : (tie O w n).ev (.mk [] (some t') true) a.2 a.1 >>= asBool with
      | error => rw [hx] at this; cases this
      | ok b =>
        rw [hx] at this
        simp [bind, Except.bind, pure, Except.pure] at this
        subst this
        exact bind_asBool hx
    next => exact ⟨1, by simp [sem, tie, Ctx.eval, Val.canon, Functor.map, Except.map, pure, Except.pure]⟩
  cases hcs : md.candidates none md.initAtom with
  | error => rw [hcs] at h; cases h
  | ok cs =>
    rw [hcs] at h
    unfold Model.candidates at hcs
    rw [hu] at hcs
    simp only [bind, Except.bind] at hcs
    cases hg : genStates md.c none md.initAtom.2 md.initAtom.1 with
    | error e => rw [hg] at hcs; cases e <;> cases hcs
    | ok gs =>
      rw [hg] at hcs
      rw [hc] at hg
      have hin := genStates_complete hO hA hcd n none (fun _ e => by cases e) hg t' ho' hg' hc' ha
      by_cases hp : (!gs.all (State.plain md.c.w.vars)) = true
      · simp [hp, unknown] at hcs
      · simp [hp, pure, Except.pure] at hcs
        subst hcs
        exact (filterM_ok h t').2 ⟨hin, hi⟩


/-! ## Each state enumeration gives is in order -/

theorem Gen.put_canon (g : Gen) {t : State} (ht : ∀ p ∈ t, Canon p.2) {x v} (hv : Canon v) :
    ∀ p ∈ g.put t x v, Canon p.2 := by
  intro p hp
  rw [g.put_eq, List.mem_filterMap] at hp
  obtain ⟨y, _, hy⟩ := hp
  split at hy
  · cases hy; exact hv
  · cases hl : t.lookup y with
    | none => rw [hl] at hy; cases hy
    | some u => rw [hl] at hy; cases hy; exact ht _ (lookup_mem hl)

/-- A condition keeps `t` or nothing. -/
theorem guard_sub {g : Gen} {t ρ e ts}
    (h : (do pure (if (← g.cond t ρ e) == some false then [] else [t]) : M (List State)) = .ok ts) :
    ∀ u ∈ ts, u = t := by
  cases hc : g.cond t ρ e with
  | error => rw [hc] at h; cases h
  | ok b =>
    rw [hc] at h; cases h
    intro u hu
    split at hu
    · cases hu
    · exact List.mem_singleton.1 hu

theorem keep_canon (n s0 xs) : ∀ t t1, (∀ p ∈ t, Canon p.2) →
    (Gen.mk (tie O w n) (some s0)).keep s0 t xs = some t1 → ∀ p ∈ t1, Canon p.2 := by
  induction xs with
  | nil => intro t t1 ht h; simp [Gen.keep, pure] at h; subst h; exact ht
  | cons x xs ih =>
    intro t t1 ht h
    unfold Gen.keep at h
    rw [List.foldlM_cons] at h
    by_cases hx : (t.lookup x).isSome
    · simp only [hx, ite_true] at h
      exact ih t t1 ht h
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      cases hu : s0.lookup x with
      | none => rw [hu] at h; cases h
      | some u =>
        rw [hu] at h
        simp only [Option.bind_some] at h
        split at h
        · exact ih _ t1 (Gen.put_canon _ ht (canon_canon u)) (by unfold Gen.keep; exact h)
        · cases h

/-- Each state enumeration gives from one in order is in order: each value
it gives is one `sem` computes, or in order (`Val.canon`). -/
theorem states_canon (n s) : ∀ fuel t ρ e ts, (∀ p ∈ t, Canon p.2) →
    (Gen.mk (tie O w n) s).states fuel t ρ e = .ok ts → ∀ u ∈ ts, ∀ p ∈ u, Canon p.2
  | 0, _, _, _, _, _, h => by cases h
  | fuel + 1, t, ρ, e, ts, ht, h => by
    have guard : ∀ {e'} {ts'},
        (do pure (if (← (Gen.mk (tie O w n) s).cond t ρ e') == some false then [] else [t]) :
          M (List State)) = .ok ts' → ∀ u ∈ ts', ∀ p ∈ u, Canon p.2 :=
      fun h u hu => (guard_sub h u hu) ▸ ht
    have go := fun {t ρ e ts} ht h => states_canon n s fuel t ρ e ts ht h
    -- what `UNCHANGED` keeps, checked
    have keeps : ∀ {e' t1 ts'}, (∀ p ∈ t1, Canon p.2) →
        (do pure (if (← (Gen.mk (tie O w n) s).cond t1 ρ e') == some false then [] else [t1]) :
          M (List State)) = .ok ts' → ∀ u ∈ ts', ∀ p ∈ u, Canon p.2 :=
      fun h1 h u hu => (guard_sub h u hu) ▸ h1
    have unch : ∀ {v r}, (match s, (Gen.mk (tie O w n) s).leaves fuel ρ v with
        | some s0, some xs => (do pure (if (← (Gen.mk (tie O w n) s).cond
            (((Gen.mk (tie O w n) s).keep s0 t xs).getD t) ρ e) == some false then []
            else [((Gen.mk (tie O w n) s).keep s0 t xs).getD t]) : M (List State))
        | _, _ => (do pure (if (← (Gen.mk (tie O w n) s).cond t ρ e) == some false then [] else [t]) :
            M (List State))) = .ok r → ∀ u ∈ r, ∀ p ∈ u, Canon p.2 := by
      intro v r hr
      cases s with
      | none => exact guard hr
      | some s0 =>
        cases hlv : (Gen.mk (tie O w n) (some s0)).leaves fuel ρ v with
        | none => rw [hlv] at hr; exact guard hr
        | some xs =>
          rw [hlv] at hr
          refine keeps ?_ hr
          cases hk : (Gen.mk (tie O w n) (some s0)).keep s0 t xs with
          | none => exact ht
          | some t1 => exact keep_canon n s0 xs t t1 ht hk
    unfold Gen.states at h
    split at h
    next f args =>
      split at h
      next ps body ρ' hl =>
        split at h
        next => exact go ht h
        next => exact guard h
      next => exact guard h
      next hl =>
        split at h
        next a b =>
          dsimp only at h
          cases ha1 : (Gen.mk (tie O w n) s).states fuel t ρ a with
          | error => rw [ha1] at h; cases h
          | ok la =>
            rw [ha1] at h
            intro u hu
            obtain ⟨u1, hu1, lb, hlb, hu'⟩ := flatMapM_mem h u hu
            exact go (go ht ha1 u1 hu1) hlb u hu'
        next a b =>
          dsimp only at h
          obtain ⟨f, r, hf, hr, rfl⟩ := append2_ok h
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact go ht hf u hu
          · exact go ht hr u hu
        next a v =>
          dsimp only at h
          obtain ⟨f, r, hf, hr, rfl⟩ := append2_ok h
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact go ht hf u hu
          · exact unch hr u hu
        next a v => exact go ht h
        next p a b =>
          dsimp only at h
          cases hc : (Gen.mk (tie O w n) s).cond t ρ p with
          | error => rw [hc] at h; cases h
          | ok c =>
            rw [hc] at h
            simp only [bind, Except.bind] at h
            split at h
            · exact go ht h
            · exact go ht h
            · obtain ⟨f, r, hf, hr, rfl⟩ := append2_ok h
              intro u hu
              rcases List.mem_append.1 hu with hu | hu
              · exact go ht hf u hu
              · exact go ht hr u hu
        next l r =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next =>
              cases he : (Gen.mk (tie O w n) s).eval t ρ r with
              | error => rw [he] at h; cases h
              | ok rv =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                split at h
                next =>
                  cases h
                  intro u hu
                  rw [List.mem_singleton.1 hu]
                  exact Gen.put_canon _ ht (sem_canon (show sem O w n _ ρ r = .ok rv from he))
                next => cases h
          next => exact guard h
        next l S =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next =>
              cases he : (Gen.mk (tie O w n) s).eval t ρ S with
              | error => rw [he] at h; cases h
              | ok SV =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                cases SV with
                | set vs =>
                  dsimp only at h
                  split at h
                  next =>
                    cases h
                    intro u hu
                    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hu
                    exact Gen.put_canon _ ht (canon_canon _)
                  next => cases h
                | _ => cases h
          next => exact guard h
        next l S =>
          dsimp only at h
          split at h
          next x hx =>
            split at h
            next => exact guard h
            next =>
              cases he : (Gen.mk (tie O w n) s).eval t ρ S with
              | error => rw [he] at h; cases h
              | ok SV =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                cases hset : asSet SV with
                | error => rw [hset] at h; cases h
                | ok vs =>
                  rw [hset] at h
                  simp only at h
                  have hSV := asSet_ok hset
                  subst hSV
                  have hc : Canon (.set vs) := sem_canon (show sem O w n _ ρ S = .ok _ from he)
                  split at h
                  next =>
                    cases h
                    intro u hu
                    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
                    cases hc with
                    | set hc _ => exact Gen.put_canon _ ht (hc v hv)
                  next => cases h
          next => exact guard h
        all_goals first | exact guard h | skip
        · dsimp only at h
          exact unch h
        · rename_i a b
          dsimp only at h
          cases s with
          | none => exact guard h
          | some s0 =>
            unfold Gen.cdotStates at h
            dsimp only at h
            cases hla : (Gen.mk (tie O w n) (some s0)).states fuel [] ρ a with
            | error => simp only [hla, bind, Except.bind] at h; cases h
            | ok la =>
              cases hms : fillStates (tie O w n) (some s0) false la with
              | error => simp only [hla, hms, bind, Except.bind] at h; cases h
              | ok ms =>
                simp only [hla, hms, bind, Except.bind] at h
                intro u hu
                obtain ⟨m, _, lb, hlb, hu'⟩ := flatMapM_mem h u hu
                exact states_canon n (some m) fuel t ρ b lb ht hlb u hu'
    next x S body =>
      cases he : (Gen.mk (tie O w n) s).eval t ρ S with
      | error => simp [he, bind, Except.bind] at h
      | ok SV =>
        cases hset : asSet SV with
        | error => simp [he, hset, bind, Except.bind] at h
        | ok vs =>
          simp only [he, hset, bind, Except.bind] at h
          intro u hu
          obtain ⟨v, _, r', hr', hu'⟩ := flatMapM_mem h u hu
          exact go ht hr' u hu'
    next arms other =>
      cases hg : arms.mapM (fun (p, _) => (Gen.mk (tie O w n) s).cond t ρ p) with
      | error => rw [hg] at h; cases h
      | ok gens =>
        rw [hg] at h
        obtain ⟨f, r, hf, hr, rfl⟩ := append_ok h
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, _, r', hr', hu'⟩ := flatMapM_mem hf u hu
          exact go ht hr' u hu'
        · split at hr
          · cases hr; cases hu
          · split at hr
            · exact go ht hr u hu
            · exact guard hr u hu
    all_goals first | exact go ht h | exact guard h | skip
    dsimp only at h
    split at h
    · exact go ht h
    · exact go ht h
    · exact guard h


/-- Each state `genStates` gives is in order, its values in order. -/
theorem genStates_canon (n : Nat) (s : Option State) {ρ e us}
    (h : genStates (tie O w n) s ρ e = .ok us) : ∀ u ∈ us, State.Ordered w.vars u ∧ ∀ p ∈ u, Canon p.2 := by
  unfold genStates at h
  cases hts : (Gen.mk (tie O w n) s).states 1000 [] ρ e with
  | error => rw [hts] at h; cases h
  | ok ts =>
    rw [hts] at h
    intro u hu
    obtain ⟨hlen, hi⟩ := mapM_ok_get h
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hu
    have hr := hi i (by omega)
    unfold fillState at hr
    rw [tie_w] at hr
    obtain ⟨hr1, _⟩ := mapM_lookup (u := ts[i]) (fun x y hf => by
      split at hf
      · cases hf; exact ⟨by assumption, rfl⟩
      · simp at hf
      · cases hf) hr
    have hc := states_canon n s 1000 [] ρ e ts (fun _ h => by cases h) hts ts[i] (List.getElem_mem _)
    rw [hr1]
    refine ⟨ordered_filterMap _ _, fun p hp => ?_⟩
    obtain ⟨y, _, hy⟩ := List.mem_filterMap.1 hp
    cases hl : ts[i].lookup y with
    | none => rw [hl] at hy; cases hy
    | some v => rw [hl] at hy; cases hy; exact hc _ (lookup_mem hl)

theorem candidates_canon {md : Model} {n} (hc : md.c = tie O w n) (hu : md.univ = none) {s a cs}
    (h : md.candidates s a = .ok cs) :
    ∀ u ∈ cs, State.Ordered w.vars u ∧ (∀ p ∈ u, p.2.ground) ∧ ∀ p ∈ u, Canon p.2 := by
  unfold Model.candidates at h
  rw [hu] at h
  simp only [bind, Except.bind] at h
  cases hg : genStates md.c s a.2 a.1 with
  | error e => rw [hg] at h; cases e <;> cases h
  | ok gs =>
    rw [hg] at h
    rw [hc] at hg
    by_cases hp : (!gs.all (State.plain md.c.w.vars)) = true
    · simp [hp, unknown] at h
    · simp [hp, pure, Except.pure] at h
      subst h
      intro u hu
      obtain ⟨ho, hcn⟩ := genStates_canon n s hg u hu
      have hpl := List.all_eq_true.1 (by simpa using hp) u hu
      simp only [State.plain, Bool.and_eq_true, List.all_eq_true] at hpl
      exact ⟨ho, hpl.2, hcn⟩

/-- `Model.steps`, wherever it answers, gives exactly the states a step of
the specification may go to from `s`, each variable given a value with
nothing kept unevaluated, in order: enumerated, without a universe. -/
theorem Model.steps_iff (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n} (hc : md.c = tie O w n)
    (hu : md.univ = none) {s : State} (hgs : ∀ p ∈ s, p.2.ground) {ts} (h : md.steps s = .ok ts) (t' : State) :
    t' ∈ ts ↔ State.Ordered w.vars t' ∧ (∀ p ∈ t', p.2.ground) ∧ (∀ p ∈ t', Canon p.2) ∧
      md.step s t' = .ok true := by
  refine ⟨fun ht => ?_, fun ⟨ho', hg', hc', hst⟩ =>
    Model.steps_complete hO hA hcd hc hu hgs h t' ho' hg' hc' hst⟩
  unfold Model.steps at h
  simp only [bind, Except.bind] at h
  cases hcs : md.candidates (some s) md.stepAtom with
  | error => rw [hcs] at h; cases h
  | ok cs =>
    rw [hcs] at h
    obtain ⟨hin, hst⟩ := (filterM_ok h t').1 ht
    exact ⟨(candidates_canon hc hu hcs t' hin).1, (candidates_canon hc hu hcs t' hin).2.1,
      (candidates_canon hc hu hcs t' hin).2.2, hst⟩

/-- `Model.moves`, which the deadlock check asks, wherever it answers,
says whether the action allows a step from `s` to some state of values
with nothing kept unevaluated: enumerated, without a universe. -/
theorem Model.moves_iff (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n} (hc : md.c = tie O w n)
    (hu : md.univ = none) {s : State} (hgs : ∀ p ∈ s, p.2.ground) {a b} (h : md.moves a s = .ok b) :
    b = true ↔ ∃ t', State.Ordered w.vars t' ∧ (∀ p ∈ t', p.2.ground) ∧ (∀ p ∈ t', Canon p.2) ∧
      holds md.c s (some t') a.2 a.1 = .ok true := by
  unfold Model.moves at h
  simp only [bind, Except.bind] at h
  cases hcs : md.candidates (some s) a with
  | error => rw [hcs] at h; cases h
  | ok cs =>
    rw [hcs] at h
    have hp : ∀ t, (do pure ((← holds md.c s (some t) a.2 a.1) && (← (fun _ => pure true : State → M Bool) t)) :
        M Bool) = .ok true ↔ holds md.c s (some t) a.2 a.1 = .ok true := by
      intro t; cases holds md.c s (some t) a.2 a.1 <;> simp [bind, Except.bind, pure, Except.pure]
    have := anyM_ok h
    cases b
    · simp only [Bool.false_eq_true, ite_false] at this
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro t' ho' hg' hc' ht
      have := (this t' (Model.candidates_complete hO hA hcd hc hu hgs hcs t' ho' hg' hc'
        ⟨n, by unfold holds at ht; rw [hc] at ht; exact bind_asBool ht⟩)).symm.trans
        ((hp t').2 ht)
      cases this
    · simp only [ite_true] at this
      obtain ⟨t, ht, hpt⟩ := this
      have := candidates_canon hc hu hcs t ht
      exact iff_of_true rfl ⟨t, this.1, this.2.1, this.2.2, (hp t).1 hpt⟩

/-- `Model.initStates`, wherever it answers, gives exactly the states the
initial predicate allows, each variable given a value with nothing kept
unevaluated, in order: enumerated, without a universe. -/
theorem Model.initStates_iff (hO : ORel Refines.rel O O) (hA : O.Apart) (hcd : CdotOk O w) {md : Model} {n} (hc : md.c = tie O w n)
    (hu : md.univ = none) {ts} (h : md.initStates = .ok ts) (t' : State) :
    t' ∈ ts ↔ State.Ordered w.vars t' ∧ (∀ p ∈ t', p.2.ground) ∧ (∀ p ∈ t', Canon p.2) ∧
      md.init.allM (·.holdsInit md.c t') = .ok true := by
  refine ⟨fun ht => ?_, fun ⟨ho', hg', hc', hi⟩ =>
    Model.initStates_complete hO hA hcd hc hu h t' ho' hg' hc' hi⟩
  unfold Model.initStates at h
  simp only [bind, Except.bind] at h
  cases hcs : md.candidates none md.initAtom with
  | error => rw [hcs] at h; cases h
  | ok cs =>
    rw [hcs] at h
    obtain ⟨hin, hi⟩ := (filterM_ok h t').1 ht
    have := candidates_canon hc hu hcs t' hin
    exact ⟨this.1, this.2.1, this.2.2, hi⟩


/-! ## The search tells its states apart -/

theorem partitionM_sub {α} {p : α → M Bool} : ∀ {l : List α} {y n}, partitionM p l = .ok (y, n) →
    (∀ x ∈ y, x ∈ l) ∧ ∀ x ∈ n, x ∈ l
  | [], y, n, h => by cases h; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | a :: l, y, n, h => by
    simp only [partitionM, bind, Except.bind] at h
    cases hb : p a with
    | error => rw [hb] at h; cases h
    | ok b =>
      cases hl : partitionM p l with
      | error => rw [hb] at h; simp only [hl] at h; cases h
      | ok r =>
        obtain ⟨y', n'⟩ := r
        rw [hb] at h; simp only [hl, pure, Except.pure] at h
        obtain ⟨hy, hn⟩ := partitionM_sub hl
        cases b
        · simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fun x hx => .tail _ (hy x hx), fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact .head _
            · exact .tail _ (hn x hx)⟩
        · simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fun x hx => by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact .head _
            · exact .tail _ (hy x hx), fun x hx => .tail _ (hn x hx)⟩

theorem Model.candidates_plain {md : Model} {s a cs} (h : md.candidates s a = .ok cs) :
    ∀ t ∈ cs, t.plain md.c.w.vars := by
  have key : ∀ X : M (List State), (do
      let ts ← X
      if !ts.all (State.plain md.c.w.vars) then unknown "a state with a value kept unevaluated"
      pure ts) = .ok cs → ∀ t ∈ cs, t.plain md.c.w.vars := by
    intro X h
    cases hX : X with
    | error => rw [hX] at h; cases h
    | ok ts =>
      rw [hX] at h
      by_cases hp : ts.all (State.plain md.c.w.vars) = true
      · simp [hp, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact List.all_eq_true.1 hp
      · simp [hp, bind, Except.bind, unknown] at h
  unfold Model.candidates at h
  cases hu : md.univ <;> simp only [hu] at h <;> exact key _ h

theorem Model.initStates_plain {md : Model} {ts} (h : md.initStates = .ok ts) :
    ∀ t ∈ ts, t.plain md.c.w.vars := by
  unfold Model.initStates at h
  simp only [bind, Except.bind] at h
  cases hc : md.candidates none md.initAtom with
  | error => rw [hc] at h; cases h
  | ok cs =>
    rw [hc] at h
    exact fun t ht => Model.candidates_plain hc t ((filterM_ok h t).1 ht).1

theorem Model.steps_plain {md : Model} {s ts} (h : md.steps s = .ok ts) :
    ∀ t ∈ ts, t.plain md.c.w.vars := by
  unfold Model.steps at h
  simp only [bind, Except.bind] at h
  cases hc : md.candidates (some s) md.stepAtom with
  | error => rw [hc] at h; cases h
  | ok cs =>
    rw [hc] at h
    exact fun t ht => Model.candidates_plain hc t ((filterM_ok h t).1 ht).1

theorem Model.initial_plain {md : Model} {init out} (h : md.initial = .ok (init, out)) :
    ∀ t ∈ init, t.plain md.c.w.vars := by
  unfold Model.initial at h
  cases hi : md.initStates with
  | error => rw [hi] at h; cases h
  | ok is =>
    rw [hi] at h
    exact fun t ht => Model.initStates_plain hi t ((partitionM_sub h).1 t ht)

theorem Model.successors_plain {md : Model} {s ts out} (h : md.successors s = .ok (ts, out)) :
    ∀ t ∈ ts, t.plain md.c.w.vars := by
  unfold Model.successors at h
  cases hs : md.steps s with
  | error => rw [hs] at h; cases h
  | ok ss =>
    rw [hs] at h
    exact fun t ht => Model.steps_plain hs t ((partitionM_sub h).1 t ht)

/-- The search `ref model` makes is `explore` from the initial states in
the constraints, each state's successors those in the action
constraints; and its keys tell apart the states it reaches as finely as
its steps, so its levels are the states reachable in `k` steps and in no
fewer (`explore_sound`, `explore_least`, `explore_complete`), with no
assumption left. -/
theorem Model.explore_eq {md : Model} {levels outside} (h : md.explore = .ok (levels, outside)) :
    ∃ init fuel, md.initial = .ok (init, outside) ∧
      Ref.explore stateKey md.successors fuel init = .ok levels ∧
      (searched md.successors init).Cong stateKey := by
  unfold Model.explore at h
  cases hr : md.initial with
  | error => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨init, out⟩ := r
    rw [hr] at h
    simp only [bind, Except.bind, exploreFast_eq] at h
    split at h
    · cases h
    · next ls he =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨init, _, rfl, he, Sys.cong_of_inj (searched_inj (U := fun t => t.plain md.c.w.vars)
        (Model.initial_plain hr) (fun _ _ _ t hn ht => Model.successors_plain hn t ht)
        (fun _ _ hs hs' e => plain_inj hs hs' e))⟩

end

end Manyanlib.Ref