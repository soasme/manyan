import Ref.Ext
import Ref.Gen
import Ref.Canon
import Ref.Fragment

/-!
# Enumeration leaves out no state

`Gen.states` lists, from a state `t` enumeration has given so far, the
states an action allows. Each it lists, `sem` checks; this proves the
other half: every whole state the action allows, and that extends `t`,
extends one it lists. The tools are `sem_ext` (an answer at `t` is the
answer at each state completing it), `sem_mono` (and at every depth),
and `computed_eq_eval` (a value `=` has equal to a ground one is it).
-/
namespace Ref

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
abbrev nextAt (s t : State) : St := .mk s (some t) false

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
  filterMap_congr fun y hy => by rw [lookup_filterMap, if_pos hy]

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
  rw [if_pos hm, hne]; exact hy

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

theorem connective_and {bx by_} {x y : M Bool} (h : connective "/\\" bx by_ x y = .ok true) :
    x = .ok true ∧ y = .ok true := by
  rcases x with (_ | _) | ⟨_ | _⟩ <;> rcases y with (_ | _) | ⟨_ | _⟩ <;> cases bx <;> cases by_ <;>
    simp_all [connective, operand, allOf, anyOf, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem connective_or {bx by_} {x y : M Bool} (h : connective "\\/" bx by_ x y = .ok true) :
    x = .ok true ∨ y = .ok true := by
  rcases x with (_ | _) | ⟨_ | _⟩ <;> rcases y with (_ | _) | ⟨_ | _⟩ <;> cases bx <;> cases by_ <;>
    simp_all [connective, operand, anyOf, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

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

section
variable {O : Oracle} {w : World} (hO : ORel Refines.rel O O)
include hO

/-- Two answers known, at related states and any depths, are one. -/
theorem ok_ext {n k σ1 σ2 ρ e a b} (he : St.Ext w.vars σ1 σ2)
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
def Allows (s t' : State) (ρ : Env) (e : Expr) : Prop := ∃ k, sem O w k (nextAt s t') ρ e = .ok (.bool true)

/-- A condition false at `t` is false at each state completing it. -/
theorem cond_false {n s t t' ρ e} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hc : (Gen.mk (tie O w n) (some s)).cond t ρ e = .ok (some false)) (ha : Allows (O := O) (w := w) s t' ρ e) :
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
theorem guard_complete {n s t t' ρ e ts} (hext : St.Ext w.vars (nextAt s t) (nextAt s t'))
    (hts : (do pure (if (← (Gen.mk (tie O w n) (some s)).cond t ρ e) == some false then [] else [t]) :
      M (List State)) = .ok ts)
    (ha : Allows (O := O) (w := w) s t' ρ e) : t ∈ ts := by
  cases hc : (Gen.mk (tie O w n) (some s)).cond t ρ e with
  | error => rw [hc] at hts; cases hts
  | ok b =>
    rw [hc] at hts
    cases hts
    by_cases hb : b = some false
    · subst hb; exact (cond_false hO hext hc ha).elim
    · simp [hb]

omit hO in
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

omit hO in
theorem tie_lookup (O w n k) : (tie O w n).lookup = (tie O w k).lookup := by
  funext ρ x; unfold Ctx.lookup; rw [tie_w, tie_w]

omit hO in
theorem tie_arg (O w n k) : (tie O w n).arg = (tie O w k).arg := by
  funext ρ e; unfold Ctx.arg; rw [tie_w, tie_w]

omit hO in
theorem map_bool {r : M Bool} {b} (h : (Val.bool <$> r) = .ok (.bool b)) : r = .ok b := by
  rcases r with _ | _ <;> simp [Functor.map, Except.map] at h ⊢; exact h

theorem allows_and {n s t' ρ a b} (hl : (tie O w n).lookup ρ "/\\" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "/\\" [a, b])) :
    Allows (O := O) (w := w) s t' ρ a ∧ Allows (O := O) (w := w) s t' ρ b := by
  obtain ⟨k, hk⟩ := allows_eval hO ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  obtain ⟨h1, h2⟩ := connective_and (map_bool hk)
  exact ⟨⟨k, bind_asBool h1⟩, ⟨k, bind_asBool h2⟩⟩

theorem allows_or {n s t' ρ a b} (hl : (tie O w n).lookup ρ "\\/" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "\\/" [a, b])) :
    Allows (O := O) (w := w) s t' ρ a ∨ Allows (O := O) (w := w) s t' ρ b := by
  obtain ⟨k, hk⟩ := allows_eval hO ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  rcases connective_or (map_bool hk) with h1 | h2
  · exact .inl ⟨k, bind_asBool h1⟩
  · exact .inr ⟨k, bind_asBool h2⟩

theorem allows_angle {n s t' ρ a v} (hl : (tie O w n).lookup ρ "<<A>>_" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "<<A>>_" [a, v])) : Allows (O := O) (w := w) s t' ρ a := by
  obtain ⟨k, hk⟩ := allows_eval hO ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only at hk
  cases hx : (tie O w k).ev (nextAt s t') ρ a >>= asBool with
  | error => rw [hx] at hk; cases hk
  | ok x =>
    rw [hx] at hk
    cases x
    · cases hu : (tie O w k).unchanged (nextAt s t') ρ v <;> rw [hu] at hk <;> simp [bind, Except.bind, pure, Except.pure] at hk
    · exact ⟨k, bind_asBool hx⟩

theorem allows_if {n s t' ρ p a b} (hl : (tie O w n).lookup ρ "IF" = none)
    (ha : Allows (O := O) (w := w) s t' ρ (.op "IF" [p, a, b])) :
    ∃ k bp, sem O w k (nextAt s t') ρ p = .ok (.bool bp) ∧
      Allows (O := O) (w := w) s t' ρ (if bp then a else b) := by
  obtain ⟨k, hk⟩ := allows_eval hO ha
  unfold Ctx.eval Ctx.op at hk
  dsimp only at hk
  rw [tie_lookup O w k n, hl] at hk
  simp only [if_pos] at hk
  cases hp : (tie O w k).ev (nextAt s t') ρ p >>= asBool with
  | error => rw [hp] at hk; cases hk
  | ok bp =>
    rw [hp] at hk
    exact ⟨k, bp, bind_asBool hp, k, hk⟩

omit hO in
theorem canon_self {u : Val} (hc : Canon u) (hg : u.ground) : u.canon = u :=
  canon_eq (canon_canon u) hc (ground_canon u hg) hg (canon_feq u (ground_of_canon u hc hg))

/-- What `var` names, `sem` reads at a primed state: the next state's
value, the same where it is ground and in order. -/
theorem var_sem (n s) : ∀ fuel ρ e x, (Gen.mk (tie O w n) (some s)).var fuel ρ e = some x →
    ∀ k σ v, σ.primed = true → sem O w k σ ρ e = .ok v →
      ∃ t u, σ.nxt = some t ∧ t.lookup x = some u ∧ (Canon u → u.ground → v = u)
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
                exact ⟨t, _, rfl, hu, fun hc hg => canon_self hc hg⟩
          · cases h
        | some d =>
          rw [hl] at h hr
          cases d with
          | val => cases h
          | expr d ρ' =>
            obtain ⟨t, u, h1, h2, h3⟩ := var_sem n s fuel ρ' d x h k σ r hp hr
            exact ⟨t, u, h1, h2, fun hc hg => by rw [h3 hc hg, canon_self hc hg]⟩
          | op ps d ρ' =>
            cases ps with
            | nil =>
              obtain ⟨t, u, h1, h2, h3⟩ := var_sem n s fuel ρ' d x h k σ r hp hr
              exact ⟨t, u, h1, h2, fun hc hg => by rw [h3 hc hg, canon_self hc hg]⟩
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
              exact ⟨t, u, h1, h2, fun hc hg => by rw [h3 hc hg, canon_self hc hg]⟩
            · cases h
          | val => cases h
          | expr => cases h
      | _ => cases h

/-- What `target` names, `sem` reads at the next state: its value there,
the same where it is ground and in order. -/
theorem target_sem (n s t) : ∀ fuel ρ l x, (Gen.mk (tie O w n) (some s)).target fuel ρ l = some x →
    ∀ k v, sem O w k (nextAt s t) ρ l = .ok v → ∃ u, t.lookup x = some u ∧ (Canon u → u.ground → v = u)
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
      have done : ∀ u, t.lookup x = some u → (Canon u → u.ground → r = u) →
          ∃ u, t.lookup x = some u ∧ (Canon u → u.ground → r.canon = u) :=
        fun u hu h3 => ⟨u, hu, fun hc hg => by rw [h3 hc hg, canon_self hc hg]⟩
      cases l with
      | op f args =>
        unfold Gen.target at h
        split at h
        all_goals try cases h
        all_goals first
          | (cases ‹Expr.op _ _ = Expr.letIn _ _ _ _›)
          | (cases ‹Expr.op _ _ = Expr.name _›)
          | skip
        rename_i e hfuel hop
        cases hop
        cases hfuel
        dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
          unfold Ctx.eval Ctx.op at hr
          dsimp only at hr
          rw [tie_lookup O w k n, hc.2] at hr
          simp only at hr
          obtain ⟨t2, u, h1, h2, h3⟩ := var_sem hO n s fuel _ e x h k _ r rfl hr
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
        have through : ∀ d ρ', (Gen.mk (tie O w n) (some s)).target fuel ρ' d = some x →
            (tie O w k).ev (nextAt s t) ρ' d = .ok r → ∃ u, t.lookup x = some u ∧ (Canon u → u.ground → r.canon = u) :=
          fun d ρ' ht he => (target_sem n s t fuel ρ' d x ht k r he).elim fun u ⟨hu, h3⟩ => done u hu h3
        cases hl : (tie O w n).lookup ρ y with
        | none => rw [hl] at h; simp at h
        | some df =>
          rw [hl] at h hr
          cases df with
          | val => simp at h
          | expr d ρ' =>
            dsimp only at h hr
            exact through d ρ' (by split at h; exact h; simp at h) hr
          | op ps d ρ' =>
            cases ps with
            | nil =>
              dsimp only at h hr
              exact through d ρ' (by split at h; exact h; simp at h) hr
            | cons => simp at h
      | _ => simp [Gen.target] at h

omit hO in
theorem put_ordered_tie (n s t x v) : State.Ordered w.vars ((Gen.mk (tie O w n) s).put t x v) := by
  have := Gen.put_ordered (Gen.mk (tie O w n) s) t x v
  rwa [show (Gen.mk (tie O w n) s).c.w = w from tie_w] at this

omit hO in
theorem force_ground (c : Ctx) {v : Val} (h : v.ground) : c.force v = pure v := by
  unfold Ctx.force; split
  · simp [Val.ground] at h
  · rfl

omit hO in
theorem strict_eq (c : Ctx) (a b : Val) : c.strict "=" [a, b] = .bool <$> c.eq a b := by
  unfold Ctx.strict Ctx.strict2; simp

omit hO in
theorem lookup_mem {x : String} {u : Val} : ∀ {t : State}, t.lookup x = some u → (x, u) ∈ t
  | [], h => by cases h
  | (y, v) :: t, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)

/-- Where a state an action allows extends `t`, enumeration from `t`
lists one it extends. -/
theorem states_complete (hA : O.Apart) (n : Nat) (s : State) : ∀ fuel t ρ e ts, State.Ordered w.vars t →
    (Gen.mk (tie O w n) (some s)).states fuel t ρ e = .ok ts →
    ∀ t', State.Ordered w.vars t' → (∀ p ∈ t', p.2.ground) → (∀ p ∈ t', Canon p.2) → State.Sub t t' →
    Allows (O := O) (w := w) s t' ρ e →
    ∃ u ∈ ts, State.Sub u t' ∧ State.Sub t u ∧ State.Ordered w.vars u
  | 0, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | fuel + 1, t, ρ, e, ts, ho, h, t', ho', hg', hc', hs, ha => by
    have hext := ext_of_sub (s := s) ho ho' hs
    have guard : (do pure (if (← (Gen.mk (tie O w n) (some s)).cond t ρ e) == some false then [] else [t]) :
        M (List State)) = .ok ts → ∃ u ∈ ts, State.Sub u t' ∧ State.Sub t u ∧ State.Ordered w.vars u :=
      fun hts => ⟨t, guard_complete hO hext hts ha, hs, State.Sub.refl t, ho⟩
    unfold Gen.states at h
    split at h
    next f args =>
      split at h
      next ps body ρ' hl =>
        split at h
        next hlen =>
          obtain ⟨k, hk⟩ := allows_eval hO ha
          unfold Ctx.eval Ctx.op at hk
          dsimp only at hl hk
          rw [tie_lookup O w k n, hl] at hk
          simp only [show (ps.length != args.length) = false by simpa using hlen] at hk
          rw [tie_arg O w k n] at hk
          exact states_complete hA n s fuel t _ body ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
        next => exact guard h
      next => exact guard h
      next hl =>
        dsimp only at hl
        split at h
        next a b =>
          dsimp only at h
          obtain ⟨haa, hab⟩ := allows_and hO hl ha
          cases ha1 : (Gen.mk (tie O w n) (some s)).states fuel t ρ a with
          | error => rw [ha1] at h; cases h
          | ok la =>
            rw [ha1] at h
            obtain ⟨u1, hu1, hs1, ht1, ho1⟩ := states_complete hA n s fuel t ρ a la ho ha1 t' ho' hg' hc' hs haa
            obtain ⟨lb, hlb, hsub⟩ := flatMapM_ok h u1 hu1
            obtain ⟨u2, hu2, hs2, ht2, ho2⟩ := states_complete hA n s fuel u1 ρ b lb ho1 hlb t' ho' hg' hc' hs1 hab
            exact ⟨u2, hsub u2 hu2, hs2, ht1.trans ht2, ho2⟩
        next a b =>
          dsimp only at h
          cases ha1 : (Gen.mk (tie O w n) (some s)).states fuel t ρ a with
          | error => rw [ha1] at h; cases h
          | ok la =>
            cases hb1 : (Gen.mk (tie O w n) (some s)).states fuel t ρ b with
            | error => rw [ha1, hb1] at h; cases h
            | ok lb =>
              rw [ha1, hb1] at h; cases h
              rcases allows_or hO hl ha with haa | hab
              · obtain ⟨u, hu, h'⟩ := states_complete hA n s fuel t ρ a la ho ha1 t' ho' hg' hc' hs haa
                exact ⟨u, List.mem_append_left _ hu, h'⟩
              · obtain ⟨u, hu, h'⟩ := states_complete hA n s fuel t ρ b lb ho hb1 t' ho' hg' hc' hs hab
                exact ⟨u, List.mem_append_right _ hu, h'⟩
        next a v => (trace_state; sorry)
        next a v => exact states_complete hA n s fuel t ρ a ts ho h t' ho' hg' hc' hs (allows_angle hO hl ha)
        next p a b =>
          dsimp only at h
          obtain ⟨k, bp, hp, hab⟩ := allows_if hO hl ha
          cases hc : (Gen.mk (tie O w n) (some s)).cond t ρ p with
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
              cases ha1 : (Gen.mk (tie O w n) (some s)).states fuel t ρ a with
              | error => rw [ha1] at h; cases h
              | ok la =>
                cases hb1 : (Gen.mk (tie O w n) (some s)).states fuel t ρ b with
                | error => rw [ha1, hb1] at h; cases h
                | ok lb =>
                  rw [ha1, hb1] at h; cases h
                  cases bp
                  · obtain ⟨u, hu, h'⟩ := states_complete hA n s fuel t ρ b lb ho hb1 t' ho' hg' hc' hs hab
                    exact ⟨u, List.mem_append_right _ hu, h'⟩
                  · obtain ⟨u, hu, h'⟩ := states_complete hA n s fuel t ρ a la ho ha1 t' ho' hg' hc' hs hab
                    exact ⟨u, List.mem_append_left _ hu, h'⟩
            | some c =>
              have := agree c rfl
              subst this
              cases c
              · exact states_complete hA n s fuel t ρ b ts ho h t' ho' hg' hc' hs hab
              · exact states_complete hA n s fuel t ρ a ts ho h t' ho' hg' hc' hs hab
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
              cases he : (Gen.mk (tie O w n) (some s)).eval t ρ r with
              | error => rw [he] at h; cases h
              | ok rv =>
                rw [he] at h
                simp only [bind, Except.bind] at h
                split at h
                next hgr =>
                  cases h
                  obtain ⟨k, hk⟩ := allows_eval hO ha
                  unfold Ctx.eval at hk
                  dsimp only at hk
                  rw [op_eq_same _ (by rw [tie_lookup O w k n]; exact hl)] at hk
                  split at hk
                  next hsame =>
                    rw [← Expr.eq_of_same l hsame] at he
                    obtain ⟨u, hu, _⟩ := target_sem hO n s t fuel ρ l x hx n rv he
                    rw [hxn] at hu; cases hu
                  next =>
                    unfold Ctx.op.strictOp at hk
                    cases hla : (tie O w k).ev (nextAt s t') ρ l with
                    | error => simp [hla, bind, Except.bind] at hk
                    | ok a =>
                      cases hrb : (tie O w k).ev (nextAt s t') ρ r with
                      | error => simp [hla, hrb, bind, Except.bind] at hk
                      | ok b =>
                        have hb : b = rv := (ok_ext hO hext he hrb).symm
                        subst hb
                        obtain ⟨u, hu, hau⟩ := target_sem hO n s t' fuel ρ l x hx k a hla
                        have hmem := lookup_mem hu
                        have hau := hau (hc' _ hmem) (hg' _ hmem)
                        subst hau
                        simp [hla, hrb, bind, Except.bind, force_ground _ hgr, force_ground _ (hg' _ hmem),
                          strict_eq, pure, Except.pure] at hk
                        have heq := computed_eq_eval hA hla hrb (hg' _ hmem) hgr (map_bool hk)
                        subst heq
                        refine ⟨_, .head _, Gen.put_sub _ hs hu, Gen.sub_put _ ?_ hxn _, ?_⟩
                        · rw [show (Gen.mk (tie O w n) (some s)).c.w = w from tie_w]; exact ho
                        · exact put_ordered_tie _ _ _ _ _
                next => cases h
          next => exact guard h
        all_goals first | exact guard h | (trace_state; sorry)
    next x S body => (trace_state; sorry)
    next arms other => (trace_state; sorry)
    next x ps d body =>
      obtain ⟨k, hk⟩ := allows_eval hO ha
      exact states_complete hA n s fuel t _ body ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
    next x =>
      split at h
      all_goals first | exact guard h | skip
      all_goals
        rename_i d ρ' hl
        obtain ⟨k, hk⟩ := allows_eval hO ha
        unfold Ctx.eval at hk
        dsimp only at hl hk
        rw [tie_lookup O w k n, hl] at hk
        exact states_complete hA n s fuel t _ d ts ho h t' ho' hg' hc' hs ⟨k, hk⟩
    all_goals exact guard h

end

end Ref
