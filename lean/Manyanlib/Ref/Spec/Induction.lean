import Manyanlib.Ref.Spec.Verdict
import Manyanlib.Ref.Spec.Sequential

/-!
# The rule of invariance

`Spec == Init /\ [][Next]_v` satisfies `[]Safe` where some `Inv` holds
initially (`Init => Inv`), is kept by each step (`Inv /\ [Next]_v =>
Inv'`) and gives `Safe` (`Inv => Safe`): *Specifying Systems* §8.9.1's
INV1 with §5.6's reading of `[]`. A behavior is a sequence of states,
and a formula without temporal operators is read of its first step
(`stepAt`). Each premise is valid: true of every two states, whatever
the constants mean (the scope `ρ`, a model of TLAPS's axioms `M`).

`Inv` is a state predicate: its value is of the current state alone
(`StatePred`). It must be: of an action, `Inv'` is not `Inv` at the
next step.
-/

namespace Manyanlib.Ref.Spec.Model

variable {U : Type _} {M : Model U}

/-- The `i`th step of the behavior `b`, at which a formula without
temporal operators is read. -/
def stepAt (b : _root_.Nat → _root_.String → U) (i : _root_.Nat) : Moment U :=
  { cur := b i, nxt := b (i + 1) }

/-- `e`'s value is of the current state alone. -/
def StatePred (e : Exp U) : Prop :=
  ∀ m m' : Moment U, m.cur = m'.cur → e m = e m'

/-- The operators of actions. -/
def actOps : List _root_.String := ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"]

/-- An argument of state predicates: one, or an operator that of state
predicates gives one. -/
def StateArg : Arg U → Prop
  | .exp e => StatePred e
  | .op f => ∀ es, (∀ e ∈ es, StatePred e) → StatePred (f es)

def StateMeaning : Meaning U → Prop
  | .exp e => StatePred e
  | .op f => ∀ as, (∀ a ∈ as, StateArg a) → StatePred (f as)

/-- Each name `e` mentions means in `ρ` what `StateMeaning` says, and an
operator of actions only where `ρ` gives it a meaning of its own. -/
def StateIn (ρ : Scope U) (e : Expr) : Prop :=
  ∀ x, Mentions x e → (x ∈ actOps → ρ.lookup x ≠ none) ∧ ∀ v, ρ.lookup x = some v → StateMeaning v

theorem StateIn.append {L ρ : Scope U} {e d : Expr} (hL : ∀ x v, L.lookup x = some v → StateMeaning v)
    (h : StateIn ρ e) (hm : ∀ x, Mentions x d → L.lookup x = none → Mentions x e) : StateIn (L ++ ρ) d := by
  intro x hx
  rw [List.lookup_append]
  cases hl : L.lookup x with
  | some v => exact ⟨fun _ => by simp, fun w hw => by simp at hw; subst hw; exact hL x v hl⟩
  | none => simpa using h x (hm x hx hl)

theorem StateIn.cons {ρ : Scope U} {e d : Expr} {y : _root_.String} {v : Meaning U} (hv : StateMeaning v)
    (h : StateIn ρ e) (hm : ∀ x, Mentions x d → x ≠ y → Mentions x e) : StateIn ((y, v) :: ρ) d :=
  StateIn.append (L := [(y, v)]) (fun x w hw => by
      simp only [List.lookup] at hw; split at hw <;> first | (cases hw; exact hv) | cases hw)
    h fun x hx hl => hm x hx fun e => by subst e; simp [List.lookup] at hl

theorem statePred_const (u : U) : StatePred fun (_ : Moment U) => u := fun _ _ _ => rfl

theorem lookup_mem {β} : ∀ {l : List (_root_.String × β)} {a : _root_.String} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (k, v) :: l, a, b, h => by
    unfold List.lookup at h
    split at h
    · rename_i hk; cases h; rw [beq_iff_eq.1 hk]; exact .head _
    · exact .tail _ (lookup_mem h)

theorem stateArg_toExp {a : Arg U} (h : StateArg a) : StatePred (Arg.toExp M a) := by
  cases a with
  | exp e => exact h
  | op f => exact statePred_const _

theorem bindParams_state {ps : List _root_.String} {as : List (Arg U)} (ha : ∀ a ∈ as, StateArg a) :
    ∀ x v, (M.bindParams ps as).lookup x = some v → StateMeaning v := fun x v hv => by
  have hm := List.of_mem_zip (lookup_mem hv)
  obtain ⟨a, ha', e⟩ := List.mem_map.1 hm.2
  have hsa : StateArg a := by
    rcases List.mem_append.1 ha' with ha' | ha'
    · exact ha a ha'
    · rw [List.eq_of_mem_replicate ha']; exact statePred_const _
  subst e
  cases a with
  | exp e => exact hsa
  | op f =>
    intro bs hb
    refine hsa _ fun e he => ?_
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 he
    exact stateArg_toExp (hb b hb')

theorem prim_state {o : _root_.String} (ho : o ∉ actOps) {es : List (Exp U)} (he : ∀ e ∈ es, StatePred e) :
    StatePred (M.prim o es) := fun m m' hc => by
  have k : M.prim o es = fun m => M.op o (es.map (· m)) := by
    funext m; unfold prim; split <;> first | rfl | simp [actOps] at ho
  rw [k]; show M.op o (es.map (· m)) = M.op o (es.map (· m'))
  rw [List.map_congr_left fun e hm => he e hm m m' hc]

theorem denArgs_state {ρ : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, StatePred (M.den ρ a)) →
    (∀ g, .name g ∈ args → ∀ f, ρ.lookup g = some (.op f) → StateMeaning (.op f)) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U), (∀ e ∈ es, StatePred e) →
      StatePred (M.den (M.bindParams ps (es.map .exp) ++ ρ) b)) →
    ∀ a ∈ M.denArgs ρ args, StateArg a
  | [], _, _, _ => by rw [denArgs]; nofun
  | a :: args, hd, hl, hb => by
    have ih := denArgs_state (args := args) (fun b hb => hd b (.tail _ hb))
      (fun g hg => hl g (.tail _ hg)) (fun ps b hm => hb ps b (.tail _ hm))
    intro x hx
    cases a with
    | lambda ps b =>
      simp only [denArgs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hb ps b (.head _)
      · exact ih x hx
    | name g =>
      cases hg : ρ.lookup g with
      | some v => cases v with
        | op f =>
          simp only [denArgs, hg, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact fun es he => hl g (.head _) f hg _ fun a ha => by
              obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha; exact he e he'
          · exact ih x hx
        | exp _ =>
          simp only [denArgs, hg, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hd _ (.head _)
          · exact ih x hx
      | none =>
        simp only [denArgs, hg, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hd _ (.head _)
        · exact ih x hx
    | _ =>
      simp only [denArgs, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hd _ (.head _)
      · exact ih x hx

/-- An expression with no operator of actions, in a scope whose meanings
it reads are of states, is a state predicate. -/
theorem den_state : ∀ (e : Expr) {ρ : Scope U}, StateIn ρ e → StatePred (M.den ρ e)
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ => fun _ _ _ => rfl
  | .lambda .., _, _ => by rw [den]; exact statePred_const _
  | .name x, ρ, h => by
    rw [den]
    cases hl : ρ.lookup x with
    | none => exact fun m m' hc => by show M.free x m = M.free x m'; unfold free; split <;> first | rfl | rw [hc]
    | some v => cases v with
      | exp e => exact (h x .name).2 _ hl
      | op f => exact statePred_const _
  | .op o args, ρ, h => by
    have hd : ∀ e ∈ args, StatePred (M.den ρ e) := fun e he =>
      have := List.sizeOf_lt_of_mem he
      den_state e fun x hx => h x (.arg he hx)
    rw [den]
    cases hl : ρ.lookup o with
    | none =>
      have ho : o ∉ actOps := fun ho => (h o .op).1 ho hl
      rw [denList_eq]
      exact prim_state ho fun e he => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he; exact hd a ha
    | some v => cases v with
      | exp e =>
        simp only
        split
        · exact (h o .op).2 _ hl
        · exact statePred_const _
      | op f =>
        refine ((h o .op).2 _ hl) _ (denArgs_state hd (fun g hg f hf => (h g (.arg hg .name)).2 _ hf)
          fun ps b hm es he => ?_)
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        exact den_state b (StateIn.append (bindParams_state fun a ha => by
          obtain ⟨e, he', rfl⟩ := List.mem_map.1 ha; exact he e he') h fun x hx _ => .arg hm (.lamBody hx))
  | .bind b y s body, ρ, h => by
    have hS := den_state s fun x hx => h x (.bindSet hx)
    have hB : ∀ u, StatePred (M.den ((y, .exp fun _ => u) :: ρ) body) := fun u =>
      den_state body (StateIn.cons (statePred_const u) h fun x hx hne => .bindBody hne hx)
    have hR : ∀ F u, StatePred (M.den ((y, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body) := fun F u =>
      den_state body (StateIn.append (L := [(y, .exp fun _ => u), ("$self", .exp fun _ => F)])
        (fun x v hv => by
          simp only [List.lookup] at hv
          split at hv
          · cases hv; exact statePred_const u
          · split at hv
            · cases hv; exact statePred_const F
            · cases hv)
        h fun x hx hl => .bindBody (fun e => by subst e; simp [List.lookup] at hl) hx)
    intro m m' hc
    cases b
    case select =>
      rw [den]
      cases hl : ρ.lookup "SelectSeq" with
      | some v => cases v with
        | op f =>
          simp only
          refine ((h _ (.select rfl)).2 _ hl) _ (fun a ha => ?_) m m' hc
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
          rcases ha with rfl | rfl
          · exact hS
          · intro es he n n' hn
            have e1 : (es.headD fun _ => M.default) n = (es.headD fun _ => M.default) n' := by
              cases es with
              | nil => rfl
              | cons e _ => exact he e (.head _) n n' hn
            simp only
            rw [e1]; exact hB _ n n' hn
        | exp _ => rfl
      | none => rfl
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        rw [den]
        simp only [hS m m' hc, fun u => hB u m m' hc, fun F u => hR F u m m' hc]
      · rw [den] <;> first | exact hs | simp only [hS m m' hc, fun u => hB u m m' hc, fun F u => hR F u m m' hc]
  | .record fs, ρ, h => fun m m' hc => by
    have hF : fs.map (fun fe => M.den ρ fe.2 m) = fs.map (fun fe => M.den ρ fe.2 m') :=
      List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_state fe.2 (fun x hx => h x (.field hfe hx)) m m' hc
    rw [den]; simp only [denFields_eq, List.map_map, Function.comp_def, hF]
  | .recordSet fs, ρ, h => fun m m' hc => by
    have hF : fs.map (fun fe => M.den ρ fe.2 m) = fs.map (fun fe => M.den ρ fe.2 m') :=
      List.map_congr_left fun (fe : _root_.String × Expr) hfe =>
        have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
        have := List.sizeOf_lt_of_mem hfe
        den_state fe.2 (fun x hx => h x (.fieldSet hfe hx)) m m' hc
    rw [den]; simp only [denFields_eq, List.map_map, Function.comp_def, hF]
  | .except f us, ρ, h => fun m m' hc => by
    have hf := den_state f (fun x hx => h x (.exceptFcn hx)) m m' hc
    have hu : ∀ q ∈ us, (q.1.map fun k => M.den ρ k m) = (q.1.map fun k => M.den ρ k m') ∧
        ∀ old, M.den (("@", .exp fun _ => old) :: ρ) q.2 m = M.den (("@", .exp fun _ => old) :: ρ) q.2 m' :=
      fun q hq =>
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have h3 := List.sizeOf_lt_of_mem hq
        ⟨List.map_congr_left fun k hk =>
          have h4 := List.sizeOf_lt_of_mem hk
          den_state k (fun x hx => h x (.exceptKey hq hk hx)) m m' hc,
         fun old => den_state q.2 (StateIn.cons (v := .exp fun _ => old) (statePred_const old) h fun x hx _ => .exceptVal hq hx) m m' hc⟩
    rw [den]
    simp only [denUpdates_eq, List.foldl_map, List.map_map, Function.comp_def, hf]
    refine foldl_congr_mem _ _ fun q hq v => ?_
    simp only [(hu q hq).1, (hu q hq).2]
  | .letIn y ps d body, ρ, h => by
    rw [den]
    split
    · exact den_state body (StateIn.cons (den_state d fun x hx => h x (.letDef hx)) h
        fun x hx hne => .letBody hne hx)
    · refine den_state body (StateIn.cons (fun as ha => ?_) h fun x hx hne => .letBody hne hx)
      exact den_state d (StateIn.append (bindParams_state ha) h fun x hx _ => .letDef hx)
  | .case arms other, ρ, h => fun m m' hc => by
    have hA : ∀ a ∈ arms, M.den ρ a.1 m = M.den ρ a.1 m' ∧ M.den ρ a.2 m = M.den ρ a.2 m' := fun a ha =>
      have h1 : sizeOf a.1 < sizeOf a := by cases a; simp; omega
      have h2 : sizeOf a.2 < sizeOf a := by cases a; simp; omega
      have := List.sizeOf_lt_of_mem ha
      ⟨den_state a.1 (fun x hx => h x (.guard ha hx)) m m' hc, den_state a.2 (fun x hx => h x (.arm ha hx)) m m' hc⟩
    have e1 : arms.map (fun a => M.den ρ a.1 m) = arms.map (fun a => M.den ρ a.1 m') :=
      List.map_congr_left fun a ha => (hA a ha).1
    have e2 : arms.map (fun a => M.den ρ a.2 m) = arms.map (fun a => M.den ρ a.2 m') :=
      List.map_congr_left fun a ha => (hA a ha).2
    cases other with
    | none => rw [den]; simp only [denArms_eq, List.map_map, Function.comp_def, e1, e2]
    | some o =>
      have := den_state o (fun x hx => h x (.other hx)) m m' hc
      rw [den]; simp only [denArms_eq, List.map_map, Function.comp_def, e1, e2, this]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- Each meaning the scope gives is of states. -/
def AllState (ρ : Scope U) : Prop := ∀ x v, ρ.lookup x = some v → StateMeaning v

theorem AllState.append {A B : Scope U} (hA : AllState A) (hB : AllState B) : AllState (A ++ B) := fun x v hv => by
  rw [List.lookup_append] at hv
  cases hl : A.lookup x with
  | some w => rw [hl] at hv; cases hv; exact hA x _ hl
  | none => rw [hl] at hv; exact hB x v (by simpa using hv)

theorem AllState.cons {ρ : Scope U} {y : _root_.String} {v : Meaning U} (hv : StateMeaning v) (h : AllState ρ) :
    AllState ((y, v) :: ρ) :=
  AllState.append (A := [(y, v)]) (fun x w hw => by
    simp only [List.lookup] at hw; split at hw <;> first | (cases hw; exact hv) | cases hw) h

/-- With no operator of actions in it, `e` reads of a scope of states only
states. -/
theorem stateIn_of {ρ : Scope U} {e : Expr} (hρ : AllState ρ) (ha : ∀ a ∈ actOps, mentions? a e = false) :
    StateIn ρ e := fun x hx =>
  ⟨fun hxa => absurd (mentions?_complete hx) (by rw [ha x hxa]; simp), fun v hv => hρ x v hv⟩

/-- The prelude's operators are of states. -/
theorem preludeScope_state : AllState M.preludeScope := by
  have step : ∀ (l : List (_root_.String × List _root_.String × Expr)) (ρ : Scope U),
      (∀ q ∈ l, ∀ a ∈ actOps, mentions? a q.2.2 = false) → AllState ρ →
      AllState (l.foldl (fun ρ (x, ps, d) =>
        (x, if ps.isEmpty then .exp (M.den ρ d) else .op fun as => M.den (M.bindParams ps as ++ ρ) d) :: ρ) ρ) := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons q l ih =>
      intro ρ hl hρ
      obtain ⟨x, ps, d⟩ := q
      refine ih _ (fun q hq => hl q (.tail _ hq)) (AllState.cons ?_ hρ)
      have hd := hl _ (.head _)
      split
      · exact den_state d (stateIn_of hρ hd)
      · exact fun as ha => den_state d (StateIn.append (bindParams_state ha) (stateIn_of hρ hd) fun _ hx _ => hx)
  exact step prelude [] (by decide +kernel) (fun _ _ h => by cases h)

/-- Constants, each its value. -/
theorem consts_state (xs : List _root_.String) (c : _root_.String → U) :
    AllState (xs.map fun y => (y, Meaning.exp fun _ => c y)) := fun x v hv => by
  obtain ⟨y, -, e⟩ := List.mem_map.1 (lookup_mem hv)
  cases e; exact statePred_const _

/-- Whether `e`, in the scope the definitions `R` make (the last first),
mentions no operator of actions, nor a definition whose body
`stateOkR?` does not hold of, nor an operator that applies itself. -/
def stateOkR? : List (_root_.String × List _root_.String × Expr) → Expr → Bool
  | [], e => actOps.all fun a => !mentions? a e
  | (x, ps, d) :: R, e =>
    (!mentions? x e || (ps.isEmpty || !mentions? x d || ps.contains x) && stateOkR? R d) && stateOkR? R e

theorem scopeOf_concat {ρ : Scope U} {A : List (_root_.String × List _root_.String × Expr)} {x : _root_.String}
    {ps : List _root_.String} {d : Expr} : M.scopeOf ρ (A ++ [(x, ps, d)]) =
      (x, if ps.isEmpty then .exp (M.den (M.scopeOf ρ A) d) else .op (M.opOf (M.scopeOf ρ A) x ps d)) :: M.scopeOf ρ A := by
  unfold scopeOf; rw [List.foldl_append]; rfl

theorem stateOkR?_sound {ρ : Scope U} (hρ : AllState ρ) :
    ∀ (R : List (_root_.String × List _root_.String × Expr)) (e : Expr), stateOkR? R e = true →
      StateIn (M.scopeOf ρ R.reverse) e
  | [], e, h => by
    simp only [stateOkR?, List.all_eq_true, Bool.not_eq_true'] at h
    exact stateIn_of hρ h
  | (x, ps, d) :: R, e, h => by
    simp only [stateOkR?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hR⟩ := h
    rw [List.reverse_cons, scopeOf_concat]
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      rcases hx with hx | ⟨hps, hd⟩
      · rw [mentions?_complete hy] at hx; cases hx
      · refine ⟨fun _ => by simp [List.lookup], fun v hv => ?_⟩
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hv
        subst hv
        have hd := stateOkR?_sound hρ R d hd
        split
        · exact den_state d hd
        · rename_i hne
          rw [opOf_plain (hps.imp (fun h hm => by
            rw [mentions?_complete hm] at h; cases h.resolve_left hne) List.contains_iff_mem.1)]
          exact fun as ha => den_state d (StateIn.append (bindParams_state ha) hd fun _ hx _ => hx)
    · simp only [List.lookup, show (y == x) = false from beq_false_of_ne hyx]
      exact stateOkR?_sound hρ R e hR y hy

theorem lookup_ne_none {β} : ∀ {l : List (_root_.String × β)} {z : _root_.String}, z ∈ l.map (·.1) → l.lookup z ≠ none
  | (k, v) :: l, z, h => by
    unfold List.lookup
    split
    · nofun
    · rename_i hk
      rcases List.mem_cons.1 h with e | h
      · subst e; simp at hk
      · exact lookup_ne_none h

/-- A definition, in definitions none of which uses one after it and
which applies itself only as a parameter: what its name means. -/
theorem lookup_flat {ρ : Scope U} {D : List (_root_.String × List _root_.String × Expr)} {x : _root_.String}
    {ps : List _root_.String} {d : Expr} (hl : Later D) (hnd : (D.map (·.1)).Nodup) (hq : (x, ps, d) ∈ D)
    (hx : (!mentions? x d || ps.contains x) = true) :
    (M.scopeOf ρ D).lookup x = some (if ps.isEmpty then .exp (M.den (M.scopeOf ρ D) d)
      else .op fun as => M.den (M.bindParams ps as ++ M.scopeOf ρ D) d) := by
  obtain ⟨A, post, rfl⟩ := List.mem_iff_append.1 hq
  have hy : x ∉ post.map (·.1) := by
    rw [List.map_append, List.map_cons] at hnd
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hL := hl A (x, ps, d) post rfl
  have hself : ¬ Mentions x d ∨ x ∈ ps := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hx
    exact hx.imp (fun h hm => by rw [mentions?_complete hm] at h; cases h) id
  -- the scope before it and the whole agree on each name `d` reads but itself and its parameters
  have ag : ∀ z, Mentions z d → z ∉ ps → (M.scopeOf ρ A).lookup z = (M.scopeOf ρ (A ++ (x, ps, d) :: post)).lookup z :=
    fun z hz hzp => by
      have hz1 : z ∉ post.map (·.1) := fun h => hL.1 z h ⟨hz, hzp⟩
      have hz2 : z ≠ x := fun e => by subst e; exact hself.elim (· hz) hzp
      rw [scopeOf_append, scopeOf_cons, scopeOf_lookup hz1]
      simp only [List.lookup, beq_false_of_ne hz2]
  have e : (M.scopeOf ρ (A ++ (x, ps, d) :: post)).lookup x = some (M.meaningOf (M.scopeOf ρ A) x ps d) := by
    rw [scopeOf_append, scopeOf_cons, scopeOf_lookup hy]; simp [List.lookup]
  rw [e, meaningOf, Option.some.injEq]
  cases ps with
  | nil =>
    simp only [List.isEmpty_nil, ite_true, Meaning.exp.injEq]
    exact den_agree d fun z hz => ag z hz (by simp)
  | cons p ps =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, Meaning.op.injEq]
    rw [opOf_plain hself]
    funext as
    refine den_agree d fun z hz => ?_
    rw [List.lookup_append, List.lookup_append]
    by_cases hzp : z ∈ p :: ps
    · cases hb : (M.bindParams (p :: ps) as).lookup z with
      | none => exact absurd hb (lookup_ne_none (by rw [bindParams_keys]; exact hzp))
      | some v => rfl
    · rw [ag z hz hzp]


/-- A name neither the definitions `D`, nor the constants, nor the prelude
define means nothing in their scope: a variable, or an operator of TLAPS. -/
theorem scope_none {xs : List _root_.String} {c : _root_.String → U} {D : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} (h : (D.map (·.1) ++ xs ++ prelude.map (·.1)).contains x = false) :
    (M.scopeOf ((xs.map fun y => (y, Meaning.exp fun _ => c y)) ++ M.preludeScope) D).lookup x = none := by
  simp only [List.contains_append, Bool.or_eq_false_iff] at h
  have nm : ∀ {l : List _root_.String}, l.contains x = false → x ∉ l := fun h hm => by
    rw [List.contains_iff_mem.2 hm] at h; cases h
  obtain ⟨⟨hD, hx⟩, hP⟩ := And.intro (And.intro (nm h.1.1) (nm h.1.2)) (nm h.2)
  rw [scopeOf_lookup hD, List.lookup_append, preludeScope_none hP]
  cases hl : (xs.map fun y => (y, Meaning.exp fun _ => c y)).lookup x with
  | none => rfl
  | some v =>
    obtain ⟨y, hy, e⟩ := List.mem_map.1 (lookup_mem hl)
    cases e; exact absurd hy hx

/-- A constant means its value. -/
theorem scope_const {xs : List _root_.String} {c : _root_.String → U} {D : List (_root_.String × List _root_.String × Expr)}
    {x : _root_.String} (hd : (D.map (·.1)).contains x = false) (hx : xs.contains x = true) :
    (M.scopeOf ((xs.map fun y => (y, Meaning.exp fun _ => c y)) ++ M.preludeScope) D).lookup x =
      some (.exp fun _ => c x) := by
  have hD : x ∉ D.map (·.1) := fun hm => by rw [List.contains_iff_mem.2 hm] at hd; cases hd
  rw [scopeOf_lookup hD, List.lookup_append]
  have : ∀ l : List _root_.String, x ∈ l → (l.map fun y => (y, Meaning.exp fun _ => c y)).lookup x =
      some (.exp fun _ => c x) := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons y l ih =>
      simp only [List.map_cons, List.lookup]
      by_cases e : x = y
      · subst e; simp
      · simp only [beq_false_of_ne e]; exact ih ((List.mem_cons.1 hl).resolve_left e)
  rw [this xs (List.contains_iff_mem.1 hx)]; rfl

/-- An operator of TLAPS's other than of actions, of its arguments' values. -/
theorem prim_other {o : _root_.String} (ho : o ∉ actOps) (es : List (Exp U)) :
    M.prim o es = fun m => M.op o (es.map (· m)) := by
  funext m; unfold prim; split <;> first | rfl | simp [actOps] at ho

/-- The operators TLAPS has, each of its arguments' values (`Model.op`). -/
theorem tla_enum (l : List U) : M.op "{}" l = M.enum l := rfl
theorem tla_tuple (l : List U) : M.op "<<>>" l = M.tuple l := rfl
theorem tla_product (l : List U) : M.op "\\X" l = M.Product (M.tuple l) := rfl
theorem tla_if (p a b : U) : M.op "IF" [p, a, b] = M.cond p a b := rfl
theorem tla_not (a : U) : M.op "~" [a] = M.not a := rfl
theorem tla_conj (a b : U) : M.op "/\\" [a, b] = M.conj a b := rfl
theorem tla_disj (a b : U) : M.op "\\/" [a, b] = M.disj a b := rfl
theorem tla_imp (a b : U) : M.op "=>" [a, b] = M.imp a b := rfl
theorem tla_iff (a b : U) : M.op "<=>" [a, b] = M.iff a b := rfl
theorem tla_eq (a b : U) : M.op "=" [a, b] = M.eq a b := rfl
theorem tla_neq (a b : U) : M.op "#" [a, b] = M.not (M.eq a b) := rfl
theorem tla_mem (a b : U) : M.op "\\in" [a, b] = M.mem a b := rfl
theorem tla_notin (a b : U) : M.op "\\notin" [a, b] = M.notin a b := rfl
theorem tla_subseteq (a b : U) : M.op "\\subseteq" [a, b] = M.subset a b := rfl
theorem tla_subset (a b : U) : M.op "\\subset" [a, b] = M.conj (M.subset a b) (M.not (M.eq a b)) := rfl
theorem tla_supseteq (a b : U) : M.op "\\supseteq" [a, b] = M.subset b a := rfl
theorem tla_supset (a b : U) : M.op "\\supset" [a, b] = M.conj (M.subset b a) (M.not (M.eq b a)) := rfl
theorem tla_cup (a b : U) : M.op "\\cup" [a, b] = M.union a b := rfl
theorem tla_cap (a b : U) : M.op "\\cap" [a, b] = M.inter a b := rfl
theorem tla_setminus (a b : U) : M.op "\\" [a, b] = M.setminus a b := rfl
theorem tla_SUBSET (a : U) : M.op "SUBSET" [a] = M.SUBSET a := rfl
theorem tla_UNION (a : U) : M.op "UNION" [a] = M.UNION a := rfl
theorem tla_DOMAIN (f : U) : M.op "DOMAIN" [f] = M.DOMAIN f := rfl
theorem tla_app (f a : U) : M.op "app" [f, a] = M.fapply f a := rfl
theorem tla_funcSet (a b : U) : M.op "->" [a, b] = M.FuncSet a b := rfl
theorem tla_oneArg (a b : U) : M.op ":>" [a, b] = M.oneArg a b := rfl
theorem tla_extend (f g : U) : M.op "@@" [f, g] = M.extend f g := rfl
theorem tla_Seq (a : U) : M.op "Seq" [a] = M.Seq a := rfl
theorem tla_Len (s : U) : M.op "Len" [s] = M.Len s := rfl
theorem tla_add (a b : U) : M.op "+" [a, b] = M.addint a b := rfl
theorem tla_sub (a b : U) : M.op "-" [a, b] = M.subint a b := rfl
theorem tla_mul (a b : U) : M.op "*" [a, b] = M.multint a b := rfl
theorem tla_div (a b : U) : M.op "\\div" [a, b] = M.div a b := rfl
theorem tla_mod (a b : U) : M.op "%" [a, b] = M.mod a b := rfl
theorem tla_neg (a : U) : M.op "-." [a] = M.uminus a := rfl
theorem tla_le (a b : U) : M.op "<=" [a, b] = M.leq a b := rfl
theorem tla_ge (a b : U) : M.op ">=" [a, b] = M.leq b a := rfl
theorem tla_lt (a b : U) : M.op "<" [a, b] = M.less a b := rfl
theorem tla_gt (a b : U) : M.op ">" [a, b] = M.less b a := rfl
theorem tla_intvl (a b : U) : M.op ".." [a, b] = M.intvl a b := rfl

/-- A variable means its value in the current state. -/
theorem free_var {x : _root_.String} (hx : x ∉ ["Nat", "Int", "BOOLEAN", "STRING"]) (m : Moment U) :
    M.free x m = m.cur x := by
  unfold free; split <;> first | rfl | simp at hx

/-- A built-in set is the same at every moment. -/
theorem free_Nat (m : Moment U) : M.free "Nat" m = M.Nat := rfl
theorem free_Int (m : Moment U) : M.free "Int" m = M.Int := rfl
theorem free_BOOLEAN (m : Moment U) : M.free "BOOLEAN" m = M.enum [M.TRUE, M.FALSE] := rfl
theorem free_STRING (m : Moment U) : M.free "STRING" m = M.String := rfl

/-- The operators of actions, as `prim` reads them. -/
theorem prim_prime (a : Exp U) : M.prim "'" [a] = M.prime a := rfl
theorem prim_unchanged (a : Exp U) : M.prim "UNCHANGED" [a] = fun m => M.eq (M.prime a m) (a m) := rfl
theorem prim_box (a v : Exp U) : M.prim "[A]_" [a, v] = fun m => M.disj (a m) (M.eq (M.prime v m) (v m)) := rfl
theorem prim_angle (a v : Exp U) : M.prim "<<A>>_" [a, v] = fun m => M.conj (a m) (M.not (M.eq (M.prime v m) (v m))) :=
  rfl
theorem prim_enabled (a : Exp U) :
    M.prim "ENABLED" [a] = fun m => M.ofProp (∃ t, M.holds (a { cur := m.cur, nxt := t })) := rfl

/-- `e'` at a step from `s` to `t`: `e` at `t`. -/
theorem prime_step (e : Exp U) (s t : _root_.String → U) :
    M.prime e { cur := s, nxt := t } = e { cur := t, nxt := t, primed := true } := rfl

/-! ## The specification's behaviors -/

/-- The value the configuration `Γ` gives a constant. -/
noncomputable def cOf (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) (y : _root_.String) : U :=
  ((Γ.lookup y).map (M.ofVal ι)).getD M.default

/-- `constScope` gives each constant `cOf`'s value. -/
theorem constScope_eq {ι : _root_.String → U} : ∀ {Γ : List (_root_.String × Val)}, (Γ.map (·.1)).Nodup →
    M.constScope ι Γ = (Γ.map (·.1)).map fun y => (y, Meaning.exp fun _ => cOf M ι Γ y)
  | [], _ => rfl
  | (x, v) :: Γ, hnd => by
    have hx := (List.nodup_cons.1 hnd).1
    have ih := constScope_eq (ι := ι) (List.nodup_cons.1 hnd).2
    simp only [constScope, List.map_cons, cOf, List.lookup, beq_self_eq_true, Option.map_some, Option.getD_some] at ih ⊢
    refine congrArg _ (ih.trans (List.map_congr_left fun y hy => ?_))
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    simp only [beq_false_of_ne hne]

/-- Where `stateOkR?` holds of `e` in the definitions `D` and constants
`xs`, `e` is a state predicate. -/
theorem statePred_of_check {xs : List _root_.String} {c : _root_.String → U}
    {D : List (_root_.String × List _root_.String × Expr)} {e : Expr} (h : stateOkR? D.reverse e = true) :
    StatePred (M.den (M.scopeOf ((xs.map fun y => (y, Meaning.exp fun _ => c y)) ++ M.preludeScope) D) e) := by
  have := stateOkR?_sound (M := M) (AllState.append (consts_state xs c) (preludeScope_state (M := M))) D.reverse e h
  rw [List.reverse_reverse] at this
  exact den_state e this

/-- **INV1 of the specification.** What `inv_rule_den` gives, in the
scope `specSys` reads the module's definitions in, is of each behavior of
`specSys` where `Init` is an atom of its first state and `[Next]_v` an
action of each step (as ref's model of `Init /\ [][Next]_v` has them):
`Safe` holds at each of its states. -/
theorem spec_of_steps {ρ : Scope U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)} {md : Ref.Model} {Init Next v Safe : Expr}
    (hρ : M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D = ρ) (hl : Later D) (hbox : ρ.lookup "[A]_" = none)
    (hInit : StatePred (M.den ρ Init)) (hv : StatePred (M.den ρ v)) (hSafe : StatePred (M.den ρ Safe))
    (hthm : ∀ b, M.holds (M.den ρ Init (stepAt b 0)) →
      (∀ k, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b k))) → ∀ k, M.holds (M.den ρ Safe (stepAt b k)))
    (hi : Ltl.atom (Init, ([] : Env)) true ∈ md.init) (hb : (.op "[A]_" [Next, v], ([] : Env)) ∈ md.box) :
    ∀ b, (specSys M ι Γ D md).Behaves b → ∀ k, M.holds (M.sem (M.constScope ι Γ) D Safe (M.moment ι (b k) (b k))) := by
  have hs : ∀ e, M.sem (M.constScope ι Γ) D e = M.den ρ e := fun e => by
    rw [Model.sem, scopeRec_flat hl, hρ]
  have box : ∀ m, M.den ρ (.op "[A]_" [Next, v]) m = M.disj (M.den ρ Next m) (M.eq (M.prime (M.den ρ v) m) (M.den ρ v m)) :=
    fun m => by rw [den, hbox]; rfl
  intro b ⟨h0, hstep⟩ k
  let b' : _root_.Nat → _root_.String → U := fun i => (M.moment ι (b i) (b i)).cur
  have mom : ∀ i, stepAt b' i = M.moment ι (b i) (b (i + 1)) := fun _ => rfl
  rw [hs, hSafe (M.moment ι (b k) (b k)) (M.moment ι (b k) (b (k + 1))) rfl, ← mom]
  refine hthm b' ?_ (fun i => ?_) k
  · have := (h0 Init true hi).2 rfl
    rw [hs, hInit (M.moment ι (b 0) (b 0)) (M.moment ι (b 0) (b 1)) rfl] at this
    rw [mom]; exact this
  · rw [mom]
    rcases hstep i with e | e
    · rw [e, box, holds_disj, holds_eq]
      exact .inr (hv _ _ rfl)
    · have := e _ hb
      rwa [hs] at this

/-- **INV1.** Where `Init => Inv`, `Inv /\ [Next]_v => Inv'` and
`Inv => Safe` hold of every two states, `Safe` holds at every step of
every behavior of `Init /\ [][Next]_v`. -/
theorem inv_rule {Init Next v Inv Safe : Exp U} (hI : StatePred Inv)
    (h1 : ∀ s t, M.holds (Init { cur := s, nxt := t }) → M.holds (Inv { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [Next, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Inv] { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (Safe { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.prim "[A]_" [Next, v] (stepAt b i))) :
    ∀ k, M.holds (Safe (stepAt b k)) := by
  have inv : ∀ k, M.holds (Inv (stepAt b k)) := fun k => by
    induction k with
    | zero => exact h1 _ _ hb0
    | succ k ih =>
      have := h2 _ _ ih (hb k)
      have e : M.prim "'" [Inv] { cur := b k, nxt := b (k + 1) } = Inv { cur := b (k + 1), nxt := b (k + 1), primed := true } := rfl
      rw [e, hI { cur := b (k + 1), nxt := b (k + 1), primed := true } (stepAt b (k + 1)) rfl] at this
      exact this
  exact fun k => h3 _ _ (inv k)

/-- INV1 of expressions, read in a scope `ρ` that gives none of the
operators it uses another meaning: where `Init => Inv`,
`Inv /\ [Next]_v => Inv'` and `Inv => Safe` are valid, so is
`Init /\ [][Next]_v => []Safe`. -/
theorem inv_rule_den {ρ : Scope U} {Init Next v Inv Safe : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], ρ.lookup o = none) (hI : StatePred (M.den ρ Inv))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [Init, Inv]) { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [Inv, .op "[A]_" [Next, v]], .op "'" [Inv]]) { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (M.den ρ (.op "=>" [Inv, Safe]) { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (M.den ρ Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b i))) :
    ∀ k, M.holds (M.den ρ Safe (stepAt b k)) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  have imp : ∀ a b m, M.holds (M.den ρ (.op "=>" [a, b]) m) → M.holds (M.den ρ a m) → M.holds (M.den ρ b m) :=
    fun a b m h => holds_imp.1 (by rw [l _ (hρ _ (by decide))] at h; exact h)
  have box : ∀ i, M.holds (M.prim "[A]_" [M.den ρ Next, M.den ρ v] (stepAt b i)) := fun i => by
    have := hb i; rwa [l _ (hρ _ (by decide))] at this
  refine inv_rule hI (fun s t h => imp _ _ _ (h1 s t) h) (fun s t hi hn => ?_) (fun s t h => imp _ _ _ (h3 s t) h) b hb0 box
  have h := imp _ _ _ (h2 s t) (by
    rw [l _ (hρ _ (by decide))]
    have hn' : M.holds (M.den ρ (.op "[A]_" [Next, v]) { cur := s, nxt := t }) := by rw [l _ (hρ _ (by decide))]; exact hn
    exact holds_conj.2 ⟨hi, hn'⟩)
  rwa [show M.den ρ (.op "'" [Inv]) { cur := s, nxt := t } = M.prim "'" [M.den ρ Inv] { cur := s, nxt := t } by
    rw [den, hρ _ (by decide)]; rfl] at h

/-- `A /\ B => C` valid: so is `B /\ A => C`. -/
theorem imp_and_comm {ρ : Scope U} {A B C : Expr} (hρ : ∀ o ∈ ["=>", "/\\"], ρ.lookup o = none)
    (h : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [A, B], C]) { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [B, A], C]) { cur := s, nxt := t }) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  intro s t
  have imp : ∀ a b m, M.holds (M.den ρ (.op "=>" [a, b]) m) → M.holds (M.den ρ a m) → M.holds (M.den ρ b m) :=
    fun a b m h => holds_imp.1 (by rw [l _ (hρ _ (by decide))] at h; exact h)
  have conj : ∀ a b m, M.holds (M.den ρ (.op "/\\" [a, b]) m) ↔ M.holds (M.den ρ a m) ∧ M.holds (M.den ρ b m) :=
    fun a b m => by rw [l _ (hρ _ (by decide))]; exact holds_conj
  rw [l "=>" (hρ "=>" (by decide))]
  exact holds_imp.2 fun hc => imp _ _ _ (h s t) ((conj _ _ _).2 (And.symm ((conj _ _ _).1 hc)))

/-- `A /\ [N]_v => C` valid: so is `A /\ [N]_w => C`, where `w` and `v` mean the
same (a name the module defines as the other). -/
theorem imp_box_sub {ρ : Scope U} {A N v w C : Expr} (hρ : ∀ o ∈ ["=>", "/\\", "[A]_"], ρ.lookup o = none)
    (hw : M.den ρ w = M.den ρ v)
    (h : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [A, .op "[A]_" [N, v]], C]) { cur := s, nxt := t })) :
    ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [A, .op "[A]_" [N, w]], C]) { cur := s, nxt := t }) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  have e : M.den ρ (.op "[A]_" [N, w]) = M.den ρ (.op "[A]_" [N, v]) := by
    funext m; rw [l _ (hρ _ (by decide)), l _ (hρ _ (by decide)), hw]
  have e2 : M.den ρ (.op "/\\" [A, .op "[A]_" [N, w]]) = M.den ρ (.op "/\\" [A, .op "[A]_" [N, v]]) := by
    funext m; rw [l _ (hρ _ (by decide)), l _ (hρ _ (by decide)), e]
  have e3 : M.den ρ (.op "=>" [.op "/\\" [A, .op "[A]_" [N, w]], C]) =
      M.den ρ (.op "=>" [.op "/\\" [A, .op "[A]_" [N, v]], C]) := by
    funext m; rw [l _ (hρ _ (by decide)), l _ (hρ _ (by decide)), e2]
  intro s t
  rw [e3]
  exact h s t

/-- **INV1 with a cited invariant.** Where `Init => Inv`, `J /\ Inv /\ [Next]_v => Inv'` hold of every two states, `J`
holds at every step of every behavior of `Init /\ [][Next]_v`, and `Inv` is of states, `Inv` holds at every step of
every such behavior. -/
theorem inv_cite {ρ : Scope U} {Init Next v Inv J : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], ρ.lookup o = none)
    (hJ : ∀ b, M.holds (M.den ρ Init (stepAt b 0)) → (∀ k, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den ρ J (stepAt b k)))
    (hI : StatePred (M.den ρ Inv))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [Init, Inv]) { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [.op "/\\" [J, Inv], .op "[A]_" [Next, v]], .op "'" [Inv]])
      { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den ρ Init (stepAt b 0)) → (∀ k, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den ρ Inv (stepAt b k)) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  have imp : ∀ a b m, M.holds (M.den ρ (.op "=>" [a, b]) m) → M.holds (M.den ρ a m) → M.holds (M.den ρ b m) :=
    fun a b m h => holds_imp.1 (by rw [l _ (hρ _ (by decide))] at h; exact h)
  have conj : ∀ a b m, M.holds (M.den ρ (.op "/\\" [a, b]) m) ↔ M.holds (M.den ρ a m) ∧ M.holds (M.den ρ b m) :=
    fun a b m => by rw [l _ (hρ _ (by decide))]; exact holds_conj
  intro b h0 hb k
  induction k with
  | zero => exact imp _ _ _ (h1 _ _) h0
  | succ k ih =>
    have := imp _ _ _ (h2 _ _) ((conj _ _ _).2 ⟨(conj _ _ _).2 ⟨hJ b h0 hb k, ih⟩, by
      have := hb k; exact this⟩)
    rw [show M.den ρ (.op "'" [Inv]) { cur := b k, nxt := b (k + 1) } =
      M.prim "'" [M.den ρ Inv] { cur := b k, nxt := b (k + 1) } by rw [den, hρ _ (by decide)]; rfl] at this
    have e : M.prim "'" [M.den ρ Inv] { cur := b k, nxt := b (k + 1) } =
      M.den ρ Inv { cur := b (k + 1), nxt := b (k + 1), primed := true } := rfl
    rw [e, hI { cur := b (k + 1), nxt := b (k + 1), primed := true } (stepAt b (k + 1)) rfl] at this
    exact this

/-- A cited invariant's steps: where `J` holds at every step of every behavior of `Init /\ [][Next]_v`, and
`J /\ [Next]_v => A` is valid, `A` holds at every step. `A'` and `A` mean the same. -/
theorem box_of_inv {ρ : Scope U} {Init Next v J A A' : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\"], ρ.lookup o = none) (hA : M.den ρ A' = M.den ρ A)
    (hJ : ∀ b, M.holds (M.den ρ Init (stepAt b 0)) → (∀ k, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den ρ J (stepAt b k)))
    (h : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [J, .op "[A]_" [Next, v]], A']) { cur := s, nxt := t })) :
    ∀ b, M.holds (M.den ρ Init (stepAt b 0)) → (∀ k, M.holds (M.den ρ (.op "[A]_" [Next, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den ρ A (stepAt b k)) := by
  have l : ∀ o, ρ.lookup o = none → ∀ a b m, M.den ρ (.op o [a, b]) m = M.prim o [M.den ρ a, M.den ρ b] m :=
    fun o ho a b m => by rw [den, ho]; rfl
  have imp : ∀ a b m, M.holds (M.den ρ (.op "=>" [a, b]) m) → M.holds (M.den ρ a m) → M.holds (M.den ρ b m) :=
    fun a b m h => holds_imp.1 (by rw [l _ (hρ _ (by decide))] at h; exact h)
  have conj : ∀ a b m, M.holds (M.den ρ (.op "/\\" [a, b]) m) ↔ M.holds (M.den ρ a m) ∧ M.holds (M.den ρ b m) :=
    fun a b m => by rw [l _ (hρ _ (by decide))]; exact holds_conj
  intro b h0 hb k
  have := imp _ _ _ (h _ _) ((conj _ _ _).2 ⟨hJ b h0 hb k, hb k⟩)
  rw [hA] at this
  exact this

end Manyanlib.Ref.Spec.Model
