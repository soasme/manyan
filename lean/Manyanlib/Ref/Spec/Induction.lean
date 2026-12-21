import Manyanlib.Ref.Spec.Module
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
def actOps : List _root_.String := ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED"]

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
mentions no operator of actions, nor a definition with parameters, nor
one whose body `stateOkR?` does not hold of. -/
def stateOkR? : List (_root_.String × List _root_.String × Expr) → Expr → Bool
  | [], e => actOps.all fun a => !mentions? a e
  | (x, ps, d) :: R, e => (!mentions? x e || ps.isEmpty && stateOkR? R d) && stateOkR? R e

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
        simp only [List.lookup, beq_self_eq_true, hps, ite_true, Option.some.injEq] at hv
        subst hv
        exact den_state d (stateOkR?_sound hρ R d hd)
    · simp only [List.lookup, show (y == x) = false from beq_false_of_ne hyx]
      exact stateOkR?_sound hρ R e hR y hy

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

end Manyanlib.Ref.Spec.Model
