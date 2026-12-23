import Manyanlib.Ref.Open
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Ext
import Manyanlib.Ref.Graph

/-!
# Checking `F -+-> G`

`Model.whilePlus` decides `F -+-> G` (`WhilePlus`, `Open.lean`) of a
model's behaviors, for `F` and `G` conjunctions of state predicates,
`[]P` and `[][A]_v` (`parts`); of any other formula it says unknown.
Where it says holds, every run of the specification satisfies it
(`whilePlus_holds`); where it says violated, a fair behavior of the
specification does not (`whilePlus_violated`).

An atom's value at an unfinished next state, none of it given, is its
value on every step from the state (`sem_ext`): so a state predicate is
known without telling it from an action.
-/
namespace Manyanlib.Ref.While

/-- An atom of a step, with its environment. -/
abbrev A := Expr × Env

/-- The atom is true of the step. -/
def on (c : Ctx) (a : A) (s t : State) : Bool :=
  match atomOf c a s t with | .ok true => true | _ => false

/-- The atom's value on every step from `s`, where `s` alone gives it. -/
def at_ (c : Ctx) (a : A) (s : State) : Option Bool := (atomOf c a s []).toOption

/-- The atom is false of the step: it has a value, `FALSE`. One with no
value is neither true nor false here. -/
def off (c : Ctx) (a : A) (s t : State) : Bool :=
  match atomOf c a s t with | .ok false => true | _ => false

/-- The initial atoms and the atoms of every step of a conjunction of state
predicates, `[]P` and `[][A]_v`, definitions expanded. -/
def parts (c : Ctx) (ρ : Env) (e : Expr) (depth : Nat) : Option (List A × List A) :=
  if !temporal c ρ 64 e then some ([(e, ρ)], []) else
  if _h : depth > 1000 then none else
  match e with
  | .op "/\\" [a, g] => do
    let x ← parts c ρ a depth
    let y ← parts c ρ g depth
    pure (x.1 ++ y.1, x.2 ++ y.2)
  | .op "[]" [a] => if !temporal c ρ 64 a then some ([], [(a, ρ)]) else none
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => parts c ρ' d (depth + 1)
    | _ => none
  | _ => none
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; simp; omega)

/-- What `parts` says of a formula is what `TSat` says. -/
def Says (c : Ctx) (p : List A × List A) (τ : Nat → State) : Prop :=
  (∀ a ∈ p.1, on c a (τ 0) (τ 1) = true) ∧ ∀ a ∈ p.2, ∀ i, on c a (τ i) (τ (i + 1)) = true

theorem on_iff {c a s t} : on c a s t = true ↔ atomOf c a s t = .ok true := by
  unfold on; split <;> simp_all

theorem off_iff {c a s t} : off c a s t = true ↔ atomOf c a s t = .ok false := by
  unfold off; split <;> simp_all

theorem not_off_of_on {c a s t} (h : on c a s t = true) : off c a s t = false := by
  rw [on_iff] at h; simp [off, h]

theorem parts_sat (c : Ctx) : ∀ ρ e depth p, parts c ρ e depth = some p →
    ∀ τ : Nat → State, TSat c ρ e depth τ ↔ Says c p τ := by
  intro ρ e depth
  induction ρ, e, depth using parts.induct c with
  | case1 ρ e depth ht =>
    intro p h τ
    rw [parts.eq_def, ite_eq_left ht] at h; cases h
    rw [TSat.eq_def, ite_eq_left ht]; simp [Says, Atom, on_iff]
  | case2 ρ e depth ht hd =>
    intro p h; rw [parts.eq_def, ite_eq_right ht, dite_eq_left hd] at h; cases h
  | case3 ρ depth hd a g ht iha ihg =>
    intro p h τ
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h
    simp only [bind, Option.bind] at h
    cases hx : parts c ρ a depth with
    | none => rw [hx] at h; cases h
    | some x =>
    rw [hx] at h; dsimp only at h
    cases hy : parts c ρ g depth with
    | none => rw [hy] at h; cases h
    | some y =>
    rw [hy] at h; dsimp only [pure] at h
    cases h
    rw [TSat.eq_def, ite_eq_right ht, dite_eq_right hd]
    simp only [iha x hx, ihg y hy, Says, List.mem_append, or_imp, forall_and]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  | case4 ρ depth hd a ha ht =>
    intro p h τ
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h
    simp only [ite_eq_left ha, Option.some.injEq] at h; subst h
    rw [TSat.eq_def, ite_eq_right ht, dite_eq_right hd]
    have : ∀ b : Nat → State, TSat c ρ a depth b ↔ Atom c ρ a b := fun b => by rw [TSat.eq_def, ite_eq_left ha]
    simp only [this, Says, Atom, on_iff, List.not_mem_nil, false_imp_iff, implies_true, true_and,
      List.mem_singleton, forall_eq]
    exact Iff.rfl
  | case5 ρ depth hd a ha ht =>
    intro p h; rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [ite_eq_right ha] at h; cases h
  | case6 ρ depth hd x d ρ' hx ht ih =>
    intro p h τ
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [hx] at h
    rw [TSat.eq_def, ite_eq_right ht, dite_eq_right hd]; simp only [hx]; exact ih p h τ
  | case7 ρ depth hd x d ρ' hx ht ih =>
    intro p h τ
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [hx] at h
    rw [TSat.eq_def, ite_eq_right ht, dite_eq_right hd]; simp only [hx]; exact ih p h τ
  | case8 ρ depth hd x h1 h2 ht =>
    intro p
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd]
    show (match c.lookup ρ x with
      | some (.expr d ρ') | some (.op [] d ρ') => parts c ρ' d (depth + 1)
      | _ => none) = some p → _
    split
    · exact (h1 _ _ (by assumption)).elim
    · exact (h2 _ _ (by assumption)).elim
    · intro h; cases h
  | case9 ρ e depth ht hd h1 h2 h3 =>
    intro p
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd]
    split
    · exact (h1 _ _ rfl).elim
    · exact (h2 _ rfl).elim
    · exact (h3 _ rfl).elim
    · intro h; cases h

/-- A state predicate's value is its value on every step from the state. -/
theorem at_sound {w : World} {n : Nat} (hv : w.vars ≠ []) {a : A} {s : State} {b : Bool}
    (h : at_ (tie .exec w n) a s = some b) (t : State) : atomOf (tie .exec w n) a s t = .ok b := by
  have h' : atomOf (tie .exec w n) a s [] = .ok b := by
    revert h; unfold at_; cases atomOf (tie .exec w n) a s [] <;> simp [Except.toOption]
  have he : St.Ext w.vars (.mk s (some []) false) (.mk s (some t) false) :=
    .inr ⟨rfl, rfl, [], t, rfl, rfl, fun x v h => by simp at h, by
      cases hw : w.vars with
      | nil => exact absurd hw hv
      | cons x l => simp⟩
  have r := (tie_ext .exec w mono_exec n).ev _ _ he a.2 a.1
  unfold atomOf holds at h' ⊢
  cases hx : (tie .exec w n).ev (.mk s (some []) false) a.2 a.1 with
  | error e => rw [hx] at h'; cases h'
  | ok v =>
    rw [hx] at r h'
    have : (tie .exec w n).ev (.mk s (some t) false) a.2 a.1 = .ok v := by
      cases hy : (tie .exec w n).ev (.mk s (some t) false) a.2 a.1 with
      | error e => rw [hy] at r; cases r <;> contradiction
      | ok u => rw [hy] at r; cases r; rfl
    rw [this]; exact h'

/-!
## The two answers, of the atoms' values
-/

variable (c : Ctx) (F G : List A × List A)

/-- `F`'s first `n` states, `n > 0`, can be extended by stuttering. -/
def Stays (σ : Nat → State) (n : Nat) : Prop :=
  (∀ a ∈ F.1, at_ c a (σ 0) = some true) ∧ (∀ a ∈ F.2, ∀ i < n - 1, on c a (σ i) (σ (i + 1)) = true) ∧
    ∀ a ∈ F.2, on c a (σ (n - 1)) (σ (n - 1)) = true

/-- `G` is false of any behavior that begins with the states of `σ` up to the `k`th. -/
def Fails (σ : Nat → State) (k : Nat) : Prop :=
  (∃ a ∈ G.1, at_ c a (σ 0) = some false) ∨ (∃ a ∈ G.2, at_ c a (σ k) = some false) ∨
    ∃ a ∈ G.2, ∃ i < k, off c a (σ i) (σ (i + 1)) = true

/-- Stuttering after the `n`th state satisfies what `Stays` says. -/
theorem says_stutter {w : World} {d : Nat} (hv : w.vars ≠ []) {σ n}
    (h : Stays (tie .exec w d) F σ (n + 1)) : Says (tie .exec w d) F fun i => σ (min i n) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Nat.add_sub_cancel] at h2 h3
  refine ⟨fun a ha => ?_, fun a ha i => ?_⟩
  · simp only [Nat.zero_min]; exact on_iff.2 (at_sound hv (h1 a ha) _)
  · by_cases hi : i < n
    · simp only [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left (show i + 1 ≤ n by omega)]
      exact h2 a ha i hi
    · simp only [Nat.min_eq_right (show n ≤ i by omega), Nat.min_eq_right (show n ≤ i + 1 by omega)]
      exact h3 a ha

/-- A prefix on which `F` stays and after which `G` fails refutes
`F -+-> G`, however the behavior goes on. -/
theorem not_whilePlus {w : World} {d : Nat} (hv : w.vars ≠ []) {ρ f g depth}
    (hf : parts (tie .exec w d) ρ f depth = some F) (hg : parts (tie .exec w d) ρ g depth = some G)
    {σ : Nat → State} (hs : ∀ i, State.Of w.vars (σ i)) {k : Nat}
    (hF : match k with
      | 0 => ∃ s, State.Of w.vars s ∧ Stays (tie .exec w d) F (fun _ => s) 1
      | n + 1 => Stays (tie .exec w d) F σ (n + 1))
    (hG : Fails (tie .exec w d) G σ k) : ¬ WhilePlus (tie .exec w d) ρ f g depth σ := by
  intro ⟨_, h⟩
  have hw : (tie Oracle.exec w d).w = w := by cases d <;> rfl
  have pF : PrefixSat (tie .exec w d) ρ f depth k σ := by
    unfold PrefixSat; rw [hw]
    cases k with
    | zero =>
      obtain ⟨s, hs', h⟩ := hF
      exact ⟨fun _ => s, fun _ => hs', fun i hi => absurd hi (Nat.not_lt_zero _),
        (parts_sat _ _ _ _ _ hf _).2 (says_stutter F (n := 0) hv h)⟩
    | succ n =>
      exact ⟨_, fun i => hs _, fun i hi => by simp only [Nat.min_eq_left (show i ≤ n by omega)],
        (parts_sat _ _ _ _ _ hf _).2 (says_stutter F hv hF)⟩
  obtain ⟨τ, _, heq, hsat⟩ := h k pF
  obtain ⟨g1, g2⟩ := (parts_sat _ _ _ _ _ hg _).1 hsat
  have e0 : τ 0 = σ 0 := heq 0 (by omega)
  have no : ∀ {a : A} {s t}, at_ (tie .exec w d) a s = some false → on (tie .exec w d) a s t = true → False :=
    fun {a s t} h1 h2 => by
      rw [on_iff, at_sound hv h1 t] at h2; cases h2
  rcases hG with ⟨a, ha, h⟩ | ⟨a, ha, h⟩ | ⟨a, ha, i, hi, h⟩
  · exact no h (e0 ▸ g1 a ha)
  · exact no h (heq k (by omega) ▸ g2 a ha k)
  · have := g2 a ha i
    rw [heq i (by omega), heq (i + 1) (by omega), on_iff] at this
    rw [off_iff, this] at h; cases h

/-- What a set of states `R` closed under `F`'s steps shows: `G` holds
one step longer than `F`, on every run of `next`. -/
structure Closed (init : List State) (next : State → List State) (R : State → Prop) : Prop where
  initial : ∀ s ∈ init, (∀ a ∈ G.1, at_ c a s = some true) ∧ (∀ a ∈ G.2, on c a s s = true)
  start : ∀ s ∈ init, (∀ a ∈ F.1, at_ c a s ≠ some false) → R s
  closed : ∀ s, R s → ∀ t ∈ next s, (∀ a ∈ F.2, off c a s t = false) → R t
  keeps : ∀ s, R s → (∀ a ∈ F.2, at_ c a s ≠ some false) → ∀ t ∈ next s,
    ∀ a ∈ G.2, on c a s t = true ∧ on c a t t = true

theorem whilePlus_of_closed {w : World} {d : Nat} (hv : w.vars ≠ []) {ρ f g depth}
    (hf : parts (tie .exec w d) ρ f depth = some F) (hg : parts (tie .exec w d) ρ g depth = some G)
    {init next R} (hc : Closed (tie .exec w d) F G init next R)
    (hinit : ∀ s ∈ init, State.Of w.vars s) (hstates : ∀ s, R s → ∀ t ∈ next s, State.Of w.vars t)
    {σ : Nat → State} (h0 : σ 0 ∈ init)
    (hn : ∀ k, σ (k + 1) ∈ next (σ k)) : WhilePlus (tie .exec w d) ρ f g depth σ := by
  have hw : (tie Oracle.exec w d).w = w := by cases d <;> rfl
  have no : ∀ {a : A} {s t}, on (tie .exec w d) a s t = true → at_ (tie .exec w d) a s ≠ some false :=
    fun {a s t} h1 h2 => by rw [on_iff, at_sound hv h2 t] at h1; cases h1
  -- `G`'s atoms, where `F`'s first `n` states are not yet refuted
  have key : ∀ τ : Nat → State, Says (tie .exec w d) F τ → ∀ n, (∀ i < n, τ i = σ i) →
      (∀ a ∈ G.2, ∀ i < n, on (tie .exec w d) a (σ i) (σ (i + 1)) = true) ∧
      ∀ a ∈ G.2, on (tie .exec w d) a (σ n) (σ n) = true := by
    intro τ ⟨t1, t2⟩ n heq
    cases n with
    | zero => exact ⟨fun _ _ i hi => absurd hi (Nat.not_lt_zero _), (hc.initial _ h0).2⟩
    | succ m =>
      have hstart : R (σ 0) := hc.start _ h0 fun a ha => no (heq 0 (by omega) ▸ t1 a ha)
      have good : ∀ i < m, ∀ a ∈ F.2, on (tie .exec w d) a (σ i) (σ (i + 1)) = true := fun i hi a ha => by
        have := t2 a ha i; rwa [heq i (by omega), heq (i + 1) (by omega)] at this
      have inR : ∀ i ≤ m, R (σ i) := by
        intro i
        induction i with
        | zero => exact fun _ => hstart
        | succ i ih => exact fun hi => hc.closed _ (ih (by omega)) _ (hn i) fun a ha => not_off_of_on (good i (by omega) a ha)
      have live : ∀ i ≤ m, ∀ a ∈ F.2, at_ (tie .exec w d) a (σ i) ≠ some false := fun i hi a ha => by
        have := t2 a ha i; rw [heq i (by omega)] at this; exact no this
      have step : ∀ i ≤ m, ∀ a ∈ G.2, on (tie .exec w d) a (σ i) (σ (i + 1)) = true ∧
          on (tie .exec w d) a (σ (i + 1)) (σ (i + 1)) = true := fun i hi =>
        hc.keeps _ (inR i hi) (live i hi) _ (hn i)
      exact ⟨fun a ha i hi => (step i (by omega) a ha).1, fun a ha => (step m (by omega) a ha).2⟩
  have init1 : ∀ t, ∀ a ∈ G.1, on (tie .exec w d) a (σ 0) t = true := fun t a ha =>
    on_iff.2 (at_sound hv ((hc.initial _ h0).1 a ha) t)
  refine ⟨fun hF => ?_, fun n hpre => ?_⟩
  · have sF := (parts_sat _ _ _ _ _ hf _).1 hF
    exact (parts_sat _ _ _ _ _ hg _).2 ⟨init1 _, fun a ha i => (key σ sF (i + 1) fun _ _ => rfl).1 a ha i (by omega)⟩
  · obtain ⟨τ, _, heq, hsat⟩ := hpre
    have sF := (parts_sat _ _ _ _ _ hf _).1 hsat
    have ⟨k1, k2⟩ := key τ sF n heq
    have hs : ∀ i ≤ n, State.Of w.vars (σ i) := by
      intro i hi
      cases i with
      | zero => exact hinit _ h0
      | succ i =>
        obtain ⟨t1, t2⟩ := sF
        have inR : ∀ j ≤ i, R (σ j) := by
          intro j
          induction j with
          | zero => exact fun _ => hc.start _ h0 fun a ha => no (heq 0 (by omega) ▸ t1 a ha)
          | succ j ih =>
            intro hj
            refine hc.closed _ (ih (by omega)) _ (hn j) fun a ha => ?_
            have := t2 a ha j; rw [heq j (by omega), heq (j + 1) (by omega)] at this; exact not_off_of_on this
        exact hstates _ (inR i (Nat.le_refl _)) _ (hn i)
    refine ⟨fun i => σ (min i n), by rw [hw]; exact fun i => hs _ (Nat.min_le_right ..),
      fun i hi => by simp only [Nat.min_eq_left (show i ≤ n by omega)],
      (parts_sat _ _ _ _ _ hg _).2 ⟨fun a ha => by simp only [Nat.zero_min]; exact init1 _ a ha, fun a ha i => ?_⟩⟩
    by_cases hi : i < n
    · simp only [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left (show i + 1 ≤ n by omega)]
      exact k1 a ha i hi
    · simp only [Nat.min_eq_right (show n ≤ i by omega), Nat.min_eq_right (show n ≤ i + 1 by omega)]
      exact k2 a ha

/-!
## The checker

The search is not proved: what it finds is checked (`holdsCert`,
`lassoCert`), and the theorems are of the checks.
-/

/-- A state of TLA⁺ with nothing kept unevaluated: one key each. -/
def sound (vars : List String) (s : State) : Bool := s.plain vars && s.canonical && s.apart

/-- `l` has the state `t`. -/
def has (vars : List String) (l : List State) (t : State) : Bool :=
  sound vars t && l.any fun s => sound vars s && stateKey s == stateKey t

theorem sound_of {vars s} (h : sound vars s = true) : State.Of vars s := by
  simp only [sound, State.plain, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.2, h.2⟩

theorem has_mem {vars l t} (h : has vars l t = true) : t ∈ l ∧ State.Of vars t := by
  simp only [has, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨ht, s, hs, hs', hk⟩ := h
  refine ⟨?_, sound_of ht⟩
  simp only [sound, State.plain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht hs'
  rw [stateKey_inj (hs'.1.1.1.trans ht.1.1.1.symm) hs'.1.1.2 ht.1.1.2 hk] at hs
  exact hs

/-- A step of the specification, as `successors` gives them. -/
def stepTo (md : Model) (s t : State) : M Bool := do
  pure (has md.c.w.vars (← md.successors s).1 t)

/-- `F`'s first `n + 1` states can be extended by stuttering. -/
def staysB (c : Ctx) (F : List A × List A) (σ : Nat → State) (n : Nat) : Bool :=
  F.1.all (fun a => at_ c a (σ 0) == some true) &&
  F.2.all (fun a => (List.range n).all fun i => on c a (σ i) (σ (i + 1))) &&
  F.2.all (fun a => on c a (σ n) (σ n))

theorem stays_of {c F σ n} (h : staysB c F σ n = true) : Stays c F σ (n + 1) := by
  simp only [staysB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at h
  exact ⟨h.1.1, by simpa using h.1.2, by simpa using h.2⟩

def failsB (c : Ctx) (G : List A × List A) (σ : Nat → State) (k : Nat) : Bool :=
  G.1.any (fun a => at_ c a (σ 0) == some false) || G.2.any (fun a => at_ c a (σ k) == some false) ||
  G.2.any (fun a => (List.range k).any fun i => off c a (σ i) (σ (i + 1)))

theorem fails_of {c G σ k} (h : failsB c G σ k = true) : Fails c G σ k := by
  simp only [failsB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_range] at h
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- `R` shows `F -+-> G` of every run: what `Closed` asks of it. And each
atom of `F` has a value wherever it is followed, or the answer is unknown:
`TSat` reads no value as false, which would cut `F` short. -/
def holdsCert (md : Model) (F G : List A × List A) (init R : List State) : M Bool := do
  let c := md.c
  let vars := c.w.vars
  if !init.all (fun s => sound vars s && G.1.all (fun a => at_ c a s == some true) &&
      G.2.all (fun a => on c a s s) && F.1.all (fun a => (at_ c a s).isSome) && (F.1.any (fun a => at_ c a s == some false) || has vars R s)) then
    return false
  R.allM fun s => do
    let ts := (← md.successors s).1
    let live := F.2.all fun a => !(at_ c a s == some false)
    pure (ts.all fun t => sound vars t && F.2.all (fun a => on c a s t || off c a s t) &&
      (!(F.2.all fun a => !off c a s t) || has vars R t) &&
      (!live || G.2.all fun a => on c a s t && on c a t t))

/-- A lasso of the specification, fair, whose first states refute
`F -+-> G` after `k` of them; `w` a state of `F`, for `k = 0`. -/
def lassoCert (md : Model) (F G : List A × List A) (init trace : List State) (j k : Nat) (w : State) :
    M Bool :=
  if h : j < trace.length then do
    let vars := md.c.w.vars
    if !(← accepts (fun s => pure (has vars init s)) (stepTo md) trace) then return false
    if !(← stepTo md (trace[trace.length - 1]'(by omega)) trace[j]) then return false
    if !(← holdsOnLasso md.atom trace j h (md.fairness.foldl Ltl.and Ltl.tt) 0) then return false
    let σ := lasso trace j h
    pure (failsB md.c G σ k && match k with
      | 0 => sound vars w && staysB md.c F (fun _ => w) 0
      | n + 1 => staysB md.c F σ n)
  else pure false

theorem stepTo_ok {md s t} (h : stepTo md s t = .ok true) :
    (∃ ts x, md.successors s = .ok (ts, x) ∧ t ∈ ts) ∧ State.Of md.c.w.vars t := by
  unfold stepTo at h
  cases hs : md.successors s with
  | error e => rw [hs] at h; cases h
  | ok r =>
    rw [hs] at h
    have h' := Except.ok.inj h
    exact ⟨⟨r.1, r.2, rfl, (has_mem h').1⟩, (has_mem h').2⟩

/-- The successors ref finds of `s`; none, where it finds no answer. -/
def nextOf (md : Model) (s : State) : List State := match md.successors s with | .ok r => r.1 | .error _ => []

theorem nextOf_step {md : Model} {init s t} (h : (searched md.successors init).step s t) : t ∈ nextOf md s := by
  obtain ⟨ts, x, e, ht⟩ := h; simp only [nextOf, e]; exact ht

/-- What `holdsCert` checks: `R` is closed (`Closed`), of states of the
variables. -/
theorem holdsCert_closed {md : Model} {F G init R} (h : holdsCert md F G init R = .ok true) :
    Closed md.c F G init (nextOf md) (· ∈ R) ∧ (∀ s ∈ init, State.Of md.c.w.vars s) ∧
      ∀ s ∈ R, ∀ t ∈ nextOf md s, State.Of md.c.w.vars t := by
  unfold holdsCert at h
  dsimp only at h
  split at h
  · cases h
  next hi =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq] at hi
  have each : ∀ s ∈ R, ∃ ts x, md.successors s = .ok (ts, x) ∧ ∀ t ∈ ts,
      sound md.c.w.vars t = true ∧ ((F.2.all fun a => !off md.c a s t) = true → has md.c.w.vars R t = true) ∧
      ((F.2.all fun a => !(at_ md.c a s == some false)) = true →
        (G.2.all fun a => on md.c a s t && on md.c a t t) = true) := by
    intro s hs
    have := allM_true h s hs
    cases e : md.successors s with
    | error e' => rw [e] at this; cases this
    | ok r =>
      rw [e] at this
      have := Except.ok.inj this
      refine ⟨r.1, r.2, rfl, fun t ht => ?_⟩
      have := List.all_eq_true.1 this t ht
      simp only [Bool.and_eq_true, Bool.or_eq_true] at this
      refine ⟨this.1.1.1, fun hF => this.1.2.resolve_left (by simp [hF]), fun hl => this.2.resolve_left (by simp [hl])⟩
  have ofNext : ∀ s ∈ R, ∀ t ∈ nextOf md s, sound md.c.w.vars t = true ∧
      ((F.2.all fun a => !off md.c a s t) = true → has md.c.w.vars R t = true) ∧
      ((F.2.all fun a => !(at_ md.c a s == some false)) = true →
        (G.2.all fun a => on md.c a s t && on md.c a t t) = true) := by
    intro s hs t ht
    obtain ⟨ts, x, e, h⟩ := each s hs
    simp only [nextOf, e] at ht; exact h t ht
  refine ⟨⟨fun s hs => ?_, fun s hs hF => ?_, fun s hs t ht hF => ?_, fun s hs hl t ht a ha => ?_⟩,
    fun s hs => sound_of (hi s hs).1.1.1.1, fun s hs t ht => sound_of (ofNext s hs t ht).1⟩
  · exact ⟨(hi s hs).1.1.1.2, (hi s hs).1.1.2⟩
  · rcases (hi s hs).2 with ⟨a, ha, h⟩ | h
    · exact absurd h (hF a ha)
    · exact (has_mem h).1
  · exact (has_mem ((ofNext s hs t ht).2.1 (List.all_eq_true.2 fun a ha => by simp [hF a ha]))).1
  · have := (ofNext s hs t ht).2.2 (List.all_eq_true.2 fun a ha => by simp [hl a ha])
    simpa using List.all_eq_true.1 this a ha

theorem holdsCert_sound {md : Model} {w d} (hc : md.c = tie .exec w d) (hv : w.vars ≠ []) {ρ f g F G}
    (hf : parts md.c ρ f 0 = some F) (hg : parts md.c ρ g 0 = some G) {init R}
    (h : holdsCert md F G init R = .ok true) {σ : Nat → State} (h0 : σ 0 ∈ init)
    (hn : ∀ k, (searched md.successors init).step (σ k) (σ (k + 1))) : WhilePlus md.c ρ f g 0 σ := by
  have hw : md.c.w = w := by rw [hc]; cases d <;> rfl
  obtain ⟨hcl, hinit, hstates⟩ := holdsCert_closed h
  rw [hc] at hf hg hcl ⊢
  exact whilePlus_of_closed F G hv hf hg hcl (fun s hs => hw ▸ hinit s hs) (fun s hs t ht => hw ▸ hstates s hs t ht)
    h0 fun k => nextOf_step (hn k)

/-- What `lassoCert` checks: the lasso is a fair run of the
specification, of states of the variables, on whose first states `F`
stays and after which `G` fails. -/
theorem lassoCert_parts {md : Model} {F G init trace j k s}
    (h : lassoCert md F G init trace j k s = .ok true) :
    ∃ hj : j < trace.length, lasso trace j hj 0 ∈ init ∧
      (∀ i, (searched md.successors init).step (lasso trace j hj i) (lasso trace j hj (i + 1))) ∧
      (∀ i, sound md.c.w.vars (lasso trace j hj i) = true) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (evalAtoms md.atom) (lasso trace j hj) ∧
      Fails md.c G (lasso trace j hj) k ∧ match k with
      | 0 => ∃ s, sound md.c.w.vars s = true ∧ Stays md.c F (fun _ => s) 1
      | n + 1 => Stays md.c F (lasso trace j hj) (n + 1) := by
  unfold lassoCert at h
  split at h
  case isFalse => cases h
  next hj =>
  obtain ⟨acc, hacc, h⟩ := bind_ok h
  cases acc; · cases h
  obtain ⟨last, hlast, h⟩ := bind_ok h
  cases last; · cases h
  obtain ⟨fair, hfair, h⟩ := bind_ok h
  cases fair; · cases h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure, Except.pure, Except.ok.injEq,
    Bool.and_eq_true] at h
  obtain ⟨h0, hsteps, hat⟩ := lasso_steps hj hacc hlast
  have h0' : has md.c.w.vars init (lasso trace j hj 0) = true := Except.ok.inj h0
  have hsound : ∀ {t} {l : List State}, has md.c.w.vars l t = true → sound md.c.w.vars t = true := fun h => by
    simp only [has, Bool.and_eq_true] at h; exact h.1
  refine ⟨hj, (has_mem h0').1, fun i => (stepTo_ok (hsteps i)).1, fun i => ?_, ?_, fails_of h.1, ?_⟩
  · cases i with
    | zero => exact hsound h0'
    | succ i =>
      have := hsteps i; unfold stepTo at this
      cases hs : md.successors (lasso trace j hj i) with
      | error e => rw [hs] at this; cases this
      | ok r => rw [hs] at this; exact hsound (Except.ok.inj this)
  · have := (holdsOnLasso_iff hj _ (by omega) hfair).2 rfl
    simpa only [Nat.zero_add] using this
  · have h2 := h.2
    cases k with
    | zero =>
      simp only [Bool.and_eq_true] at h2
      exact ⟨s, h2.1, stays_of h2.2⟩
    | succ n => exact stays_of h2

theorem lassoCert_sound {md : Model} {w d} (hc : md.c = tie .exec w d) (hv : w.vars ≠ []) {ρ f g F G}
    (hf : parts md.c ρ f 0 = some F) (hg : parts md.c ρ g 0 = some G) {init trace j k s}
    (h : lassoCert md F G init trace j k s = .ok true) :
    ∃ σ : Nat → State, σ 0 ∈ init ∧ (∀ i, (searched md.successors init).step (σ i) (σ (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (evalAtoms md.atom) σ ∧ ¬ WhilePlus md.c ρ f g 0 σ := by
  have hw : md.c.w = w := by rw [hc]; cases d <;> rfl
  obtain ⟨hj, h0, hsteps, hsound, hfair, hG, hF⟩ := lassoCert_parts h
  rw [hw] at hsound hF
  refine ⟨lasso trace j hj, h0, hsteps, hfair, ?_⟩
  rw [hc] at hf hg hG hF ⊢
  refine not_whilePlus F G hv hf hg (fun i => sound_of (hsound i)) (k := k) ?_ hG
  cases k with
  | zero => obtain ⟨s, hs, h⟩ := hF; exact ⟨s, sound_of hs, h⟩
  | succ n => exact hF

/-! The search. -/

/-- The states `F`'s steps reach, each with the one before it, breadth first. -/
def reach (md : Model) (F : List A × List A) (init : List State) : M (Array (State × Option Nat)) := do
  let c := md.c
  let starts := init.filter fun s => F.1.all fun a => !(at_ c a s == some false)
  let mut seen : Std.HashSet (List (List Int)) := {}
  let mut found : Array (State × Option Nat) := #[]
  for s in starts do
    if !seen.contains (stateKey s) then
      seen := seen.insert (stateKey s)
      found := found.push (s, none)
  let mut i := 0
  for _ in [0:1000000] do
    if h : i < found.size then
      let s := found[i].1
      for t in (← md.successors s).1 do
        if (F.2.all fun a => !off c a s t) && !seen.contains (stateKey t) then
          seen := seen.insert (stateKey t)
          found := found.push (t, some i)
      i := i + 1
    else return found
  unknown "too many states"

/-- The states from an initial one to the `i`th found. -/
def pathOf (found : Array (State × Option Nat)) : Nat → Nat → List State
  | 0, _ => []
  | fuel + 1, i => match found[i]? with
    | some (s, some p) => pathOf found fuel p ++ [s]
    | some (s, none) => [s]
    | none => []

/-- A lasso of the specification that begins with `pre` and is fair: the
tableau's, from the last state of `pre`; else `pre` stuttering. -/
def fairLasso (md : Model) (g : Graph) (pre : List State) : M (List State × Nat) := do
  let some last := pre.getLast? | unknown "no states"
  if md.fairness.isEmpty then return (pre, pre.length - 1)
  let some at' := g.states.findIdx? (stateKey · == stateKey last) | unknown "a state outside the graph"
  let some (run, j) ← satisfiable md.c { g with init := [at'] } (md.fairness.foldl Ltl.and Ltl.tt)
    | unknown "no fair behavior continues the states that refute it"
  pure (pre ++ (run.map (g.states[·]!)).drop 1, pre.length - 1 + j)

inductive Answer where
  | holds
  | violated (trace : List State) (loop : Nat) (after : Nat)

/-- A behavior that may refute `F -+-> G`: a lasso, where it goes back
to, the number of its states `F` is true of, and a state of `F`. -/
abbrev Candidate := List State × Nat × Nat × State

/-- The prefixes `holdsCert` fails on, the shortest first, each as a fair
lasso. Not proved: `lassoCert` checks each. -/
def candidates (md : Model) (F G : List A × List A) (init : List State)
    (found : Array (State × Option Nat)) : M (List Candidate) := do
  let c := md.c
  let gr := graph (← md.explore).1
  -- a state of `F` among all the specification reaches: `F` need not be true of a run to be satisfiable
  let witness := (init ++ gr.states.toList).find? fun s => sound c.w.vars s && staysB c F (fun _ => s) 0
  let mut tries : List (List State × Nat × State) := []
  if let some w := witness then
    for s in init do
      if failsB c G (fun _ => s) 0 then tries := tries ++ [([s], 0, w)]
  for i in [0:found.size] do
    let pre := pathOf found (found.size + 1) i
    let some s := pre.getLast? | pure ()
    for t in (← md.successors s).1 do
      let p := pre ++ [t]
      let σ := fun n => p[min n (p.length - 1)]!
      if staysB c F σ (pre.length - 1) && failsB c G σ pre.length then
        tries := tries ++ [(p, pre.length, s)]
  pure <| tries.filterMap fun (p, k, w) => match fairLasso md gr p with
    | .ok (trace, j) => some (trace, j, k, w)
    | .error _ => none

/-- The first candidate that checks. -/
def certified (md : Model) (F G : List A × List A) (init : List State) : List Candidate → M Answer
  | [] => unknown "manyan-sem can neither prove -+-> nor find a behavior against it"
  | (trace, j, k, w) :: rest => do
    if ← lassoCert md F G init trace j k w then pure (.violated trace j k)
    else certified md F G init rest

/-- `F -+-> G` of the model's specification. -/
def check (md : Model) (ρ : Env) (f g : Expr) : M Answer :=
  if md.c.w.vars.isEmpty then unknown "-+-> of no variables" else
  if !(md.constraints.isEmpty && md.actionConstraints.isEmpty) then unknown "-+-> with a CONSTRAINT" else
  match parts md.c ρ f 0, parts md.c ρ g 0 with
  | some F, some G => do
    let init := (← md.initial).1
    let found ← reach md F init
    if ← holdsCert md F G init (found.toList.map (·.1)) then pure .holds
    else certified md F G init (← candidates md F G init found)
  | _, _ => unknown "-+-> of other than state predicates, []P and [][A]_v"

theorem certified_sound {md F G init l r} (h : certified md F G init l = .ok r) :
    ∃ trace j k w, r = .violated trace j k ∧ lassoCert md F G init trace j k w = .ok true := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨trace, j, k, w⟩ := x
    unfold certified at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases b
    · exact ih h
    · cases h; exact ⟨trace, j, k, w, rfl, hb⟩

/-- What `check` checked: `F` and `G` read by `parts`, of a model with
variables and no constraints, and the certificate of its answer. -/
theorem check_cert {md : Model} {ρ f g r} (h : check md ρ f g = .ok r) :
    md.c.w.vars ≠ [] ∧ md.constraints = [] ∧ md.actionConstraints = [] ∧
    ∃ F G init outside, parts md.c ρ f 0 = some F ∧ parts md.c ρ g 0 = some G ∧
      md.initial = .ok (init, outside) ∧ match r with
      | .holds => ∃ R, holdsCert md F G init R = .ok true
      | .violated trace j k => ∃ s, lassoCert md F G init trace j k s = .ok true := by
  unfold check at h
  split at h; · cases h
  next hv =>
  split at h; · cases h
  next hk =>
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.isEmpty_iff] at hk
  split at h
  case h_2 => cases h
  next F G hf hg =>
  obtain ⟨⟨init, outside⟩, hi, h⟩ := bind_ok h
  obtain ⟨found, _, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  refine ⟨fun e => hv (by rw [e]; rfl), hk.1, hk.2, F, G, init, outside, hf, hg, hi, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨l, _, h⟩ := bind_ok h
    obtain ⟨trace, j, k, s, rfl, hs⟩ := certified_sound h
    exact ⟨s, hs⟩
  · cases h
    exact ⟨_, hb⟩

/-- Where `check` says `F -+-> G` holds, it holds of every run of the
specification, as `WhilePlus` defines it; where it says violated, a fair
run does not satisfy it. -/
theorem check_sound {md : Model} {w d} (hc : md.c = tie .exec w d) {ρ f g r}
    (h : check md ρ f g = .ok r) :
    ∃ init outside, md.initial = .ok (init, outside) ∧ match r with
    | .holds => ∀ σ : Nat → State, σ 0 ∈ init →
        (∀ k, (searched md.successors init).step (σ k) (σ (k + 1))) → WhilePlus md.c ρ f g 0 σ
    | .violated .. => ∃ σ : Nat → State, σ 0 ∈ init ∧
        (∀ k, (searched md.successors init).step (σ k) (σ (k + 1))) ∧
        (md.fairness.foldl Ltl.and Ltl.tt).Sat (evalAtoms md.atom) σ ∧ ¬ WhilePlus md.c ρ f g 0 σ := by
  have hw : md.c.w = w := by rw [hc]; cases d <;> rfl
  obtain ⟨hv, -, -, F, G, init, outside, hf, hg, hi, hr⟩ := check_cert h
  have hv : w.vars ≠ [] := hw ▸ hv
  refine ⟨init, outside, hi, ?_⟩
  cases r with
  | holds => obtain ⟨R, hb⟩ := hr; exact fun σ h0 hn => holdsCert_sound hc hv hf hg hb h0 hn
  | violated trace j k => obtain ⟨s, hs⟩ := hr; exact lassoCert_sound hc hv hf hg hs

/-! ## In a verdict -/

/-- `F` and `G` of a property that is `F -+-> G`, a definition's name
followed (at most `fuel` of them). -/
def arrow (c : Ctx) : Nat → Env → Expr → Option (Env × Expr × Expr)
  | _, ρ, .op "-+->" [f, g] => some (ρ, f, g)
  | fuel + 1, ρ, .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => arrow c fuel ρ' d
    | _ => none
  | _, _, _ => none

/-- `v` with each property that is `F -+-> G` answered by `check`
(`check_sound`): the tableau's formulas cannot say it. -/
def verdict (md : Model) (v : Verdict) : Verdict :=
  { v with properties := v.properties.map fun (x, a) =>
      match (md.properties.lookup x).bind (arrow md.c 100 []) with
      | some (ρ, f, g) => (x, outcome do
          match ← check md ρ f g with
          | .holds => pure true
          | .violated .. => pure false)
      | none => (x, a) }

end Manyanlib.Ref.While
