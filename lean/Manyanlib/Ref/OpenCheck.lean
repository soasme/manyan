import Manyanlib.Ref.Open
import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Mono
import Manyanlib.Ref.Ext
import Manyanlib.Ref.Graph

/-!
# Checking `F -+-> G`

`check` decides `F -+-> G` (`WhilePlus`, `Open.lean`) of a model's
behaviors, for `F` and `G` conjunctions of state predicates, `[]P` and
`[][A]_v` (`parts`); of any other formula it says unknown. What it checks
is here (`check_cert`, `holdsCert_closed`, `lassoCert_parts`); that its
answers are right of the specification's behaviors in every model, in
`Spec/OpenRun.lean`.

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

theorem on_iff {c a s t} : on c a s t = true ↔ atomOf c a s t = .ok true := by
  unfold on; split <;> simp_all

theorem off_iff {c a s t} : off c a s t = true ↔ atomOf c a s t = .ok false := by
  unfold off; split <;> simp_all

theorem not_off_of_on {c a s t} (h : on c a s t = true) : off c a s t = false := by
  rw [on_iff] at h; simp [off, h]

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

/-- What a set of states `R` closed under `F`'s steps shows: `G` holds
one step longer than `F`, on every run of `next`. -/
structure Closed (init : List State) (next : State → List State) (R : State → Prop) : Prop where
  initial : ∀ s ∈ init, (∀ a ∈ G.1, at_ c a s = some true) ∧ (∀ a ∈ G.2, on c a s s = true)
  start : ∀ s ∈ init, (∀ a ∈ F.1, at_ c a s ≠ some false) → R s
  closed : ∀ s, R s → ∀ t ∈ next s, (∀ a ∈ F.2, off c a s t = false) → R t
  keeps : ∀ s, R s → (∀ a ∈ F.2, at_ c a s ≠ some false) → ∀ t ∈ next s,
    ∀ a ∈ G.2, on c a s t = true ∧ on c a t t = true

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

theorem has_mem {vars l t} (h : has vars l t = true) : t ∈ l := by
  simp only [has, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨ht, s, hs, hs', hk⟩ := h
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
one with no value would leave unknown whether `F` is cut short. -/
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
    ∃ ts x, md.successors s = .ok (ts, x) ∧ t ∈ ts := by
  unfold stepTo at h
  cases hs : md.successors s with
  | error e => rw [hs] at h; cases h
  | ok r =>
    rw [hs] at h
    have h' := Except.ok.inj h
    exact ⟨r.1, r.2, rfl, has_mem h'⟩

/-- The successors ref finds of `s`; none, where it finds no answer. -/
def nextOf (md : Model) (s : State) : List State := match md.successors s with | .ok r => r.1 | .error _ => []

theorem nextOf_step {md : Model} {init s t} (h : (searched md.successors init).step s t) : t ∈ nextOf md s := by
  obtain ⟨ts, x, e, ht⟩ := h; simp only [nextOf, e]; exact ht

/-- What `holdsCert` checks: `R` is closed (`Closed`). -/
theorem holdsCert_closed {md : Model} {F G init R} (h : holdsCert md F G init R = .ok true) :
    Closed md.c F G init (nextOf md) (· ∈ R) := by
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
  refine ⟨fun s hs => ?_, fun s hs hF => ?_, fun s hs t ht hF => ?_, fun s hs hl t ht a ha => ?_⟩
  · exact ⟨(hi s hs).1.1.1.2, (hi s hs).1.1.2⟩
  · rcases (hi s hs).2 with ⟨a, ha, h⟩ | h
    · exact absurd h (hF a ha)
    · exact has_mem h
  · exact has_mem ((ofNext s hs t ht).2.1 (List.all_eq_true.2 fun a ha => by simp [hF a ha]))
  · have := (ofNext s hs t ht).2.2 (List.all_eq_true.2 fun a ha => by simp [hl a ha])
    simpa using List.all_eq_true.1 this a ha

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
  refine ⟨hj, has_mem h0', fun i => stepTo_ok (hsteps i), fun i => ?_, ?_, fails_of h.1, ?_⟩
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

/-! ## In a verdict -/

/-- `F` and `G` of a property that is `F -+-> G`, a definition's name
followed (at most `fuel` of them). -/
def arrow (c : Ctx) : Nat → Env → Expr → Option (Env × Expr × Expr)
  | _, ρ, .op "-+->" [f, g] => some (ρ, f, g)
  | fuel + 1, ρ, .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => arrow c fuel ρ' d
    | _ => none
  | _, _, _ => none

/-- Whether `ref model` says the property `g` holds: no state or step it
checks as it finds them violates it (`boxViolates`), and the search of
the product finds no fair violation (`Model.violatedIn`). -/
def propertyHolds (md : Model) (g : Expr) : M Bool := do
  let (levels, outside) ← md.explore
  if ← boxViolates md.c (md.found levels outside) g then pure false
  else pure !(← md.violatedIn (graph levels) g)

/-- Where `g` holds, the search found no fair violation of it
(`Model.violatedIn_false`). -/
theorem propertyHolds_true {md : Model} {g} (h : propertyHolds md g = .ok true) :
    ∃ levels outside, md.explore = .ok (levels, outside) ∧ md.violatedIn (graph levels) g = .ok false := by
  unfold propertyHolds at h
  obtain ⟨⟨levels, outside⟩, hx, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  refine ⟨levels, outside, hx, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨v, hv, h⟩ := bind_ok h
    cases v
    · exact hv
    · cases h
  · simp only [ite_true, pure, Except.pure, Except.ok.injEq] at h; cases h

/-- `F -+-> G` of the model, whether it holds: `check`'s answer; where it
has none, that of `g` alone, which any behavior that satisfies it satisfies
`F -+-> G` with (`Spec.Model.model_whilePlus_of_property`), of any `F` and
with constraints. -/
def solve (md : Model) (ρ : Env) (f g : Expr) : M Bool :=
  match check md ρ f g with
  | .ok .holds => pure true
  | .ok (.violated ..) => pure false
  | .error e => if ρ.isEmpty && (propertyHolds md g).toOption == some true then pure true else .error e

/-- `v` with each property that is `F -+-> G` answered by `solve`
(`Spec.Model.model_whilePlus_holds`, `model_whilePlus_violated`,
`model_whilePlus_of_property`): the tableau's formulas cannot say it. -/
def verdict (md : Model) (v : Verdict) : Verdict :=
  { v with properties := v.properties.map fun (x, a) =>
      match (md.properties.lookup x).bind (arrow md.c 100 []) with
      | some (ρ, f, g) => (x, outcome (solve md ρ f g))
      | none => (x, a) }

end Manyanlib.Ref.While
