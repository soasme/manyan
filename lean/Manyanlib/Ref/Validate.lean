import Manyanlib.Ref.Trace
import Manyanlib.Ref.GenComplete

/-!
# Trace validation

`-validateTrace` asks whether a specification has a behavior whose states
are as a trace's have them, each naming some of the variables (`Event`).
Each state after the first is a step the model keeps from the one before:
a step of the next-state relation, as in TLC's trace validation, where
each event is an action.

The search is `explore` (`Manyanlib/Ref/Behavior.lean`) of the states paired with
their place in the trace: `(k, s)` is `s` as the trace's state `k` has it,
and its steps are the model's from `s` that the trace's state `k + 1` has.
Its levels are as many as the trace's states, from the first, that some
behavior has (`Model.followed_iff`).
-/
namespace Manyanlib.Ref

/-- A state of a trace: some of the variables, each with its value. -/
abbrev Event := List (String × Val)

/-- Whether `s` is as `e` has it: each variable `e` names has its value,
by `=`, which TLA⁺ may leave open (`{} = <<>>`) or decide where the
values are written apart (`"" = <<>>`). -/
def Model.fits (md : Model) (e : Event) (s : State) : M Bool :=
  allOf (e.map fun (x, v) => match s.lookup x with
    | some u => if u.enc == v.enc then pure true else md.c.eq u v
    | none => pure false)

/-- The states of an ITF trace, each with the variables it names. -/
def readEvents (md : Model) (vars : List String) (text : String) : M (List Event) := do
  let j ← match Lean.Json.parse text with
    | .ok j => pure j
    | .error why => undef s!"a trace that is not JSON: {why}"
  let models := md.c.w.defs.flatMap fun | (_, .val v) => v.models | _ => []
  let types : List (String × Ty) := match (j.getObjValD "#meta").getObjVal? "varTypes" with
    | .ok (.obj o) => o.toList.filterMap fun | (x, .str t) => some (x, Ty.ofString t) | _ => none
    | _ => []
  let .ok (.arr states) := j.getObjVal? "states" | undef "an ITF trace without states"
  states.toList.mapM fun
    | .obj o => do
      let fs ← (o.toList.filter (!·.1.startsWith "#")).mapM fun (x, v) => do
        if !vars.contains x then undef s!"a state naming {x}, which is not a variable"
        pure (x, Val.canon (← itfVal md.c models ((types.lookup x).getD .any) v))
      pure fs
    | _ => undef "a state that is not an object"

/-- The steps from `s` as the trace's state `k` has it: those the model
keeps from `s` that are steps of its next-state action `A` (of `[A]_v`),
and that its state `k + 1` has. -/
def Model.traceNext (md : Model) (trace : List Event) (p : Nat × State) : M (List (Nat × State) × Unit) :=
  match trace[p.1 + 1]?, md.next with
  | none, _ => pure ([], ())
  | some _, none => unknown "a specification without a next-state action [A]_v"
  | some e, some (a, ρ) =>
    md.successors p.2 >>= fun r => r.1.filterM (fun t => holds md.c p.2 (some t) ρ a) >>= fun ts =>
      ts.filterM (md.fits e) >>= fun ts => pure (ts.map (p.1 + 1, ·), ())

/-- The initial states as the trace's first state has them. -/
def Model.traceFirst (md : Model) (trace : List Event) (init : List State) : M (List (Nat × State)) :=
  match trace[0]? with
  | some e => (·.map (0, ·)) <$> init.filterM (md.fits e)
  | none => pure []

def traceKey (p : Nat × State) : Nat × List (List Int) := (p.1, stateKey p.2)

/-- How many of the trace's states, from the first, some behavior has. -/
def Model.followed (md : Model) (trace : List Event) : M Nat := do
  let (init, _) ← md.initial
  pure (← exploreFast traceKey (md.traceNext trace) (trace.length + 1) (← md.traceFirst trace init)).length

/-- The states that follow the trace one step further: the search of the
trace and a state after it that names no variable, at its last level;
the initial states, of no trace. -/
def Model.reachedNext (md : Model) (trace : List Event) : M (List State) := do
  let (init, _) ← md.initial
  let levels ← exploreFast traceKey (md.traceNext (trace ++ [[]])) ((trace ++ [[]]).length + 1)
    (← md.traceFirst (trace ++ [[]]) init)
  pure (match levels[trace.length]? with
    | some l => l.map (·.1.2)
    | none => [])

/-- `s` is state `k` of a behavior whose states to `k` are as the
trace's first `k + 1` have them: the first one of `init`, each next one
a step the model keeps and a step of its next-state action `A`, where
TLA⁺ would also have it stutter. -/
inductive Model.Follows (md : Model) (trace : List Event) (init : List State) : Nat → State → Prop
  | init {s e} : s ∈ init → trace[0]? = some e → md.fits e s = .ok true → Model.Follows md trace init 0 s
  | step {k s t ts o a ρ e} : Model.Follows md trace init k s → md.successors s = .ok (ts, o) → t ∈ ts →
      md.next = some (a, ρ) → holds md.c s (some t) ρ a = .ok true →
      trace[k + 1]? = some e → md.fits e t = .ok true → Model.Follows md trace init (k + 1) t

/-- A state that follows the trace to its state `k` ends a run of the
search's states: the first initial, each next a step it keeps of the
next-state action, each as the trace has it. -/
theorem Model.Follows.run {md : Model} {trace : List Event} {init : List State} {k s}
    (f : md.Follows trace init k s) :
    ∃ p : Nat → State, p k = s ∧ p 0 ∈ init ∧
      (∀ i < k, ∃ ts o a ρ, md.successors (p i) = .ok (ts, o) ∧ p (i + 1) ∈ ts ∧ md.next = some (a, ρ) ∧
        holds md.c (p i) (some (p (i + 1))) ρ a = .ok true) ∧
      ∀ i ≤ k, ∃ e, trace[i]? = some e ∧ md.fits e (p i) = .ok true := by
  induction f with
  | @init s e hs he hf =>
    exact ⟨fun _ => s, rfl, hs, fun i hi => absurd hi (by omega),
      fun i hi => ⟨e, by rw [show i = 0 by omega]; exact he, hf⟩⟩
  | @step k s t ts o a ρ e _ hs ht hnx hh he hf ih =>
    obtain ⟨p, hpk, h0, hst, hfit⟩ := ih
    refine ⟨fun i => if i = k + 1 then t else p i, by simp, by simpa using h0, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hik : i = k
      · subst hik
        exact ⟨ts, o, a, ρ, by simpa [hpk] using hs, by simpa using ht, hnx, by simpa [hpk] using hh⟩
      · obtain ⟨ts', o', a', ρ', h1, h2, h3, h4⟩ := hst i (by omega)
        have e1 : (if i = k + 1 then t else p i) = p i := if_neg (by omega)
        have e2 : (if i + 1 = k + 1 then t else p (i + 1)) = p (i + 1) := if_neg (by omega)
        exact ⟨ts', o', a', ρ', by dsimp only; rw [e1]; exact h1, by dsimp only; rw [e2]; exact h2, h3,
          by dsimp only; rw [e1, e2]; exact h4⟩
    · by_cases hik : i = k + 1
      · subst hik; exact ⟨e, he, by simpa using hf⟩
      · obtain ⟨e', h1, h2⟩ := hfit i (by omega)
        exact ⟨e', h1, by dsimp only; rw [if_neg hik]; exact h2⟩

section
variable {σ κ β : Type} [DecidableEq κ]

/-- Each level the search gives has a state. -/
theorem levels_ne {key : σ → κ} {next : σ → M (List σ × β)} :
    ∀ {fuel seen frontier out}, levels key next fuel seen frontier = .ok out →
      ∀ k < out.length, ∃ v, At out k v
  | _, _, [], out, h => by
    simp only [levels, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | 0, _, _ :: _, _, h => by simp [levels, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, seen, s :: ss, out, h => by
    simp only [levels, bind, Except.bind] at h
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i ls hls
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro k hk
    cases k with
    | zero =>
      have e := (visit_ok hl).1
      cases l with
      | nil => simp at e
      | cons v _ => exact ⟨v, at_cons_zero.2 (List.mem_cons_self ..)⟩
    | succ k =>
      obtain ⟨v, hv⟩ := levels_ne hls k (by simp at hk; omega)
      exact ⟨v, at_cons_succ.2 hv⟩

end

section
variable {md : Model} {trace : List Event} {init : List State} {first : List (Nat × State)}
  (hfirst : md.traceFirst trace init = .ok first)

/-- Each step of the search is to the trace's next state, by a step the
model keeps that is one of its next-state action. -/
theorem traceNext_out {p r} (h : md.traceNext trace p = .ok r) :
    ∀ q ∈ r.1, ∃ e ts o a ρ t, trace[p.1 + 1]? = some e ∧ md.successors p.2 = .ok (ts, o) ∧ t ∈ ts ∧
      md.next = some (a, ρ) ∧ holds md.c p.2 (some t) ρ a = .ok true ∧ md.fits e t = .ok true ∧ q = (p.1 + 1, t) := by
  intro q hq
  unfold Model.traceNext at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; cases hq
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · next e a ρ he hnx =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · next r' hr =>
      split at h
      · cases h
      · next us hus =>
        split at h
        · cases h
        · next vs hvs =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
          obtain ⟨ht, hf⟩ := (filterM_ok hvs t).1 ht
          obtain ⟨ht, hh⟩ := (filterM_ok hus t).1 ht
          exact ⟨e, r'.1, r'.2, a, ρ, t, he, hr, ht, hnx, hh, hf, rfl⟩

/-- And each such step, where the search's steps from `(k, s)` are known,
is one of them. -/
theorem traceNext_in {k s e ts o a ρ t r} (h : md.traceNext trace (k, s) = .ok r)
    (he : trace[k + 1]? = some e) (hs : md.successors s = .ok (ts, o)) (ht : t ∈ ts)
    (hnx : md.next = some (a, ρ)) (hh : holds md.c s (some t) ρ a = .ok true) (hf : md.fits e t = .ok true) :
    (k + 1, t) ∈ r.1 := by
  unfold Model.traceNext at h
  simp only [he, hnx, hs, bind, Except.bind] at h
  split at h
  · cases h
  · next us hus =>
    split at h
    · cases h
    · next vs hvs =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact List.mem_map.2 ⟨t, (filterM_ok hvs t).2 ⟨(filterM_ok hus t).2 ⟨ht, hh⟩, hf⟩, rfl⟩

/-- The search's first states: the initial ones as the trace's first has them. -/
theorem first_ok {md : Model} {trace : List Event} {init : List State} {first : List (Nat × State)}
    (hfirst : md.traceFirst trace init = .ok first) {e} (he : trace[0]? = some e) (s : State) :
    (0, s) ∈ first ↔ s ∈ init ∧ md.fits e s = .ok true := by
  unfold Model.traceFirst at hfirst
  rw [he] at hfirst; dsimp only at hfirst
  cases hfs : init.filterM (md.fits e) with
  | error => rw [hfs] at hfirst; cases hfirst
  | ok fs =>
    rw [hfs] at hfirst
    simp only [Functor.map, Except.map, Except.ok.injEq] at hfirst
    subst hfirst
    rw [← filterM_ok hfs s]
    simp

/-- What the search starts from is `(0, s)`, `s` initial. -/
theorem first_zero {md : Model} {trace : List Event} {init : List State} {first : List (Nat × State)}
    (hfirst : md.traceFirst trace init = .ok first) {p} (h : p ∈ first) :
    ∃ e, trace[0]? = some e ∧ p.1 = 0 ∧ p.2 ∈ init ∧ md.fits e p.2 = .ok true := by
  cases he : trace[0]? with
  | none =>
    unfold Model.traceFirst at hfirst; rw [he] at hfirst; dsimp only at hfirst
    simp [pure, Except.pure] at hfirst; subst hfirst; cases h
  | some e =>
    unfold Model.traceFirst at hfirst; rw [he] at hfirst; dsimp only at hfirst
    cases hfs : init.filterM (md.fits e) with
    | error => rw [hfs] at hfirst; cases hfirst
    | ok fs =>
      rw [hfs] at hfirst
      simp only [Functor.map, Except.map, Except.ok.injEq] at hfirst
      subst hfirst
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact ⟨e, rfl, rfl, (filterM_ok hfs s).1 hs⟩

include hfirst in
/-- What the search reaches in `n` steps is `(n, s)` for a state `s` that
follows the trace to its state `n`. -/
theorem reach_follows {n p} (r : (searched (md.traceNext trace) first).Reach n p) :
    p.1 = n ∧ md.Follows trace init n p.2 := by
  induction r with
  | init h =>
    obtain ⟨e, he, h1, hs, hf⟩ := first_zero hfirst h
    exact ⟨h1, .init hs he hf⟩
  | step _ st ih =>
    obtain ⟨ts, x, hn, ht⟩ := st
    obtain ⟨rfl, hf⟩ := ih
    obtain ⟨e, ts', o, a, ρ, t, he, hs, ht', hnx, hh, hft, rfl⟩ := traceNext_out hn _ ht
    exact ⟨rfl, .step hf hs ht' hnx hh he hft⟩

include hfirst in
/-- The search's keys tell apart the states it reaches: they are plain. -/
theorem trace_inj {out} (hi : md.initial = .ok (init, out)) :
    ∀ p q, (searched (md.traceNext trace) first).Reachable p →
      (searched (md.traceNext trace) first).Reachable q → traceKey p = traceKey q → p = q := by
  refine searched_inj (U := fun p => p.2.plain md.c.w.vars) ?_ ?_ ?_
  · intro p h
    obtain ⟨_, _, _, hs, _⟩ := first_zero hfirst h
    exact Model.initial_plain hi _ hs
  · intro p ts x q hn hq
    obtain ⟨_, _, _, _, _, t, _, hs, ht, _, _, _, rfl⟩ := traceNext_out hn _ hq
    exact Model.successors_plain hs t ht
  · intro p q hp hq e
    simp only [traceKey, Prod.mk.injEq] at e
    exact Prod.ext e.1 (plain_inj hp hq e.2)

include hfirst in
/-- A state that follows the trace to its state `k` is in the search's
level `k`, as `(k, s)`. -/
theorem follows_found {out fuel levels} (hi : md.initial = .ok (init, out))
    (he : explore traceKey (md.traceNext trace) fuel first = .ok levels) {k s}
    (f : md.Follows trace init k s) : ∃ v, At levels k v ∧ v.1 = (k, s) := by
  have hc := Sys.cong_of_inj (trace_inj hfirst hi)
  -- reached in `k` steps, it is found at level `k`
  have found : ∀ {k s}, (searched (md.traceNext trace) first).Reach k (k, s) →
      ∃ v, At levels k v ∧ v.1 = (k, s) := by
    intro k s r
    obtain ⟨j, hj, v, hv, e⟩ := explore_complete hc he r
    have rv := (explore_sound he j v hv).1
    have := trace_inj hfirst hi v.1 (k, s) ⟨j, rv⟩ ⟨k, r⟩ e
    have hj' := (reach_follows hfirst rv).1
    rw [this] at hj'
    simp only at hj'
    subst hj'
    exact ⟨v, hv, this⟩
  induction f with
  | init hs he' hf =>
    exact found (.init ((first_ok hfirst he' _).2 ⟨hs, hf⟩))
  | @step k s t ts o a ρ e _ hs ht hnx hh he' hf ih =>
    obtain ⟨v, hv, hv1⟩ := ih
    have rs := (explore_sound he k v hv).1
    rw [hv1] at rs
    have hn := (explore_levels he).next_ok k v hv
    rw [hv1] at hn
    exact found (.step rs ⟨v.2.1, v.2.2, hn, traceNext_in hn he' hs ht hnx hh hf⟩)

/-- `-validateTrace`'s search: it finds as many of the trace's states,
from the first, as some behavior of the model has. Its first `k + 1`
are a behavior's just where `k` is less than what it finds. -/
theorem Model.followed_iff {m} (h : md.followed trace = .ok m) :
    ∃ init out, md.initial = .ok (init, out) ∧ ∀ k, k < m ↔ ∃ s, md.Follows trace init k s := by
  unfold Model.followed at h
  cases hi : md.initial with
  | error => rw [hi] at h; cases h
  | ok r =>
    obtain ⟨init, out⟩ := r
    rw [hi] at h
    simp only [bind, Except.bind, exploreFast_eq] at h
    split at h
    · cases h
    · next first hfirst =>
    split at h
    · cases h
    · next levels he =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨init, out, rfl, fun k => ⟨fun hk => ?_, fun ⟨s, f⟩ => ?_⟩⟩
      · obtain ⟨v, hv⟩ := levels_ne he k hk
        exact ⟨v.1.2, (reach_follows hfirst (explore_sound he k v hv).1).2⟩
      · obtain ⟨v, ⟨l, hl, _⟩, _⟩ := follows_found hfirst hi he f
        exact (List.getElem?_eq_some_iff.1 hl).1

/-- Where the search answers, each state that follows the trace to some
state of it has its steps from there known. -/
theorem Model.followed_next {c} (h : md.followed trace = .ok c) :
    ∃ init out first, md.initial = .ok (init, out) ∧ md.traceFirst trace init = .ok first ∧
      (∀ k, k < c ↔ ∃ s, md.Follows trace init k s) ∧
      ∀ k s, md.Follows trace init k s → ∃ r, md.traceNext trace (k, s) = .ok r := by
  obtain ⟨init, out, hi, hiff⟩ := Model.followed_iff h
  unfold Model.followed at h
  rw [hi] at h
  simp only [bind, Except.bind, exploreFast_eq] at h
  split at h
  · cases h
  · next first hfirst =>
  split at h
  · cases h
  · next levels he =>
    refine ⟨init, out, first, hi, hfirst, hiff, fun k s f => ?_⟩
    obtain ⟨v, hv, hv1⟩ := follows_found hfirst hi he f
    have hn := (explore_levels he).next_ok k v hv
    rw [hv1] at hn
    exact ⟨_, hn⟩

/-- What follows a trace one step further is each state a behavior has
after the trace's states, as `-validateTrace` takes them. -/
theorem Model.reachedNext_iff {ts} (h : md.reachedNext trace = .ok ts) :
    ∃ init out, md.initial = .ok (init, out) ∧
      ∀ t, t ∈ ts ↔ md.Follows (trace ++ [[]]) init trace.length t := by
  unfold Model.reachedNext at h
  cases hi : md.initial with
  | error => rw [hi] at h; cases h
  | ok r =>
    obtain ⟨init, out⟩ := r
    rw [hi] at h
    simp only [bind, Except.bind, exploreFast_eq] at h
    split at h
    · cases h
    · next first hfirst =>
    split at h
    · cases h
    · next levels he =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨init, out, rfl, fun t => ⟨fun ht => ?_, fun f => ?_⟩⟩
      · split at ht
        · next l hl =>
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
          have r := reach_follows hfirst (explore_sound he _ v ⟨l, hl, hv⟩).1
          exact r.1 ▸ r.2
        · cases ht
      · obtain ⟨v, ⟨l, hl, hv⟩, e⟩ := follows_found hfirst hi he f
        rw [hl]
        exact List.mem_map.2 ⟨v, hv, by rw [e]⟩

/-- Where `ref next`'s search answers, each state that follows the
trace and a state after it to some state has its steps from there known. -/
theorem Model.reachedNext_next {ts} (h : md.reachedNext trace = .ok ts) :
    ∃ init out first, md.initial = .ok (init, out) ∧ md.traceFirst (trace ++ [[]]) init = .ok first ∧
      (∀ t, t ∈ ts ↔ md.Follows (trace ++ [[]]) init trace.length t) ∧
      ∀ k s, md.Follows (trace ++ [[]]) init k s → ∃ r, md.traceNext (trace ++ [[]]) (k, s) = .ok r := by
  obtain ⟨init, out, hi, hiff⟩ := Model.reachedNext_iff h
  unfold Model.reachedNext at h
  rw [hi] at h
  simp only [bind, Except.bind, exploreFast_eq] at h
  split at h
  · cases h
  · next first hfirst =>
  split at h
  · cases h
  · next levels he =>
    refine ⟨init, out, first, hi, hfirst, hiff, fun k s f => ?_⟩
    obtain ⟨v, hv, hv1⟩ := follows_found hfirst hi he f
    have hn := (explore_levels he).next_ok k v hv
    rw [hv1] at hn
    exact ⟨_, hn⟩

end

end Manyanlib.Ref
