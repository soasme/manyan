import Ref.Trace
import Ref.GenComplete

/-!
# Trace validation

`-validateTrace` asks whether a specification has a behavior whose states
are as a trace's have them, each naming some of the variables (`Event`).
Each state after the first is a step the model keeps from the one before:
a step of the next-state relation, as in TLC's trace validation, where
each event is an action.

The search is `explore` (`Ref/Behavior.lean`) of the states paired with
their place in the trace: `(k, s)` is `s` as the trace's state `k` has it,
and its steps are the model's from `s` that the trace's state `k + 1` has.
Its levels are as many as the trace's states, from the first, that some
behavior has (`Model.followed_iff`).
-/
namespace Ref

/-- A state of a trace: some of the variables, each with its value. -/
abbrev Event := List (String × Val)

/-- Whether `s` is as `e` has it: each variable `e` names has its value. -/
def Event.fits (e : Event) (s : State) : Bool :=
  e.all fun (x, v) => (s.lookup x).map (·.enc) == some v.enc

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
      pure ((ts.filter e.fits).map (p.1 + 1, ·), ())

/-- The initial states as the trace's first state has them. -/
def traceFirst (trace : List Event) (init : List State) : List (Nat × State) :=
  match trace[0]? with
  | some e => (init.filter e.fits).map (0, ·)
  | none => []

def traceKey (p : Nat × State) : Nat × List (List Int) := (p.1, stateKey p.2)

/-- How many of the trace's states, from the first, some behavior has. -/
def Model.followed (md : Model) (trace : List Event) : M Nat := do
  let (init, _) ← md.initial
  pure (← exploreFast traceKey (md.traceNext trace) (trace.length + 1) (traceFirst trace init)).length

/-- The states that follow the trace one step further: the search of the
trace and a state after it that names no variable, at its last level;
the initial states, of no trace. -/
def Model.reachedNext (md : Model) (trace : List Event) : M (List State) := do
  let (init, _) ← md.initial
  let levels ← exploreFast traceKey (md.traceNext (trace ++ [[]])) ((trace ++ [[]]).length + 1)
    (traceFirst (trace ++ [[]]) init)
  pure (match levels[trace.length]? with
    | some l => l.map (·.1.2)
    | none => [])

/-- `s` is state `k` of a behavior whose states to `k` are as the
trace's first `k + 1` have them: the first one of `init`, each next one
a step the model keeps and a step of its next-state action `A`, where
TLA⁺ would also have it stutter. -/
inductive Model.Follows (md : Model) (trace : List Event) (init : List State) : Nat → State → Prop
  | init {s e} : s ∈ init → trace[0]? = some e → e.fits s → Model.Follows md trace init 0 s
  | step {k s t ts o a ρ e} : Model.Follows md trace init k s → md.successors s = .ok (ts, o) → t ∈ ts →
      md.next = some (a, ρ) → holds md.c s (some t) ρ a = .ok true →
      trace[k + 1]? = some e → e.fits t → Model.Follows md trace init (k + 1) t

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
variable {md : Model} {trace : List Event} {init : List State}

/-- Each step of the search is to the trace's next state, by a step the
model keeps that is one of its next-state action. -/
theorem traceNext_out {p r} (h : md.traceNext trace p = .ok r) :
    ∀ q ∈ r.1, ∃ e ts o a ρ t, trace[p.1 + 1]? = some e ∧ md.successors p.2 = .ok (ts, o) ∧ t ∈ ts ∧
      md.next = some (a, ρ) ∧ holds md.c p.2 (some t) ρ a = .ok true ∧ e.fits t ∧ q = (p.1 + 1, t) := by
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
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
        obtain ⟨ht, hf⟩ := List.mem_filter.1 ht
        obtain ⟨ht, hh⟩ := (filterM_ok hus t).1 ht
        exact ⟨e, r'.1, r'.2, a, ρ, t, he, hr, ht, hnx, hh, hf, rfl⟩

/-- And each such step, where the search's steps from `(k, s)` are known,
is one of them. -/
theorem traceNext_in {k s e ts o a ρ t r} (h : md.traceNext trace (k, s) = .ok r)
    (he : trace[k + 1]? = some e) (hs : md.successors s = .ok (ts, o)) (ht : t ∈ ts)
    (hnx : md.next = some (a, ρ)) (hh : holds md.c s (some t) ρ a = .ok true) (hf : e.fits t) :
    (k + 1, t) ∈ r.1 := by
  unfold Model.traceNext at h
  simp only [he, hnx, hs, bind, Except.bind] at h
  split at h
  · cases h
  · next us hus =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨(filterM_ok hus t).2 ⟨ht, hh⟩, hf⟩, rfl⟩

/-- What the search reaches in `n` steps is `(n, s)` for a state `s` that
follows the trace to its state `n`. -/
theorem reach_follows {n p} (r : (searched (md.traceNext trace) (traceFirst trace init)).Reach n p) :
    p.1 = n ∧ md.Follows trace init n p.2 := by
  induction r with
  | init h =>
    unfold traceFirst at h
    split at h
    · next e he =>
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      obtain ⟨hs, hf⟩ := List.mem_filter.1 hs
      exact ⟨rfl, .init hs he hf⟩
    · cases h
  | step _ st ih =>
    obtain ⟨ts, x, hn, ht⟩ := st
    obtain ⟨rfl, hf⟩ := ih
    obtain ⟨e, ts', o, a, ρ, t, he, hs, ht', hnx, hh, hft, rfl⟩ := traceNext_out hn _ ht
    exact ⟨rfl, .step hf hs ht' hnx hh he hft⟩

/-- The search's keys tell apart the states it reaches: they are plain. -/
theorem trace_inj {out} (hi : md.initial = .ok (init, out)) :
    ∀ p q, (searched (md.traceNext trace) (traceFirst trace init)).Reachable p →
      (searched (md.traceNext trace) (traceFirst trace init)).Reachable q → traceKey p = traceKey q → p = q := by
  refine searched_inj (U := fun p => p.2.plain md.c.w.vars) ?_ ?_ ?_
  · intro p h
    unfold traceFirst at h
    split at h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
      exact Model.initial_plain hi s (List.mem_filter.1 hs).1
    · cases h
  · intro p ts x q hn hq
    obtain ⟨_, _, _, _, _, t, _, hs, ht, _, _, _, rfl⟩ := traceNext_out hn _ hq
    exact Model.successors_plain hs t ht
  · intro p q hp hq e
    simp only [traceKey, Prod.mk.injEq] at e
    exact Prod.ext e.1 (plain_inj hp hq e.2)

/-- A state that follows the trace to its state `k` is in the search's
level `k`, as `(k, s)`. -/
theorem follows_found {out fuel levels} (hi : md.initial = .ok (init, out))
    (he : explore traceKey (md.traceNext trace) fuel (traceFirst trace init) = .ok levels) {k s}
    (f : md.Follows trace init k s) : ∃ v, At levels k v ∧ v.1 = (k, s) := by
  have hc := Sys.cong_of_inj (trace_inj (trace := trace) hi)
  -- reached in `k` steps, it is found at level `k`
  have found : ∀ {k s}, (searched (md.traceNext trace) (traceFirst trace init)).Reach k (k, s) →
      ∃ v, At levels k v ∧ v.1 = (k, s) := by
    intro k s r
    obtain ⟨j, hj, v, hv, e⟩ := explore_complete hc he r
    have rv := (explore_sound he j v hv).1
    have := trace_inj hi v.1 (k, s) ⟨j, rv⟩ ⟨k, r⟩ e
    have hj' := (reach_follows rv).1
    rw [this] at hj'
    simp only at hj'
    subst hj'
    exact ⟨v, hv, this⟩
  induction f with
  | init hs he' hf =>
    refine found (.init ?_)
    show (_, _) ∈ traceFirst trace init
    unfold traceFirst; rw [he']
    exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hs, hf⟩, rfl⟩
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
    · next levels he =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨init, out, rfl, fun k => ⟨fun hk => ?_, fun ⟨s, f⟩ => ?_⟩⟩
      · obtain ⟨v, hv⟩ := levels_ne he k hk
        exact ⟨v.1.2, (reach_follows (explore_sound he k v hv).1).2⟩
      · obtain ⟨v, ⟨l, hl, _⟩, _⟩ := follows_found hi he f
        exact (List.getElem?_eq_some_iff.1 hl).1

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
    · next levels he =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨init, out, rfl, fun t => ⟨fun ht => ?_, fun f => ?_⟩⟩
      · split at ht
        · next l hl =>
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
          have r := reach_follows (explore_sound he _ v ⟨l, hl, hv⟩).1
          exact r.1 ▸ r.2
        · cases ht
      · obtain ⟨v, ⟨l, hl, hv⟩, e⟩ := follows_found hi he f
        rw [hl]
        exact List.mem_map.2 ⟨v, hv, by rw [e]⟩

end

end Ref
