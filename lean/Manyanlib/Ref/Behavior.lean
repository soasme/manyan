import Manyanlib.Ref.Syntax
import Std.Data.HashSet

/-!
# Behaviors, and what a model checker's search finds

A behavior is an infinite sequence of states. A system (`Sys`) has
initial states and steps, and its behaviors are those of `Init /\ [][N]_v`:
the first state initial, each step one of its steps or a stutter, which
leaves the state as it is (`Sys.Behaves`). A state is reachable in `n`
steps (`Sys.Reach`) exactly where some behavior is in it at `n` or
later: a behavior may stutter, so it is at `n` in every state reachable
in `n` steps or fewer (`behaves_iff`).

`explore` is the breadth-first search of `Manyanlib/Ref/Check.lean`: from the
initial states, level after level, each state's successors as `next`
gives them, keeping one state for each key. Its levels are the states
reachable in `k` steps and in no fewer, each up to its key
(`explore_sound`, `explore_least`, `explore_complete`), where the keys
tell states apart no more finely than the steps do (`Sys.Cong`). So the
first level with a state a check fails on (`firstBad`) is the least
position at which a behavior fails it, and where there is none, no
behavior fails it anywhere (`firstBad_some`, `firstBad_none`): an
invariant is violated, or a deadlock reached, at the depth the search
reports, by a behavior, and by no behavior sooner.

A trace a checker prints is accepted (`accepts`) where its first state
is initial and each step is one of the system's. Then it is the start of
a behavior (`accepts_behaves`), and, if its last state steps back to an
earlier one, the lasso it draws is a behavior (`lasso_behaves`).

`Ltl` is linear-time temporal logic in negation normal form, its atoms
read of a step, and `Ltl.Sat` what it means of a behavior. Weak and
strong fairness, as `Manyanlib/Ref/Check.lean` writes them (`<>[]E => []<>A` and
`[]<>E => []<>A`), are as *Specifying Systems* defines them
(`wf_iff`, `sf_iff`).
-/
namespace Manyanlib.Ref

variable {σ κ β α : Type}

/-! ## Behaviors -/

structure Sys (σ : Type) where
  init : σ → Prop
  step : σ → σ → Prop

/-- `b` is a behavior of `S`: its first state initial, each step one of
`S`'s or a stutter. -/
def Sys.Behaves (S : Sys σ) (b : Nat → σ) : Prop :=
  S.init (b 0) ∧ ∀ i, b (i + 1) = b i ∨ S.step (b i) (b (i + 1))

/-- `s` is reachable in `n` steps. -/
inductive Sys.Reach (S : Sys σ) : Nat → σ → Prop
  | init {s} : S.init s → S.Reach 0 s
  | step {n s t} : S.Reach n s → S.step s t → S.Reach (n + 1) t

theorem Sys.behaves_reach {S : Sys σ} {b : Nat → σ} (h : S.Behaves b) :
    ∀ n, ∃ m ≤ n, S.Reach m (b n)
  | 0 => ⟨0, Nat.le_refl _, .init h.1⟩
  | n + 1 => by
    obtain ⟨m, hm, r⟩ := behaves_reach h n
    rcases h.2 n with e | e
    · exact ⟨m, by omega, e ▸ r⟩
    · exact ⟨m + 1, by omega, .step r e⟩

/-- A behavior in `s` from `n` on, for `s` reachable in `n` steps. -/
theorem Sys.reach_behaves {S : Sys σ} {n : Nat} {s : σ} (r : S.Reach n s) :
    ∃ b, S.Behaves b ∧ ∀ i ≥ n, b i = s := by
  induction r with
  | init h => exact ⟨fun _ => _, ⟨h, fun _ => .inl rfl⟩, fun _ _ => rfl⟩
  | @step n s t _ hst ih =>
    obtain ⟨b, ⟨h0, hb⟩, hs⟩ := ih
    refine ⟨fun i => if i ≤ n then b i else t, ⟨by simpa using h0, fun i => ?_⟩, fun i hi => ?_⟩
    · by_cases h1 : i + 1 ≤ n
      · simp only [h1, Nat.le_of_succ_le h1, ite_true]; exact hb i
      · by_cases h2 : i = n
        · subst h2; simp only [Nat.le_refl, ite_true, h1, ite_false]; exact .inr (hs i (Nat.le_refl _) ▸ hst)
        · have : ¬ i ≤ n := by omega
          simp [h1, this]
    · simp only [show ¬ i ≤ n by omega, ite_false]

theorem Sys.behaves_iff {S : Sys σ} {n : Nat} {s : σ} :
    (∃ b, S.Behaves b ∧ b n = s) ↔ ∃ m ≤ n, S.Reach m s := by
  constructor
  · rintro ⟨b, h, rfl⟩; exact behaves_reach h n
  · rintro ⟨m, hm, r⟩
    obtain ⟨b, h, hs⟩ := reach_behaves r
    exact ⟨b, h, hs n hm⟩

/-- `s` is reachable. -/
def Sys.Reachable (S : Sys σ) (s : σ) : Prop := ∃ n, S.Reach n s

/-- Keys tell reachable states apart no more finely than the steps: from
states with one key, steps go to the same keys. -/
def Sys.Cong (S : Sys σ) (key : σ → κ) : Prop :=
  ∀ s s' t, S.Reachable s → S.Reachable s' → key s = key s' → S.step s t →
    ∃ t', S.step s' t' ∧ key t' = key t

/-- Keys that tell reachable states apart tell them apart as finely as
the steps. -/
theorem Sys.cong_of_inj {S : Sys σ} {key : σ → κ}
    (h : ∀ s s', S.Reachable s → S.Reachable s' → key s = key s' → s = s') : S.Cong key :=
  fun s s' t hs hs' e st => ⟨t, h s s' hs hs' e ▸ st, rfl⟩

/-! ## The search -/

section Search
variable [DecidableEq κ] (key : σ → κ)

/-- The members of `ts` whose key is not in `seen`, one for each key. -/
def fresh : List κ → List σ → List σ
  | _, [] => []
  | seen, t :: ts => if key t ∈ seen then fresh seen ts else t :: fresh (key t :: seen) ts

/-- A state with what `next` gives of it: its successors, and what else. -/
abbrev Visit (σ β : Type) := σ × List σ × β

def visit (next : σ → M (List σ × β)) : List σ → M (List (Visit σ β))
  | [] => pure []
  | s :: ss => do
    let (ts, x) ← next s
    let vs ← visit next ss
    pure ((s, ts, x) :: vs)

/-- The levels from `frontier` on, `seen` the keys found so far, in at
most `fuel` levels. -/
def levels (next : σ → M (List σ × β)) : Nat → List κ → List σ → M (List (List (Visit σ β)))
  | _, _, [] => pure []
  | 0, _, _ => unknown "more levels than the universe has states"
  | fuel + 1, seen, frontier => do
    let l ← visit next frontier
    let new := fresh key seen (l.flatMap (·.2.1))
    let ls ← levels next fuel (new.map key ++ seen) new
    pure (l :: ls)

/-- `levels`, but at most `fuel` of them, and whether there are more:
where the fuel runs out, the levels found so far, cut. -/
def levelsTo (next : σ → M (List σ × β)) : Nat → List κ → List σ → M (List (List (Visit σ β)) × Bool)
  | _, _, [] => pure ([], false)
  | 0, _, _ => pure ([], true)
  | fuel + 1, seen, frontier => do
    let l ← visit next frontier
    let new := fresh key seen (l.flatMap (·.2.1))
    let (ls, cut) ← levelsTo next fuel (new.map key ++ seen) new
    pure (l :: ls, cut)

/-- The levels of a breadth-first search from `init`: level `k`, the
states first found at depth `k`, each with its successors. -/
def explore (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) : M (List (List (Visit σ β))) :=
  let l := fresh key [] init
  levels key next fuel (l.map key) l

/-- The first `fuel` levels of the search `explore` makes, and whether
it has more. -/
def exploreTo (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) : M (List (List (Visit σ β)) × Bool) :=
  let l := fresh key [] init
  levelsTo key next fuel (l.map key) l

/-- The system `explore` searches: its initial states `init`, its steps
from `s` those `next s` gives. -/
def searched (next : σ → M (List σ × β)) (init : List σ) : Sys σ where
  init s := s ∈ init
  step s t := ∃ ts x, next s = .ok (ts, x) ∧ t ∈ ts

theorem fresh_sub {seen : List κ} {ts : List σ} {t : σ} (h : t ∈ fresh key seen ts) :
    t ∈ ts ∧ key t ∉ seen := by
  induction ts generalizing seen with
  | nil => simp [fresh] at h
  | cons u us ih =>
    unfold fresh at h
    split at h
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨List.mem_cons_self .., by assumption⟩
      · have := ih h
        exact ⟨List.mem_cons_of_mem _ this.1, fun hm => this.2 (List.mem_cons_of_mem _ hm)⟩

theorem fresh_cover {seen : List κ} {ts : List σ} {t : σ} (h : t ∈ ts) :
    key t ∈ seen ∨ ∃ t' ∈ fresh key seen ts, key t' = key t := by
  induction ts generalizing seen with
  | nil => simp at h
  | cons u us ih =>
    unfold fresh
    rcases List.mem_cons.1 h with rfl | h
    · split
      · exact .inl ‹_›
      · exact .inr ⟨t, List.mem_cons_self .., rfl⟩
    · split
      · exact ih h
      · rcases ih (seen := key u :: seen) h with h | ⟨t', h1, h2⟩
        · rcases List.mem_cons.1 h with h | h
          · exact .inr ⟨u, List.mem_cons_self .., h.symm⟩
          · exact .inl h
        · exact .inr ⟨t', List.mem_cons_of_mem _ h1, h2⟩

theorem visit_ok {next : σ → M (List σ × β)} {ss : List σ} {vs : List (Visit σ β)}
    (h : visit next ss = .ok vs) :
    vs.map (·.1) = ss ∧ ∀ v ∈ vs, next v.1 = .ok (v.2.1, v.2.2) := by
  induction ss generalizing vs with
  | nil => simp [visit, pure, Except.pure] at h; subst h; simp
  | cons s ss ih =>
    simp only [visit, bind, Except.bind] at h
    split at h; · cases h
    rename_i p hp
    split at h; · cases h
    rename_i ws hws
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    obtain ⟨h1, h2⟩ := ih hws
    refine ⟨by simp [h1], fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hp
    · exact h2 v hv

/-- `v` is in level `k` of `out`. -/
def At (out : List (List (Visit σ β))) (k : Nat) (v : Visit σ β) : Prop :=
  ∃ l, out[k]? = some l ∧ v ∈ l

theorem at_cons_succ {l : List (Visit σ β)} {out : List (List (Visit σ β))} {k v} :
    At (l :: out) (k + 1) v ↔ At out k v := by simp [At]

theorem at_cons_zero {l : List (Visit σ β)} {out : List (List (Visit σ β))} {v} :
    At (l :: out) 0 v ↔ v ∈ l := by simp [At]

/-- What `levels` gives: each state with what `next` gives of it; level
`0` the frontier, each later level's states successors of the one
before, their keys not seen nor in any earlier level, and each
successor's key seen or in a level up to the next. -/
structure Levels (next : σ → M (List σ × β)) (seen : List κ) (frontier : List σ)
    (out : List (List (Visit σ β))) : Prop where
  next_ok : ∀ k v, At out k v → next v.1 = .ok (v.2.1, v.2.2)
  first : ∀ v, At out 0 v → v.1 ∈ frontier
  first_all : ∀ s ∈ frontier, ∃ v, At out 0 v ∧ v.1 = s
  from_prev : ∀ k v, At out (k + 1) v → ∃ u, At out k u ∧ v.1 ∈ u.2.1
  unseen : ∀ k v, At out (k + 1) v → key v.1 ∉ seen
  apart : ∀ j k u v, j < k → At out j u → At out k v → key u.1 ≠ key v.1
  closed : ∀ k u t, At out k u → t ∈ u.2.1 → key t ∈ seen ∨ ∃ j ≤ k + 1, ∃ v, At out j v ∧ key v.1 = key t

/-- What `levelsTo` gives: as `Levels`, but where it is cut its last
level's successors may be in no level, and its first level may be
missing. -/
structure LevelsTo (next : σ → M (List σ × β)) (seen : List κ) (frontier : List σ)
    (out : List (List (Visit σ β))) (cut : Bool) : Prop where
  next_ok : ∀ k v, At out k v → next v.1 = .ok (v.2.1, v.2.2)
  first : ∀ v, At out 0 v → v.1 ∈ frontier
  first_all : out ≠ [] → ∀ s ∈ frontier, ∃ v, At out 0 v ∧ v.1 = s
  whole : cut = false → frontier ≠ [] → out ≠ []
  from_prev : ∀ k v, At out (k + 1) v → ∃ u, At out k u ∧ v.1 ∈ u.2.1
  unseen : ∀ k v, At out (k + 1) v → key v.1 ∉ seen
  apart : ∀ j k u v, j < k → At out j u → At out k v → key u.1 ≠ key v.1
  closed : ∀ k u t, At out k u → t ∈ u.2.1 → (cut = true → k + 1 < out.length) →
    key t ∈ seen ∨ ∃ j ≤ k + 1, ∃ v, At out j v ∧ key v.1 = key t

variable {key}

theorem levelsTo_ok {next : σ → M (List σ × β)} :
    ∀ {fuel seen frontier out cut}, (∀ s ∈ frontier, key s ∈ seen) →
      levelsTo key next fuel seen frontier = .ok (out, cut) → LevelsTo key next seen frontier out cut
  | _, seen, [], out, cut, _, h => by
    simp only [levelsTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [At], by simp [At], by simp, by simp, by simp [At], by simp [At], by simp [At], by simp [At]⟩
  | 0, _, _ :: _, out, cut, _, h => by
    simp only [levelsTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [At], by simp [At], by simp, by simp, by simp [At], by simp [At], by simp [At], by simp [At]⟩
  | fuel + 1, seen, s :: ss, out, cut, hseen, h => by
    simp only [levelsTo, bind, Except.bind] at h
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i r hls
    obtain ⟨ls, cut'⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hl1, hl2⟩ := visit_ok hl
    let new := fresh key seen (l.flatMap (·.2.1))
    have hnew : ∀ t ∈ new, key t ∈ new.map key ++ seen := fun t ht => by simp; exact .inl ⟨t, ht, rfl⟩
    have R := levelsTo_ok hnew hls
    -- the states of `l` are the frontier's; `l`'s successors are in `new` or seen.
    have hmem : ∀ v ∈ l, v.1 ∈ s :: ss := fun v hv => hl1 ▸ List.mem_map_of_mem hv
    have hnew_fresh : ∀ v, At ls 0 v → key v.1 ∉ seen ∧ ∃ u ∈ l, v.1 ∈ u.2.1 := fun v hv => by
      have := fresh_sub key (R.first v hv)
      obtain ⟨u, hu, hv'⟩ := List.mem_flatMap.1 this.1
      exact ⟨this.2, u, hu, hv'⟩
    have hunseen : ∀ k v, At ls k v → key v.1 ∉ seen := fun k v hv => by
      cases k with
      | zero => exact (hnew_fresh v hv).1
      | succ k => exact fun hm => R.unseen k v hv (List.mem_append_right _ hm)
    refine ⟨?_, ?_, ?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro k v hv
      cases k with
      | zero => exact hl2 v (at_cons_zero.1 hv)
      | succ k => exact R.next_ok k v (at_cons_succ.1 hv)
    · intro v hv; exact hmem v (at_cons_zero.1 hv)
    · intro _ t ht
      have : t ∈ l.map (·.1) := hl1 ▸ ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 this
      exact ⟨v, at_cons_zero.2 hv, rfl⟩
    · intro k v hv
      cases k with
      | zero =>
        obtain ⟨_, u, hu, hvu⟩ := hnew_fresh v (at_cons_succ.1 hv)
        exact ⟨u, at_cons_zero.2 hu, hvu⟩
      | succ k =>
        obtain ⟨u, hu, hvu⟩ := R.from_prev k v (at_cons_succ.1 hv)
        exact ⟨u, at_cons_succ.2 hu, hvu⟩
    · intro k v hv; exact hunseen k v (at_cons_succ.1 hv)
    · intro j k u v hjk hu hv
      cases k with
      | zero => omega
      | succ k =>
        have hv := at_cons_succ.1 hv
        cases j with
        | zero =>
          have hu := at_cons_zero.1 hu
          intro e
          exact hunseen k v hv (e ▸ hseen u.1 (hmem u hu))
        | succ j => exact R.apart j k u v (by omega) (at_cons_succ.1 hu) hv
    · intro k u t hu ht hc
      cases k with
      | zero =>
        have hu := at_cons_zero.1 hu
        rcases fresh_cover key (seen := seen) ((List.mem_flatMap (f := fun v : Visit σ β => v.2.1)).2 ⟨u, hu, ht⟩) with h | ⟨t', h1, h2⟩
        · exact .inl h
        · -- the next level is there: the search goes on, or is cut after it
          have hls : ls ≠ [] := by
            cases cut' with
            | true => intro e; have := hc rfl; simp [e] at this
            | false => exact R.whole rfl (List.ne_nil_of_mem h1)
          obtain ⟨v, hv, rfl⟩ := R.first_all hls t' h1
          exact .inr ⟨1, by omega, v, at_cons_succ.2 hv, h2⟩
      | succ k =>
        have hc' : cut' = true → k + 1 < ls.length := fun e => by have := hc e; simp at this; omega
        rcases R.closed k u t (at_cons_succ.1 hu) ht hc' with h | ⟨j, hj, v, hv, e⟩
        · rcases List.mem_append.1 h with h | h
          · obtain ⟨t', h1, h2⟩ := List.mem_map.1 h
            have hls : ls ≠ [] := by intro e; simp [e, At] at hu
            obtain ⟨v, hv, rfl⟩ := R.first_all hls t' h1
            exact .inr ⟨1, by omega, v, at_cons_succ.2 hv, h2⟩
          · exact .inl h
        · exact .inr ⟨j + 1, by omega, v, at_cons_succ.2 hv, e⟩

/-- Where `levels` gives levels, `levelsTo` gives them, not cut. -/
theorem levelsTo_of_levels {next : σ → M (List σ × β)} :
    ∀ {fuel seen frontier out}, levels key next fuel seen frontier = .ok out →
      levelsTo key next fuel seen frontier = .ok (out, false)
  | 0, _, [], _, h | _ + 1, _, [], _, h => by
    simp only [levels, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | 0, _, _ :: _, _, h => by simp [levels, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, seen, s :: ss, out, h => by
    simp only [levels, bind, Except.bind] at h
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i ls hls
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [levelsTo, bind, Except.bind, hl, levelsTo_of_levels hls, pure, Except.pure]

/-- Where `levelsTo` gives levels not cut, `levels` gives them, with as
much fuel or more. -/
theorem levels_of_levelsTo {next : σ → M (List σ × β)} :
    ∀ {fuel fuel' seen frontier out}, fuel ≤ fuel' → levelsTo key next fuel seen frontier = .ok (out, false) →
      levels key next fuel' seen frontier = .ok out
  | 0, 0, _, [], _, _, h | 0, _ + 1, _, [], _, _, h | _ + 1, 0, _, [], _, _, h | _ + 1, _ + 1, _, [], _, _, h => by
    simp only [levelsTo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl
  | 0, _, _, _ :: _, _, _, h => by simp [levelsTo, pure, Except.pure] at h
  | _ + 1, 0, _, _ :: _, _, hf, _ => by omega
  | fuel + 1, fuel' + 1, seen, s :: ss, out, hf, h => by
    simp only [levelsTo, bind, Except.bind] at h
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i r hls
    obtain ⟨ls, cut⟩ := r
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have e : fuel ≤ fuel' := by omega
    simp only [levels, bind, Except.bind, hl, levels_of_levelsTo e hls, pure, Except.pure]

theorem levels_ok {next : σ → M (List σ × β)} {fuel seen frontier out} (hseen : ∀ s ∈ frontier, key s ∈ seen)
    (h : levels key next fuel seen frontier = .ok out) : Levels key next seen frontier out :=
  have L := levelsTo_ok hseen (levelsTo_of_levels h)
  { next_ok := L.next_ok, first := L.first, from_prev := L.from_prev, unseen := L.unseen, apart := L.apart
    first_all := fun s hs => L.first_all (L.whole rfl (List.ne_nil_of_mem hs)) s hs
    closed := fun k u t hu ht => L.closed k u t hu ht (by simp) }

variable {next : σ → M (List σ × β)} {fuel : Nat} {init : List σ} {out : List (List (Visit σ β))}

theorem explore_levels (h : explore key next fuel init = .ok out) :
    Levels key next ((fresh key [] init).map key) (fresh key [] init) out :=
  levels_ok (fun _ hs => List.mem_map_of_mem hs) h

/-- Each state of level `k` is reachable in `k` steps, with what `next`
gives of it. -/
theorem explore_sound (h : explore key next fuel init = .ok out) :
    ∀ k v, At out k v → (searched next init).Reach k v.1 ∧ next v.1 = .ok (v.2.1, v.2.2) := by
  have L := explore_levels h
  intro k
  induction k with
  | zero => intro v hv; exact ⟨.init (fresh_sub key (L.first v hv)).1, L.next_ok 0 v hv⟩
  | succ k ih =>
    intro v hv
    obtain ⟨u, hu, hvu⟩ := L.from_prev k v hv
    obtain ⟨r, hn⟩ := ih u hu
    exact ⟨.step r ⟨_, _, hn, hvu⟩, L.next_ok _ v hv⟩

/-- Each state reachable in `n` steps has its key in a level up to `n`. -/
theorem explore_complete (hc : (searched next init).Cong key) (h : explore key next fuel init = .ok out) :
    ∀ {n s}, (searched next init).Reach n s → ∃ m ≤ n, ∃ v, At out m v ∧ key v.1 = key s := by
  have L := explore_levels h
  intro n s r
  induction r with
  | init hs =>
    rcases fresh_cover key (seen := []) hs with h | ⟨t', h1, h2⟩
    · simp at h
    · obtain ⟨v, hv, rfl⟩ := L.first_all t' h1
      exact ⟨0, Nat.le_refl _, v, hv, h2⟩
  | @step n s t rs hst ih =>
    obtain ⟨m, hm, u, hu, e⟩ := ih
    obtain ⟨t', ⟨ts, x, hn, ht'⟩, e'⟩ :=
      hc s u.1 t ⟨n, rs⟩ ⟨m, (explore_sound h m u hu).1⟩ e.symm hst
    have hn' := L.next_ok m u hu
    rw [hn] at hn'; cases hn'
    rcases L.closed m u t' hu ht' with h | ⟨j, hj, v, hv, e''⟩
    · obtain ⟨t'', h1, h2⟩ := List.mem_map.1 h
      obtain ⟨v, hv, rfl⟩ := L.first_all t'' h1
      exact ⟨0, by omega, v, hv, h2.trans e'⟩
    · exact ⟨j, by omega, v, hv, e''.trans e'⟩

/-- Level `k` is where each of its states is first found: no state with
its key is reachable in fewer steps. -/
theorem explore_least (hc : (searched next init).Cong key) (h : explore key next fuel init = .ok out)
    {k v} (hv : At out k v) {m s} (hm : m < k) (r : (searched next init).Reach m s) : key s ≠ key v.1 := by
  obtain ⟨j, hj, u, hu, e⟩ := explore_complete hc h r
  exact e ▸ (explore_levels h).apart j k u v (by omega) hu hv

/-! ### A search cut short

`exploreTo` gives the first levels of the search, where `explore` would
need more fuel than it has: what it finds is reachable at its level,
and each state reachable in fewer steps than it has levels is found, at
its least depth. -/

theorem exploreTo_levels {cut} (h : exploreTo key next fuel init = .ok (out, cut)) :
    LevelsTo key next ((fresh key [] init).map key) (fresh key [] init) out cut :=
  levelsTo_ok (fun _ hs => List.mem_map_of_mem hs) h

theorem at_lt {k} {v : Visit σ β} (h : At out k v) : k < out.length := by
  obtain ⟨l, hl, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hl).1

/-- Each state of level `k` is reachable in `k` steps, with what `next`
gives of it. -/
theorem exploreTo_sound {cut} (h : exploreTo key next fuel init = .ok (out, cut)) :
    ∀ k v, At out k v → (searched next init).Reach k v.1 ∧ next v.1 = .ok (v.2.1, v.2.2) := by
  have L := exploreTo_levels h
  intro k
  induction k with
  | zero => intro v hv; exact ⟨.init (fresh_sub key (L.first v hv)).1, L.next_ok 0 v hv⟩
  | succ k ih =>
    intro v hv
    obtain ⟨u, hu, hvu⟩ := L.from_prev k v hv
    obtain ⟨r, hn⟩ := ih u hu
    exact ⟨.step r ⟨_, _, hn, hvu⟩, L.next_ok _ v hv⟩

/-- Each state reachable in `n` steps, `n` less than the levels found,
has its key in a level up to `n`. -/
theorem exploreTo_complete {cut} (hc : (searched next init).Cong key) (h : exploreTo key next fuel init = .ok (out, cut)) :
    ∀ {n s}, (searched next init).Reach n s → n < out.length → ∃ m ≤ n, ∃ v, At out m v ∧ key v.1 = key s := by
  have L := exploreTo_levels h
  intro n s r
  induction r with
  | init hs =>
    intro hn
    rcases fresh_cover key (seen := []) hs with h | ⟨t', h1, h2⟩
    · simp at h
    · obtain ⟨v, hv, rfl⟩ := L.first_all (List.ne_nil_of_length_pos hn) t' h1
      exact ⟨0, Nat.le_refl _, v, hv, h2⟩
  | @step n s t rs hst ih =>
    intro hn
    obtain ⟨m, hm, u, hu, e⟩ := ih (by omega)
    obtain ⟨t', ⟨ts, x, hn', ht'⟩, e'⟩ :=
      hc s u.1 t ⟨n, rs⟩ ⟨m, (exploreTo_sound h m u hu).1⟩ e.symm hst
    have hn'' := L.next_ok m u hu
    rw [hn'] at hn''; cases hn''
    rcases L.closed m u t' hu ht' (fun _ => by omega) with h | ⟨j, hj, v, hv, e''⟩
    · obtain ⟨t'', h1, h2⟩ := List.mem_map.1 h
      obtain ⟨v, hv, rfl⟩ := L.first_all (List.ne_nil_of_length_pos (by omega)) t'' h1
      exact ⟨0, by omega, v, hv, h2.trans e'⟩
    · exact ⟨j, by omega, v, hv, e''.trans e'⟩

/-- Level `k` is where each of its states is first found: no state with
its key is reachable in fewer steps. -/
theorem exploreTo_least {cut} (hc : (searched next init).Cong key) (h : exploreTo key next fuel init = .ok (out, cut))
    {k v} (hv : At out k v) {m s} (hm : m < k) (r : (searched next init).Reach m s) : key s ≠ key v.1 := by
  obtain ⟨j, hj, u, hu, e⟩ := exploreTo_complete hc h r (by have := at_lt hv; omega)
  exact e ▸ (exploreTo_levels h).apart j k u v (by omega) hu hv

omit [DecidableEq κ] in
/-- The states reachable are in `U` where the initial states and the
successors `next` gives are, so keys that tell apart the states of `U`
tell apart the reachable ones. -/
theorem searched_inj {U : σ → Prop} (hi : ∀ s ∈ init, U s)
    (hn : ∀ s ts x t, next s = .ok (ts, x) → t ∈ ts → U t)
    (hk : ∀ s s', U s → U s' → key s = key s' → s = s') :
    ∀ s s', (searched next init).Reachable s → (searched next init).Reachable s' →
      key s = key s' → s = s' := by
  have hu : ∀ {n s}, (searched next init).Reach n s → U s := by
    intro n s r
    induction r with
    | init h => exact hi _ h
    | step _ h _ => obtain ⟨ts, x, e, ht⟩ := h; exact hn _ ts x _ e ht
  exact fun s s' ⟨_, r⟩ ⟨_, r'⟩ => hk s s' (hu r) (hu r')

/-! ## Each key once -/

theorem fresh_nodup {seen : List κ} : ∀ {ts : List σ}, ((fresh key seen ts).map key).Nodup
  | [] => by simp [fresh]
  | t :: ts => by
    unfold fresh
    split
    · exact fresh_nodup
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, fresh_nodup⟩
      obtain ⟨t', ht', e⟩ := List.mem_map.1 hm
      exact (fresh_sub key ht').2 (by rw [e]; exact .head _)

/-- A level holds each of its keys once, where its frontier does. -/
theorem levels_nodup {next : σ → M (List σ × β)} :
    ∀ {fuel seen frontier out}, (frontier.map key).Nodup →
      levels key next fuel seen frontier = .ok out → ∀ l ∈ out, (l.map (key ·.1)).Nodup
  | _, _, [], out, _, h => by
    simp only [levels, pure, Except.pure, Except.ok.injEq] at h; subst h; intro l hl; cases hl
  | 0, _, _ :: _, _, _, h => by simp [levels, unknown, throw, throwThe, MonadExceptOf.throw] at h
  | fuel + 1, seen, s :: ss, out, hf, h => by
    simp only [levels, bind, Except.bind] at h
    split at h; · cases h
    rename_i l hl
    split at h; · cases h
    rename_i ls hls
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | hl'
    · have e : l'.map (key ·.1) = (s :: ss).map key := by rw [← (visit_ok hl).1, List.map_map]; rfl
      rw [e]; exact hf
    · exact levels_nodup fresh_nodup hls l' hl'

omit [DecidableEq κ] in
theorem flatten_nodup {f : Visit σ β → κ} : ∀ {out : List (List (Visit σ β))},
    (∀ l ∈ out, (l.map f).Nodup) → (∀ j k u v, j < k → At out j u → At out k v → f u ≠ f v) →
    (out.flatten.map f).Nodup
  | [], _, _ => by simp
  | l :: out, h1, h2 => by
    rw [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨h1 l (.head _), flatten_nodup (fun l' hl' => h1 l' (.tail _ hl'))
      (fun j k u v hjk hu hv => h2 (j + 1) (k + 1) u v (by omega) (at_cons_succ.2 hu) (at_cons_succ.2 hv)), ?_⟩
    intro a ha b hb
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
    obtain ⟨l', hl', hvl⟩ := List.mem_flatten.1 hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact h2 0 (k + 1) u v (by omega) (at_cons_zero.2 hu) (at_cons_succ.2 ⟨out[k], by simp [hk], hvl⟩)

/-- The levels hold each key once: with `explore_sound` and
`explore_complete`, one state for each key of a reachable state. -/
theorem explore_nodup (h : explore key next fuel init = .ok out) : (out.flatten.map (key ·.1)).Nodup :=
  flatten_nodup (levels_nodup fresh_nodup h) (explore_levels h).apart

/-! ## The first level with a state a check fails on -/

/-- The first level with a state `bad` holds of. -/
def firstBad (bad : σ → M Bool) : List (List (Visit σ β)) → M (Option Nat)
  | [] => pure none
  | l :: ls => do
    if ← l.anyM (bad ·.1) then pure (some 0)
    else do
      let r ← firstBad bad ls
      pure (r.map (· + 1))

theorem anyM_ok {p : α → M Bool} : ∀ {l : List α} {b},
    l.anyM p = .ok b → if b then ∃ a ∈ l, p a = .ok true else ∀ a ∈ l, p a = .ok false
  | [], b, h => by simp [List.anyM, pure, Except.pure] at h; subst h; simp
  | a :: l, b, h => by
    simp only [List.anyM, bind, Except.bind] at h
    split at h; · cases h
    rename_i c hc
    cases c
    · have := anyM_ok h
      cases b
      · simp only [Bool.false_eq_true, ite_false] at this ⊢
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact this x hx
      · simp only [ite_true] at this ⊢
        obtain ⟨x, hx, e⟩ := this; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨a, List.mem_cons_self .., hc⟩

theorem firstBad_ok {bad : σ → M Bool} : ∀ {out : List (List (Visit σ β))} {r},
    firstBad bad out = .ok r →
      (∀ k, (r = some k → ∃ v, At out k v ∧ bad v.1 = .ok true) ∧
            (∀ j v, (∀ k, r = some k → j < k) → At out j v → bad v.1 = .ok false))
  | [], r, h => by
    simp only [firstBad, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact fun _ => ⟨by simp, fun _ _ _ hv => by simp [At] at hv⟩
  | l :: ls, r, h => by
    simp only [firstBad, bind, Except.bind] at h
    split at h; · cases h
    rename_i c hc
    have ha := anyM_ok hc
    cases c
    · simp only [Bool.false_eq_true, ite_false] at ha h
      split at h; · cases h
      rename_i r' hr'
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have R := firstBad_ok hr'
      intro k
      refine ⟨fun e => ?_, fun j v hj hv => ?_⟩
      · cases k with
        | zero => cases r' <;> simp at e
        | succ k =>
          obtain ⟨v, hv, e'⟩ := (R k).1 (by cases r' <;> simp_all)
          exact ⟨v, at_cons_succ.2 hv, e'⟩
      · cases j with
        | zero => exact ha v (at_cons_zero.1 hv)
        | succ j =>
          exact (R 0).2 j v (fun k e => by have := hj (k + 1) (by simp [e]); omega) (at_cons_succ.1 hv)
    · simp only [ite_true, pure, Except.pure, Except.ok.injEq] at ha h; subst h
      obtain ⟨v, hv, e⟩ := ha
      intro k
      refine ⟨fun e' => ?_, fun j v hj hv => ?_⟩
      · cases e'; exact ⟨v, at_cons_zero.2 hv, e⟩
      · have := hj 0 rfl; omega

/-- Where the first level with a state `bad` holds of is `k`, some behavior
is in such a state at `k`, and none at any position before. -/
theorem firstBad_some {bad : σ → M Bool} (hc : (searched next init).Cong key)
    (hbad : ∀ s s', (searched next init).Reachable s → (searched next init).Reachable s' →
      key s = key s' → bad s = bad s')
    (h : explore key next fuel init = .ok out) {k} (hf : firstBad bad out = .ok (some k)) :
    (∃ b, (searched next init).Behaves b ∧ bad (b k) = .ok true) ∧
    ∀ b, (searched next init).Behaves b → ∀ m < k, bad (b m) = .ok false := by
  have F := firstBad_ok hf
  refine ⟨?_, fun b hb m hm => ?_⟩
  · obtain ⟨v, hv, e⟩ := (F k).1 rfl
    obtain ⟨b, hb, hbk⟩ := Sys.behaves_iff.2 ⟨k, Nat.le_refl _, (explore_sound h k v hv).1⟩
    exact ⟨b, hb, hbk ▸ e⟩
  · obtain ⟨j, hj, r⟩ := Sys.behaves_reach hb m
    obtain ⟨i, hi, v, hv, e⟩ := explore_complete hc h r
    rw [hbad _ _ ⟨j, r⟩ ⟨i, (explore_sound h i v hv).1⟩ e.symm]
    exact (F 0).2 i v (fun k' e' => by cases e'; omega) hv

/-- Where no level has a state `bad` holds of, no behavior is ever in one. -/
theorem firstBad_none {bad : σ → M Bool} (hc : (searched next init).Cong key)
    (hbad : ∀ s s', (searched next init).Reachable s → (searched next init).Reachable s' →
      key s = key s' → bad s = bad s')
    (h : explore key next fuel init = .ok out) (hf : firstBad bad out = .ok none) :
    ∀ b, (searched next init).Behaves b → ∀ m, bad (b m) = .ok false := by
  intro b hb m
  obtain ⟨j, hj, r⟩ := Sys.behaves_reach hb m
  obtain ⟨i, hi, v, hv, e⟩ := explore_complete hc h r
  rw [hbad _ _ ⟨j, r⟩ ⟨i, (explore_sound h i v hv).1⟩ e.symm]
  exact (firstBad_ok hf 0).2 i v (fun _ e => by cases e) hv

/-! ### The same search, its keys in a hash set

`explore` keeps the keys found in a list, which makes it quadratic.
`exploreFast` keeps them in a hash set, and gives what `explore` gives
(`exploreFast_eq`), so what is proved of one holds of the other. -/

section Fast
variable [Hashable κ] (key : σ → κ)

/-- `fresh` of `seen`'s keys, and those keys with the fresh ones'. -/
def freshFast (seen : Std.HashSet κ) : List σ → List σ × Std.HashSet κ
  | [] => ([], seen)
  | t :: ts =>
    if seen.contains (key t) then freshFast seen ts
    else let r := freshFast (seen.insert (key t)) ts; (t :: r.1, r.2)

def levelsFast (next : σ → M (List σ × β)) : Nat → Std.HashSet κ → List σ → M (List (List (Visit σ β)))
  | _, _, [] => pure []
  | 0, _, _ => unknown "more levels than the universe has states"
  | fuel + 1, seen, frontier => do
    let l ← visit next frontier
    let r := freshFast key seen (l.flatMap (·.2.1))
    let ls ← levelsFast next fuel r.2 r.1
    pure (l :: ls)

def exploreFast (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) : M (List (List (Visit σ β))) :=
  let r := freshFast key ∅ init
  levelsFast key next fuel r.2 r.1

def levelsToFast (next : σ → M (List σ × β)) : Nat → Std.HashSet κ → List σ → M (List (List (Visit σ β)) × Bool)
  | _, _, [] => pure ([], false)
  | 0, _, _ => pure ([], true)
  | fuel + 1, seen, frontier => do
    let l ← visit next frontier
    let r := freshFast key seen (l.flatMap (·.2.1))
    let (ls, cut) ← levelsToFast next fuel r.2 r.1
    pure (l :: ls, cut)

def exploreToFast (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) : M (List (List (Visit σ β)) × Bool) :=
  let r := freshFast key ∅ init
  levelsToFast key next fuel r.2 r.1

variable {key}

theorem freshFast_eq : ∀ {hs : Std.HashSet κ} {ls : List κ} (ts : List σ), (∀ a, a ∈ hs ↔ a ∈ ls) →
    (freshFast key hs ts).1 = fresh key ls ts ∧
    ∀ a, a ∈ (freshFast key hs ts).2 ↔ a ∈ (fresh key ls ts).map key ++ ls
  | _, _, [], h => ⟨rfl, by simpa [freshFast, fresh] using h⟩
  | hs, ls, t :: ts, h => by
    have hc : hs.contains (key t) = decide (key t ∈ ls) := by
      rw [Bool.eq_iff_iff, Std.HashSet.contains_iff_mem, h]; simp
    by_cases ht : key t ∈ ls
    · simp only [freshFast, fresh, hc, ht, decide_true, ite_true]
      exact freshFast_eq ts h
    · simp only [freshFast, fresh, hc, ht, decide_false, Bool.false_eq_true, ite_false]
      have ih := freshFast_eq (hs := hs.insert (key t)) (ls := key t :: ls) ts fun a => by
        rw [Std.HashSet.mem_insert, beq_iff_eq, h, List.mem_cons, eq_comm]
      refine ⟨by rw [ih.1], fun a => ?_⟩
      rw [ih.2]
      simp only [List.map_cons, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp_all
      · rintro ((h | h) | h) <;> simp_all

theorem levelsFast_eq (next : σ → M (List σ × β)) : ∀ fuel {hs : Std.HashSet κ} {ls : List κ}
    (frontier : List σ), (∀ a, a ∈ hs ↔ a ∈ ls) →
    levelsFast key next fuel hs frontier = levels key next fuel ls frontier
  | 0, _, _, [], _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | 0, _, _, _ :: _, _ => rfl
  | fuel + 1, hs, ls, s :: ss, h => by
    simp only [levelsFast, levels]
    congr 1; funext l
    have e := freshFast_eq (key := key) (l.flatMap (·.2.1)) h
    rw [levelsFast_eq next fuel _ e.2, e.1]

/-- `exploreFast` is `explore`. -/
theorem exploreFast_eq (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) :
    exploreFast key next fuel init = explore key next fuel init := by
  have e := freshFast_eq (key := key) (hs := ∅) (ls := []) init (by simp)
  simp only [exploreFast, explore]
  rw [levelsFast_eq next fuel _ e.2, e.1, List.append_nil]

theorem levelsToFast_eq (next : σ → M (List σ × β)) : ∀ fuel {hs : Std.HashSet κ} {ls : List κ}
    (frontier : List σ), (∀ a, a ∈ hs ↔ a ∈ ls) →
    levelsToFast key next fuel hs frontier = levelsTo key next fuel ls frontier
  | 0, _, _, [], _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | 0, _, _, _ :: _, _ => rfl
  | fuel + 1, hs, ls, s :: ss, h => by
    simp only [levelsToFast, levelsTo]
    congr 1; funext l
    have e := freshFast_eq (key := key) (l.flatMap (·.2.1)) h
    rw [levelsToFast_eq next fuel _ e.2, e.1]

/-- `exploreToFast` is `exploreTo`. -/
theorem exploreToFast_eq (next : σ → M (List σ × β)) (fuel : Nat) (init : List σ) :
    exploreToFast key next fuel init = exploreTo key next fuel init := by
  have e := freshFast_eq (key := key) (hs := ∅) (ls := []) init (by simp)
  simp only [exploreToFast, exploreTo]
  rw [levelsToFast_eq next fuel _ e.2, e.1, List.append_nil]

end Fast

end Search

/-! ## Traces -/

/-- Whether each step of `s :: rest` is one `step` allows. -/
def chain (step : σ → σ → M Bool) : σ → List σ → M Bool
  | _, [] => pure true
  | s, t :: rest => step s t <&&> chain step t rest

/-- Whether a trace is the start of a behavior: its first state initial,
each step one `step` allows. -/
def accepts (init : σ → M Bool) (step : σ → σ → M Bool) : List σ → M Bool
  | [] => pure false
  | s :: rest => init s <&&> chain step s rest

/-- The system whose initial states and steps are those `init` and
`step` hold of. -/
def checked (init : σ → M Bool) (step : σ → σ → M Bool) : Sys σ where
  init s := init s = .ok true
  step s t := step s t = .ok true

theorem andM_ok {a b : M Bool} (h : (a <&&> b) = .ok true) : a = .ok true ∧ b = .ok true := by
  cases ha : a with
  | error e => simp [ha, andM, bind, Except.bind] at h
  | ok c => cases c <;> simp_all [andM, bind, Except.bind, toBool, pure, Except.pure]

theorem chain_ok {step : σ → σ → M Bool} : ∀ {s : σ} {rest : List σ}, chain step s rest = .ok true →
    ∀ i (h : i + 1 < (s :: rest).length), step (s :: rest)[i] (s :: rest)[i + 1] = .ok true
  | _, [], _, i, h => by simp at h
  | s, t :: rest, hc, i, h => by
    obtain ⟨h1, h2⟩ := andM_ok hc
    cases i with
    | zero => exact h1
    | succ i => exact chain_ok h2 i (by simp at h ⊢; omega)

/-- A trace accepted is the start of a behavior: the behavior that
stutters in its last state. -/
theorem accepts_behaves {init : σ → M Bool} {step : σ → σ → M Bool} {tr : List σ}
    (h : accepts init step tr = .ok true) :
    ∃ b, (checked init step).Behaves b ∧ ∀ i (hi : i < tr.length), b i = tr[i] := by
  cases tr with
  | nil => simp [accepts, pure, Except.pure] at h
  | cons s rest =>
    obtain ⟨h1, h2⟩ := andM_ok h
    have hc := chain_ok h2
    refine ⟨fun i => (s :: rest)[min i rest.length]'(by simp; omega), ⟨by simpa [checked] using h1, fun i => ?_⟩,
      fun i hi => by simp at hi; simp [show min i rest.length = i by omega]⟩
    by_cases hi : i + 1 ≤ rest.length
    · right
      simp only [show min i rest.length = i by omega, show min (i + 1) rest.length = i + 1 by omega]
      exact hc i (by simp; omega)
    · left; simp only [show min i rest.length = rest.length by omega,
        show min (i + 1) rest.length = rest.length by omega]

/-- The position in a lasso of length `n` back to `j` at step `i`: the
trace's positions, then from the last back to `j`, and round again. -/
def lassoAt (n j i : Nat) : Nat := if i < j then i else j + (i - j) % (n - j)

theorem lassoAt_lt {n j : Nat} (hj : j < n) (i : Nat) : lassoAt n j i < n := by
  unfold lassoAt; split
  · omega
  · have := Nat.mod_lt (i - j) (show n - j > 0 by omega); omega

theorem lassoAt_of_lt {n j i : Nat} (hi : i < n) : lassoAt n j i = i := by
  unfold lassoAt; split
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Each step of a lasso goes on to the next position, or from the last back to `j`. -/
theorem lassoAt_succ {n j : Nat} (hj : j < n) (i : Nat) :
    lassoAt n j (i + 1) = lassoAt n j i + 1 ∨ (lassoAt n j i = n - 1 ∧ lassoAt n j (i + 1) = j) := by
  unfold lassoAt
  by_cases h1 : i + 1 < j
  · simp [h1, show i < j by omega]
  · by_cases h2 : i + 1 = j
    · left; simp [show i < j by omega, h2]
    · simp only [h1, show ¬ i < j by omega, ↓reduceIte]
      have hr := Nat.mod_lt (i - j) (show n - j > 0 by omega)
      rw [show i + 1 - j = (i - j) + 1 by omega]
      by_cases h3 : (i - j) % (n - j) + 1 < n - j
      · left; rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h3]; omega
      · right
        have h4 : (i - j) % (n - j) = n - j - 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [Nat.add_mod, h4]
        by_cases h5 : n - j = 1
        · simp [h5]
        · rw [Nat.mod_eq_of_lt (a := 1) (by omega), show n - j - 1 + 1 = n - j by omega, Nat.mod_self, Nat.add_zero]

/-- The behavior a lasso draws. -/
def lasso (tr : List σ) (j : Nat) (h : j < tr.length) (i : Nat) : σ :=
  tr[lassoAt tr.length j i]'(lassoAt_lt h i)

/-- A trace accepted whose last state steps back to its state `j` draws
a behavior. -/
theorem lasso_steps {init : σ → M Bool} {step : σ → σ → M Bool} {tr : List σ} {j : Nat}
    (hj : j < tr.length) (h : accepts init step tr = .ok true)
    (hl : step (tr[tr.length - 1]'(by omega)) tr[j] = .ok true) :
    init (lasso tr j hj 0) = .ok true ∧ (∀ i, step (lasso tr j hj i) (lasso tr j hj (i + 1)) = .ok true) ∧
      ∀ i (hi : i < tr.length), lasso tr j hj i = tr[i] := by
  have get : ∀ a b (ha : a < tr.length) (hb : b < tr.length), a = b → tr[a] = tr[b] := by
    intro a b _ _ e; subst e; rfl
  have hat : ∀ i (hi : i < tr.length), lasso tr j hj i = tr[i] := fun i hi =>
    get _ _ _ _ (lassoAt_of_lt hi)
  cases tr with
  | nil => simp at hj
  | cons s rest =>
    obtain ⟨h1, h2⟩ := andM_ok h
    have hstep := chain_ok h2
    refine ⟨by rw [hat 0 (by simp)]; exact h1, fun i => ?_, hat⟩
    unfold lasso
    rcases lassoAt_succ hj i with e | ⟨e1, e2⟩
    · have := lassoAt_lt hj (i + 1)
      rw [get _ _ _ (by omega) e]; exact hstep _ (by omega)
    · rw [get _ _ _ (by omega) e1, get _ _ _ hj e2]; exact hl

theorem lasso_behaves {init : σ → M Bool} {step : σ → σ → M Bool} {tr : List σ} {j : Nat}
    (hj : j < tr.length) (h : accepts init step tr = .ok true)
    (hl : step (tr[tr.length - 1]'(by omega)) tr[j] = .ok true) :
    (checked init step).Behaves (lasso tr j hj) ∧ ∀ i (hi : i < tr.length), lasso tr j hj i = tr[i] :=
  let ⟨h0, hs, hat⟩ := lasso_steps hj h hl
  ⟨⟨h0, fun i => .inr (hs i)⟩, hat⟩

/-! ## Linear-time temporal logic -/

/-- A formula in negation normal form, its atoms (`pos`, or negated) read
of a step. -/
inductive Ltl (α : Type) where
  | atom (a : α) (pos : Bool)
  | tt | ff
  | and (a b : Ltl α) | or (a b : Ltl α)
  | always (a : Ltl α) | eventually (a : Ltl α)
  deriving Inhabited

/-- `f` holds of the behavior `b`, `I a s t pos` saying that the atom `a`
is `pos` of the step from `s` to `t`. -/
def Ltl.Sat {σ : Type _} (I : α → σ → σ → Bool → Prop) (b : Nat → σ) : Ltl α → Prop
  | .atom a pos => I a (b 0) (b 1) pos
  | .tt => True
  | .ff => False
  | .and f g => f.Sat I b ∧ g.Sat I b
  | .or f g => f.Sat I b ∨ g.Sat I b
  | .always f => ∀ i, f.Sat I (fun k => b (i + k))
  | .eventually f => ∃ i, f.Sat I (fun k => b (i + k))

/-- Every atom of a formula. -/
def Ltl.All (P : α → Prop) : Ltl α → Prop
  | .atom a _ => P a
  | .tt | .ff => True
  | .and f g | .or f g => f.All P ∧ g.All P
  | .always f | .eventually f => f.All P

/-- The atoms of a formula. -/
def Ltl.atoms : Ltl α → List α
  | .atom a _ => [a]
  | .tt | .ff => []
  | .and f g | .or f g => f.atoms ++ g.atoms
  | .always f | .eventually f => f.atoms

theorem Ltl.all_true : ∀ f : Ltl α, f.All fun _ => True
  | .atom _ _ | .tt | .ff => trivial
  | .and f g | .or f g => ⟨Ltl.all_true f, Ltl.all_true g⟩
  | .always f | .eventually f => Ltl.all_true f

theorem Ltl.All.imp {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) {f : Ltl α} (h : f.All P) : f.All Q := by
  induction f with
  | atom => exact hPQ _ h
  | tt | ff => trivial
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | always _ ih | eventually _ ih => exact ih h

theorem Ltl.All.of_foldl_and {P : α → Prop} : ∀ {gs : List (Ltl α)} {f : Ltl α}, (gs.foldl .and f).All P → f.All P
  | [], _, h => h
  | g :: _, f, h => (Ltl.All.of_foldl_and (f := .and f g) h).1

section Fairness
variable (P : α → σ → σ → Bool) (b : Nat → σ) (E A : α)

/-- Atoms of a Boolean of each step. -/
def boolAtoms (a : α) (s t : σ) (pos : Bool) : Prop := P a s t = pos

/-- `WF`, as `Manyanlib/Ref/Check.lean` writes it, `[]<>(~E \/ A)`, is as
*Specifying Systems* defines it: `[]([]E => <>A)`. -/
theorem wf_iff :
    (Ltl.always (.eventually (.or (.atom E false) (.atom A true)))).Sat (boolAtoms P) b ↔
    ∀ i, (∀ j ≥ i, P E (b j) (b (j + 1))) → ∃ j ≥ i, P A (b j) (b (j + 1)) := by
  simp only [Ltl.Sat, boolAtoms, Nat.add_zero]
  constructor
  · intro h i hE
    obtain ⟨k, hk | hk⟩ := h i
    · have := hE (i + k) (by omega)
      rw [Nat.add_assoc] at this; rw [this] at hk; cases hk
    · exact ⟨i + k, by omega, by rw [Nat.add_assoc]; exact hk⟩
  · intro h i
    refine Classical.byContradiction fun hn => ?_
    have hall : ∀ j ≥ i, P E (b j) (b (j + 1)) := fun j hj => by
      cases e : P E (b j) (b (j + 1))
      · exact absurd ⟨j - i, .inl (by rw [show i + (j - i) = j by omega, ← Nat.add_assoc,
          show i + (j - i) = j by omega]; exact e)⟩ hn
      · rfl
    obtain ⟨j, hj, hA⟩ := h i hall
    exact hn ⟨j - i, .inr (by rw [show i + (j - i) = j by omega, ← Nat.add_assoc, show i + (j - i) = j by omega]; exact hA)⟩

/-- `SF`, as `Manyanlib/Ref/Check.lean` writes it, `[]<>E => []<>A`, is as
*Specifying Systems* defines it: `[]<>E` implies `[]<>A`. -/
theorem sf_iff :
    (Ltl.or (.eventually (.always (.atom E false))) (.always (.eventually (.atom A true)))).Sat
      (boolAtoms P) b ↔
    ((∀ i, ∃ j ≥ i, P E (b j) (b (j + 1))) → ∀ i, ∃ j ≥ i, P A (b j) (b (j + 1))) := by
  simp only [Ltl.Sat, boolAtoms, Nat.add_zero]
  constructor
  · rintro (⟨i, hi⟩ | h) hE k
    · obtain ⟨j, hj, e⟩ := hE i
      have := hi (j - i)
      rw [← Nat.add_assoc, show i + (j - i) = j by omega] at this
      rw [this] at e; cases e
    · obtain ⟨m, hm⟩ := h k
      exact ⟨k + m, by omega, by rw [Nat.add_assoc]; exact hm⟩
  · intro h
    by_cases hE : ∀ i, ∃ j ≥ i, P E (b j) (b (j + 1))
    · right; intro i
      obtain ⟨j, hj, e⟩ := h hE i
      exact ⟨j - i, by rw [← Nat.add_assoc, show i + (j - i) = j by omega]; exact e⟩
    · left
      obtain ⟨i, hi⟩ := Classical.not_forall.1 hE
      refine ⟨i, fun k => ?_⟩
      cases e : P E (b (i + k)) (b (i + (k + 1)))
      · rfl
      · exact absurd ⟨i + k, by omega, by rw [Nat.add_assoc]; exact e⟩ hi

end Fairness

/-! ## Formulas on a lasso -/

theorem allM_ok {p : α → M Bool} : ∀ {l : List α} {b},
    l.allM p = .ok b → if b then ∀ a ∈ l, p a = .ok true else ∃ a ∈ l, p a = .ok false
  | [], b, h => by simp [List.allM, pure, Except.pure] at h; subst h; simp
  | a :: l, b, h => by
    simp only [List.allM, bind, Except.bind] at h
    split at h; · cases h
    rename_i c hc
    cases c
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨a, List.mem_cons_self .., hc⟩
    · have := allM_ok h
      cases b
      · simp only [Bool.false_eq_true, ite_false] at this ⊢
        obtain ⟨x, hx, e⟩ := this; exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
      · simp only [ite_true] at this ⊢
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact this x hx

theorem lassoAt_add (n j q m : Nat) :
    lassoAt n j (q + m) = lassoAt n j (lassoAt n j q + m) := by
  unfold lassoAt
  by_cases hq : q < j
  · simp [hq]
  · simp only [hq, ↓reduceIte, show ¬ q + m < j by omega, show ¬ j + (q - j) % (n - j) + m < j by omega]
    rw [show q + m - j = (q - j) + m by omega, show j + (q - j) % (n - j) + m - j = (q - j) % (n - j) + m by omega,
      Nat.mod_add_mod]

/-- From position `k < n` on, a lasso of `n` states back to `j` is at
the positions from `min k j` up to `n`, and only there. -/
theorem lassoAt_from {n j k : Nat} (hj : j < n) (hk : k < n) (p : Nat) :
    (∃ i, lassoAt n j (k + i) = p) ↔ p ∈ List.range' (min k j) (n - min k j) := by
  simp only [List.mem_range'_1]
  constructor
  · rintro ⟨i, rfl⟩
    have := lassoAt_lt hj (k + i)
    revert this; unfold lassoAt; split <;> intro <;> omega
  · intro ⟨h1, h2⟩
    by_cases hp : k ≤ p
    · exact ⟨p - k, by rw [show k + (p - k) = p by omega]; exact lassoAt_of_lt (by omega)⟩
    · refine ⟨n - k + (p - j), ?_⟩
      unfold lassoAt
      simp only [show ¬ k + (n - k + (p - j)) < j by omega, ↓reduceIte]
      rw [show k + (n - k + (p - j)) - j = (p - j) + (n - j) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

/-- Whether `f` holds of a lasso from position `k` on, each atom `a`
evaluated by `atom a` on a step. -/
def holdsOnLasso (atom : α → σ → σ → M Bool) (tr : List σ) (j : Nat) (h : j < tr.length) :
    Ltl α → Nat → M Bool
  | .atom a pos, k => do pure ((← atom a (lasso tr j h k) (lasso tr j h (k + 1))) == pos)
  | .tt, _ => pure true
  | .ff, _ => pure false
  | .and f g, k => holdsOnLasso atom tr j h f k <&&> holdsOnLasso atom tr j h g k
  | .or f g, k => holdsOnLasso atom tr j h f k <||> holdsOnLasso atom tr j h g k
  | .always f, k => (List.range' (min k j) (tr.length - min k j)).allM (holdsOnLasso atom tr j h f)
  | .eventually f, k => (List.range' (min k j) (tr.length - min k j)).anyM (holdsOnLasso atom tr j h f)

/-- Atoms as `atom` evaluates them. -/
def evalAtoms (atom : α → σ → σ → M Bool) (a : α) (s t : σ) (pos : Bool) : Prop := atom a s t = .ok pos

theorem lasso_mem {tr : List σ} {j : Nat} (h : j < tr.length) (i : Nat) : lasso tr j h i ∈ tr := by
  unfold lasso; exact List.getElem_mem _

/-- Where `holdsOnLasso` answers, it answers whether `f` holds of the
lasso from `k` on, its atoms read by any `I` that agrees with `atom`
where `atom` answers, of the atoms of `f` (`P`) on the states of the
trace. -/
theorem holdsOnLasso_sat {atom : α → σ → σ → M Bool} {tr : List σ} {j : Nat} (h : j < tr.length)
    {I : α → σ → σ → Bool → Prop} {P : α → Prop}
    (hI : ∀ a, P a → ∀ s ∈ tr, ∀ t ∈ tr, ∀ v, atom a s t = .ok v → ∀ pos, (I a s t pos ↔ v = pos)) :
    ∀ (f : Ltl α) {k b}, f.All P → k < tr.length → holdsOnLasso atom tr j h f k = .ok b →
      (f.Sat I (fun m => lasso tr j h (k + m)) ↔ b = true) := by
  -- the lasso from `q` on is the lasso from `lassoAt q` on
  have shift : ∀ q, (fun m => lasso tr j h (q + m)) = (fun m => lasso tr j h (lassoAt tr.length j q + m)) :=
    fun q => funext fun m => by
      unfold lasso
      have e := lassoAt_add tr.length j q m
      have get : ∀ a b (ha : a < tr.length) (hb : b < tr.length), a = b → tr[a] = tr[b] := by
        intro a b _ _ e; subst e; rfl
      exact get _ _ _ _ e
  intro f
  induction f with
  | atom a pos =>
    intro k b hP _ hb
    simp only [holdsOnLasso, bind, Except.bind] at hb
    split at hb; · cases hb
    rename_i c hc
    simp only [pure, Except.pure, Except.ok.injEq] at hb; subst hb
    simp only [Ltl.Sat, Nat.add_zero]
    rw [hI a hP _ (lasso_mem h _) _ (lasso_mem h _) c hc pos]
    simp
  | tt => intro k b _ _ hb; simp [holdsOnLasso, pure, Except.pure] at hb; subst hb; simp [Ltl.Sat]
  | ff => intro k b _ _ hb; simp [holdsOnLasso, pure, Except.pure] at hb; subst hb; simp [Ltl.Sat]
  | and f g ihf ihg =>
    intro k b hP hk hb
    simp only [holdsOnLasso, andM, bind, Except.bind] at hb
    split at hb; · cases hb
    rename_i c hc
    cases c
    · simp [toBool, pure, Except.pure] at hb; subst hb; simp [Ltl.Sat, ihf hP.1 hk hc]
    · simp only [toBool] at hb; simp [Ltl.Sat, ihf hP.1 hk hc, ihg hP.2 hk hb]
  | or f g ihf ihg =>
    intro k b hP hk hb
    simp only [holdsOnLasso, orM, bind, Except.bind] at hb
    split at hb; · cases hb
    rename_i c hc
    cases c
    · simp only [toBool] at hb; simp [Ltl.Sat, ihf hP.1 hk hc, ihg hP.2 hk hb]
    · simp [toBool, pure, Except.pure] at hb; subst hb; simp [Ltl.Sat, ihf hP.1 hk hc]
  | always f ih =>
    intro k b hP hk hb
    simp only [holdsOnLasso] at hb
    have ha := allM_ok hb
    simp only [Ltl.Sat]
    have step : ∀ i, f.Sat I (fun m => lasso tr j h (k + (i + m))) =
        f.Sat I (fun m => lasso tr j h (lassoAt tr.length j (k + i) + m)) := fun i => by
      rw [← shift (k + i)]; simp only [Nat.add_assoc]
    simp only [step]
    cases b
    · simp only [Bool.false_eq_true, ite_false, iff_false] at ha ⊢
      obtain ⟨p, hp, e⟩ := ha
      obtain ⟨i, rfl⟩ := (lassoAt_from h hk p).2 hp
      intro hall
      exact absurd ((ih hP (lassoAt_lt h _) e).1 (hall i)) (by simp)
    · simp only [ite_true, iff_true] at ha ⊢
      intro i
      exact (ih hP (lassoAt_lt h _) (ha _ ((lassoAt_from h hk _).1 ⟨i, rfl⟩))).2 rfl
  | eventually f ih =>
    intro k b hP hk hb
    simp only [holdsOnLasso] at hb
    have ha := anyM_ok hb
    simp only [Ltl.Sat]
    have step : ∀ i, f.Sat I (fun m => lasso tr j h (k + (i + m))) =
        f.Sat I (fun m => lasso tr j h (lassoAt tr.length j (k + i) + m)) := fun i => by
      rw [← shift (k + i)]; simp only [Nat.add_assoc]
    simp only [step]
    cases b
    · simp only [Bool.false_eq_true, ite_false, iff_false, not_exists] at ha ⊢
      intro i hi
      have := (ih hP (lassoAt_lt h _) (ha _ ((lassoAt_from h hk _).1 ⟨i, rfl⟩))).1 hi
      cases this
    · simp only [ite_true, iff_true] at ha ⊢
      obtain ⟨p, hp, e⟩ := ha
      obtain ⟨i, rfl⟩ := (lassoAt_from h hk p).2 hp
      exact ⟨i, (ih hP (lassoAt_lt h _) e).2 rfl⟩

/-- Where `holdsOnLasso` answers, it answers whether `f` holds of the
lasso from `k` on, its atoms as `atom` evaluates them. -/
theorem holdsOnLasso_iff {atom : α → σ → σ → M Bool} {tr : List σ} {j : Nat} (h : j < tr.length)
    (f : Ltl α) {k b} (hk : k < tr.length) (hb : holdsOnLasso atom tr j h f k = .ok b) :
    f.Sat (evalAtoms atom) (fun m => lasso tr j h (k + m)) ↔ b = true :=
  holdsOnLasso_sat h (P := fun _ => True) (fun _ _ _ _ _ _ v hv pos => by simp [evalAtoms, hv])
    f (Ltl.all_true f) hk hb

end Manyanlib.Ref
