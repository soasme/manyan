import Ref.Twin
import Ref.Canon

/-!
# A fragment of the language, by induction

The evaluator's answers for a fragment of the language, by induction
over its expressions (`Frag`, by kind):
- atoms: literals, names bound to atoms, and `+`, `-`, `*` of integers;
- of any kind: `LET x == d IN e` and names defined, as `x == d`;
- sets of atoms: names bound to them, enumerated or kept unevaluated,
  set literals of atoms, `\cup`, `\cap`, `\`, `{x \in S : p}`,
  `{e : x \in S}` and `a..b`;
- Booleans: `=` of atoms or of sets, `\in`, `\subseteq`, `/\`, `\/`,
  `~`, `\A x \in S : p`, `\E x \in S : p`, and `<`, `<=`, `>`, `>=` of
  integers.

A binder's body is in the fragment for each member of its set, with the
name bound to it. `den` gives each expression its denotation: an atom,
a set of atoms, or a proposition, from its names' denotations (`δ`).

The theorem (`Frag.sound`): at any depth, an expression of the fragment
is `unknown` or has a value as its denotation says (`Good`, `Holds`); it
is never `undef`. A set is `Atoms`: enumerated, its elements are the
denotation's; and membership in it, at any depth, is `unknown` or
answers by the denotation. These are claims about answers only, so no
depth is needed. So a Boolean of the fragment answers, where it answers,
its denotation, and two environments whose names denote alike (one `δ`
for both), however their sets are written, give it the same answer
(`Frag.twins`).
-/
namespace Ref

theorem Binder.eq_of_beq {b c : Binder} (h : (b == c) = true) : b = c := by
  cases b <;> cases c <;> first | rfl | exact nomatch h

mutual
/-- Expressions written alike are one. -/
theorem Expr.eq_of_same : ∀ (a : Expr) {b : Expr}, a.same b = true → a = b
  | .bool _, b, h | .int _, b, h | .str _, b, h | .name _, b, h => by
    cases b <;> simp_all [Expr.same]
  | .op _ as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_sameList as h.2]
  | .bind _ _ s e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [Binder.eq_of_beq h.1.1.1, h.1.1.2, Expr.eq_of_same s h.1.2, Expr.eq_of_same e h.2]
  | .lambda _ e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1, Expr.eq_of_same e h.2]
  | .record as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .recordSet as, b, h => by
    cases b <;> simp only [Expr.same, reduceCtorEq] at h
    rw [Expr.eq_of_sameFields as h]
  | .except e as, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
    rw [Expr.eq_of_same e h.1, Expr.eq_of_sameUpdates as h.2]
  | .letIn _ _ d e, b, h => by
    cases b <;> simp only [Expr.same, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
    rw [h.1.1.1, h.1.1.2, Expr.eq_of_same d h.1.2, Expr.eq_of_same e h.2]
  | .case as (some e), b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, Bool.and_eq_true, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h.1, Expr.eq_of_same e h.2]
    | _ => simp [Expr.same] at h
  | .case as none, b, h => by
    cases b with
    | case bs o =>
      cases o <;> simp only [Expr.same, reduceCtorEq] at h
      rw [Expr.eq_of_sameArms as h]
    | _ => simp [Expr.same] at h
theorem Expr.eq_of_sameList : ∀ (l : List Expr) {l' : List Expr}, Expr.sameList l l' = true → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', h => by
    simp only [Expr.sameList, Bool.and_eq_true] at h
    rw [Expr.eq_of_same a h.1, Expr.eq_of_sameList l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameFields : ∀ (l : List (String × Expr)) {l' : List (String × Expr)}, Expr.sameFields l l' = true → l = l'
  | [], [], _ => rfl
  | (x, a) :: l, (y, b) :: l', h => by
    simp only [Expr.sameFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameFields l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameUpdates : ∀ (l : List (List Expr × Expr)) {l' : List (List Expr × Expr)}, Expr.sameUpdates l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameUpdates, Bool.and_eq_true] at h
    rw [Expr.eq_of_sameList p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameUpdates l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
theorem Expr.eq_of_sameArms : ∀ (l : List (Expr × Expr)) {l' : List (Expr × Expr)}, Expr.sameArms l l' = true → l = l'
  | [], [], _ => rfl
  | (p, a) :: l, (q, b) :: l', h => by
    simp only [Expr.sameArms, Bool.and_eq_true] at h
    rw [Expr.eq_of_same p h.1.1, Expr.eq_of_same a h.1.2, Expr.eq_of_sameArms l h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
end

/-- The operators `op` treats apart from the rest. -/
def special : List String :=
  ["IF", "'", "UNCHANGED", "ENABLED", "[]", "<>", "=", "#", "[A]_", "<<A>>_", "~>", "WF_", "SF_"]

theorem op_strict (c : Ctx) {σ ρ o args} (hl : c.lookup ρ o = none) (ho : o ∉ special) :
    c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
  simp only [special, List.mem_cons, List.not_mem_nil, or_false, not_or] at ho
  unfold Ctx.op; rw [hl]
  split
  · simp at *
  · simp at *
  · simp [ho]
  · split <;> simp_all
  · split <;> simp_all
  · rfl

/-- What an expression of the fragment denotes: an atom, a set of atoms
(those a predicate holds of), or a proposition. -/
inductive D where
  | atom (v : Val)
  | set (P : Val → Prop)
  | prop (p : Prop)

namespace D
def holds : D → Prop
  | prop p => p
  | _ => False

def mem (v : Val) : D → Prop
  | set P => P v
  | _ => False

/-- `=` between denotations. -/
def eqv : D → D → Prop
  | atom u, atom v => u = v
  | set P, set Q => ∀ v, P v ↔ Q v
  | prop p, prop q => p ↔ q
  | _, _ => False

theorem eqv_refl : ∀ d : D, d.eqv d
  | atom _ => rfl
  | set _ => fun _ => Iff.rfl
  | prop _ => Iff.rfl

/-- An operator of integers (`arith`) applied to two. -/
def arith (o : String) (m n : Int) : D :=
  match o with
  | "+" => atom (.int (m + n))
  | "-" => atom (.int (m - n))
  | "*" => atom (.int (m * n))
  | "<" => prop (m < n)
  | "<=" => prop (m ≤ n)
  | ">" => prop (m > n)
  | ">=" => prop (m ≥ n)
  | ".." => set fun v => ∃ i, v = .int i ∧ m ≤ i ∧ i ≤ n
  | _ => prop False
end D

/-- The denotations of names. -/
abbrev DEnv := String → D

/-- `δ` with `x` denoting `d`. -/
def DEnv.bind (δ : DEnv) (x : String) (d : D) : DEnv := fun y => if y = x then d else δ y

/-! ## Denotations -/

mutual
/-- The denotation of an expression, `δ` giving the names theirs. -/
def den (δ : DEnv) : Expr → D
  | .bool b => .atom (.bool b)
  | .int n => .atom (.int n)
  | .str s => .atom (.str s)
  | .name x => δ x
  | .op "{}" ts => .set fun v => .atom v ∈ dens δ ts
  | .op "\\cup" [a, b] => .set fun v => (den δ a).mem v ∨ (den δ b).mem v
  | .op "\\cap" [a, b] => .set fun v => (den δ a).mem v ∧ (den δ b).mem v
  | .op "\\" [a, b] => .set fun v => (den δ a).mem v ∧ ¬ (den δ b).mem v
  | .op "=" [a, b] => .prop ((den δ a).eqv (den δ b))
  | .op "\\in" [a, b] => .prop (match den δ a with | .atom u => (den δ b).mem u | _ => False)
  | .op "\\subseteq" [a, b] => .prop (∀ v, (den δ a).mem v → (den δ b).mem v)
  | .op "/\\" [p, q] => .prop ((den δ p).holds ∧ (den δ q).holds)
  | .op "\\/" [p, q] => .prop ((den δ p).holds ∨ (den δ q).holds)
  | .op "~" [p] => .prop ¬ (den δ p).holds
  | .op o [a, b] => match den δ a, den δ b with
    | .atom (.int m), .atom (.int n) => D.arith o m n
    | _, _ => .prop False
  | .bind .filter x s p => .set fun v => (den δ s).mem v ∧ (den (δ.bind x (.atom v)) p).holds
  | .bind .map x s e => .set fun v => ∃ u, (den δ s).mem u ∧ den (δ.bind x (.atom u)) e = .atom v
  | .bind .all x s p => .prop (∀ v, (den δ s).mem v → (den (δ.bind x (.atom v)) p).holds)
  | .bind .ex x s p => .prop (∃ v, (den δ s).mem v ∧ (den (δ.bind x (.atom v)) p).holds)
  | .letIn x [] d body => den (δ.bind x (den δ d)) body
  | _ => .prop False
  termination_by structural e => e
def dens (δ : DEnv) : List Expr → List D
  | [] => []
  | e :: es => den δ e :: dens δ es
  termination_by structural es => es
end


/-! ## Answers, where there are any -/

/-- `r` is `unknown`, or a value `Φ` holds of: never `undef`. -/
def Good {α} (r : M α) (Φ : α → Prop) : Prop := known r → ∃ a, r = .ok a ∧ Φ a

namespace Good
variable {α β : Type} {Φ : α → Prop} {Ψ : β → Prop}

theorem ok {r : M α} (h : Good r Φ) {a} (e : r = .ok a) : Φ a := by
  obtain ⟨b, e', hb⟩ := h (by rw [e]; intro _ h; cases h)
  rw [e] at e'; cases e'; exact hb

theorem cases {r : M α} (h : Good r Φ) : (∃ a, r = .ok a ∧ Φ a) ∨ ∃ why, r = .error (.unknown why) := by
  rcases r with (why | why) | a
  · obtain ⟨_, e, _⟩ := h (fun _ h => nomatch h); cases e
  · exact .inr ⟨why, rfl⟩
  · exact .inl ⟨a, rfl, h.ok rfl⟩

theorem unknown {why} : Good (.error (.unknown why) : M α) Φ := fun k => absurd rfl (k why)

theorem pure {a : α} (h : Φ a) : Good (Pure.pure a : M α) Φ := fun _ => ⟨a, rfl, h⟩

theorem imp {r : M α} {Φ' : α → Prop} (h : Good r Φ) (f : ∀ a, Φ a → Φ' a) : Good r Φ' := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (f a ha)
  · exact unknown

theorem bind {m : M α} {f : α → M β} (h : Good m Φ) (hf : ∀ a, Φ a → Good (f a) Ψ) : Good (m >>= f) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact hf a ha
  · exact unknown

theorem map {m : M α} {f : α → β} (h : Good m Φ) (hf : ∀ a, Φ a → Ψ (f a)) : Good (f <$> m) Ψ := by
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨why, rfl⟩
  · exact Good.pure (hf a ha)
  · exact unknown
end Good

/-- `anyOf` of results each answering a proposition, where it answers. -/
theorem anyOf_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (anyOf (l.map Prod.fst)) (· = true ↔ ∃ p ∈ l, p.2)
  | [], _ => Good.pure (by simp)
  | (r, P) :: l, h => by
    have ih := anyOf_good l fun p hp => h p (.tail _ hp)
    rw [List.map_cons, anyOf_cons]
    rcases (h (r, P) (.head _)).cases with ⟨b, rfl, hb⟩ | ⟨why, rfl⟩
    · cases b
      · exact ih.imp fun a ha => by simp at hb; simp [ha, hb]
      · exact Good.pure (by simp at hb; exact ⟨fun _ => ⟨_, .head _, hb⟩, fun _ => rfl⟩)
    · rcases ih.cases with ⟨a, e, ha⟩ | ⟨why', e⟩
      · rw [e]; cases a
        · exact Good.unknown
        · exact Good.pure (by
            obtain ⟨p, hp, hp2⟩ := ha.1 rfl
            exact ⟨fun _ => ⟨p, .tail _ hp, hp2⟩, fun _ => rfl⟩)
      · rw [e]; exact Good.unknown

/-- `strictAll` of results each answering a proposition. -/
theorem strictAll_good : ∀ l : List (M Bool × Prop), (∀ p ∈ l, Good p.1 (· = true ↔ p.2)) →
    Good (strictAll (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2)
  | [], _ => by simp [strictAll]; exact Good.pure (by simp)
  | (r, P) :: l, h => by
    rw [List.map_cons, strictAll_cons]
    exact (h _ (.head _)).bind fun b hb => (strictAll_good l fun p hp => h p (.tail _ hp)).bind
      fun c hc => Good.pure (by
        simp only [Bool.and_eq_true, hb, hc, List.mem_cons, forall_eq_or_imp])

open Classical in
/-- `allOf`, as `strictAll`. -/
theorem allOf_good (l : List (M Bool × Prop)) (h : ∀ p ∈ l, Good p.1 (· = true ↔ p.2)) :
    Good (allOf (l.map Prod.fst)) (· = true ↔ ∀ p ∈ l, p.2) := by
  unfold allOf
  have := anyOf_good (l.map fun p => ((! ·) <$> p.1, ¬ p.2)) fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (h q hq).map fun b hb => by cases b <;> simp_all
  have e : (l.map Prod.fst).map (fun r => (! ·) <$> r) =
      (l.map fun p => ((! ·) <$> p.1, ¬ p.2)).map Prod.fst := by simp
  rw [e]
  refine this.map fun b hb => ?_
  have key : (∃ p ∈ l.map (fun p => ((! ·) <$> p.1, ¬ p.2)), p.2) ↔ ∃ q ∈ l, ¬ q.2 := by
    simp only [List.mem_map]
    exact ⟨fun ⟨_, ⟨q, hq, e⟩, h⟩ => ⟨q, hq, by subst e; exact h⟩, fun ⟨q, hq, h⟩ => ⟨_, ⟨q, hq, rfl⟩, h⟩⟩
  rw [key] at hb
  cases b <;> simp only [Bool.not_false, Bool.not_true, true_iff, Bool.false_eq_true, false_iff] at hb ⊢
  · intro q hq; exact Classical.byContradiction fun h => hb ⟨q, hq, h⟩
  · obtain ⟨q, hq, h⟩ := hb; exact fun h' => h (h' q hq)

theorem filterAuxM_good {p : Val → M Bool} {Q : Val → Prop} : ∀ (l acc : List Val),
    (∀ v ∈ l, Good (p v) (· = true ↔ Q v)) →
    Good (List.filterAuxM p l acc) (fun r => ∀ v, v ∈ r ↔ v ∈ acc ∨ (v ∈ l ∧ Q v))
  | [], acc, _ => Good.pure (by simp)
  | a :: l, acc, h => by
    simp only [List.filterAuxM]
    refine (h a (.head _)).bind fun b hb => (filterAuxM_good l _ fun v hv => h v (.tail _ hv)).imp
      fun r hr v => ?_
    rw [hr v]
    cases b <;> by_cases e : v = a <;> simp_all

theorem filterM_good {p : Val → M Bool} {Q : Val → Prop} {l : List Val}
    (h : ∀ v ∈ l, Good (p v) (· = true ↔ Q v)) :
    Good (l.filterM p) (fun r => ∀ v, v ∈ r ↔ v ∈ l ∧ Q v) := by
  unfold List.filterM
  exact (filterAuxM_good l [] h).bind fun r hr => Good.pure fun v => by simp [hr v]

theorem mapM_good {α β : Type} {f : α → M β} {Φ : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, Good (f a) (Φ a)) →
    Good (l.mapM f) (fun vs => (∀ a ∈ l, ∃ b ∈ vs, Φ a b) ∧ ∀ b ∈ vs, ∃ a ∈ l, Φ a b)
  | [], _ => by rw [List.mapM_nil]; exact Good.pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    refine (h a (.head _)).bind fun b hb => (mapM_good fun a' ha' => h a' (.tail _ ha')).bind
      fun bs ⟨h1, h2⟩ => Good.pure ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, .head _, hb⟩
      · obtain ⟨c, hc, e⟩ := h1 a' ha'; exact ⟨c, .tail _ hc, e⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, .head _, hb⟩
      · obtain ⟨c, hc, e⟩ := h2 b' hb'; exact ⟨c, .tail _ hc, e⟩

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `=` with an atom, at any depth, where it answers. -/
theorem eq_good (k) {u : Val} (hu : u.atom) (v) :
    Good ((tie (.classical χ) w k).eq v u) (· = true ↔ v = u) := by
  cases k with
  | zero => exact Good.unknown
  | succ i =>
    rw [tie_eq]
    obtain ⟨b, hb⟩ := equal_atom_ok (tie (.classical χ) w i) (tie_O ..) hu v
    have hO : (tie (.classical χ) w i).O.Apart := by rw [tie_O]; exact apart_classical χ
    have := equal_atom _ hO hu v
    rw [hb] at this ⊢
    exact Good.pure (by simpa using this)

theorem anyOf_eq_good (k) {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    Good (anyOf (l.map ((tie (.classical χ) w k).eq v))) (· = true ↔ v ∈ l) := by
  have := anyOf_good (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)) fun p hp => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
    exact eq_good k (hl u hu) v
  have e : (l.map fun u => ((tie (.classical χ) w k).eq v u, v = u)).map Prod.fst =
      l.map ((tie (.classical χ) w k).eq v) := by simp
  rw [e] at this
  refine this.imp fun b hb => hb.trans ⟨fun ⟨p, hp, h⟩ => ?_, fun h => ⟨_, List.mem_map.2 ⟨v, h, rfl⟩, rfl⟩⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
  exact (show v = u from h) ▸ hu

/-- `mkSet` of atoms, where it answers, enumerates them. -/
theorem mkSet_good (k) {vs : List Val} (hv : ∀ u ∈ vs, u.atom) :
    Good ((tie (.classical χ) w k).mkSet vs) (fun R => ∃ z, R = .set z ∧ ∀ v, v ∈ z ↔ v ∈ vs) := by
  unfold Ctx.mkSet
  split
  · exact Good.unknown
  have : ∀ (vs out : List Val), (∀ u ∈ vs, u.atom) → (∀ u ∈ out, u.atom) →
      Good (vs.foldlM (fun out v => do
        pure (if ← anyOf (out.map ((tie (.classical χ) w k).eq v)) then out else out ++ [v])) out)
        (fun r => ∀ v, v ∈ r ↔ v ∈ out ∨ v ∈ vs) := by
    intro vs
    induction vs with
    | nil => intro out _ _; exact Good.pure (by simp)
    | cons a vs ih =>
      intro out hv ho
      rw [List.foldlM_cons]
      refine Good.bind (Φ := fun r : List Val => (∀ u ∈ r, u.atom) ∧ ∀ v, v ∈ r ↔ v ∈ out ∨ v = a)
        ((anyOf_eq_good k ho a).bind fun b hb => Good.pure ?_) fun r ⟨hr, hm⟩ =>
          (ih r (fun u hu => hv u (.tail _ hu)) hr).imp fun r' h' v => by
            rw [h', hm]; simp [or_assoc]
      cases b
      · refine ⟨fun u hu => ?_, fun v => by simp⟩
        rcases List.mem_append.1 hu with h | h
        · exact ho u h
        · rw [List.mem_singleton.1 h]; exact hv a (.head _)
      · exact ⟨ho, fun v => ⟨.inl, fun h => h.elim id fun e => e ▸ hb.1 rfl⟩⟩
  exact (this vs [] hv (by simp)).map fun r hr => ⟨r, rfl, fun v => by simp [hr v]⟩

open Classical in
/-- The classical `\A` over a set kept unevaluated, where it answers. -/
theorem classical_all_good {mem p : Val → M Bool} {P Q : Val → Prop}
    (hm : ∀ v, Good (mem v) (· = true ↔ P v)) (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).all mem p) (· = true ↔ ∀ v, P v → Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hd, hk⟩ := hc
    have hmem : ∀ v, mem v = .ok true ↔ P v := fun v => by
      obtain ⟨a, e, ha⟩ := hm v (hd v); rw [e, ← ha]; simp
    have hpv : ∀ v, P v → ∃ b, p v = .ok b ∧ (b = true ↔ Q v) := fun v hv =>
      hp v hv (hk v ((hmem v).2 hv))
    split
    rotate_left
    · rename_i hn
      exact absurd (fun v e => by
        obtain ⟨b, e', -⟩ := hpv v ((hmem v).1 e); rw [e']; cases b <;> simp) hn
    refine Good.pure ?_
    simp only [decide_eq_true_eq]
    refine forall_congr' fun v => ?_
    rw [hmem v]
    refine ⟨fun h hv => ?_, fun h hv => ?_⟩
    · obtain ⟨b, e, hb⟩ := hpv v hv; rw [e] at h; cases h hv; exact hb.1 rfl
    · obtain ⟨b, e, hb⟩ := hpv v hv; rw [e, hb.2 (h hv)]
  · exact Good.unknown

open Classical in
/-- The classical `=` of sets, one kept unevaluated, where it answers. -/
theorem classical_same_good {a b : Val → M Bool} {P Q : Val → Prop}
    (ha : ∀ v, Good (a v) (· = true ↔ P v)) (hb : ∀ v, Good (b v) (· = true ↔ Q v)) :
    Good ((Oracle.classical χ).same a b) (· = true ↔ ∀ v, P v ↔ Q v) := by
  simp only [Oracle.classical]
  split
  · rename_i hc
    obtain ⟨hda, hdb⟩ := hc
    have h1 : ∀ v, a v = .ok true ↔ P v := fun v => by
      obtain ⟨x, e, hx⟩ := ha v (hda v); rw [e, ← hx]; simp
    have h2 : ∀ v, b v = .ok true ↔ Q v := fun v => by
      obtain ⟨x, e, hx⟩ := hb v (hdb v); rw [e, ← hx]; simp
    exact Good.pure (by simp only [decide_eq_true_eq, h1, h2])
  · exact Good.unknown

end

/-! ## Sets of atoms -/

section
variable {χ : (Val → Prop) → Val} {w : World}

variable (χ w) in
/-- `S` is a set of atoms, those `P` holds of: enumerated, its elements
are they; and membership in it, at any depth, is `unknown` or answers by
`P`. -/
def Atoms (S : Val) (P : Val → Prop) : Prop :=
  S.isSet ∧ (∀ s, S = .lazy s → s.infinite = false) ∧ (∀ v, P v → v.atom) ∧
    (∀ l, S = .set l → ∀ v, v ∈ l ↔ P v) ∧
    ∀ k v, Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v)

theorem Atoms.mem {S P} (h : Atoms χ w S P) (k v) :
    Good ((tie (.classical χ) w k).mem v S) (· = true ↔ P v) := h.2.2.2.2 k v

theorem Atoms.isSet {S P} (h : Atoms χ w S P) : S.isSet := h.1

theorem Atoms.congr {S P P'} (h : Atoms χ w S P) (e : ∀ v, P v ↔ P' v) : Atoms χ w S P' := by
  have : P = P' := funext fun v => propext (e v)
  exact this ▸ h

/-- An enumerated set of atoms. -/
theorem atoms_set {l : List Val} {P : Val → Prop} (hP : ∀ v, P v → v.atom) (hl : ∀ v, v ∈ l ↔ P v) :
    Atoms χ w (.set l) P := by
  refine ⟨rfl, (fun _ h => nomatch h), hP, (fun _ h => by cases h; exact hl), fun k v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    exact (anyOf_eq_good j (fun u hu => hP u ((hl u).1 hu)) v).imp fun b hb => hb.trans (hl v)

/-- `A \cup B` kept unevaluated. -/
theorem atoms_cup {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Atoms χ w (.lazy (.cup A B)) fun v => P v ∨ Q v := by
  refine ⟨rfl, ?_, fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v), (fun _ h => nomatch h), fun k v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hB.2.1; have := hA.1; have := hB.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      have := anyOf_good [((tie (.classical χ) w j).mem v A, P v), ((tie (.classical χ) w j).mem v B, Q v)]
        (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hA.mem j v, hB.mem j v⟩)
      exact this.imp fun b hb => by simpa using hb

/-- `A \ B` kept unevaluated. -/
theorem atoms_diff {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Atoms χ w (.lazy (.diff A B)) fun v => P v ∧ ¬ Q v := by
  refine ⟨rfl, ?_, fun v h => hA.2.2.1 v h.1, (fun _ h => nomatch h), fun k v => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hA.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · cases k with
    | zero => exact Good.unknown
    | succ j =>
      change Good (do pure ((← _) && !(← _)) : M Bool) _
      exact (hA.mem j v).bind fun a ha => (hB.mem j v).bind fun c hc => Good.pure (by
        show _ ↔ P v ∧ ¬ Q v
        rw [← ha, ← hc]; cases a <;> cases c <;> simp)

/-- Enumerating a sublist of atoms. -/
theorem atoms_mkSet {k vs P} (hP : ∀ v, P v → v.atom) (hv : ∀ v, v ∈ vs ↔ P v) :
    Good ((tie (.classical χ) w k).mkSet vs) (Atoms χ w · P) :=
  (mkSet_good k fun u hu => hP u ((hv u).1 hu)).imp fun _ ⟨_, e, hz⟩ =>
    e ▸ atoms_set hP fun v => (hz v).trans (hv v)

theorem strict2_cup (k) {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cup" A B) (Atoms χ w · fun v => P v ∨ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact atoms_mkSet (fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v))
      (fun v => by rw [List.mem_append, hA.2.2.2.1 _ rfl, hB.2.2.2.1 _ rfl])
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_cup hA hB)

theorem strict2_diff (k) {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\" A B) (Atoms χ w · fun v => P v ∧ ¬ Q v) := by
  simp only [Ctx.strict2]
  split
  · simp only [hB.isSet, Bool.not_true, Bool.false_eq_true, ite_false]
    refine (filterM_good (Q := fun v => ¬ Q v) fun v _ => (hB.mem k v).map fun b hb => ?_).bind
      fun r hr => atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
    cases b <;> simp_all
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure (atoms_diff hA hB)

theorem strict2_cap (k) {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Good ((tie (.classical χ) w k).strict2 "\\cap" A B) (Atoms χ w · fun v => P v ∧ Q v) := by
  simp only [Ctx.strict2]
  split
  · exact (filterM_good fun v _ => hB.mem k v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hA.2.2.2.1 _ rfl]
  · exact (filterM_good fun v _ => hA.mem k v).bind fun r hr =>
      atoms_mkSet (fun v h => hA.2.2.1 v h.1) fun v => by rw [hr, hB.2.2.2.1 _ rfl, and_comm]
  · simp only [hA.isSet, hB.isSet, Bool.and_self, ite_true]
    exact Good.pure ((atoms_diff hA (atoms_diff hA hB)).congr fun v => by
      constructor
      · rintro ⟨p, h⟩; exact ⟨p, Classical.byContradiction fun q => h ⟨p, q⟩⟩
      · rintro ⟨p, q⟩; exact ⟨p, fun h => h.2 q⟩)

/-- `S = T` of sets of atoms, where it answers. -/
theorem equal_good (k) {S T P Q} (hS : Atoms χ w S P) (hT : Atoms χ w T Q) :
    Good ((tie (.classical χ) w k).equal S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  have hO : (tie (.classical χ) w k).O = .classical χ := tie_O ..
  have same : Good ((tie (.classical χ) w k).O.same ((tie (.classical χ) w k).mem · S)
      ((tie (.classical χ) w k).mem · T)) (· = true ↔ ∀ v, P v ↔ Q v) := by
    rw [hO]; exact classical_same_good (hS.mem k) (hT.mem k)
  unfold Ctx.equal
  split
  case h_5 x y =>
    have hx := hS.2.2.2.1 x rfl
    have hy := hT.2.2.2.1 y rfl
    have := allOf_good ((x.map fun u => ((tie (.classical χ) w k).mem u (.set y), Q u)) ++
        (y.map fun u => ((tie (.classical χ) w k).mem u (.set x), P u))) (by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact hT.mem k u
      · exact hS.mem k u)
    simp only [List.map_append, List.map_map] at this
    refine this.imp fun b hb => hb.trans ⟨fun h v => ?_, fun h p hp => ?_⟩
    · rw [← hx, ← hy]
      exact ⟨fun hv => (hy v).2 (h _ (List.mem_append_left _ (List.mem_map.2 ⟨v, hv, rfl⟩))),
        fun hv => (hx v).2 (h _ (List.mem_append_right _ (List.mem_map.2 ⟨v, hv, rfl⟩)))⟩
    · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hp
      · exact (h u).1 ((hx u).1 hu)
      · exact (h u).2 ((hy u).1 hu)
  case h_7 =>
    simp only [isFcn_of_isSet hS.isSet, Bool.false_and, hS.isSet, hT.isSet, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false]
    split
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · exact absurd (hS.2.1 _ rfl) (by simp [Lazy.infinite])
    · rw [hS.2.1 _ rfl]; exact same
    · rw [hT.2.1 _ rfl]; exact same
    · exact same
  all_goals exact absurd hS.isSet (by simp [Val.isSet])

end

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `\A v \in S : p v` over a set of atoms, where it answers. -/
theorem all_good (k) {S P} (hS : Atoms χ w S P) {p : Val → M Bool} {Q : Val → Prop}
    (hp : ∀ v, P v → Good (p v) (· = true ↔ Q v)) :
    Good ((tie (.classical χ) w k).all S p) (· = true ↔ ∀ v, P v → Q v) := by
  unfold Ctx.all
  split
  case h_1 l =>
    have hl := hS.2.2.2.1 l rfl
    have := strictAll_good (l.map fun v => (p v, Q v)) fun q hq => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact hp v ((hl v).1 hv)
    have e : (l.map fun v => (p v, Q v)).map Prod.fst = l.map p := by simp
    rw [e] at this
    exact this.imp fun b hb => hb.trans ⟨fun h v hv => h _ (List.mem_map.2 ⟨v, (hl v).2 hv, rfl⟩),
      fun h q hq => by obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact h v ((hl v).1 hv)⟩
  all_goals first
    | (rw [tie_O]; exact classical_all_good (hS.mem k) hp)
    | exact absurd hS.isSet (by simp [Val.isSet])

/-- `{x \in S : p}` kept unevaluated. -/
theorem atoms_filter {S P x p ρ σ} {Q : Val → Prop} (hS : Atoms χ w S P)
    (hp : ∀ v, P v → ∀ k, Good ((tie (.classical χ) w k).ev σ ((x, .val v) :: ρ) p >>= asBool)
      (· = true ↔ Q v)) :
    Atoms χ w (.lazy (.filter S x p ρ σ)) fun v => P v ∧ Q v := by
  refine ⟨rfl, (fun _ h => by cases h; rfl), fun v h => hS.2.2.1 v h.1, (fun _ h => nomatch h),
    fun k v => ?_⟩
  cases k with
  | zero => exact Good.unknown
  | succ j =>
    rw [tie_mem]; unfold Ctx.member
    refine (hS.mem j v).bind fun b hb => ?_
    cases b
    · exact Good.pure (by simp only [Bool.false_eq_true, false_iff] at hb ⊢; exact fun h => hb h.1)
    · exact (hp v (hb.1 rfl) j).imp fun c hc => hc.trans ⟨fun q => ⟨hb.1 rfl, q⟩, And.right⟩

theorem canon_atom {a : Val} (h : a.atom) : a.canon = a := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.canon <;> rfl

theorem ground_atom {a : Val} (h : a.atom) : a.ground := by
  cases a <;> simp_all [Val.atom] <;> unfold Val.ground <;> rfl

theorem mem_canon_atoms {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    v ∈ sortBy Val.code (l.attach.map fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := by
  have hm : ∀ v, v ∈ l.attach.map (fun ⟨a, _⟩ => a.canon) ↔ v ∈ l := fun v => by
    simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, e⟩ => by rw [← e, canon_atom (hl a ha)]; exact ha, fun hv => ⟨v, hv, canon_atom (hl v hv)⟩⟩
  refine ⟨fun hv => (hm v).1 (mem_sortBy _ hv), fun hv => ?_⟩
  obtain ⟨b, hb, e⟩ := sortBy_complete Val.code ((hm v).2 hv)
  have hb' := (hm b).1 (mem_sortBy _ hb)
  rwa [code_inj (ground_atom (hl b hb')) (ground_atom (hl v hv)) e] at hb

/-- The evaluator puts a value in order: still the same set of atoms. -/
theorem Atoms.canon {S P} (h : Atoms χ w S P) : Atoms χ w S.canon P := by
  cases S with
  | set l =>
    rw [canon_set]
    have hl := h.2.2.2.1 l rfl
    have ha : ∀ u ∈ l, u.atom := fun u hu => h.2.2.1 u ((hl u).1 hu)
    exact atoms_set h.2.2.1 fun v => by rw [mem_canon_atoms ha, hl]
  | lazy s => unfold Val.canon; exact h
  | _ => cases h.1

theorem force_pure (c : Ctx) {v : Val} (h : v.atom ∨ v.isSet) : c.force v = pure v := by
  unfold Ctx.force; split
  · rcases h with h | h <;> simp [Val.isSet, Val.atom] at h
  · rfl

theorem dens_eq (δ) : ∀ ts : List Expr, dens δ ts = ts.map (den δ)
  | [] => by simp [dens]
  | t :: ts => by simp [dens, dens_eq δ ts]

/-- `o` is TLA⁺'s, not a definition's. -/
def Builtin (w : World) (ρ : Env) (o : String) : Prop := ρ.lookup o = none ∧ w.defs.lookup o = none

theorem Builtin.lookup {ρ o} (h : Builtin w ρ o) (k) : (tie (.classical χ) w k).lookup ρ o = none := by
  unfold Ctx.lookup; rw [tie_w, h.1, h.2]; rfl

/-! ## The fragment -/

/-- The kinds of the fragment's expressions. -/
inductive Kind | atom | set | bool

variable (χ w) in
/-- The fragment, by kind: names defined, as `x == d`, and `LET x == d IN
e`, of any kind; atoms, literal or bound to a name, and `+`,
`-`, `*` of integers; sets of atoms bound to names, set literals of
atoms, `\cup`, `\cap`, `\`, `{x \in S : p}`, `{e : x \in S}` and `a..b`;
and `=`, `\in`, `\subseteq`, `/\`, `\/`, `~`, `\A`, `\E`, and `<`, `<=`,
`>`, `>=` of integers. -/
inductive Frag : Env → DEnv → Kind → Expr → Prop
  | int {ρ δ} n : Frag ρ δ .atom (.int n)
  | str {ρ δ} s : Frag ρ δ .atom (.str s)
  | bool {ρ δ} b : Frag ρ δ .atom (.bool b)
  | atom {ρ δ x v} : ρ.lookup x = some (.val v) → v.atom → δ x = .atom v →
      Frag ρ δ .atom (.name x)
  | name {ρ δ x V P} : ρ.lookup x = some (.val V) → Atoms χ w V P → δ x = .set P →
      Frag ρ δ .set (.name x)
  | defn {ρ δ x d ρ' δ' κ} : (ρ.lookup x <|> w.defs.lookup x) = some (.expr d ρ') →
      Frag ρ' δ' κ d → δ x = den δ' d → Frag ρ δ κ (.name x)
  | letIn {ρ δ x d body κ} : Frag ((x, .expr d ρ) :: ρ) (δ.bind x (den δ d)) κ body →
      Frag ρ δ κ (.letIn x [] d body)
  | lit {ρ δ ts} : Builtin w ρ "{}" → (∀ t ∈ ts, Frag ρ δ .atom t) → Frag ρ δ .set (.op "{}" ts)
  | cup {ρ δ a b} : Builtin w ρ "\\cup" → Frag ρ δ .set a → Frag ρ δ .set b →
      Frag ρ δ .set (.op "\\cup" [a, b])
  | cap {ρ δ a b} : Builtin w ρ "\\cap" → Frag ρ δ .set a → Frag ρ δ .set b →
      Frag ρ δ .set (.op "\\cap" [a, b])
  | diff {ρ δ a b} : Builtin w ρ "\\" → Frag ρ δ .set a → Frag ρ δ .set b →
      Frag ρ δ .set (.op "\\" [a, b])
  | filter {ρ δ x s p} : Frag ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag ρ δ .set (.bind .filter x s p)
  | map {ρ δ x s e} : Frag ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag ((x, .val v) :: ρ) (δ.bind x (.atom v)) .atom e) →
      Frag ρ δ .set (.bind .map x s e)
  | eqAtom {ρ δ a b} : Builtin w ρ "=" → Frag ρ δ .atom a → Frag ρ δ .atom b →
      Frag ρ δ .bool (.op "=" [a, b])
  | eqSet {ρ δ a b} : Builtin w ρ "=" → Frag ρ δ .set a → Frag ρ δ .set b →
      Frag ρ δ .bool (.op "=" [a, b])
  | mem {ρ δ a b} : Builtin w ρ "\\in" → Frag ρ δ .atom a → Frag ρ δ .set b →
      Frag ρ δ .bool (.op "\\in" [a, b])
  | sub {ρ δ a b} : Builtin w ρ "\\subseteq" → Frag ρ δ .set a → Frag ρ δ .set b →
      Frag ρ δ .bool (.op "\\subseteq" [a, b])
  | and {ρ δ p q} : Builtin w ρ "/\\" → Frag ρ δ .bool p → Frag ρ δ .bool q →
      Frag ρ δ .bool (.op "/\\" [p, q])
  | or {ρ δ p q} : Builtin w ρ "\\/" → Frag ρ δ .bool p → Frag ρ δ .bool q →
      Frag ρ δ .bool (.op "\\/" [p, q])
  | not {ρ δ p} : Builtin w ρ "~" → Frag ρ δ .bool p → Frag ρ δ .bool (.op "~" [p])
  | arith {ρ δ o a b} : Builtin w ρ o → o ∈ ["+", "-", "*"] → Frag ρ δ .atom a → Frag ρ δ .atom b →
      (∃ m, den δ a = .atom (.int m)) → (∃ n, den δ b = .atom (.int n)) → Frag ρ δ .atom (.op o [a, b])
  | less {ρ δ o a b} : Builtin w ρ o → o ∈ ["<", "<=", ">", ">="] → Frag ρ δ .atom a → Frag ρ δ .atom b →
      (∃ m, den δ a = .atom (.int m)) → (∃ n, den δ b = .atom (.int n)) → Frag ρ δ .bool (.op o [a, b])
  | range {ρ δ a b} : Builtin w ρ ".." → Frag ρ δ .atom a → Frag ρ δ .atom b →
      (∃ m, den δ a = .atom (.int m)) → (∃ n, den δ b = .atom (.int n)) → Frag ρ δ .set (.op ".." [a, b])
  | all {ρ δ x s p} : Frag ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag ρ δ .bool (.bind .all x s p)
  | ex {ρ δ x s p} : Frag ρ δ .set s →
      (∀ v, (den δ s).mem v → Frag ((x, .val v) :: ρ) (δ.bind x (.atom v)) .bool p) →
      Frag ρ δ .bool (.bind .ex x s p)

variable (χ w) in
/-- A value of an expression of the fragment, as its denotation says. -/
def Holds (δ : DEnv) : Kind → Expr → Val → Prop
  | .atom, e, R => R.atom ∧ den δ e = .atom R
  | .set, e, R => ∃ P, den δ e = .set P ∧ Atoms χ w R P
  | .bool, e, R => ∃ b, R = .bool b ∧ (b = true ↔ (den δ e).holds)

theorem Holds.congr {δ δ' κ e e' R} (h : den δ e = den δ' e') :
    Holds χ w δ κ e R ↔ Holds χ w δ' κ e' R := by
  cases κ <;> simp only [Holds, h]

theorem Holds.canon {δ κ e R} (h : Holds χ w δ κ e R) : Holds χ w δ κ e R.canon := by
  cases κ with
  | atom => rw [canon_atom h.1]; exact h
  | set => obtain ⟨P, d, hR⟩ := h; exact ⟨P, d, hR.canon⟩
  | bool => obtain ⟨b, rfl, hb⟩ := h; exact ⟨b, by unfold Val.canon; rfl, hb⟩

/-- An evaluation one level down, as the evaluator's at each depth. -/
theorem sem_good {ρ δ κ e}
    (h : ∀ n σ, Good ((tie (.classical χ) w n).eval σ ρ e) (Holds χ w δ κ e)) :
    ∀ n σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w δ κ e)
  | 0, _ => Good.unknown
  | n + 1, σ => (h n σ).map fun _ hR => hR.canon

end

section
variable {χ : (Val → Prop) → Val} {w : World}

theorem mapM_pure {f : Val → M Val} : ∀ {vs : List Val}, (∀ v ∈ vs, f v = pure v) → vs.mapM f = pure vs
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.mapM_cons, h v (.head _), mapM_pure fun u hu => h u (.tail _ hu)]; rfl

/-- A value that `force` keeps. -/
def Plain (v : Val) : Prop := v.atom ∨ v.isSet

/-- The arguments of a built-in operator, evaluated one by one, then its
values. -/
theorem strictOp_good {σ ρ o args n} (hap : o ≠ "app") {Φ : Expr → Val → Prop} {Ψ : Val → Prop}
    (ha : ∀ a ∈ args, Good (sem (.classical χ) w n σ ρ a) (Φ a))
    (hp : ∀ a ∈ args, ∀ A, Φ a A → Plain A)
    (hs : ∀ vs, (∀ a ∈ args, ∃ A ∈ vs, Φ a A) → (∀ A ∈ vs, ∃ a ∈ args, Φ a A) →
      Good ((tie (.classical χ) w n).strict o vs) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o args) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  simp only [this]
  refine (mapM_good ha).bind fun vs ⟨h1, h2⟩ => ?_
  rw [mapM_pure fun A hA => by
    obtain ⟨a, ha, hA'⟩ := h2 A hA
    exact force_pure _ (hp a ha A hA')]
  exact hs vs h1 h2

/-- `strictOp` of two arguments. -/
theorem strictOp2_good {σ ρ o a b n} (hap : o ≠ "app") {Φa Φb Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φa) (hb : Good (sem (.classical χ) w n σ ρ b) Φb)
    (pa : ∀ A, Φa A → Plain A) (pb : ∀ B, Φb B → Plain B)
    (hs : ∀ A B, Φa A → Φb B → Good ((tie (.classical χ) w n).strict o [A, B]) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a, b]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have two : ∀ {f : Expr → M Val}, [a, b].mapM f = (do let A ← f a; let B ← f b; pure [A, B]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, two, bind_assoc]
  refine ha.bind fun A hA => hb.bind fun B hB => ?_
  simp only [pure_bind, Bool.false_eq_true, ite_false]
  rw [mapM_pure (vs := [A, B]) fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact force_pure _ (pa _ hA)
    · exact force_pure _ (pb _ hB)]
  exact hs A B hA hB

/-- `strictOp` of one argument. -/
theorem strictOp1_good {σ ρ o a n} (hap : o ≠ "app") {Φ Ψ : Val → Prop}
    (ha : Good (sem (.classical χ) w n σ ρ a) Φ) (pa : ∀ A, Φ A → Plain A)
    (hs : ∀ A, Φ A → Good ((tie (.classical χ) w n).strict o [A]) Ψ) :
    Good (Ctx.op.strictOp (tie (.classical χ) w n) σ ρ o [a]) Ψ := by
  unfold Ctx.op.strictOp
  have : (o == "app") = false := by simpa using hap
  have one : ∀ {f : Expr → M Val}, [a].mapM f = (do let A ← f a; pure [A]) := by
    intro f; simp [List.mapM_cons]
  simp only [this, one, bind_assoc]
  refine ha.bind fun A hA => ?_
  simp only [pure_bind, Bool.false_eq_true, ite_false]
  rw [mapM_pure (vs := [A]) fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [hv]; exact force_pure _ (pa _ hA)]
  exact hs A hA

theorem strict_two (c : Ctx) {o A B} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A, B] = c.strict2 o A B := by
  unfold Ctx.strict; split <;> simp_all

theorem strict_one (c : Ctx) {o A} (h1 : o ≠ "{}") (h2 : o ≠ "<<>>") (h3 : o ≠ "\\X") :
    c.strict o [A] = c.strict1 o A := by
  unfold Ctx.strict; split <;> simp_all

theorem op_eq_same (c : Ctx) {σ ρ a b} (hl : c.lookup ρ "=" = none) :
    c.op σ ρ "=" [a, b] = if a.same b then pure (.bool true) else Ctx.op.strictOp c σ ρ "=" [a, b] := by
  unfold Ctx.op; rw [hl]; simp

theorem eq_set_good (k) {S T P Q} (hS : Atoms χ w S P) (hT : Atoms χ w T Q) :
    Good ((tie (.classical χ) w k).eq S T) (· = true ↔ ∀ v, P v ↔ Q v) := by
  cases k with
  | zero => exact Good.unknown
  | succ i => rw [tie_eq]; exact equal_good i hS hT

theorem Holds.plain {δ κ e R} (h : Holds χ w δ κ e R) : Plain R := by
  cases κ with
  | atom => exact .inl h.1
  | set => obtain ⟨_, _, h⟩ := h; exact .inr h.isSet
  | bool => obtain ⟨b, rfl, _⟩ := h; exact .inl rfl

theorem asBool_good {δ e} {r : M Val} (h : Good r (Holds χ w δ .bool e)) :
    Good (r >>= asBool) (· = true ↔ (den δ e).holds) :=
  h.bind fun _ ⟨b, e, hb⟩ => by rw [e]; exact Good.pure hb

/-- The set a binder ranges over. -/
theorem set_arg_good {ρ δ s n σ} (h : Good (sem (.classical χ) w n σ ρ s) (Holds χ w δ .set s)) :
    Good ((tie (.classical χ) w n).ev σ ρ s >>= (tie (.classical χ) w n).force) (Holds χ w δ .set s) :=
  h.bind fun _ hS => by rw [force_pure _ hS.plain]; exact Good.pure hS

/-- The fragment's theorem: an expression of the fragment, at any depth,
is `unknown` or has a value as its denotation says. -/
theorem Frag.sound {ρ δ κ e} (h : Frag χ w ρ δ κ e) :
    ∀ n σ, Good (sem (.classical χ) w n σ ρ e) (Holds χ w δ κ e) := by
  induction h with
  | int k | str k | bool k =>
    exact sem_good fun n σ => Good.pure ⟨rfl, by simp [den]⟩
  | atom hx hv hd =>
    exact sem_good fun n σ => by
      simp only [Ctx.eval, Ctx.lookup, hx]
      exact Good.pure ⟨hv, by simp [den, hd]⟩
  | name hx hV hd =>
    exact sem_good fun n σ => by
      simp only [Ctx.eval, Ctx.lookup, hx]
      exact Good.pure ⟨_, by simp [den, hd], hV⟩
  | @defn ρ' _ x d ρ'' _ _ hx _ hd ih =>
    refine sem_good fun n σ => ?_
    have hx : (tie (.classical χ) w n).lookup ρ' x = some (.expr d ρ'') := by
      unfold Ctx.lookup; rw [tie_w]; exact hx
    simp only [Ctx.eval, hx]
    exact (ih n σ).imp fun R hR => (Holds.congr (by simp only [den, hd])).2 hR
  | letIn _ ih =>
    exact sem_good fun n σ => (ih n σ).imp fun R hR => (Holds.congr (by simp only [den])).2 hR
  | @lit ρ' δ' ts hl _ ih =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    refine strictOp_good (by decide) (fun t ht => ih t ht n σ) (fun t _ _ h => h.plain) fun vs h1 h2 => ?_
    have hva : ∀ v ∈ vs, v.atom ∧ ∃ t ∈ ts, den _ t = .atom v := fun v hv => by
      obtain ⟨t, ht, a, d⟩ := h2 v hv
      exact ⟨a, t, ht, d⟩
    have hP : ∀ v, D.atom v ∈ dens _ ts ↔ v ∈ vs := fun v => by
      rw [dens_eq]
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨t, ht, d⟩ := List.mem_map.1 hv
        obtain ⟨u, hu, -, d'⟩ := h1 t ht
        rw [d', D.atom.injEq] at d
        exact d ▸ hu
      · obtain ⟨t, ht, d⟩ := (hva v hv).2
        exact List.mem_map.2 ⟨t, ht, d⟩
    exact (atoms_mkSet (P := fun v => D.atom v ∈ dens _ ts) (fun v h => (hva v ((hP v).1 h)).1)
      fun v => (hP v).symm).imp fun R hR => ⟨_, by simp only [den], hR⟩
  | cup hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_cup n hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | cap hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_cap n hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | diff hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact (strict2_diff n hA hB).imp fun R hR => ⟨_, by simp [den, dP, dQ, D.mem], hR⟩
  | eqAtom hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_eq_same _ (hl.lookup n)]
    split
    · rename_i hs
      cases Expr.eq_of_same _ hs
      exact Good.pure ⟨true, rfl, by simp [den, D.holds, D.eqv_refl]⟩
    · exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
        fun A B ⟨_, dA⟩ ⟨hB, dB⟩ => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          simp only [Ctx.strict2]
          exact (eq_good n hB A).map fun b hb => ⟨b, rfl, by simp [den, dA, dB, D.holds, D.eqv]; exact hb⟩
  | eqSet hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_eq_same _ (hl.lookup n)]
    split
    · rename_i hs
      cases Expr.eq_of_same _ hs
      exact Good.pure ⟨true, rfl, by simp [den, D.holds, D.eqv_refl]⟩
    · exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
        fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
          rw [strict_two _ (by decide) (by decide) (by decide)]
          simp only [Ctx.strict2]
          exact (eq_set_good n hA hB).map fun b hb => ⟨b, rfl, by simp [den, dP, dQ, D.holds, D.eqv]; exact hb⟩
  | mem hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨_, dA⟩ ⟨P, dP, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2]
        exact (hB.mem n A).map fun b hb => ⟨b, rfl, by simp [den, dA, dP, D.holds, D.mem]; exact hb⟩
  | sub hl _ _ iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨P, dP, hA⟩ ⟨Q, dQ, hB⟩ => by
        rw [strict_two _ (by decide) (by decide) (by decide)]
        simp only [Ctx.strict2, Ctx.subseteq]
        exact (all_good n hA fun v _ => hB.mem n v).map fun b hb =>
          ⟨b, rfl, by simp [den, dP, dQ, D.holds, D.mem]; exact hb⟩
  | and hl _ _ ihp ihq =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (ihp n σ) (ihq n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨a, ea, ha⟩ ⟨b, eb, hb⟩ => by
        subst ea eb
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact Good.pure ⟨a && b, by simp, by
          simp only [den]; rw [Bool.and_eq_true]; exact and_congr ha hb⟩
  | or hl _ _ ihp ihq =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (ihp n σ) (ihq n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨a, ea, ha⟩ ⟨b, eb, hb⟩ => by
        subst ea eb
        rw [strict_two _ (by decide) (by decide) (by decide)]
        exact Good.pure ⟨a || b, rfl, by
          simp only [den]; rw [Bool.or_eq_true]; exact or_congr ha hb⟩
  | not hl _ ihp =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp1_good (by decide) (ihp n σ) (fun _ h => h.plain) fun A ⟨a, ea, ha⟩ => by
      subst ea
      rw [strict_one _ (by decide) (by decide) (by decide)]
      exact Good.pure ⟨!a, rfl, by
        simp only [den]
        exact ⟨fun h hp => by simp [ha.2 hp] at h, fun h => by
          cases a
          · rfl
          · exact absurd (ha.1 rfl) h⟩⟩
  | arith hl ho _ _ ha hb iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    rcases ho with rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
        fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
          rw [di, D.atom.injEq] at dA
          rw [dj, D.atom.injEq] at dB
          subst dA dB
          rw [strict_two _ (by decide) (by decide) (by decide)]
          exact Good.pure ⟨rfl, by simp [den, di, dj, D.arith]⟩
  | less hl ho _ _ ha hb iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    rcases ho with rfl | rfl | rfl | rfl <;>
    · rw [op_strict _ (hl.lookup n) (by simp [special])]
      exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
        fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
          rw [di, D.atom.injEq] at dA
          rw [dj, D.atom.injEq] at dB
          subst dA dB
          rw [strict_two _ (by decide) (by decide) (by decide)]
          exact Good.pure ⟨_, rfl, by simp [den, di, dj, D.arith, D.holds]⟩
  | range hl _ _ ha hb iha ihb =>
    refine sem_good fun n σ => ?_
    show Good ((tie _ w n).op σ _ _ _) _
    obtain ⟨i, di⟩ := ha
    obtain ⟨j, dj⟩ := hb
    rw [op_strict _ (hl.lookup n) (by simp [special])]
    exact strictOp2_good (by decide) (iha n σ) (ihb n σ) (fun _ h => h.plain) (fun _ h => h.plain)
      fun A B ⟨_, dA⟩ ⟨_, dB⟩ => by
        rw [di, D.atom.injEq] at dA
        rw [dj, D.atom.injEq] at dB
        subst dA dB
        rw [strict_two _ (by decide) (by decide) (by decide)]
        show Good (if j - i ≥ limit then (unknown "a range too large to enumerate" : M Val)
          else pure (Val.set ((List.range (j - i + 1).toNat).map fun (k : Nat) => .int (i + k)))) _
        split
        · exact Good.unknown
        · refine Good.pure ⟨fun v => ∃ k, v = .int k ∧ i ≤ k ∧ k ≤ j, by simp [den, di, dj, D.arith],
            atoms_set ?_ fun v => ?_⟩
          · rintro _ ⟨k, rfl, -⟩; rfl
          · simp only [List.mem_map, List.mem_range]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
            · rintro ⟨k, rfl, h1, h2⟩; exact ⟨(k - i).toNat, by omega, by simp; omega⟩
  | @filter ρ' δ' x s p _ _ ihs ihp =>
    refine sem_good fun n σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .filter x S p) _
    refine (set_arg_good (ihs n σ)).bind fun S ⟨P, dP, hS⟩ => ?_
    have test : ∀ v, P v → ∀ k σ', Good ((tie (.classical χ) w k).ev σ' ((x, .val v) :: ρ') p >>= asBool)
        (· = true ↔ (den (δ'.bind x (.atom v)) p).holds) := fun v hv k σ' =>
      asBool_good (ihp v (by rw [dP]; exact hv) k σ')
    unfold Ctx.binder
    simp only
    split
    · rename_i l _
      have hl := hS.2.2.2.1 l rfl
      refine (filterM_good fun v hv => test v ((hl v).1 hv) n σ).bind fun r hr => ?_
      exact (atoms_mkSet (P := fun v => P v ∧ (den (δ'.bind x (.atom v)) p).holds)
        (fun v h => hS.2.2.1 v h.1) fun v => by rw [hr, hl]).imp
        fun R hR => ⟨_, by simp only [den, dP, D.mem], hR⟩
    · simp only [hS.isSet, ite_true]
      exact Good.pure ⟨_, by simp only [den, dP, D.mem], atoms_filter hS fun v hv k => test v hv k σ⟩
  | @map ρ' δ' x s e _ _ ihs ihe =>
    refine sem_good fun n σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .map x S e) _
    refine (set_arg_good (ihs n σ)).bind fun S ⟨P, dP, hS⟩ => ?_
    unfold Ctx.binder
    simp only
    cases S with
    | set l =>
      have hl := hS.2.2.2.1 l rfl
      simp only [asSet, pure_bind]
      refine (mapM_good (Φ := fun u R => Holds χ w (δ'.bind x (.atom u)) .atom e R)
        fun u hu => ihe u (by rw [dP]; exact (hl u).1 hu) n σ).bind fun vs ⟨h1, h2⟩ => ?_
      have key : ∀ v, v ∈ vs ↔ ∃ u, P u ∧ den (δ'.bind x (.atom u)) e = .atom v := fun v =>
        ⟨fun hv => by obtain ⟨u, hu, -, d⟩ := h2 v hv; exact ⟨u, (hl u).1 hu, d⟩,
         fun ⟨u, hu, d⟩ => by
          obtain ⟨b, hb, -, d'⟩ := h1 u ((hl u).2 hu)
          rw [d', D.atom.injEq] at d
          exact d ▸ hb⟩
      exact (atoms_mkSet (fun v h => by obtain ⟨u, -, a, -⟩ := h2 v ((key v).2 h); exact a)
        fun v => key v).imp fun R hR => ⟨_, by simp only [den, dP, D.mem], hR⟩
    | lazy s' =>
      simp only [asSet, hS.2.1 _ rfl, Bool.false_eq_true, ite_false]
      exact Good.unknown
    | _ => exact absurd hS.isSet (by simp [Val.isSet])
  | @all ρ' δ' x s p _ _ ihs ihp =>
    refine sem_good fun n σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .all x S p) _
    refine (set_arg_good (ihs n σ)).bind fun S ⟨P, dP, hS⟩ => ?_
    unfold Ctx.binder
    simp only
    exact (all_good n hS fun v hv => asBool_good (ihp v (by rw [dP]; exact hv) n σ)).map
      fun b hb => ⟨b, rfl, by simp only [den, dP, D.mem]; exact hb⟩
  | @ex ρ' δ' x s p _ _ ihs ihp =>
    refine sem_good fun n σ => ?_
    show Good (do let S ← (tie _ w n).ev σ ρ' s >>= (tie _ w n).force
                  (tie _ w n).binder σ ρ' .ex x S p) _
    refine (set_arg_good (ihs n σ)).bind fun S ⟨P, dP, hS⟩ => ?_
    unfold Ctx.binder Ctx.any
    simp only
    have h := all_good n hS (Q := fun v => ¬ (den (δ'.bind x (.atom v)) p).holds)
      (p := fun v => (! ·) <$> (sem (.classical χ) w n σ ((x, .val v) :: ρ') p >>= asBool)) fun v hv =>
      (asBool_good (ihp v (by rw [dP]; exact hv) n σ)).map
        (Ψ := fun c => c = true ↔ ¬ (den (δ'.bind x (.atom v)) p).holds) fun b hb => by cases b <;> simp_all
    refine (h.map (Ψ := fun b => b = true ↔ ∃ v, P v ∧ (den (δ'.bind x (.atom v)) p).holds)
      fun b hb => ?_).map fun b hb => ⟨b, rfl, by simp only [den, dP, D.mem]; exact hb⟩
    cases b
    · simp only [Bool.not_false, true_iff]
      exact Classical.byContradiction fun hn => by
        simp only [Bool.false_eq_true, false_iff] at hb
        exact hb fun v hv hp => hn ⟨v, hv, hp⟩
    · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
      exact hb.1 rfl

/-- Where it answers, a Boolean of the fragment answers its denotation:
so over two environments whose names denote alike (one `δ`), the same
atoms and sets with the same members however they are written, it
answers alike. -/
theorem Frag.twins {δ ρ₁ ρ₂ p} (h₁ : Frag χ w ρ₁ δ .bool p) (h₂ : Frag χ w ρ₂ δ .bool p)
    {n₁ n₂ σ₁ σ₂ R₁ R₂}
    (e₁ : sem (.classical χ) w n₁ σ₁ ρ₁ p = .ok R₁) (e₂ : sem (.classical χ) w n₂ σ₂ ρ₂ p = .ok R₂) :
    R₁ = R₂ := by
  obtain ⟨b₁, rfl, hb₁⟩ := (h₁.sound n₁ σ₁).ok e₁
  obtain ⟨b₂, rfl, hb₂⟩ := (h₂.sound n₂ σ₂).ok e₂
  rw [← hb₂] at hb₁
  rw [Bool.eq_iff_iff.2 hb₁]

end

end Ref
