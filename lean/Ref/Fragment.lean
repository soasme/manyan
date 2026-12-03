import Ref.Twin
import Ref.Canon

/-!
# A fragment of the language, by induction

The evaluator's answers for a fragment of the language, by induction
over its expressions (`Frag`, by kind): atoms, literal or bound to a
name; sets of atoms bound to names, enumerated or kept unevaluated (`ν`
gives their members), set literals of atoms, and `\cup`, `\cap` and `\`
of sets. `den` gives each expression its denotation: an atom, a set of
atoms, or a proposition.

The theorem (`Frag.sound`): where an expression of the fragment has a
value, at any depth, the value is as its denotation says (`Holds`); a
set is `Atoms`: enumerated, its elements are the denotation's;
kept unevaluated, where membership answers, it answers by the
denotation. Each is a claim about answers only, so it needs no depth:
an answer at one depth is the answer at every deeper one (`ok_le`).
-/
namespace Ref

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
end D

mutual
/-- The denotation of an expression, `ν` giving the names bound to sets
theirs. -/
def den (ν : String → Val → Prop) (ρ : Env) : Expr → D
  | .bool b => .atom (.bool b)
  | .int n => .atom (.int n)
  | .str s => .atom (.str s)
  | .name x => match ρ.lookup x with
    | some (.val v) => if v.atom then .atom v else .set (ν x)
    | _ => .set (ν x)
  | .op "{}" ts => .set fun v => .atom v ∈ dens ν ρ ts
  | .op "\\cup" [a, b] => .set fun v => (den ν ρ a).mem v ∨ (den ν ρ b).mem v
  | .op "\\cap" [a, b] => .set fun v => (den ν ρ a).mem v ∧ (den ν ρ b).mem v
  | .op "\\" [a, b] => .set fun v => (den ν ρ a).mem v ∧ ¬ (den ν ρ b).mem v
  | .op "=" [a, b] => .prop ((den ν ρ a).eqv (den ν ρ b))
  | .op "\\in" [a, b] => .prop (match den ν ρ a with | .atom u => (den ν ρ b).mem u | _ => False)
  | .op "\\subseteq" [a, b] => .prop (∀ v, (den ν ρ a).mem v → (den ν ρ b).mem v)
  | .op "/\\" [p, q] => .prop ((den ν ρ p).holds ∧ (den ν ρ q).holds)
  | .op "\\/" [p, q] => .prop ((den ν ρ p).holds ∨ (den ν ρ q).holds)
  | .op "~" [p] => .prop ¬ (den ν ρ p).holds
  | .bind .filter x s p => .set fun v => (den ν ρ s).mem v ∧ (den ν ((x, .val v) :: ρ) p).holds
  | .bind .map x s e => .set fun v => ∃ u, (den ν ρ s).mem u ∧ den ν ((x, .val u) :: ρ) e = .atom v
  | .bind .all x s p => .prop (∀ v, (den ν ρ s).mem v → (den ν ((x, .val v) :: ρ) p).holds)
  | .bind .ex x s p => .prop (∃ v, (den ν ρ s).mem v ∧ (den ν ((x, .val v) :: ρ) p).holds)
  | _ => .prop False
  termination_by structural e => e
def dens (ν : String → Val → Prop) (ρ : Env) : List Expr → List D
  | [] => []
  | e :: es => den ν ρ e :: dens ν ρ es
  termination_by structural es => es
end

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- An answer at one depth is the answer at every deeper one. -/
theorem ok_le {α} {f : Ctx → M α}
    (hf : ∀ k, Refines (f (tie (.classical χ) w k)) (f (tie (.classical χ) w (k + 1))))
    {j k a} (hjk : j ≤ k) (h : f (tie (.classical χ) w j) = .ok a) : f (tie (.classical χ) w k) = .ok a := by
  induction hjk with
  | refl => exact h
  | @step m _ ih => have := hf m; rw [ih] at this; exact this

variable (χ w) in
/-- `S` is a set of atoms, those `P` holds of, as far as the evaluator
answers: enumerated, its elements are they; kept unevaluated, where
membership answers, it answers by `P`. -/
def Atoms (S : Val) (P : Val → Prop) : Prop :=
  S.isSet ∧ (∀ s, S = .lazy s → s.infinite = false) ∧ (∀ v, P v → v.atom) ∧
    (∀ l, S = .set l → ∀ v, v ∈ l ↔ P v) ∧
    ∀ k v b, (tie (.classical χ) w k).mem v S = .ok b → (b = true ↔ P v)

theorem Atoms.mem {S P} (h : Atoms χ w S P) {k v b} (e : (tie (.classical χ) w k).mem v S = .ok b) :
    b = true ↔ P v := h.2.2.2.2 k v b e

/-- An enumerated set of atoms. -/
theorem atoms_set {l : List Val} {P : Val → Prop} (hP : ∀ v, P v → v.atom) (hl : ∀ v, v ∈ l ↔ P v) :
    Atoms χ w (.set l) P := by
  refine ⟨rfl, (fun _ h => nomatch h), hP, (fun _ h => by cases h; exact hl), fun k v b e => ?_⟩
  cases k with
  | zero => cases e
  | succ j =>
    rw [tie_mem] at e
    unfold Ctx.member at e
    have eq_atom : ∀ u, u.atom → (tie (.classical χ) w j).eq v u = .ok true ∨
        (tie (.classical χ) w j).eq v u = .ok false → (v = u ↔ (tie (.classical χ) w j).eq v u = .ok true) := by
      intro u hu h
      cases j with
      | zero => rcases h with h | h <;> cases h
      | succ i =>
        rw [tie_eq]
        have hO : (tie (.classical χ) w i).O.Apart := by rw [tie_O]; exact apart_classical χ
        rw [equal_atom _ hO hu v]
    cases b
    · simp only [Bool.false_eq_true, false_iff]
      intro hv
      have := anyOf_false e _ (List.mem_map.2 ⟨v, (hl v).2 hv, rfl⟩)
      have := (eq_atom v (hP v hv) (.inr this)).1 rfl
      simp_all
    · simp only [true_iff]
      obtain ⟨m, hm, rfl⟩ := anyOf_true e
      obtain ⟨u, hu, e⟩ := List.mem_map.1 hm
      have hu' := (hl u).1 hu
      rw [(eq_atom u (hP u hu') (.inl e)).2 e]
      exact hu'

theorem bind_ok {α β} {m : M α} {f : α → M β} {b} (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- `A \cup B` kept unevaluated. -/
theorem atoms_cup {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Atoms χ w (.lazy (.cup A B)) fun v => P v ∨ Q v := by
  refine ⟨rfl, ?_, fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v), (fun _ h => nomatch h), fun k v b e => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hB.2.1; have := hA.1; have := hB.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · match k, e with
    | 0, e => cases e
    | j + 1, e =>
      change anyOf [_, _] = _ at e
      show _ ↔ P v ∨ Q v
      cases b
      · have h1 := anyOf_false e _ (.head _)
        have h2 := anyOf_false e _ (.tail _ (.head _))
        refine ⟨(fun h => nomatch h), fun h => ?_⟩
        rcases h with h | h
        · exact nomatch (hA.mem h1).2 h
        · exact nomatch (hB.mem h2).2 h
      · simp only [true_iff]
        obtain ⟨m, hm, rfl⟩ := anyOf_true e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h
        · exact .inl ((hA.mem h.symm).1 rfl)
        · exact .inr ((hB.mem h.symm).1 rfl)

/-- `A \ B` kept unevaluated. -/
theorem atoms_diff {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) :
    Atoms χ w (.lazy (.diff A B)) fun v => P v ∧ ¬ Q v := by
  refine ⟨rfl, ?_, fun v h => hA.2.2.1 v h.1, (fun _ h => nomatch h), fun k v b e => ?_⟩
  · rintro _ ⟨⟩
    have := hA.2.1; have := hA.1
    cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
  · match k, e with
    | 0, e => cases e
    | j + 1, e =>
      change (do pure ((← _) && !(← _)) : M Bool) = _ at e
      obtain ⟨a, ha, e⟩ := bind_ok e
      obtain ⟨c, hc, e⟩ := bind_ok e
      cases e
      show _ ↔ P v ∧ ¬ Q v
      rw [← hA.mem ha, ← hB.mem hc]
      cases a <;> cases c <;> simp

theorem Atoms.congr {S P P'} (h : Atoms χ w S P) (e : ∀ v, P v ↔ P' v) : Atoms χ w S P' := by
  have : P = P' := funext fun v => propext (e v)
  exact this ▸ h

theorem Atoms.isSet {S P} (h : Atoms χ w S P) : S.isSet := h.1

/-- `mkSet` of atoms, where it answers, enumerates them. -/
theorem atoms_mkSet {k vs P} (hP : ∀ v, P v → v.atom) (hv : ∀ v, v ∈ vs ↔ P v) {R}
    (h : (tie (.classical χ) w k).mkSet vs = .ok R) : Atoms χ w R P := by
  have h' := ok_le (f := (·.mkSet vs)) (fun k => Ctx.mkSet_rel (tie_mono _ w (mono_classical χ) k) vs)
    (Nat.le_add_right k 2) h
  obtain ⟨z, rfl, -, hm⟩ := mkSet_atoms (n := k) (fun u hu => hP u ((hv u).1 hu)) h'
  exact atoms_set hP fun v => by rw [hm, hv]

theorem filterAuxM_answers {p : Val → M Bool} : ∀ {l acc r : List Val}, List.filterAuxM p l acc = .ok r →
    ∀ v ∈ l, ∃ b, p v = .ok b
  | [], _, _, _, _, h => nomatch h
  | a :: l, acc, r, h, v, hv => by
    simp only [List.filterAuxM] at h
    cases hp : p a with
    | error => simp [hp, bind, Except.bind] at h
    | ok b =>
      simp only [hp, bind, Except.bind] at h
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨b, hp⟩
      · exact filterAuxM_answers h v hv

/-- Filtering by a test that, where it answers, answers whether `Q`. -/
theorem filter_ok {l : List Val} {p : Val → M Bool} {Q : Val → Prop}
    (hp : ∀ v b, p v = .ok b → (b = true ↔ Q v)) {r} (h : l.filterM p = .ok r) (v) :
    v ∈ r ↔ v ∈ l ∧ Q v := by
  rw [filterM_ok h]
  refine and_congr_right fun hv => ⟨fun e => (hp v true e).1 rfl, fun q => ?_⟩
  unfold List.filterM at h
  obtain ⟨r', h', -⟩ := bind_ok h
  obtain ⟨b, hb⟩ := filterAuxM_answers h' v hv
  rw [hb, (hp v b hb).2 q]

theorem map_ok {α β} {f : α → β} {m : M α} {b} (h : f <$> m = .ok b) : ∃ a, m = .ok a ∧ b = f a := by
  cases m with
  | error => cases h
  | ok a => exact ⟨a, rfl, (Except.ok.inj h).symm⟩

theorem strict2_cup {k A B P Q R} (hA : Atoms χ w A P) (hB : Atoms χ w B Q)
    (h : (tie (.classical χ) w k).strict2 "\\cup" A B = .ok R) : Atoms χ w R fun v => P v ∨ Q v := by
  simp only [Ctx.strict2] at h
  split at h
  · exact atoms_mkSet (fun v h => h.elim (hA.2.2.1 v) (hB.2.2.1 v))
      (fun v => by rw [List.mem_append, hA.2.2.2.1 _ rfl, hB.2.2.2.1 _ rfl]) h
  · split at h
    · cases h; exact atoms_cup hA hB
    · cases h

theorem strict2_diff {k A B P Q R} (hA : Atoms χ w A P) (hB : Atoms χ w B Q)
    (h : (tie (.classical χ) w k).strict2 "\\" A B = .ok R) : Atoms χ w R fun v => P v ∧ ¬ Q v := by
  simp only [Ctx.strict2] at h
  split at h
  · simp only [hB.isSet, Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨r, hr, h⟩ := bind_ok h
    refine atoms_mkSet (fun v h => hA.2.2.1 v h.1) (fun v => ?_) h
    rw [filter_ok (Q := fun v => ¬ Q v) (fun v b e => ?_) hr, hA.2.2.2.1 _ rfl]
    obtain ⟨c, hc, rfl⟩ := map_ok e
    rw [← hB.mem hc]; cases c <;> simp
  · split at h
    · cases h; exact atoms_diff hA hB
    · cases h

theorem strict2_cap {k A B P Q R} (hA : Atoms χ w A P) (hB : Atoms χ w B Q)
    (h : (tie (.classical χ) w k).strict2 "\\cap" A B = .ok R) : Atoms χ w R fun v => P v ∧ Q v := by
  simp only [Ctx.strict2] at h
  split at h
  · obtain ⟨r, hr, h⟩ := bind_ok h
    refine atoms_mkSet (fun v h => hA.2.2.1 v h.1) (fun v => ?_) h
    rw [filter_ok (fun v b e => hB.mem e) hr, hA.2.2.2.1 _ rfl]
  · obtain ⟨r, hr, h⟩ := bind_ok h
    refine atoms_mkSet (fun v h => hA.2.2.1 v h.1) (fun v => ?_) h
    rw [filter_ok (fun v b e => hA.mem e) hr, hB.2.2.2.1 _ rfl, and_comm]
  · split at h
    · cases h
      exact (atoms_diff hA (atoms_diff hA hB)).congr fun v => by
        constructor
        · rintro ⟨p, h⟩; exact ⟨p, Classical.byContradiction fun q => h ⟨p, q⟩⟩
        · rintro ⟨p, q⟩; exact ⟨p, fun h => h.2 q⟩
    · cases h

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

/-- `o` is TLA⁺'s, not a definition's. -/
def Builtin (w : World) (ρ : Env) (o : String) : Prop := ρ.lookup o = none ∧ w.defs.lookup o = none

/-- A built-in operator applied: one level deeper than its arguments. -/
theorem sem_op {ρ o args n σ R} (hl : Builtin w ρ o) (ho : o ∉ special) (hap : o ≠ "app")
    (h : sem (.classical χ) w (n + 1) σ ρ (.op o args) = .ok R) :
    ∃ vs, args.mapM (sem (.classical χ) w n σ ρ) = .ok vs ∧
      ∃ R', (do (tie (.classical χ) w n).strict o (← vs.mapM (tie (.classical χ) w n).force)) = .ok R' ∧
        R = R'.canon := by
  have hl' : (tie (.classical χ) w n).lookup ρ o = none := by
    unfold Ctx.lookup; rw [tie_w, hl.1, hl.2]; rfl
  simp only [sem, tie_ev, Ctx.eval, op_strict _ hl' ho, Ctx.op.strictOp] at h
  have : (o == "app") = false := by simpa using hap
  simp only [this] at h
  obtain ⟨a, ha, rfl⟩ := map_ok h
  obtain ⟨vs, hvs, ha⟩ := bind_ok ha
  exact ⟨vs, hvs, a, ha, rfl⟩

theorem mapM_ok {α β} {f : α → M β} : ∀ {l : List α} {vs}, l.mapM f = .ok vs →
    (∀ a ∈ l, ∃ b ∈ vs, f a = .ok b) ∧ ∀ b ∈ vs, ∃ a ∈ l, f a = .ok b
  | [], vs, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; simp
  | a :: l, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨bs, hbs, h⟩ := bind_ok h
    cases h
    have ih := mapM_ok hbs
    refine ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, .head _, hb⟩
      · obtain ⟨c, hc, e⟩ := ih.1 a' ha'; exact ⟨c, .tail _ hc, e⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, .head _, hb⟩
      · obtain ⟨c, hc, e⟩ := ih.2 b' hb'; exact ⟨c, .tail _ hc, e⟩

theorem mapM_two {α β} {f : α → M β} {a b : α} {vs} (h : [a, b].mapM f = .ok vs) :
    ∃ A B, f a = .ok A ∧ f b = .ok B ∧ vs = [A, B] := by
  cases ha : f a with
  | error => simp [List.mapM_cons, ha, bind, Except.bind] at h
  | ok A =>
    cases hb : f b with
    | error => simp [List.mapM_cons, ha, hb, bind, Except.bind] at h
    | ok B =>
      simp [List.mapM_cons, ha, hb, bind, Except.bind, pure, Except.pure] at h
      exact ⟨A, B, rfl, rfl, h.symm⟩

theorem mapM_pure {f : Val → M Val} : ∀ {vs : List Val}, (∀ v ∈ vs, f v = pure v) → vs.mapM f = pure vs
  | [], _ => rfl
  | v :: vs, h => by
    rw [List.mapM_cons, h v (.head _), mapM_pure fun u hu => h u (.tail _ hu)]; rfl

theorem dens_eq (ν ρ) : ∀ ts : List Expr, dens ν ρ ts = ts.map (den ν ρ)
  | [] => by simp [dens]
  | t :: ts => by simp [dens, dens_eq ν ρ ts]

theorem isSet_not_atom {v : Val} (h : v.isSet) : v.atom = false := by
  cases v <;> simp_all [Val.isSet, Val.atom]

/-- The kinds of the fragment's expressions. -/
inductive Kind | atom | set | bool

variable (χ w) in
/-- The fragment, by kind: an atom literal or a name bound to an atom; a
name bound to a set of atoms (`ν` giving its members), a set literal of
atoms, and `\cup`, `\cap`, `\` of sets. -/
inductive Frag (ν : String → Val → Prop) : Env → Kind → Expr → Prop
  | int {ρ} n : Frag ν ρ .atom (.int n)
  | str {ρ} s : Frag ν ρ .atom (.str s)
  | bool {ρ} b : Frag ν ρ .atom (.bool b)
  | atom {ρ x v} : ρ.lookup x = some (.val v) → v.atom → Frag ν ρ .atom (.name x)
  | name {ρ x V} : ρ.lookup x = some (.val V) → Atoms χ w V (ν x) → Frag ν ρ .set (.name x)
  | lit {ρ ts} : Builtin w ρ "{}" → (∀ t ∈ ts, Frag ν ρ .atom t) → Frag ν ρ .set (.op "{}" ts)
  | cup {ρ a b} : Builtin w ρ "\\cup" → Frag ν ρ .set a → Frag ν ρ .set b →
      Frag ν ρ .set (.op "\\cup" [a, b])
  | cap {ρ a b} : Builtin w ρ "\\cap" → Frag ν ρ .set a → Frag ν ρ .set b →
      Frag ν ρ .set (.op "\\cap" [a, b])
  | diff {ρ a b} : Builtin w ρ "\\" → Frag ν ρ .set a → Frag ν ρ .set b →
      Frag ν ρ .set (.op "\\" [a, b])

variable (χ w) in
/-- A value of an expression of the fragment is as its denotation says. -/
def Holds (ν : String → Val → Prop) (ρ : Env) : Kind → Expr → Val → Prop
  | .atom, e, R => R.atom ∧ den ν ρ e = .atom R
  | .set, e, R => ∃ P, den ν ρ e = .set P ∧ Atoms χ w R P
  | .bool, e, R => ∃ b, R = .bool b ∧ (b = true ↔ (den ν ρ e).holds)

/-- An operator on two sets of the fragment. -/
theorem set2 {ν ρ o a b} {F : (Val → Prop) → (Val → Prop) → Val → Prop} (hl : Builtin w ρ o)
    (ho : o ∉ special) (hap : o ≠ "app")
    (hd : ∀ P Q, den ν ρ a = .set P → den ν ρ b = .set Q → den ν ρ (.op o [a, b]) = .set (F P Q))
    (hs : ∀ {k A B P Q R}, Atoms χ w A P → Atoms χ w B Q → (tie (.classical χ) w k).strict o [A, B] = .ok R →
      Atoms χ w R (F P Q))
    (ha : ∀ {n σ R}, sem (.classical χ) w n σ ρ a = .ok R → Holds χ w ν ρ .set a R)
    (hb : ∀ {n σ R}, sem (.classical χ) w n σ ρ b = .ok R → Holds χ w ν ρ .set b R) :
    ∀ {n σ R}, sem (.classical χ) w n σ ρ (.op o [a, b]) = .ok R → Holds χ w ν ρ .set (.op o [a, b]) R
  | 0, _, _, h => nomatch h
  | n + 1, σ, R, h => by
    obtain ⟨vs, hvs, R', h, rfl⟩ := sem_op hl ho hap h
    obtain ⟨A, B, eA, eB, rfl⟩ := mapM_two hvs
    obtain ⟨P, dP, hA⟩ := ha eA
    obtain ⟨Q, dQ, hB⟩ := hb eB
    rw [mapM_pure (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact force_pure _ (.inr hA.isSet)
      · exact force_pure _ (.inr hB.isSet))] at h
    exact ⟨_, hd P Q dP dQ, (hs hA hB h).canon⟩

/-- The fragment's theorem: where an expression of the fragment has a
value, at any depth, the value is as its denotation says. -/
theorem Frag.sound {ν ρ κ e} (h : Frag χ w ν ρ κ e) :
    ∀ {n σ R}, sem (.classical χ) w n σ ρ e = .ok R → Holds χ w ν ρ κ e R := by
  induction h with
  | int k | str k | bool k =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      simp only [sem, tie_ev, Ctx.eval] at hR
      obtain ⟨_, e, rfl⟩ := map_ok hR
      cases e
      rw [canon_atom]
      · exact ⟨rfl, by simp [den]⟩
      · rfl
  | atom hx hv =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      simp only [sem, tie_ev, Ctx.eval, Ctx.lookup, hx] at hR
      obtain ⟨_, e, rfl⟩ := map_ok hR
      cases e
      rw [canon_atom hv]
      exact ⟨hv, by simp [den, hx, hv]⟩
  | name hx hV =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      simp only [sem, tie_ev, Ctx.eval, Ctx.lookup, hx] at hR
      obtain ⟨_, e, rfl⟩ := map_ok hR
      cases e
      exact ⟨_, by simp [den, hx, isSet_not_atom hV.isSet], hV.canon⟩
  | @lit ts hl _ ih =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      obtain ⟨vs, hvs, R', h, rfl⟩ := sem_op hl (by decide) (by decide) hR
      obtain ⟨h1, h2⟩ := mapM_ok hvs
      have hva : ∀ v ∈ vs, v.atom ∧ ∃ t ∈ ts, den ν ρ t = .atom v := fun v hv => by
        obtain ⟨t, ht, e⟩ := h2 v hv
        obtain ⟨a, d⟩ := ih t ht e
        exact ⟨a, t, ht, d⟩
      rw [mapM_pure fun v hv => force_pure _ (.inl (hva v hv).1)] at h
      refine ⟨_, by simp only [den], (atoms_mkSet (P := fun v => .atom v ∈ dens ν ρ ts) ?_ ?_ h).canon⟩
      · intro v hv
        rw [dens_eq] at hv
        obtain ⟨t, ht, d⟩ := List.mem_map.1 hv
        obtain ⟨u, hu, e⟩ := h1 t ht
        obtain ⟨a, d'⟩ := ih t ht e
        rw [d', D.atom.injEq] at d
        exact d ▸ a
      · intro v
        rw [dens_eq]
        refine ⟨fun hv => ?_, fun hv => ?_⟩
        · obtain ⟨t, ht, d⟩ := (hva v hv).2
          exact List.mem_map.2 ⟨t, ht, d⟩
        · obtain ⟨t, ht, d⟩ := List.mem_map.1 hv
          obtain ⟨u, hu, e⟩ := h1 t ht
          obtain ⟨-, d'⟩ := ih t ht e
          rw [d', D.atom.injEq] at d
          exact d ▸ hu
  | cup hl _ _ iha ihb =>
    exact set2 hl (by decide) (by decide) (fun P Q dP dQ => by simp [den, dP, dQ, D.mem])
      (fun hA hB h => strict2_cup hA hB h) iha ihb
  | cap hl _ _ iha ihb =>
    exact set2 hl (by decide) (by decide) (fun P Q dP dQ => by simp [den, dP, dQ, D.mem])
      (fun hA hB h => strict2_cap hA hB h) iha ihb
  | diff hl _ _ iha ihb =>
    exact set2 hl (by decide) (by decide) (fun P Q dP dQ => by simp [den, dP, dQ, D.mem])
      (fun hA hB h => strict2_diff hA hB h) iha ihb

end
end Ref
