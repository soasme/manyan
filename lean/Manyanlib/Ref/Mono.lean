import Manyanlib.Ref.Walk

/-!
# Answers do not change with depth

`sem O w n` evaluates at most `n` deep and is `unknown` deeper. A deeper
evaluation answers where a shallower one did not, but where the
shallower one answers it answers alike: the same value, or `undef` again
(`sem_mono`). So the definition is one, whatever the depth: the answer of
any depth that answers. The proof follows the evaluator one level at a
time (`Manyanlib/Ref/Walk.lean`), as `Manyanlib/Ref/Sound.lean` does, with `Refines` for the
relation: the oracles
answer a question only where nothing it depends on is `unknown`
(`mono_classical`).
-/
namespace Manyanlib.Ref

/-- `b` answers as `a` does, where `a` answers: the same value, or
`undef` where `a` is; where `a` is `unknown`, anything. -/
def Refines {α} : M α → M α → Prop
  | .ok x, b => b = .ok x
  | .error (.undef _), b => ∃ why, b = .error (.undef why)
  | .error (.undefBool _), b => ∃ why, b = .error (.undefBool why)
  | .error (.unknown _), _ => True

namespace Refines

theorem refl {α} : ∀ {a : M α}, Refines a a
  | .ok _ => rfl
  | .error (.undef _) => ⟨_, rfl⟩
  | .error (.undefBool _) => ⟨_, rfl⟩
  | .error (.unknown _) => trivial

theorem unknown {α} {why} {b : M α} : Refines (.error (.unknown why)) b := trivial

theorem undef {α} {why why'} : Refines (.error (.undef why) : M α) (.error (.undef why')) := ⟨_, rfl⟩

/-- Where `a` answers, `b` has the same values. -/
theorem ok_iff {α} {a b : M α} (h : Refines a b) (k : known a) (x) : a = .ok x ↔ b = .ok x := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h; simp
  · exact absurd rfl (k _)
  · obtain ⟨_, rfl⟩ := h; simp
  · cases h; simp

theorem known {α} {a b : M α} (h : Refines a b) (k : Ref.known a) : Ref.known b := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h; intro _; simp
  · exact absurd rfl (k _)
  · obtain ⟨_, rfl⟩ := h; intro _; simp
  · cases h; intro _; simp

theorem bind {α β} {a b : M α} {f g : α → M β} (h : Refines a b) (hf : ∀ x, Refines (f x) (g x)) :
    Refines (a >>= f) (b >>= g) := by
  rcases a with (_ | _ | _) | x
  · obtain ⟨_, rfl⟩ := h; exact undef
  · exact unknown
  · obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩
  · cases h; exact hf x

/-- A question asked of `b` only where it is asked of `a`. -/
theorem ite_iff {α} {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) {a b c d : M α}
    (h1 : Refines a b) (h2 : Refines c d) : Refines (if p then a else c) (if q then b else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (e.1 hp)]; exact h1
  · rw [ite_eq_right hp, ite_eq_right (mt e.2 hp)]; exact h2

/-- `a` answers only where its guard holds, and then so does `b`'s. -/
theorem guard {α} {p q : Prop} [Decidable p] [Decidable q] (e : p → q) {a b d : M α} {why}
    (h : p → Refines a b) : Refines (if p then a else .error (.unknown why)) (if q then b else d) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (e hp)]; exact h hp
  · rw [ite_eq_right hp]; exact unknown

theorem decide {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) :
    Refines (pure (decide p) : M Bool) (pure (decide q)) := by
  show Except.ok _ = Except.ok _
  rw [decide_eq_decide.2 e]

theorem anyStep {a b r1 r2 : M Bool} (hab : Refines a b) (hr : Refines r1 r2) :
    Refines (Ref.anyStep a r1) (Ref.anyStep b r2) := by
  rcases a with (_ | _) | ⟨_ | _⟩ <;> rcases b with (_ | _) | ⟨_ | _⟩ <;>
    rcases r1 with (_ | _) | ⟨_ | _⟩ <;> rcases r2 with (_ | _) | ⟨_ | _⟩ <;>
    simp_all [Refines, Ref.anyStep]

theorem trans {α} {a b c : M α} (h1 : Refines a b) (h2 : Refines b c) : Refines a c := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h1; exact h2
  · exact unknown
  · obtain ⟨_, rfl⟩ := h1; exact h2
  · cases h1; exact h2

theorem boolean {α} {a b : M α} (h : Refines a b) : Refines (Ref.boolean a) (Ref.boolean b) := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩
  · exact unknown
  · obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩
  · cases h; exact refl

theorem soft {α} (what) {a b : M α} (h : Refines a b) : Refines (Ref.soft what a) (Ref.soft what b) := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h; exact unknown
  · exact unknown
  · obtain ⟨_, rfl⟩ := h; exact unknown
  · cases h; exact refl

theorem openBool {α} {a b : M α} (h : Refines a b) : Refines (Ref.openBool a) (Ref.openBool b) := by
  rcases a with (_ | _ | _) | _
  · obtain ⟨_, rfl⟩ := h; exact ⟨_, rfl⟩
  · exact unknown
  · obtain ⟨_, rfl⟩ := h; exact unknown
  · cases h; exact refl

theorem bothOpen {α β} {a1 a2 b1 b2 : M α} {k1 k2 : α → α → M β} (ha : Refines a1 a2) (hb : Refines b1 b2)
    (hk : ∀ x y, Refines (k1 x y) (k2 x y)) : Refines (Ref.bothOpen a1 b1 k1) (Ref.bothOpen a2 b2 k2) := by
  rcases a1 with (_ | _ | _) | x <;> rcases b1 with (_ | _ | _) | y
  all_goals first | exact unknown | skip
  all_goals (try obtain ⟨_, rfl⟩ := ha) <;> (try cases ha) <;> (try obtain ⟨_, rfl⟩ := hb) <;> (try cases hb)
  all_goals first | exact hk _ _ | exact ⟨_, rfl⟩ | exact unknown

/-- `Refines` is kept by the evaluator. -/
abbrev rel : Rel := ⟨Refines, refl, bind, anyStep, boolean, soft, openBool, bothOpen⟩

end Refines

theorem mono_exec : ORel Refines.rel Oracle.exec Oracle.exec where
  all _ _ _ _ _ _ := trivial
  same _ _ _ _ _ _ := trivial
  finite _ _ _ _ _ _ := trivial
  card _ _ _ _ _ _ := trivial
  choose _ _ _ _ := Refines.refl
  apart _ := Refines.rel.refl

section
variable {χ : (Val → Prop) → Val}
open Classical

theorem decided_of {m1 m2 : Val → M Bool} (hm : ∀ v, Refines (m1 v) (m2 v)) (d : decided m1) : decided m2 :=
  fun v => (hm v).known (d v)

theorem decidedOn_of {e1 e2 : Val → Val → M Bool} {m1 m2 : Val → M Bool} (he : ∀ u v, Refines (e1 u v) (e2 u v))
    (hm : ∀ v, Refines (m1 v) (m2 v)) (d : decided m1) (k : decidedOn e1 m1) : decidedOn e2 m2 :=
  fun v w hv hw => (he v w).known (k v w (((hm v).ok_iff (d v) true).2 hv) (((hm w).ok_iff (d w) true).2 hw))

/-- The classical oracle answers alike at every depth where it answers. -/
theorem mono_classical (χ) : ORel Refines.rel (Oracle.classical χ) (Oracle.classical χ) where
  all m1 m2 p1 p2 hm hp := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ =>
      ⟨decided_of hm d, fun v hv => (hp v).known (k v (((hm v).ok_iff (d v) true).2 hv))⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ep v (hv : m1 v = .ok true) x : p1 v = .ok x ↔ p2 v = .ok x := (hp v).ok_iff (k v hv) x
    apply Refines.ite_iff
    · exact exists_congr fun v => ⟨fun ⟨hv, e⟩ => ⟨(em v).1 hv, (ep v hv false).1 e⟩,
        fun ⟨hv, e⟩ => ⟨(em v).2 hv, (ep v ((em v).2 hv) false).2 e⟩⟩
    · exact Refines.refl
    apply Refines.ite_iff
    · exact forall_congr' fun v => imp_congr_ctx (em v) fun hv => ep v ((em v).2 hv) true
    · exact Refines.refl
    · exact Refines.undef
  same a1 a2 b1 b2 ha hb := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨da, db⟩ => ⟨decided_of ha da, decided_of hb db⟩
    rintro ⟨da, db⟩
    exact Refines.decide (forall_congr' fun v =>
      iff_congr ((ha v).ok_iff (da v) true) ((hb v).ok_iff (db v) true))
  finite e1 e2 m1 m2 he hm := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ => ⟨decided_of hm d, decidedOn_of he hm d k⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ee v w (hv : m1 v = .ok true) (hw : m1 w = .ok true) x : e1 v w = .ok x ↔ e2 v w = .ok x :=
      (he v w).ok_iff (k v w hv hw) x
    apply Refines.decide
    constructor
    · rintro ⟨l, hl, hc⟩
      refine ⟨l, fun w hw => (em w).1 (hl w hw), fun v hv => ?_⟩
      obtain ⟨w, hw, e⟩ := hc v ((em v).2 hv)
      exact ⟨w, hw, (ee v w ((em v).2 hv) (hl w hw) true).1 e⟩
    · rintro ⟨l, hl, hc⟩
      have hl' w (hw : w ∈ l) := (em w).2 (hl w hw)
      refine ⟨l, hl', fun v hv => ?_⟩
      obtain ⟨w, hw, e⟩ := hc v ((em v).1 hv)
      exact ⟨w, hw, (ee v w hv (hl' w hw) true).2 e⟩
  card e1 e2 m1 m2 he hm := by
    simp only [Oracle.classical]
    apply Refines.guard fun ⟨d, k⟩ => ⟨decided_of hm d, decidedOn_of he hm d k⟩
    rintro ⟨d, k⟩
    have em v : m1 v = .ok true ↔ m2 v = .ok true := (hm v).ok_iff (d v) true
    have ee v w (hv : m1 v = .ok true) (hw : m1 w = .ok true) x : e1 v w = .ok x ↔ e2 v w = .ok x :=
      (he v w).ok_iff (k v w hv hw) x
    have hc : Counts e1 m1 = Counts e2 m2 := by
      funext n; apply propext
      constructor
      · rintro ⟨l, hn, hl, hc, hp⟩
        refine ⟨l, hn, fun w hw => (em w).1 (hl w hw), fun v hv => ?_,
          List.Pairwise.imp_of_mem (fun ha hb e => (ee _ _ (hl _ ha) (hl _ hb) false).1 e) hp⟩
        obtain ⟨w, hw, e⟩ := hc v ((em v).2 hv)
        exact ⟨w, hw, (ee v w ((em v).2 hv) (hl w hw) true).1 e⟩
      · rintro ⟨l, hn, hl, hc, hp⟩
        have hl' w (hw : w ∈ l) := (em w).2 (hl w hw)
        refine ⟨l, hn, hl', fun v hv => ?_,
          List.Pairwise.imp_of_mem (fun ha hb e => (ee _ _ (hl' _ ha) (hl' _ hb) false).2 e) hp⟩
        obtain ⟨w, hw, e⟩ := hc v ((em v).1 hv)
        exact ⟨w, hw, (ee v w hv (hl' w hw) true).2 e⟩
    rw [hc]
    exact Refines.refl
  choose s1 s2 h hs := by
    cases h with
    | some l => cases l <;> exact Refines.rel.refl
    | none =>
      simp only [Oracle.classical]
      apply Refines.guard (decided_of hs)
      intro d
      have es v : s1 v = .ok true ↔ s2 v = .ok true := (hs v).ok_iff (d v) true
      apply Refines.ite_iff (exists_congr es)
      · rw [show (fun v => s1 v = .ok true) = (fun v => s2 v = .ok true) from funext fun v => propext (es v)]
        exact Refines.refl
      · exact Refines.undef
  apart _ := Refines.rel.refl

end

/-- At every depth, evaluating one level deeper answers alike where the
shallower evaluation answers. -/
theorem tie_mono (O w) (hO : ORel Refines.rel O O) : ∀ n, CRel Refines.rel Eq (tie O w n) (tie O w (n + 1))
  | 0 => ⟨WRel.refl _ _, SRel.eq _ _, hO, fun _ _ _ _ _ => trivial, fun _ _ => trivial,
          fun _ _ => trivial, fun _ _ => trivial⟩
  | n + 1 => (tie_mono O w hO n).succ hO

/-- Where an evaluation answers, a deeper one answers alike. -/
theorem sem_mono (O w) (hO : ORel Refines.rel O O) {n m} (hnm : n ≤ m) (σ ρ e) :
    Refines (sem O w n σ ρ e) (sem O w m σ ρ e) := by
  induction hnm with
  | refl => exact Refines.refl
  | step _ ih => exact ih.trans ((tie_mono O w hO _).ev σ σ rfl ρ e)

/-- So the definition's value, where a depth gives one, is every deeper one's. -/
theorem sem_classical_mono (χ w) {n m} (hnm : n ≤ m) {σ ρ e v}
    (h : sem (.classical χ) w n σ ρ e = .ok v) : sem (.classical χ) w m σ ρ e = .ok v := by
  have := sem_mono (.classical χ) w (mono_classical χ) hnm σ ρ e
  rw [h] at this
  exact this

end Manyanlib.Ref
