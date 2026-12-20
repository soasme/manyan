import Manyanlib.Ref.Lazy
import Manyanlib.Ref.Mono

/-!
# Values written differently

`Manyanlib/Ref/Walk.lean` relates the evaluator's answers over two contexts for the
same values. Here the values differ: a set or a function enumerated, and
its twin kept unevaluated. Results are related as values are (`Lift`):
where both are values, the values are twins; `Agree` is `Lift Eq`, and
`Lift.bind` takes related values to related continuations, the walk's
`bind` for two values.

`Twin` is the relation, recursive over nesting: a value and itself; a
set of atoms and a set kept unevaluated with the same members; a
function from atoms and one kept unevaluated with the same domain and
values; and enumerated sets whose members are twins one by one. The
evaluator's answers are related operator by operator: `=` with a twin
on either side (`equal_lift`, `equal_lift_left`) or, for sets of atoms,
both (`equal_atomSets`), `\in` a family of twins and a twin `\in` a set
(`mem_lift`, `mem_lift_left`), `\A`,
`\E` and `CHOOSE` over one (`all_twins` … `choose_twins`), and `f[a]`
(`apply_twin`). What remains is listed in `lean/README.md`.
-/
namespace Manyanlib.Ref

/-- Two results related as values are, where both are values. -/
def Lift {α} (E : α → α → Prop) (a b : M α) : Prop := ∀ x y, a = .ok x → b = .ok y → E x y

namespace Lift
variable {α β : Type} {E : α → α → Prop} {F : β → β → Prop}

theorem agree {a b : M α} : Lift Eq a b ↔ Agree a b := Iff.rfl

theorem pure {x y : α} (h : E x y) : Lift E (Pure.pure x) (Pure.pure y) := by
  intro _ _ h1 h2; cases h1; cases h2; exact h

theorem bind {a b : M α} {f g : α → M β} (h : Lift E a b) (hf : ∀ x y, E x y → Lift F (f x) (g y)) :
    Lift F (a >>= f) (b >>= g) := by
  intro u v h1 h2
  cases ha : a <;> cases hb : b <;> simp only [ha, hb, Bind.bind, Except.bind] at h1 h2
  all_goals first | cases h1 | cases h2 | exact hf _ _ (h _ _ ha hb) u v h1 h2

theorem map {a b : M α} {f g : α → β} (h : Lift E a b) (hf : ∀ x y, E x y → F (f x) (g y)) :
    Lift F (f <$> a) (g <$> b) := by
  have e : ∀ (c : M α) (k : α → β), k <$> c = c >>= fun x => Pure.pure (k x) := fun c k => by
    cases c <;> rfl
  rw [e, e]
  exact h.bind fun x y hxy => Lift.pure (hf x y hxy)

end Lift

/-! ## Sets of atoms, however written -/

/-- `S` is a set whose members, as `c` has them, are the atoms of `x`. -/
def AtomSet (c : Ctx) (S : Val) (x : List Val) : Prop :=
  (∀ u ∈ x, u.atom) ∧ S.isSet ∧ (∀ s, S = .lazy s → s.infinite = false) ∧
    (∀ x', S = .set x' → x' = x) ∧ ∀ v, c.mem v S = .ok true ↔ v ∈ x

theorem atomSet_set {χ w n} {x : List Val} (hx : ∀ u ∈ x, u.atom) :
    AtomSet (tie (.classical χ) w (n + 2)) (.set x) x :=
  ⟨hx, rfl, (fun _ h => nomatch h), (fun _ h => by cases h; rfl), mem_atoms _ _ _ (apart_classical χ) hx⟩

theorem atomSet_lazy {χ w n} {y : List Val} {s : Lazy} (hy : ∀ u ∈ y, u.atom) (hs : (Val.lazy s).isSet)
    (hi : s.infinite = false) (hm : SameMembers (tie (.classical χ) w (n + 2)) (.set y) (.lazy s)) :
    AtomSet (tie (.classical χ) w (n + 2)) (.lazy s) y :=
  ⟨hy, hs, (fun _ h => by cases h; exact hi), (fun _ h => nomatch h), mem_lazy_atoms hy hm⟩

open Classical in
/-- `S = T` for sets of atoms, enumerated or kept unevaluated: where the
definition answers, it answers whether they have the same atoms. -/
theorem equal_atomSet {χ w n} {S T : Val} {x y : List Val}
    (hS : AtomSet (tie (.classical χ) w n) S x) (hT : AtomSet (tie (.classical χ) w n) T y) {b}
    (h : (tie (.classical χ) w n).equal S T = .ok b) : b = decide (∀ v, v ∈ x ↔ v ∈ y) := by
  obtain ⟨hx, hSs, hSi, hSx, hSm⟩ := hS
  obtain ⟨hy, hTs, hTi, hTx, hTm⟩ := hT
  have viaSame : (tie (.classical χ) w n).equal S T =
      (Oracle.classical χ).same ((tie (.classical χ) w n).mem · S) ((tie (.classical χ) w n).mem · T) →
      b = decide (∀ v, v ∈ x ↔ v ∈ y) := fun e => by
    rw [e] at h
    rw [same_ok h]
    exact decide_eq_decide.2 (forall_congr' fun v => by rw [hSm, hTm])
  cases S with
  | lazy s =>
    apply viaSame
    rw [equal_lazy T hSs (hSi s rfl), hTs, tie_O]; rfl
  | set x' =>
    cases T with
    | lazy t =>
      apply viaSame
      rw [equal_lazy_right _ hTs (hTi t rfl), hSs, tie_O]; rfl
    | set y' =>
      cases hSx x' rfl; cases hTx y' rfl
      rw [Ctx.equal_set] at h
      cases b
      · obtain ⟨m', hm', e⟩ := allOf_false h
        rcases List.mem_cons.1 hm' with rfl | hm'
        · exact (decide_eq_false (sizes_false (eq_atom_self _ w (apart_classical χ) _) hx hy e)).symm
        refine (decide_eq_false fun hxy => ?_).symm
        rcases List.mem_append.1 hm' with h' | h' <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h'
        · have := (hTm a).2 ((hxy a).1 ha); rw [e] at this; cases this
        · have := (hSm a).2 ((hxy a).2 ha); rw [e] at this; cases this
      · have h' := allOf_true h
        refine (decide_eq_true fun a => ⟨fun ha => ?_, fun ha => ?_⟩).symm
        · exact (hTm a).1 (h' _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem ha))))
        · exact (hSm a).1 (h' _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem ha))))
    | _ => cases hTs
  | _ => cases hSs

/-- So `S = T` answers alike for any ways of writing two sets of atoms. -/
theorem equal_atomSets {χ w n} {S S' T T' : Val} {x y : List Val}
    (hS : AtomSet (tie (.classical χ) w n) S x) (hS' : AtomSet (tie (.classical χ) w n) S' x)
    (hT : AtomSet (tie (.classical χ) w n) T y) (hT' : AtomSet (tie (.classical χ) w n) T' y) :
    Agree ((tie (.classical χ) w n).equal S T) ((tie (.classical χ) w n).equal S' T') :=
  fun _ _ h1 h2 => (equal_atomSet hS hT h1).trans (equal_atomSet hS' hT' h2).symm

open Classical in
/-- `S \subseteq T` for sets of atoms, however written: whether the atoms
of `x` are among those of `y`. -/
theorem subseteq_atomSet {χ w n} {S T : Val} {x y : List Val}
    (hS : AtomSet (tie (.classical χ) w n) S x) (hT : AtomSet (tie (.classical χ) w n) T y) {b}
    (h : (tie (.classical χ) w n).subseteq S T = .ok b) : b = decide (∀ v ∈ x, v ∈ y) := by
  obtain ⟨-, hSs, -, hSx, hSm⟩ := hS
  obtain ⟨-, -, -, -, hTm⟩ := hT
  unfold Ctx.subseteq at h
  cases S with
  | set x' =>
    cases hSx x' rfl
    apply bool_of_iff
    rw [strictAll_ok h]
    simp only [decide_eq_true_eq, hTm]
  | lazy s =>
    rw [all_lazy hSs, tie_O] at h
    rw [(all_ok h).1]
    exact decide_eq_decide.2 ⟨fun h v hv => (hTm v).1 (h v ((hSm v).2 hv)),
      fun h v hv => (hTm v).2 (h v ((hSm v).1 hv))⟩
  | _ => cases hSs

theorem subseteq_atomSets {χ w n} {S S' T T' : Val} {x y : List Val}
    (hS : AtomSet (tie (.classical χ) w n) S x) (hS' : AtomSet (tie (.classical χ) w n) S' x)
    (hT : AtomSet (tie (.classical χ) w n) T y) (hT' : AtomSet (tie (.classical χ) w n) T' y) :
    Agree ((tie (.classical χ) w n).subseteq S T) ((tie (.classical χ) w n).subseteq S' T') :=
  fun _ _ h1 h2 => (subseteq_atomSet hS hT h1).trans (subseteq_atomSet hS' hT' h2).symm

/-- `IsFiniteSet(S)` is `TRUE` of a set of atoms, however written. -/
theorem isFiniteSet_atomSet {χ w n} {S : Val} {x : List Val} (hS : AtomSet (tie (.classical χ) w (n + 1)) S x)
    {v} (h : (tie (.classical χ) w (n + 1)).strict1 "IsFiniteSet" S = .ok v) : v = .bool true := by
  obtain ⟨hx, hSs, hSi, -, hSm⟩ := hS
  cases S with
  | set _ => cases h; rfl
  | lazy s =>
    rw [isFiniteSet_lazy hSs (hSi s rfl), tie_O] at h
    replace h := boolean_ok h
    have hO : (tie (.classical χ) w n).O.Apart := by rw [tie_O]; exact apart_classical χ
    cases e : (Oracle.classical χ).finite (tie (.classical χ) w (n + 1)).eq
        ((tie (.classical χ) w (n + 1)).mem · (.lazy s)) with
    | error => rw [e] at h; cases h
    | ok b =>
      rw [e] at h; cases h
      rw [classical_finite_list hSm (fun v hv => (equal_atom _ hO (hx v hv) v).2 rfl) true b rfl e]
  | _ => cases hSs

/-- `Cardinality(S)` of a set of atoms, however written, is how many atoms. -/
theorem cardinality_atomSet {χ w n} {S : Val} {x : List Val} (hS : AtomSet (tie (.classical χ) w (n + 1)) S x)
    (hn : x.Nodup) {v} (h : (tie (.classical χ) w (n + 1)).strict1 "Cardinality" S = .ok v) :
    v = .int x.length := by
  obtain ⟨hx, hSs, hSi, hSx, hSm⟩ := hS
  cases S with
  | set x' =>
    cases hSx x' rfl
    rw [cardinality_set _ (hn.imp_of_mem fun ha _ hab => by
        rw [tie_eq]; exact equal_atoms_ne _ (tie_O ..) (hx _ ha) (Ne.symm hab))
      fun u hu => by
        rw [tie_eq]; exact (equal_atom _ (by rw [tie_O]; exact apart_classical χ) (hx u hu) u).2 rfl] at h
    cases h; rfl
  | lazy s =>
    rw [cardinality_lazy hSs (hSi s rfl), tie_O] at h
    have hO : (tie (.classical χ) w n).O.Apart := by rw [tie_O]; exact apart_classical χ
    cases e : (Oracle.classical χ).card (tie (.classical χ) w (n + 1)).eq
        ((tie (.classical χ) w (n + 1)).mem · (.lazy s)) with
    | error => rw [e] at h; cases h
    | ok k =>
      rw [e] at h; cases h
      rw [classical_card_list hSm hx (fun v u hu => equal_atom _ hO hu v) hn _ k rfl e]
  | _ => cases hSs

section
variable {χ : (Val → Prop) → Val} {w : World} {n : Nat}

theorem anyOf_atoms (v : Val) : ∀ {out : List Val}, (∀ u ∈ out, u.atom) →
    ∃ b, anyOf (out.map ((tie (.classical χ) w n).equal v)) = .ok b ∧ (b = true ↔ v ∈ out)
  | [], _ => ⟨false, rfl, by simp⟩
  | u :: out, h => by
    obtain ⟨b, hb, hiff⟩ := anyOf_atoms v (out := out) fun u' hu' => h u' (.tail _ hu')
    have hu := h u (.head _)
    obtain ⟨a, ha⟩ := equal_atom_ok (tie (.classical χ) w n) (tie_O ..) hu v
    have e := equal_atom (tie (.classical χ) w n) (by rw [tie_O]; exact apart_classical χ) hu v
    rw [List.map_cons, anyOf_cons, ha, hb]
    cases a
    · refine ⟨b, rfl, ?_⟩
      rw [ha] at e
      rw [hiff, List.mem_cons]
      exact ⟨.inr, fun h => h.resolve_left fun h' => by cases e.2 h'⟩
    · exact ⟨true, rfl, by simp [List.mem_cons, (e.1 (by rw [ha]))]⟩

/-- A fold that adds atoms to a list of atoms, keeping its members. -/
theorem foldlM_atoms {f : List Val → Val → M (List Val)}
    (hf : ∀ out a r, (∀ u ∈ out, u.atom) → a.atom → f out a = .ok r →
      (∀ u ∈ r, u.atom) ∧ ∀ v, v ∈ r ↔ v ∈ out ∨ v = a) :
    ∀ (l out r : List Val), (∀ u ∈ out, u.atom) → (∀ u ∈ l, u.atom) → l.foldlM f out = .ok r →
      (∀ u ∈ r, u.atom) ∧ ∀ v, v ∈ r ↔ v ∈ out ∨ v ∈ l
  | [], out, r, ho, _, h => by simp [pure, Except.pure] at h; subst h; exact ⟨ho, by simp⟩
  | a :: l, out, r, ho, hl, h => by
    simp only [List.foldlM_cons] at h
    cases e : f out a with
    | error => rw [e] at h; cases h
    | ok out' =>
      rw [e] at h
      obtain ⟨h1, h2⟩ := hf out a out' ho (hl a (.head _)) e
      obtain ⟨hr, hm⟩ := foldlM_atoms hf l out' r h1 (fun u hu => hl u (.tail _ hu)) h
      refine ⟨hr, fun v => ?_⟩
      rw [hm, h2, List.mem_cons, or_assoc]

/-- `mkSet` of atoms enumerates them. -/
theorem mkSet_atoms {vs : List Val} (hv : ∀ u ∈ vs, u.atom) {R}
    (h : (tie (.classical χ) w (n + 2)).mkSet vs = .ok R) :
    ∃ z, R = .set z ∧ (∀ u ∈ z, u.atom) ∧ ∀ v, v ∈ z ↔ v ∈ vs := by
  unfold Ctx.mkSet Ctx.distinct at h
  split at h
  · cases h
  cases e : vs.foldlM (fun out v => do
      pure (if ← settle (anyOf (out.map ((tie (.classical χ) w (n + 2)).eq v))) then out else out ++ [v])) [] with
  | error => rw [e] at h; cases h
  | ok r =>
    rw [e] at h; cases h
    refine ⟨r, rfl, ?_⟩
    have := foldlM_atoms (fun out a r ho ha hr => by
        obtain ⟨b, hb, hiff⟩ := anyOf_atoms (χ := χ) (w := w) (n := n + 1) a ho
        have hb' : anyOf (out.map ((tie (.classical χ) w (n + 2)).eq a)) = .ok b := hb
        simp only [hb', settle, soft, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
        subst hr
        cases b
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun u hu => ?_, fun v => by simp⟩
          rcases List.mem_append.1 hu with h | h
          · exact ho u h
          · rw [List.mem_singleton.1 h]; exact ha
        · simp only [ite_true]
          refine ⟨ho, fun v => ⟨.inl, fun h => h.elim id fun e => e ▸ hiff.1 rfl⟩⟩)
      vs [] r (by simp) hv e
    exact ⟨this.1, fun v => by simpa using this.2 v⟩


theorem anyOf_pair {a b : M Bool} : anyOf [a, b] = .ok true ↔ a = .ok true ∨ b = .ok true := by
  rcases a with (_ | _) | ⟨_ | _⟩ <;> rcases b with (_ | _) | ⟨_ | _⟩ <;> simp [anyOf, pure, Except.pure]

/-- `A \cup B` of sets of atoms, however written, is a set of their atoms
one level deeper. -/
theorem cup_atomSet {A B : Val} {x y : List Val} (hA : AtomSet (tie (.classical χ) w (n + 2)) A x)
    (hB : AtomSet (tie (.classical χ) w (n + 2)) B y) {R}
    (h : (tie (.classical χ) w (n + 2)).strict2 "\\cup" A B = .ok R) :
    ∃ z, AtomSet (tie (.classical χ) w (n + 3)) R z ∧ ∀ v, v ∈ z ↔ v ∈ x ∨ v ∈ y := by
  obtain ⟨hx, hAs, hAi, hAx, hAm⟩ := hA
  obtain ⟨hy, hBs, hBi, hBx, hBm⟩ := hB
  have lazyCup : R = .lazy (.cup A B) →
      ∃ z, AtomSet (tie (.classical χ) w (n + 3)) R z ∧ ∀ v, v ∈ z ↔ v ∈ x ∨ v ∈ y := by
    rintro rfl
    refine ⟨x ++ y, ⟨fun u hu => (List.mem_append.1 hu).elim (hx u) (hy u), rfl, ?_, (fun _ h => nomatch h),
      fun v => ?_⟩, fun v => List.mem_append⟩
    · rintro _ ⟨⟩
      cases A <;> cases B <;> simp_all [Lazy.infinite, Val.isSet]
    · show anyOf [_, _] = _ ↔ _
      rw [anyOf_pair, hAm, hBm, List.mem_append]
  cases A <;> cases B <;> simp_all [Ctx.strict2, Val.isSet]
  all_goals first
    | (obtain rfl := (Except.ok.inj h).symm; exact lazyCup rfl)
    | skip
  obtain ⟨z, rfl, hz, hm⟩ := mkSet_atoms (fun u hu => (List.mem_append.1 hu).elim (hx u) (hy u)) h
  exact ⟨z, atomSet_set hz, fun v => by rw [hm, List.mem_append]⟩

end

/-! ## Sets of atoms with membership decided -/

/-- A set of atoms whose membership is decided: a value not among them is
not a member. Unlike `SameMembers` alone, this holds at every deeper
depth too (`DAtomSet.succ`). -/
def DAtomSet (c : Ctx) (S : Val) (x : List Val) : Prop :=
  AtomSet c S x ∧ ∀ v, v ∉ x → c.mem v S = .ok false

section
variable {χ : (Val → Prop) → Val} {w : World}

theorem mem_succ {k v S b} (h : (tie (.classical χ) w k).mem v S = .ok b) :
    (tie (.classical χ) w (k + 1)).mem v S = .ok b := by
  have := (tie_mono (.classical χ) w (mono_classical χ) k).mem v S
  rw [h] at this; exact this

theorem DAtomSet.mem {c S x} (h : DAtomSet c S x) (v) : ∃ b, c.mem v S = .ok b ∧ (b = true ↔ v ∈ x) := by
  by_cases hv : v ∈ x
  · exact ⟨true, (h.1.2.2.2.2 v).2 hv, by simp [hv]⟩
  · exact ⟨false, h.2 v hv, by simp [hv]⟩

theorem DAtomSet.succ {k S x} (h : DAtomSet (tie (.classical χ) w k) S x) :
    DAtomSet (tie (.classical χ) w (k + 1)) S x := by
  have hm := h.mem
  obtain ⟨⟨hx, hs, hi, hsx, _⟩, hf⟩ := h
  refine ⟨⟨hx, hs, hi, hsx, fun v => ?_⟩, fun v hv => mem_succ (hf v hv)⟩
  obtain ⟨b, hb, hiff⟩ := hm v
  rw [mem_succ hb, Except.ok.injEq, hiff]

theorem dAtomSet_set {n x} (hx : ∀ u ∈ x, u.atom) : DAtomSet (tie (.classical χ) w (n + 2)) (.set x) x := by
  refine ⟨atomSet_set hx, fun v hv => ?_⟩
  obtain ⟨b, hb, hiff⟩ := anyOf_atoms (χ := χ) (w := w) (n := n) v hx
  cases b
  · exact hb
  · exact absurd (hiff.1 rfl) hv

/-- `A \cup B` of sets of atoms, however written, with membership decided. -/
theorem cup_dAtomSet {n A B x y} (hA : DAtomSet (tie (.classical χ) w (n + 2)) A x)
    (hB : DAtomSet (tie (.classical χ) w (n + 2)) B y) {R}
    (h : (tie (.classical χ) w (n + 2)).strict2 "\\cup" A B = .ok R) :
    ∃ z, DAtomSet (tie (.classical χ) w (n + 3)) R z ∧ ∀ v, v ∈ z ↔ v ∈ x ∨ v ∈ y := by
  have hAm := hA.mem
  have hBm := hB.mem
  obtain ⟨z, hz, hm⟩ := cup_atomSet hA.1 hB.1 h
  refine ⟨z, ⟨hz, fun v hv => ?_⟩, hm⟩
  obtain ⟨hx, hy⟩ := not_or.1 ((not_congr (hm v)).1 hv)
  cases R with
  | set r => cases hz.2.2.2.1 r rfl; exact (dAtomSet_set (n := n + 1) hz.1).2 v hv
  | lazy s =>
    obtain ⟨a, ha, hia⟩ := hAm v
    obtain ⟨b, hb, hib⟩ := hBm v
    obtain rfl : a = false := by cases a; rfl; exact absurd (hia.1 rfl) hx
    obtain rfl : b = false := by cases b; rfl; exact absurd (hib.1 rfl) hy
    obtain ⟨⟨hxa, hAs, -, hAx, -⟩, -⟩ := hA
    obtain ⟨⟨hya, hBs, -, hBx, -⟩, -⟩ := hB
    have hs : s = .cup A B := by
      simp only [Ctx.strict2] at h
      split at h
      · cases hAx _ rfl; cases hBx _ rfl
        obtain ⟨_, e, -⟩ := mkSet_atoms (fun u hu => (List.mem_append.1 hu).elim (hxa u) (hya u)) h
        cases e
      · split at h
        · cases h; rfl
        · cases h
    subst hs
    show anyOf [_, _] = _
    rw [ha, hb]; rfl
  | _ => cases hz.2.1

theorem DAtomSet.le {j k S x} (hjk : j ≤ k) (h : DAtomSet (tie (.classical χ) w j) S x) :
    DAtomSet (tie (.classical χ) w k) S x := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Filtering atoms and enumerating the rest. -/
theorem filter_mkSet {n} {l : List Val} (hl : ∀ u ∈ l, u.atom) {p : Val → M Bool} {Q : Val → Prop}
    (hp : ∀ v ∈ l, ∃ b, p v = .ok b ∧ (b = true ↔ Q v)) {R}
    (h : (do let r ← l.filterM p; (tie (.classical χ) w (n + 2)).mkSet r) = .ok R) :
    ∃ z, R = .set z ∧ (∀ u ∈ z, u.atom) ∧ ∀ v, v ∈ z ↔ v ∈ l ∧ Q v := by
  cases e : l.filterM p with
  | error => rw [e] at h; cases h
  | ok r =>
    rw [e] at h
    have hr := filterM_ok e
    obtain ⟨z, rfl, hz, hm⟩ := mkSet_atoms (fun u hu => hl u ((hr u).1 hu).1) h
    refine ⟨z, rfl, hz, fun v => ?_⟩
    rw [hm, hr]
    constructor
    · rintro ⟨hv, e⟩
      obtain ⟨b, hb, hiff⟩ := hp v hv
      rw [hb] at e; cases e
      exact ⟨hv, hiff.1 rfl⟩
    · rintro ⟨hv, q⟩
      obtain ⟨b, hb, hiff⟩ := hp v hv
      rw [hb, hiff.2 q]
      exact ⟨hv, rfl⟩

open Classical in
/-- `A \ B` of sets of atoms, however written, with membership decided. -/
theorem diff_dAtomSet {n A B x y} (hA : DAtomSet (tie (.classical χ) w (n + 2)) A x)
    (hB : DAtomSet (tie (.classical χ) w (n + 2)) B y) {R}
    (h : (tie (.classical χ) w (n + 2)).strict2 "\\" A B = .ok R) :
    ∃ z, DAtomSet (tie (.classical χ) w (n + 3)) R z ∧ ∀ v, v ∈ z ↔ v ∈ x ∧ v ∉ y := by
  have hAm := hA.mem
  have hBm := hB.mem
  obtain ⟨⟨hx, hAs, hAi, hAx, -⟩, -⟩ := hA
  obtain ⟨⟨hy, hBs, hBi, hBx, -⟩, -⟩ := hB
  cases A with
  | set a =>
    cases hAx a rfl
    simp [Ctx.strict2, hBs] at h
    obtain ⟨z, rfl, hz, hm⟩ := filter_mkSet hx (Q := fun v => v ∉ y) (fun v _ => by
      obtain ⟨b, hb, hiff⟩ := hBm v
      refine ⟨!b, by rw [hb]; rfl, ?_⟩
      cases b <;> simp_all) h
    exact ⟨z, dAtomSet_set (n := n + 1) hz, hm⟩
  | lazy s =>
    have hR : R = .lazy (.diff (.lazy s) B) := by
      simp [Ctx.strict2, hBs, hAs] at h; exact (Except.ok.inj h).symm
    subst hR
    refine ⟨x.filter fun v => decide (v ∉ y), ⟨⟨fun u hu => hx u (List.mem_filter.1 hu).1, rfl, ?_,
      (fun _ h => nomatch h), fun v => ?_⟩, fun v hv => ?_⟩, fun v => by simp [List.mem_filter]⟩
    · rintro _ ⟨⟩
      have := hAi s rfl
      cases B <;> simp_all [Lazy.infinite]
    · obtain ⟨a, ha, hia⟩ := hAm v
      obtain ⟨b, hb, hib⟩ := hBm v
      show (do pure ((← (tie (.classical χ) w (n + 2)).mem v (.lazy s)) &&
        !(← (tie (.classical χ) w (n + 2)).mem v B)) : M Bool) = _ ↔ _
      rw [ha, hb]
      cases a <;> cases b <;> simp_all [List.mem_filter, pure, Except.pure, bind, Except.bind]
    · obtain ⟨a, ha, hia⟩ := hAm v
      obtain ⟨b, hb, hib⟩ := hBm v
      show (do pure ((← (tie (.classical χ) w (n + 2)).mem v (.lazy s)) &&
        !(← (tie (.classical χ) w (n + 2)).mem v B)) : M Bool) = _
      rw [ha, hb]
      cases a <;> cases b <;> simp_all [List.mem_filter, pure, Except.pure, bind, Except.bind]
  | _ => cases hAs

open Classical in
/-- `A \cap B` of sets of atoms, however written, with membership decided
one level below. -/
theorem cap_dAtomSet {n A B x y} (hA : DAtomSet (tie (.classical χ) w (n + 1)) A x)
    (hB : DAtomSet (tie (.classical χ) w (n + 1)) B y) {R}
    (h : (tie (.classical χ) w (n + 2)).strict2 "\\cap" A B = .ok R) :
    ∃ z, DAtomSet (tie (.classical χ) w (n + 3)) R z ∧ ∀ v, v ∈ z ↔ v ∈ x ∧ v ∈ y := by
  have hA1 := hA.mem
  have hB1 := hB.mem
  have hA2 := hA.succ.mem
  have hB2 := hB.succ.mem
  obtain ⟨⟨hx, hAs, hAi, hAx, -⟩, -⟩ := hA
  obtain ⟨⟨hy, hBs, hBi, hBx, -⟩, -⟩ := hB
  cases A with
  | set a =>
    cases hAx a rfl
    simp [Ctx.strict2] at h
    obtain ⟨z, rfl, hz, hm⟩ := filter_mkSet hx (Q := fun v => v ∈ y) (fun v _ => hB2 v) h
    exact ⟨z, dAtomSet_set (n := n + 1) hz, hm⟩
  | lazy s =>
    cases B with
    | set b =>
      cases hBx b rfl
      simp [Ctx.strict2] at h
      obtain ⟨z, rfl, hz, hm⟩ := filter_mkSet hy (Q := fun v => v ∈ x) (fun v _ => hA2 v) h
      exact ⟨z, dAtomSet_set (n := n + 1) hz, fun v => by rw [hm, and_comm]⟩
    | lazy t =>
      have hR : R = .lazy (.diff (.lazy s) (.lazy (.diff (.lazy s) (.lazy t)))) := by
        simp [Ctx.strict2, hBs, hAs] at h; exact (Except.ok.inj h).symm
      subst hR
      have key v : (tie (.classical χ) w (n + 3)).mem v (.lazy (.diff (.lazy s) (.lazy (.diff (.lazy s) (.lazy t))))) =
          .ok (decide (v ∈ x ∧ v ∈ y)) := by
        obtain ⟨a1, ha1, hia1⟩ := hA1 v
        obtain ⟨b1, hb1, hib1⟩ := hB1 v
        obtain ⟨a2, ha2, hia2⟩ := hA2 v
        show (do pure ((← (tie (.classical χ) w (n + 2)).mem v (.lazy s)) &&
          !(← (do pure ((← (tie (.classical χ) w (n + 1)).mem v (.lazy s)) &&
            !(← (tie (.classical χ) w (n + 1)).mem v (.lazy t))) : M Bool))) : M Bool) = _
        rw [ha2, ha1, hb1]
        cases a1 <;> cases a2 <;> cases b1 <;> simp_all [pure, Except.pure, bind, Except.bind]
      refine ⟨x.filter fun v => decide (v ∈ y), ⟨⟨fun u hu => hx u (List.mem_filter.1 hu).1, rfl,
        (fun _ h => by cases h; rfl), (fun _ h => nomatch h), fun v => ?_⟩, fun v hv => ?_⟩,
        fun v => by simp [List.mem_filter]⟩
      · rw [key]; simp [List.mem_filter]
      · rw [key]; simp_all [List.mem_filter]
    | _ => cases hBs
  | _ => cases hAs

open Classical in
/-- `A \subset B` of sets of atoms, however written. -/
theorem subset_dAtomSet {n A B x y} (hA : DAtomSet (tie (.classical χ) w (n + 2)) A x)
    (hB : DAtomSet (tie (.classical χ) w (n + 2)) B y) {b}
    (h : (tie (.classical χ) w (n + 3)).strict2 "\\subset" A B = .ok b) :
    b = .bool (decide (∀ v ∈ x, v ∈ y) && !decide (∀ v, v ∈ x ↔ v ∈ y)) := by
  change (do pure (.bool ((← (tie (.classical χ) w (n + 3)).subseteq A B) &&
    !(← (tie (.classical χ) w (n + 2)).equal A B))) : M Val) = _ at h
  cases e1 : (tie (.classical χ) w (n + 3)).subseteq A B with
  | error => rw [e1] at h; cases h
  | ok b1 =>
    cases e2 : (tie (.classical χ) w (n + 2)).equal A B with
    | error => rw [e1, e2] at h; cases h
    | ok b2 =>
      rw [e1, e2] at h
      cases h
      rw [subseteq_atomSet hA.succ.1 hB.succ.1 e1, equal_atomSet hA.1 hB.1 e2]

end

section
variable (χ : (Val → Prop) → Val) (w : World) (m : Nat)

/-- Twins one level deep, as the definition at depth `m + 3` compares them:
a value and itself, a set of atoms and a set kept unevaluated with the
same members, a function from atoms and one kept unevaluated with the
same domain, at the two depths `=` looks it up, mapping each key alike. -/
inductive Twin0 : Val → Val → Prop
  | same (v) : Twin0 v v
  | set {y s} : (∀ u ∈ y, u.atom) → (Val.lazy s).isSet → s.infinite = false →
      SameMembers (tie (.classical χ) w (m + 3)) (.set y) (.lazy s) → Twin0 (.set y) (.lazy s)
  | fcn {g D x e ρ σ} : (∀ p ∈ g, p.1.atom) → (Val.lazy D).isSet → D.infinite = false →
      SameMembers (tie (.classical χ) w (m + 2)) (.set (g.map Prod.fst)) (.lazy D) →
      SameMembers (tie (.classical χ) w (m + 3)) (.set (g.map Prod.fst)) (.lazy D) →
      (∀ p ∈ g, (tie (.classical χ) w (m + 2)).apply (.lazy (.fcn (.lazy D) x e ρ σ)) p.1 = .ok p.2) →
      Twin0 (.fcn g) (.lazy (.fcn (.lazy D) x e ρ σ))

/-- Twins at any nesting: twins one level deep, and enumerated sets whose
members are twins one by one. -/
inductive Twin : Val → Val → Prop
  | base {a b} : Twin0 χ w m a b → Twin a b
  | family {ps : List (Val × Val)} : (∀ p ∈ ps, Twin p.1 p.2) → Twin (.set (ps.map (·.1))) (.set (ps.map (·.2)))

end

/-- The values `v = A` is proved to answer alike for twins `A`: those of
`Probe`, and functions enumerated with distinct atoms as keys. -/
def Probe' (v : Val) : Prop :=
  Probe v ∨ ∃ h : List (Val × Val), v = .fcn h ∧ (∀ p ∈ h, p.1.atom) ∧ (h.map Prod.fst).Nodup

section
variable {χ : (Val → Prop) → Val} {w : World} {m : Nat}

/-- `v = f` for values of different kinds, one a function. -/
theorem equal_kinds (c : Ctx) {v f : Val} (hv : v.isFcn = false) (hf : f.isFcn = true) (hs : f.isSet = false) :
    c.equal v f = c.kinds v f ∧ c.equal f v = c.kinds f v := by
  cases v <;> cases f <;> simp_all [Ctx.equal, Val.isFcn, Val.isSet]

theorem equal_apart (c : Ctx) (hO : c.O = .classical χ) {v f : Val} (hv : v.isFcn = false) (hf : f.isFcn = true)
    (hs : f.isSet = false) : c.equal v f = .ok false ∧ c.equal f v = .ok false := by
  obtain ⟨h1, h2⟩ := equal_kinds c hv hf hs
  have hk : ∀ why, c.O.apart why = .ok false := fun _ => by rw [hO]; rfl
  exact ⟨h1 ▸ c.kinds_of hk, h2 ▸ c.kinds_of hk⟩

/-- `v = A` and `v = B`, for twins `A` and `B` one level deep. -/
theorem equal_lift {A B : Val} (h : Twin0 χ w m A B) {v} (hv : Probe' v) :
    Agree ((tie (.classical χ) w (m + 3)).equal v A) ((tie (.classical χ) w (m + 3)).equal v B) := by
  cases h with
  | same => exact Agree.refl
  | set hy hs hi hm =>
    rcases hv with hv | ⟨h, rfl, -⟩
    · exact equal_twin (n := m + 1) hy hs hi hm hv
    · rw [(equal_apart _ (tie_O ..) rfl rfl rfl).2, (equal_apart _ (tie_O ..) (isFcn_of_isSet hs) rfl rfl).2]
      exact Agree.refl
  | fcn hk hD hi hm _ happ =>
    rcases hv with hv | ⟨h, rfl, hh, hn⟩
    · have hvf : v.isFcn = false := by
        rcases hv with hv | ⟨x, rfl, -⟩ | ⟨u, rfl, hu, -⟩ | ⟨x, rfl, -⟩
        · cases v <;> simp_all [Val.atom, Val.isFcn]
        · rfl
        · exact isFcn_of_isSet hu
        · rfl
      rw [(equal_apart _ (tie_O ..) hvf rfl rfl).1, (equal_apart _ (tie_O ..) hvf rfl rfl).1]
      exact Agree.refl
    · exact equal_fcn_twin (n := m) hk happ hD hi hm rfl hh hn


/-- `v \in {A1, ..., Ak}` and `v \in {B1, ..., Bk}`, for `Ai` and `Bi`
twins one level deep. -/
theorem mem_lift {ps : List (Val × Val)} (h : ∀ p ∈ ps, Twin0 χ w m p.1 p.2) {v} (hv : Probe' v) :
    Agree ((tie (.classical χ) w (m + 5)).mem v (.set (ps.map (·.1))))
      ((tie (.classical χ) w (m + 5)).mem v (.set (ps.map (·.2)))) := by
  show Agree (anyOf ((ps.map (·.1)).map ((tie (.classical χ) w (m + 3)).equal v)))
    (anyOf ((ps.map (·.2)).map ((tie (.classical χ) w (m + 3)).equal v)))
  rw [List.map_map, List.map_map]
  exact Agree.rel.anyOf (Agree.rel.forall₂_map fun p hp => equal_lift (h p hp) hv)

/-- `\A x \in S : P` over twins at any nesting, where `P` answers alike on
each pair of members. -/
theorem all_lift (c : Ctx) {ps : List (Val × Val)} {p : Val → M Bool}
    (hp : ∀ q ∈ ps, Agree (p q.1) (p q.2)) :
    Agree (c.all (.set (ps.map (·.1))) p) (c.all (.set (ps.map (·.2))) p) :=
  all_twins _ _ c hp


open Classical in
/-- `f = h` and `F = h`, for `f` enumerated with atoms as keys, `F` kept
unevaluated with the same domain at two depths and mapping each key
alike, and `h` enumerated with atoms as keys. -/
theorem equal_fcn_twin_left {g h : List (Val × Val)} {D : Lazy} {x e ρ σ}
    (hk : ∀ p ∈ g, p.1.atom) (hD : (Val.lazy D).isSet) (hi : D.infinite = false)
    (hm : SameMembers (tie (.classical χ) w (m + 2)) (.set (g.map Prod.fst)) (.lazy D))
    (hm3 : SameMembers (tie (.classical χ) w (m + 3)) (.set (g.map Prod.fst)) (.lazy D))
    (happ : ∀ p ∈ g, (tie (.classical χ) w (m + 2)).apply (.lazy (.fcn (.lazy D) x e ρ σ)) p.1 = .ok p.2)
    (hh : ∀ p ∈ h, p.1.atom) :
    Agree ((tie (.classical χ) w (m + 3)).equal (.fcn g) (.fcn h))
      ((tie (.classical χ) w (m + 3)).equal (.lazy (.fcn (.lazy D) x e ρ σ)) (.fcn h)) := by
  have gk : ∀ u ∈ g.map Prod.fst, u.atom := fun u hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact hk p hp
  have hk' : ∀ u ∈ h.map Prod.fst, u.atom := fun u hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact hh p hp
  show Agree (do
      if !(← (tie (.classical χ) w (m + 2)).equal (.set (g.map Prod.fst)) (.set (h.map Prod.fst))) then
        return false
      allOf (g.map fun (k, u) => do
        (tie (.classical χ) w (m + 2)).equal u (← part ((tie (.classical χ) w (m + 2)).apply (.fcn h) k))))
    (do
      if !(← (tie (.classical χ) w (m + 2)).equal (.lazy D) (.set (h.map Prod.fst))) then return false
      (tie (.classical χ) w (m + 3)).all (.lazy D) fun k => do
        (tie (.classical χ) w (m + 2)).equal (← part ((tie (.classical χ) w (m + 2)).apply (.lazy (.fcn (.lazy D) x e ρ σ)) k))
          (← part ((tie (.classical χ) w (m + 2)).apply (.fcn h) k)))
  refine Agree.bind (equal_atomSets (atomSet_set gk) (atomSet_lazy gk hD hi hm)
    (atomSet_set hk') (atomSet_set hk')) fun b => ?_
  cases b
  · exact Agree.refl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [all_lazy hD, tie_O]
  intro b1 b2 h1 h2
  obtain ⟨rfl, -⟩ := all_ok h2
  have mem3 v : (tie (.classical χ) w (m + 3)).mem v (.lazy D) = .ok true ↔ v ∈ g.map Prod.fst :=
    mem_lazy_atoms (n := m + 1) gk hm3 v
  have hp : ∀ p ∈ g, (part ((tie (.classical χ) w (m + 2)).apply (.lazy (.fcn (.lazy D) x e ρ σ)) p.1) >>= fun a =>
      part ((tie (.classical χ) w (m + 2)).apply (.fcn h) p.1) >>= fun b => (tie (.classical χ) w (m + 2)).equal a b) =
      (part ((tie (.classical χ) w (m + 2)).apply (.fcn h) p.1) >>= fun b => (tie (.classical χ) w (m + 2)).equal p.2 b) :=
    fun p hp => by rw [happ p hp]; rfl
  cases b1
  · obtain ⟨r, hr, e⟩ := allOf_false h1
    obtain ⟨⟨k, u⟩, hku, rfl⟩ := List.mem_map.1 hr
    refine (decide_eq_false fun hall => ?_).symm
    have := hall k ((mem3 k).2 (List.mem_map_of_mem (f := Prod.fst) hku))
    rw [hp _ hku] at this
    rw [this] at e; cases e
  · have h' := allOf_true h1
    refine (decide_eq_true fun v hv => ?_).symm
    obtain ⟨⟨k, u⟩, hku, rfl⟩ := List.mem_map.1 ((mem3 v).1 hv)
    rw [hp _ hku]
    exact h' _ (List.mem_map_of_mem hku)

/-- `A = v` and `B = v`, for twins `A` and `B` one level deep. -/
theorem equal_lift_left {A B : Val} (h : Twin0 χ w m A B) {v} (hv : Probe' v) :
    Agree ((tie (.classical χ) w (m + 3)).equal A v) ((tie (.classical χ) w (m + 3)).equal B v) := by
  cases h with
  | same => exact Agree.refl
  | set hy hs hi hm =>
    rcases hv with (hv | ⟨x, rfl, hx⟩ | ⟨u, rfl, hu, hj⟩ | ⟨x, rfl, a, ha, has⟩) | ⟨h, rfl, -⟩
    · cases v <;> simp [Val.atom] at hv <;> simp [Ctx.equal, Ctx.kinds, Ctx.strDiffers, Ctx.modelApart, Val.isFcn, Val.isSet] <;>
        first | exact Agree.refl | (split <;> first | exact Agree.refl | (exfalso; rename_i s _; cases s <;> simp_all [Val.isFcn]))
    · exact equal_atomSets (n := m + 3) (atomSet_set (n := m + 1) hy) (atomSet_lazy hy hs hi hm)
        (atomSet_set hx) (atomSet_set hx)
    · exact (equal_agree_lazy (tie_O ..) rfl hs hm hu hj).2
    · rw [equal_lazy _ hs hi, tie_O]
      simp only [Val.isSet, ite_true]
      rw [classical_same, ite_eq_right fun h => not_decided χ w (m + 1) ha has h.2]
      exact Agree.err_right
    · rw [(equal_apart _ (tie_O ..) rfl rfl rfl).1, (equal_apart _ (tie_O ..) (isFcn_of_isSet hs) rfl rfl).1]
      exact Agree.refl
  | fcn hk hD hi hm hm3 happ =>
    rcases hv with hv | ⟨h, rfl, hh, -⟩
    · have hvf : v.isFcn = false := by
        rcases hv with hv | ⟨x, rfl, -⟩ | ⟨u, rfl, hu, -⟩ | ⟨x, rfl, -⟩
        · cases v <;> simp_all [Val.atom, Val.isFcn]
        · rfl
        · exact isFcn_of_isSet hu
        · rfl
      rw [(equal_apart _ (tie_O ..) hvf rfl rfl).2, (equal_apart _ (tie_O ..) hvf rfl rfl).2]
      exact Agree.refl
    · exact equal_fcn_twin_left hk hD hi hm hm3 happ hh

/-- `A \in S` and `B \in S`, for twins `A` and `B` one level deep and `S`
enumerated, its members of `Probe'`. -/
theorem mem_lift_left {A B : Val} (h : Twin0 χ w m A B) {l : List Val} (hl : ∀ v ∈ l, Probe' v) :
    Agree ((tie (.classical χ) w (m + 5)).mem A (.set l)) ((tie (.classical χ) w (m + 5)).mem B (.set l)) :=
  Agree.rel.anyOf (Agree.rel.forall₂_map fun v hv => equal_lift_left h (hl v hv))

end

end Manyanlib.Ref
