import Ref.Choice

/-!
# `=` on sets kept unevaluated

`Oracle.classical χ` answers a question about a set kept unevaluated,
as `\A x \in Nat : P` or `{x \in Nat : x < 2} = {0, 1}`, where membership
in it is never `unknown`, a value whose membership TLA⁺ leaves open
counting as outside. So the definition has `{x \in Nat : x < 2} = {0, 1}`
(`lt2_eq_pair`), and where it has two sets equal, one kept unevaluated,
they have the same members (`sameMembers_of_eq`).

Its answers depend on a set only through its members: `v \in S` and
`T \subseteq S` for any sets with the same members (`mem_agree`,
`subseteq_right`), `S = A` and `A = S` for `S` kept unevaluated
(`equal_agree_lazy`), and, between two sets kept unevaluated, `\A`, `\E`
and `S \subseteq T` (`all_agree`), `S = C` (`equal_agree`), `CHOOSE`
(`choose_agree`), `IsFiniteSet` and `Cardinality` (`isFiniteSet_agree`,
`cardinality_agree`). Between an enumerated set of atoms and a set kept
unevaluated with the same members, `\A`, `\E`, `CHOOSE`, `IsFiniteSet` and
`Cardinality` answer alike (`all_atoms` … `choose_atoms`), as of `{0, 1}` and
`{x \in Nat : x < 2}` (`all_pair_lt2`).

`=` is transitive among sets kept unevaluated and not marked infinite
(`eq_trans_lazy`). A set marked infinite, `Nat \ {"a"}`, has the numbers
as members, as values of different kinds differ: the definition has it
equal to `{x \in Nat \ {"a"} : TRUE}`, and neither is `{}` or finite
(`natNoA_eq_twin` … `isFiniteSet_twin`).

One level up, `v \in {A1, ..., Ak}` answers alike when each `Ai`, a set of
atoms, is written unevaluated, for `v` an atom, a set of atoms, a set
kept unevaluated (`equal_twin`, `mem_twins`), or a set with a set as a
member: no depth decides membership in that (`not_decided`), so the
definition does not answer `v = B` for `B` kept unevaluated.
Over `{A1, ..., Ak}` and `{B1, ..., Bk}`, where `P` answers alike on `Ai`
and `Bi`, `\A` and `\E` answer alike (`all_twins`, `any_twins`), and
`CHOOSE` takes `Ai` where the other takes `Bi` (`choose_twins`).
A function `f` enumerated with atoms as keys and `F = [x \in D |-> e]`
kept unevaluated, with the same domain and mapping each key alike, have
`f[a]` alike (`apply_twin`), domains with the same members
(`domain_twin`), and `h = f` and `h = F` answer alike for `h` enumerated
with distinct atoms as keys (`equal_fcn_twin`).

`e = e` is `TRUE` for any `e`, even one whose value TLA⁺ leaves open
(`op_same`): `{x \in Nat : <<>>[x] = <<>>[x]}` is `Nat` (`mem_emptyAt`).
-/
namespace Ref

section
variable (O : Oracle) (w : World) (n : Nat)
-- One level of `tie`.
theorem tie_ev : (tie O w (n + 1)).ev = fun σ ρ e => Val.canon <$> (tie O w n).eval σ ρ e := rfl
theorem tie_mem : (tie O w (n + 1)).mem = (tie O w n).member := rfl
theorem tie_eq : (tie O w (n + 1)).eq = (tie O w n).equal := rfl
theorem tie_O : (tie O w n).O = O := by cases n <;> rfl
end

theorem lt_two (O n j) : (tie O {} (n + 3)).ev St.empty [("x", .val (.int j))] (.op "<" [.name "x", .int 2]) =
    .ok (.bool (decide (j < 2))) := by
  show Val.canon <$> Ctx.op.strictOp (tie O {} (n + 2)) St.empty [("x", .val (.int j))] "<"
    [.name "x", .int 2] = _
  have h1 : (tie O {} (n + 1)).eval St.empty [("x", .val (.int j))] (.name "x") = .ok (.int j) := rfl
  have h2 : (tie O {} (n + 1)).eval St.empty [("x", .val (.int j))] (.int 2) = .ok (.int 2) := rfl
  have h3 : (tie O {} (n + 2)).strict "<" [.int j, .int 2] = .ok (.bool (decide (j < 2))) := rfl
  unfold Ctx.op.strictOp
  simp only [List.mapM_cons, List.mapM_nil, tie_ev, h1, h2]
  simp [Val.canon, Ctx.force, h3, bind, Except.bind, pure, Except.pure, Functor.map, Except.map, Ctx.strictOps]

open Classical in
theorem classical_same (χ a b) : (Oracle.classical χ).same a b =
    if decided a ∧ decided b then pure (decide (∀ v, a v = .ok true ↔ b v = .ok true))
    else unknown "the equality of a set nested too deep" := rfl

open Classical in
theorem classical_finite_def (χ eq mem) : (Oracle.classical χ).finite eq mem =
    if decided mem ∧ decidedOn eq mem then
      pure (decide (∃ l : List Val, (∀ w ∈ l, mem w = .ok true) ∧
        ∀ v, mem v = .ok true → ∃ w ∈ l, eq v w = .ok true))
    else unknown "a set nested too deep" := rfl

/-- `{x \in Nat : x < 2}`. -/
def lt2 : Val := .lazy (.filter (.lazy .nat) "x" (.op "<" [.name "x", .int 2]) [] St.empty)

/-- `{0, 1}`. -/
def pair : Val := .set [.int 0, .int 1]

theorem mem_lt2 (χ n v) : (tie (.classical χ) {} (n + 4)).mem v lt2 =
    .ok (match v with | .int j => decide (0 ≤ j) && decide (j < 2) | _ => false) := by
  rw [tie_mem]
  unfold lt2 Ctx.member
  simp only [tie_mem]
  cases v
  case int j =>
    unfold Ctx.member
    by_cases hj : 0 ≤ j
    · simp [pure, Except.pure, bind, Except.bind, hj, lt_two, asBool]
    · simp [pure, Except.pure, bind, Except.bind, hj]
  all_goals simp [Ctx.member, tie_O, Oracle.classical, pure, Except.pure, bind, Except.bind]

theorem mem_pair (χ w n v) : (tie (.classical χ) w (n + 2)).mem v pair =
    .ok (match v with | .int j => j == 0 || j == 1 | _ => false) := by
  rw [tie_mem]
  unfold pair Ctx.member
  simp only [tie_eq, List.map_cons, List.map_nil]
  cases v
  case int j => simp only [Ctx.equal, Ctx.kinds, pure, Except.pure]; cases j == 0 <;> cases j == 1 <;> rfl
  case lazy s => cases s <;> simp [Ctx.equal, Ctx.kinds, anyOf, Val.isFcn, Val.isSet, tie_O, Oracle.classical, pure, Except.pure]
  all_goals simp [Ctx.equal, Ctx.kinds, anyOf, Val.isFcn, Val.isSet, tie_O, Oracle.classical, pure, Except.pure]

/-- The definition has `{x \in Nat : x < 2} = {0, 1}`. -/
theorem lt2_eq_pair (χ n) : (tie (.classical χ) {} (n + 5)).eq lt2 pair = .ok true := by
  rw [tie_eq]
  show (tie (.classical χ) {} (n + 4)).O.same (fun v => (tie (.classical χ) {} (n + 4)).mem v lt2)
    (fun v => (tie (.classical χ) {} (n + 4)).mem v pair) = _
  have d1 : decided fun v => (tie (.classical χ) {} (n + 4)).mem v lt2 := by
    intro v why; dsimp only; rw [mem_lt2]; simp
  have d2 : decided fun v => (tie (.classical χ) {} (n + 4)).mem v pair := by
    intro v why; dsimp only; rw [mem_pair]; simp
  rw [tie_O, classical_same]
  split
  case isFalse h => exact absurd ⟨d1, d2⟩ h
  simp only [pure, Except.pure, Except.ok.injEq, decide_eq_true_eq]
  intro v
  rw [mem_lt2, mem_pair]
  cases v <;> simp
  omega

/-! ## Sets with the same members -/

/-- Two sets with the same members, as membership has them at a depth. -/
def SameMembers (c : Ctx) (A B : Val) : Prop := ∀ v, c.mem v A = .ok true ↔ c.mem v B = .ok true

theorem same_true {χ a b} (h : (Oracle.classical χ).same a b = .ok true) :
    ∀ v, a v = .ok true ↔ b v = .ok true := by
  rw [classical_same] at h
  split at h
  · simpa [pure, Except.pure] using h
  · cases h

theorem isFcn_of_isSet {v : Val} (h : v.isSet) : v.isFcn = false := by
  cases v <;> simp [Val.isSet, Val.isFcn] at h ⊢
  case lazy s => cases s <;> simp_all

/-- Where the definition has two sets equal, one kept unevaluated, they
have the same members. -/
theorem sameMembers_of_eq (χ w n) {A B : Val} (hA : A.isSet) (hB : B.isSet)
    (hl : ∀ x y, A = .set x → B = .set y → False)
    (h : (tie (.classical χ) w (n + 1)).eq A B = .ok true) : SameMembers (tie (.classical χ) w n) A B := by
  rw [tie_eq] at h
  unfold Ctx.equal at h
  split at h
  all_goals try (simp [Val.isSet] at hA hB; done)
  · exact (hl _ _ rfl rfl).elim
  all_goals try (simp [Val.isSet] at hA hB; done)
  split at h
  · simp [isFcn_of_isSet hA] at *
  split at h
  case isFalse hs => simp [hA, hB] at hs
  split at h
  any_goals (intro v; exact Iff.rfl)
  all_goals first
    | (rw [tie_O] at h; exact same_true h)
    | (split at h
       · simp [pure, Except.pure] at h
       · rw [tie_O] at h; exact same_true h)

/-! ## The definition answers alike of sets with the same members -/

section
variable {χ : (Val → Prop) → Val}
open Classical

/-! What the definition's answers about a set are, where it answers. -/

theorem all_ok {m p : Val → M Bool} {b} (h : (Oracle.classical χ).all m p = .ok b) :
    b = decide (∀ v, m v = .ok true → p v = .ok true) ∧
      (b = false → ∃ v, m v = .ok true ∧ p v = .ok false) := by
  simp only [Oracle.classical] at h
  split at h
  · split at h
    · rename_i hf
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨v, hv, e⟩ := hf
      exact ⟨(decide_eq_false fun hall => by simp [hall v hv] at e).symm, fun _ => ⟨v, hv, e⟩⟩
    · split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨(decide_eq_true ‹_›).symm, fun h => by cases h⟩
      · cases h
  · cases h

theorem same_ok {a b : Val → M Bool} {r} (h : (Oracle.classical χ).same a b = .ok r) :
    r = decide (∀ v, a v = .ok true ↔ b v = .ok true) := by
  rw [classical_same] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  · cases h

theorem finite_ok {eq : Val → Val → M Bool} {m : Val → M Bool} {r} (h : (Oracle.classical χ).finite eq m = .ok r) :
    r = decide (∃ l : List Val, (∀ w ∈ l, m w = .ok true) ∧ ∀ v, m v = .ok true → ∃ w ∈ l, eq v w = .ok true) := by
  simp only [Oracle.classical] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h; exact h.symm
  · cases h

theorem card_ok {eq : Val → Val → M Bool} {m : Val → M Bool} {r} (h : (Oracle.classical χ).card eq m = .ok r) :
    ∃ h : ∃ k, Counts eq m k, r = Classical.choose h := by
  simp only [Oracle.classical] at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨‹_›, h.symm⟩
    · cases h
  · cases h

theorem choose_ok {sat : Val → M Bool} {r} (h : (Oracle.classical χ).choose sat none = .ok r) :
    (∃ v, sat v = .ok true) ∧ r = χ (fun v => sat v = .ok true) := by
  simp only [Oracle.classical] at h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; exact ⟨‹_›, h.symm⟩
    · cases h
  · cases h

theorem classical_all {m1 m2 p1 p2 : Val → M Bool} (hm : ∀ v, m1 v = .ok true ↔ m2 v = .ok true)
    (hp : ∀ v, Agree (p1 v) (p2 v)) : Agree ((Oracle.classical χ).all m1 p1) ((Oracle.classical χ).all m2 p2) := by
  intro x y h1 h2
  obtain ⟨e1, f1⟩ := all_ok h1
  obtain ⟨e2, f2⟩ := all_ok h2
  cases x <;> cases y
  · rfl
  · obtain ⟨v, hv, hp1⟩ := f1 rfl
    exact absurd (hp v _ _ hp1 (of_decide_eq_true e2.symm v ((hm v).1 hv))) (by decide)
  · obtain ⟨v, hv, hp2⟩ := f2 rfl
    exact absurd (hp v _ _ (of_decide_eq_true e1.symm v ((hm v).2 hv)) hp2) (by decide)
  · rfl

theorem classical_same_left {a1 a2 b : Val → M Bool} (h : ∀ v, a1 v = .ok true ↔ a2 v = .ok true) :
    Agree ((Oracle.classical χ).same a1 b) ((Oracle.classical χ).same a2 b) := by
  intro x y h1 h2
  rw [same_ok h1, same_ok h2]
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [h v])

theorem classical_same_right {a b1 b2 : Val → M Bool} (h : ∀ v, b1 v = .ok true ↔ b2 v = .ok true) :
    Agree ((Oracle.classical χ).same a b1) ((Oracle.classical χ).same a b2) := by
  intro x y h1 h2
  rw [same_ok h1, same_ok h2]
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [h v])

theorem classical_finite {e} {m1 m2 : Val → M Bool} (h : ∀ v, m1 v = .ok true ↔ m2 v = .ok true) :
    Agree ((Oracle.classical χ).finite e m1) ((Oracle.classical χ).finite e m2) := by
  intro x y h1 h2
  rw [finite_ok h1, finite_ok h2]
  simp only [h]

theorem choose_congr {α} {p q : α → Prop} (e : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) :
    Classical.choose hp = Classical.choose hq := by
  subst e; rfl

theorem classical_card {e} {m1 m2 : Val → M Bool} (h : ∀ v, m1 v = .ok true ↔ m2 v = .ok true) :
    Agree ((Oracle.classical χ).card e m1) ((Oracle.classical χ).card e m2) := by
  intro x y h1 h2
  obtain ⟨c1, rfl⟩ := card_ok h1
  obtain ⟨c2, rfl⟩ := card_ok h2
  exact choose_congr (by funext k; simp only [Counts, h]) c1 c2

theorem classical_choose {s1 s2 : Val → M Bool} (h : ∀ v, s1 v = .ok true ↔ s2 v = .ok true) :
    Agree ((Oracle.classical χ).choose s1 none) ((Oracle.classical χ).choose s2 none) := by
  intro x y h1 h2
  rw [(choose_ok h1).2, (choose_ok h2).2]
  simp only [h]

end

/-! ## The evaluator, on sets kept unevaluated with the same members -/

theorem agree_iff {a b : M Bool} (h : a = .ok true ↔ b = .ok true) : Agree a b := by
  intro x y ha hb; subst ha hb; cases x <;> cases y <;> simp_all

theorem and_true_iff {a b : M Bool} : (do pure ((← a) && (← b)) : M Bool) = .ok true ↔
    a = .ok true ∧ b = .ok true := by
  rcases a with _ | ⟨_ | _⟩ <;> rcases b with _ | ⟨_ | _⟩ <;> simp [bind, Except.bind, pure, Except.pure]

theorem all_lazy {c : Ctx} {s p} (h : (Val.lazy s).isSet) : c.all (.lazy s) p = c.O.all (c.mem · (.lazy s)) p := by
  cases s <;> first | rfl | simp [Val.isSet] at h

theorem equal_lazy {c : Ctx} {s} (C : Val) (h : (Val.lazy s).isSet) (hs : s.infinite = false) :
    c.equal (.lazy s) C = if C.isSet then c.O.same (c.mem · (.lazy s)) (c.mem · C)
      else c.O.apart "= between values of different kinds" := by
  unfold Ctx.equal
  rw [isFcn_of_isSet h]
  cases C
  case lazy t => cases s <;> cases t <;> simp_all [Val.isSet, Ctx.strDiffers, Ctx.kinds, Val.isFcn, Lazy.infinite]
  all_goals cases s <;> simp_all [Val.isSet, Ctx.strDiffers, Ctx.kinds, Val.isFcn, Lazy.infinite]

theorem equal_lazy_right {c : Ctx} {s} (C : Val) (h : (Val.lazy s).isSet) (hs : s.infinite = false) :
    c.equal C (.lazy s) = if C.isSet then c.O.same (c.mem · C) (c.mem · (.lazy s))
      else c.O.apart "= between values of different kinds" := by
  unfold Ctx.equal
  rw [isFcn_of_isSet h]
  cases C
  case lazy t => cases s <;> cases t <;> simp_all [Val.isSet, Val.isFcn, Ctx.strDiffers, Ctx.kinds, Lazy.infinite]
  all_goals cases s <;> simp_all [Val.isSet, Val.isFcn, Ctx.strDiffers, Ctx.kinds, Lazy.infinite]

/-- `v \in S`, whether `S` is kept unevaluated or not. -/
theorem mem_agree {c : Ctx} {A B} (hm : SameMembers c A B) (v) : Agree (c.mem v A) (c.mem v B) :=
  agree_iff (hm v)

/-- `T \subseteq S`. -/
theorem subseteq_right {χ} {c : Ctx} (hO : c.O = .classical χ) {A B} (hm : SameMembers c A B) (C) :
    Agree (c.subseteq C A) (c.subseteq C B) := by
  unfold Ctx.subseteq Ctx.all
  split
  · exact Agree.rel.strictAll (Agree.rel.forall₂_map fun v _ => mem_agree hm v)
  all_goals first
    | exact Agree.refl
    | (rw [hO]; exact classical_all (fun _ => Iff.rfl) fun v => mem_agree hm v)

/-- `S = A` and `A = S`, for a set `S` kept unevaluated. -/
theorem equal_agree_lazy {χ} {c : Ctx} (hO : c.O = .classical χ) {A B} (hA : A.isSet) (hB : B.isSet)
    (hm : SameMembers c A B) {u} (hu : (Val.lazy u).isSet) (hi : u.infinite = false) :
    Agree (c.equal (.lazy u) A) (c.equal (.lazy u) B) ∧ Agree (c.equal A (.lazy u)) (c.equal B (.lazy u)) := by
  rw [equal_lazy A hu hi, equal_lazy B hu hi, equal_lazy_right A hu hi, equal_lazy_right B hu hi, hA, hB, hO]
  exact ⟨classical_same_right hm, classical_same_left hm⟩

section
variable {χ : (Val → Prop) → Val} {c : Ctx} (hO : c.O = .classical χ) {s t : Lazy}
  (hs : (Val.lazy s).isSet) (ht : (Val.lazy t).isSet) (hm : SameMembers c (.lazy s) (.lazy t))
include hO hs ht hm

/-- `\A x \in S : P`, `\E x \in S : P` and `S \subseteq T`. -/
theorem all_agree (p) : Agree (c.all (.lazy s) p) (c.all (.lazy t) p) := by
  rw [all_lazy hs, all_lazy ht, hO]
  exact classical_all hm fun _ => Agree.refl

omit hO ht hm in
theorem binder_choose (σ ρ x body) : c.binder σ ρ .choose x (.lazy s) body =
    c.O.choose (fun v => do pure ((← c.mem v (.lazy s)) && (← c.ev σ ((x, .val v) :: ρ) body >>= asBool))) none := by
  unfold Ctx.binder; simp [hs]

/-- `CHOOSE x \in S : P` takes the same value. -/
theorem choose_agree (σ ρ x body) : Agree (c.binder σ ρ .choose x (.lazy s) body) (c.binder σ ρ .choose x (.lazy t) body) := by
  rw [binder_choose hs, binder_choose ht, hO]
  exact classical_choose fun v => by rw [and_true_iff, and_true_iff, hm v]

omit hO ht hm in
theorem isFiniteSet_lazy (hi : s.infinite = false) : c.strict1 "IsFiniteSet" (.lazy s) =
    boolean (.bool <$> c.O.finite c.eq (c.mem · (.lazy s))) := by
  show boolean (if s.infinite then _ else if (Val.lazy s).isSet then _ else _) = _
  simp [hi, hs]

omit hO ht hm in
theorem cardinality_lazy (hi : s.infinite = false) : c.strict1 "Cardinality" (.lazy s) =
    (fun k : Nat => Val.int k) <$> c.O.card c.eq (c.mem · (.lazy s)) := by
  show (if s.infinite then _ else if (Val.lazy s).isSet then _ else _) = _
  simp [hi, hs]

variable (hi : s.infinite = false) (hj : t.infinite = false)
include hi hj

theorem isFiniteSet_agree : Agree (c.strict1 "IsFiniteSet" (.lazy s)) (c.strict1 "IsFiniteSet" (.lazy t)) := by
  rw [isFiniteSet_lazy hs hi, isFiniteSet_lazy ht hj, hO]
  exact Agree.rel.boolean (Agree.rel.map _ (classical_finite hm))

theorem cardinality_agree : Agree (c.strict1 "Cardinality" (.lazy s)) (c.strict1 "Cardinality" (.lazy t)) := by
  rw [cardinality_lazy hs hi, cardinality_lazy ht hj, hO]
  exact Agree.rel.map _ (classical_card hm)

/-- `S = C`. -/
theorem equal_agree (C) : Agree (c.equal (.lazy s) C) (c.equal (.lazy t) C) := by
  rw [equal_lazy C hs hi, equal_lazy C ht hj, hO]
  split
  · exact classical_same_left hm
  · exact Agree.refl

end

/-- `=` is transitive among sets kept unevaluated, not marked infinite:
where the definition has `S = T` and `T = U`, it has `S = U`. -/
theorem eq_trans_lazy (χ w n) {s t : Lazy} (hs : (Val.lazy s).isSet) (ht : (Val.lazy t).isSet)
    (hi : s.infinite = false) (hj : t.infinite = false) {U}
    (h1 : (tie (.classical χ) w (n + 1)).eq (.lazy s) (.lazy t) = .ok true)
    (h2 : (tie (.classical χ) w (n + 1)).eq (.lazy t) U = .ok true) :
    Agree ((tie (.classical χ) w (n + 1)).eq (.lazy s) U) (pure true) := by
  have hm := sameMembers_of_eq χ w n hs ht (fun _ _ h => nomatch h) h1
  rw [tie_eq] at h2 ⊢
  intro x y hx hy
  rw [equal_agree (tie_O ..) hs ht hm hi hj U x true hx h2]
  exact Except.ok.inj hy

/-! ## Sets of atoms, enumerated or kept unevaluated

An enumerated set of atoms has its elements as members and no others,
as nothing else is equal to an atom. A set kept unevaluated with the
same members takes the same values in each, so `\A`, `\E`, `CHOOSE`,
`IsFiniteSet` and `Cardinality` answer alike of the two. -/

/-- A Boolean, number, string or model value: the only value equal to it is itself. -/
def Val.atom : Val → Bool
  | .bool _ | .int _ | .str _ | .model _ => true
  | _ => false

theorem equal_atom (c : Ctx) (hO : c.O.Apart) {u : Val} (hu : u.atom) (v) :
    c.equal v u = .ok true ↔ v = u := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;>
    simp [Ctx.equal, Val.isFcn, Val.isSet, pure, Except.pure] <;>
    first | exact fun h => nomatch hO _ _ h | exact fun h => nomatch c.kinds_false hO h | (split <;> first | simp | exact fun h => nomatch hO _ _ h | exact fun h => nomatch c.kinds_false hO h)

theorem equal_atom_ok {χ} (c : Ctx) (hO : c.O = .classical χ) {u : Val} (hu : u.atom) (v) :
    ∃ b, c.equal v u = .ok b := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;>
    simp [Ctx.equal, Ctx.kinds, Val.isFcn, Val.isSet, hO, Oracle.classical, pure, Except.pure]

/-- `=` between different atoms is `FALSE`. -/
theorem equal_atoms_ne {χ} (c : Ctx) (hO : c.O = .classical χ) {u v : Val} (hu : u.atom) (h : v ≠ u) :
    c.equal v u = .ok false := by
  obtain ⟨b, hb⟩ := equal_atom_ok c hO hu v
  cases b
  · exact hb
  · exact absurd ((equal_atom c (hO ▸ apart_classical χ) hu v).1 hb) h

theorem feq_atom_iff {u : Val} (hu : u.atom) (v) : v.feq u = true ↔ v = u := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;> simp [Val.feq]

theorem anyOf_of_mem : ∀ {l : List (M Bool)}, .ok true ∈ l → anyOf l = .ok true
  | a :: l, h => by
    rw [anyOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · have := anyOf_of_mem h
      rcases a with _ | ⟨_ | _⟩ <;> simp [anyStep, this]

/-- At any depth, an atom is never apart from itself. -/
theorem eq_atom_self (O w) (hO : O.Apart) (n) (u : Val) (hu : u.atom) : (tie O w n).eq u u ≠ .ok false := by
  cases n with
  | zero => simp [tie]
  | succ n =>
    have hO' : (tie O w n).O.Apart := by rw [tie_O]; exact hO
    rw [tie_eq, (equal_atom _ hO' hu u).2 rfl]; simp

/-- Atoms each apart from the others are distinct. -/
theorem nodup_of_apart {c : Ctx} (hc : ∀ u : Val, u.atom → c.eq u u ≠ .ok false) {l : List Val}
    (hl : ∀ u ∈ l, u.atom) (h : allOf ((pairs l).map fun (u, v) => (! ·) <$> c.eq u v) = .ok true) :
    l.Nodup := by
  have hall := allOf_true h
  refine pairwise_of_pairs fun p hp e => ?_
  have hm := hall _ (List.mem_map_of_mem (f := fun (u, v) => (! ·) <$> c.eq u v) hp)
  obtain ⟨u, v⟩ := p
  simp only at e; subst e
  simp only at hm
  have := hc u (hl u (mem_pairs hp).1)
  cases e : c.eq u u with
  | error => simp [e, Functor.map, Except.map] at hm
  | ok r =>
    cases r
    · exact this e
    · rw [e] at hm; simp [Functor.map, Except.map] at hm

/-- `S = T` for enumerated sets of atoms is `FALSE` by their sizes only
where they do not have the same atoms. -/
theorem sizes_false {c : Ctx} (hc : ∀ u : Val, u.atom → c.eq u u ≠ .ok false) {x y : List Val}
    (hx : ∀ u ∈ x, u.atom) (hy : ∀ u ∈ y, u.atom)
    (e : (if x.length == y.length || !(x.all Val.ground && y.all Val.ground) then pure true else do
      if ← allOf ((pairs x).map fun (u, v) => (! ·) <$> c.eq u v)
      then (! ·) <$> allOf ((pairs y).map fun (u, v) => (! ·) <$> c.eq u v) else pure true : M Bool) = .ok false) :
    ¬ ∀ v, v ∈ x ↔ v ∈ y := by
  intro hxy
  split at e
  · cases e
  rename_i hlen
  simp only [bind, Except.bind] at e
  split at e; · cases e
  rename_i dx hdx
  cases dx
  · cases e
  simp only [ite_true] at e
  cases ey : allOf ((pairs y).map fun (u, v) => (! ·) <$> c.eq u v) with
  | error => rw [ey] at e; cases e
  | ok dy =>
    rw [ey] at e; cases dy
    · cases e
    exact hlen (by simp only [Bool.or_eq_true, beq_iff_eq]; exact .inl ((List.perm_ext_iff_of_nodup
      (nodup_of_apart hc hx hdx) (nodup_of_apart hc hy ey)).2 hxy).length_eq)

theorem mem_atoms (O w n) (hO : O.Apart) {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    (tie O w (n + 2)).mem v (.set l) = .ok true ↔ v ∈ l := by
  rw [tie_mem]; unfold Ctx.member; rw [tie_eq]
  have hO' : (tie O w n).O.Apart := by rw [tie_O]; exact hO
  constructor
  · intro h
    obtain ⟨m, hm, e⟩ := anyOf_true h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    rw [equal_atom _ hO' (hl u hu)] at e
    exact e ▸ hu
  · intro h
    exact anyOf_of_mem (List.mem_map.2 ⟨v, h, (equal_atom _ hO' (hl v h) v).2 rfl⟩)

theorem strictAll_cons (a : M Bool) (l) : strictAll (a :: l) = (do let b ← a; let r ← strictAll l; pure (b && r)) := by
  unfold strictAll
  rcases a with _ | b <;> simp [List.mapM_cons, bind, Except.bind, pure, Except.pure]
  cases List.mapM id l <;> rfl

theorem strictAll_ok {p : Val → M Bool} : ∀ {l : List Val} {x}, strictAll (l.map p) = .ok x →
    (x = true ↔ ∀ u ∈ l, p u = .ok true)
  | [], x, h => by simp [strictAll, bind, Except.bind, pure, Except.pure] at h; simp [h]
  | a :: l, x, h => by
    rw [List.map_cons, strictAll_cons] at h
    cases hp : p a with
    | error => simp [hp, bind, Except.bind] at h
    | ok b =>
      cases hr : strictAll (l.map p) with
      | error => simp [hp, hr, bind, Except.bind] at h
      | ok r =>
        simp [hp, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        simp [strictAll_ok hr, hp]

theorem filterAuxM_ok {α} {p : α → M Bool} : ∀ {l acc r : List α}, List.filterAuxM p l acc = .ok r →
    ∀ v, v ∈ r ↔ v ∈ acc ∨ (v ∈ l ∧ p v = .ok true)
  | [], acc, r, h, v => by
    simp [List.filterAuxM, pure, Except.pure] at h; subst h; simp
  | a :: l, acc, r, h, v => by
    simp only [List.filterAuxM] at h
    cases hp : p a with
    | error => simp [hp, bind, Except.bind] at h
    | ok b =>
      simp only [hp, bind, Except.bind] at h
      rw [filterAuxM_ok h v]
      cases b <;> by_cases e : v = a <;> simp_all

theorem filterM_ok {α} {p : α → M Bool} {l r : List α} (h : l.filterM p = .ok r) (v) :
    v ∈ r ↔ v ∈ l ∧ p v = .ok true := by
  unfold List.filterM at h
  cases ha : List.filterAuxM p l [] with
  | error => simp [ha, bind, Except.bind] at h
  | ok r' =>
    simp [ha, bind, Except.bind, pure, Except.pure] at h
    subst h
    simp [filterAuxM_ok ha v]

section
variable {χ : (Val → Prop) → Val} {l : List Val}

theorem classical_all_list {m p : Val → M Bool} (hm : ∀ v, m v = .ok true ↔ v ∈ l) :
    Agree (strictAll (l.map p)) ((Oracle.classical χ).all m p) := by
  intro x y h1 h2
  rw [(all_ok h2).1]
  apply bool_of_iff
  rw [strictAll_ok h1]
  simp only [decide_eq_true_eq, hm]

open Classical in
theorem classical_finite_list {eq : Val → Val → M Bool} {m : Val → M Bool} (hm : ∀ v, m v = .ok true ↔ v ∈ l)
    (he : ∀ v ∈ l, eq v v = .ok true) : Agree (pure true) ((Oracle.classical χ).finite eq m) := by
  intro x y h1 h2
  simp only [pure, Except.pure, Except.ok.injEq] at h1
  rw [← h1, finite_ok h2]
  exact (decide_eq_true ⟨l, fun w hw => (hm w).2 hw, fun v hv => ⟨v, (hm v).1 hv, he v ((hm v).1 hv)⟩⟩).symm

/-- Lists of atoms without duplicates, with the same elements, are as long. -/
theorem classical_card_list {eq : Val → Val → M Bool} {m : Val → M Bool} (hm : ∀ v, m v = .ok true ↔ v ∈ l)
    (ha : ∀ u ∈ l, u.atom) (he : ∀ v u, u.atom → (eq v u = .ok true ↔ v = u)) (hn : l.Nodup) :
    Agree (pure l.length) ((Oracle.classical χ).card eq m) := by
  intro x y h1 h2
  obtain ⟨h, rfl⟩ := card_ok h2
  obtain ⟨l', hk, hin, hcover, hp⟩ := Classical.choose_spec h
  simp only [pure, Except.pure, Except.ok.injEq] at h1
  have sub : l' ⊆ l := fun w hw => (hm w).1 (hin w hw)
  have sup : l ⊆ l' := fun v hv => by
    obtain ⟨w, hw, e⟩ := hcover v ((hm v).2 hv)
    exact ((he v w (ha w (sub hw))).1 e) ▸ hw
  have hn' : l'.Nodup := List.Pairwise.imp_of_mem
    (fun ha' _ hab e => by subst e; rw [(he _ _ (ha _ (sub ha'))).2 rfl] at hab; cases hab) hp
  rw [← h1, ← hk]
  exact Nat.le_antisymm (hn.length_le_of_subset sup) (hn'.length_le_of_subset sub)

/-- `CHOOSE` among the atoms `l`, as enumerated and as kept unevaluated,
for a choice function `χ`. -/
theorem classical_choose_list (hχ : Chooses χ) (ha : ∀ u ∈ l, u.atom)
    {sat sat' : Val → M Bool} (hs : ∀ v, sat' v = .ok true ↔ v ∈ l) :
    Agree ((Oracle.classical χ).choose sat (some l)) ((Oracle.classical χ).choose sat' none) := by
  intro a b h1 h2
  obtain ⟨-, rfl⟩ := choose_ok h2
  cases l with
  | nil => cases h1
  | cons z rest =>
    simp only [Oracle.classical] at h1
    split at h1
    case isFalse => cases h1
    simp only [pure, Except.pure, Except.ok.injEq] at h1
    subst h1
    -- χ chooses among the same values, one of them.
    have e : (fun v => ∃ u ∈ z :: rest, v.feq u = true) = (fun v => sat' v = .ok true) := by
      funext v
      apply propext
      rw [hs]
      exact ⟨fun ⟨u, hu, h⟩ => (feq_atom_iff (ha u hu) v).1 h ▸ hu,
        fun h => ⟨v, h, (feq_atom_iff (ha v h) v).2 rfl⟩⟩
    rw [e]
    have hc := (hs _).1 (hχ (fun v => sat' v = .ok true) ⟨z, (hs z).2 (.head _)⟩)
    generalize χ (fun v => sat' v = .ok true) = c at hc ⊢
    cases hfind : (z :: rest).find? c.feq with
    | none => exact absurd ((feq_atom_iff (ha c hc) c).2 rfl) (List.find?_eq_none.1 hfind c hc)
    | some u => exact ((feq_atom_iff (ha u (List.mem_of_find?_eq_some hfind)) c).1 (List.find?_some hfind)).symm

end

theorem binder_choose_set (c : Ctx) (σ ρ x l body) : c.binder σ ρ .choose x (.set l) body =
    (do let sat ← l.filterM fun v => c.ev σ ((x, .val v) :: ρ) body >>= asBool
        c.O.choose (fun v => do pure ((← c.mem v (.set l)) && (← c.ev σ ((x, .val v) :: ρ) body >>= asBool)))
          (some sat)) := rfl

section
variable {χ : (Val → Prop) → Val} {w : World} {n : Nat} {l : List Val} {s : Lazy}
  (hl : ∀ u ∈ l, u.atom) (hs : (Val.lazy s).isSet)
  (hm : SameMembers (tie (.classical χ) w (n + 2)) (.set l) (.lazy s))
include hl hm

theorem mem_lazy_atoms (v) : (tie (.classical χ) w (n + 2)).mem v (.lazy s) = .ok true ↔ v ∈ l :=
  (hm v).symm.trans (mem_atoms _ _ _ (apart_classical χ) hl v)

include hs

/-- `\A x \in S : P`. -/
theorem all_atoms (p) : Agree ((tie (.classical χ) w (n + 2)).all (.set l) p)
    ((tie (.classical χ) w (n + 2)).all (.lazy s) p) := by
  rw [all_lazy hs, tie_O]
  exact classical_all_list (mem_lazy_atoms hl hm)

/-- `\E x \in S : P`. -/
theorem any_atoms (p) : Agree ((tie (.classical χ) w (n + 2)).any (.set l) p)
    ((tie (.classical χ) w (n + 2)).any (.lazy s) p) :=
  Agree.rel.map _ (all_atoms hl hs hm _)

/-- `IsFiniteSet(S)`, for `S` not marked infinite. -/
theorem isFiniteSet_atoms (hi : s.infinite = false) :
    Agree ((tie (.classical χ) w (n + 2)).strict1 "IsFiniteSet" (.set l))
      ((tie (.classical χ) w (n + 2)).strict1 "IsFiniteSet" (.lazy s)) := by
  rw [isFiniteSet_lazy hs hi, tie_O]
  refine Agree.rel.boolean (Agree.rel.map Val.bool (classical_finite_list (mem_lazy_atoms hl hm) fun v hv => ?_))
  rw [tie_eq]
  exact (equal_atom _ (apart_classical χ) (hl v hv) v).2 rfl

/-- `Cardinality(S)`, for `S` not marked infinite and `l` without duplicates. -/
theorem cardinality_atoms (hi : s.infinite = false) (hn : l.Nodup) :
    Agree ((tie (.classical χ) w (n + 2)).strict1 "Cardinality" (.set l))
      ((tie (.classical χ) w (n + 2)).strict1 "Cardinality" (.lazy s)) := by
  rw [cardinality_set _ (hn.imp_of_mem fun ha _ hab => by
      rw [tie_eq]; exact equal_atoms_ne _ (tie_O ..) (hl _ ha) (Ne.symm hab))
    fun u hu => by rw [tie_eq]; exact (equal_atom _ (apart_classical χ) (hl u hu) u).2 rfl]
  rw [cardinality_lazy hs hi, tie_O, tie_eq]
  exact Agree.rel.map (fun k : Nat => Val.int k)
    (classical_card_list (mem_lazy_atoms hl hm) hl (fun v _ hu => equal_atom _ (apart_classical χ) hu v) hn)

/-- `CHOOSE x \in S : P`, for a choice function `χ`. -/
theorem choose_atoms (hχ : Chooses χ) (σ ρ x body) :
    Agree ((tie (.classical χ) w (n + 2)).binder σ ρ .choose x (.set l) body)
      ((tie (.classical χ) w (n + 2)).binder σ ρ .choose x (.lazy s) body) := by
  rw [binder_choose hs, binder_choose_set, tie_O]
  intro a b h1 h2
  cases hf : List.filterM (fun v => (tie (.classical χ) w (n + 2)).ev σ ((x, .val v) :: ρ) body >>= asBool) l with
  | error => rw [hf] at h1; cases h1
  | ok sat =>
    rw [hf] at h1
    refine classical_choose_list hχ (fun u hu => hl u ((filterM_ok hf u).1 hu).1) (fun v => ?_) _ _ h1 h2
    rw [and_true_iff, mem_lazy_atoms hl hm, filterM_ok hf]
end

theorem pair_lt2 (χ n) : SameMembers (tie (.classical χ) {} (n + 4)) pair lt2 := by
  intro v
  rw [mem_pair, mem_lt2]
  cases v <;> simp
  omega

/-- `\A x \in {0, 1} : P` and `\A x \in {x \in Nat : x < 2} : P`. -/
theorem all_pair_lt2 (χ n p) :
    Agree ((tie (.classical χ) {} (n + 4)).all pair p) ((tie (.classical χ) {} (n + 4)).all lt2 p) :=
  all_atoms (by simp [Val.atom]) rfl (pair_lt2 χ n) p

/-! ## A set marked infinite

`Nat \ {"a"}` is marked infinite. Its members are the numbers, as values
of different kinds differ, and so are `{x \in Nat \ {"a"} : TRUE}`'s: the
definition has the two equal, neither `{}` nor finite, and
`\A x \in Nat \ {"a"} : FALSE` false. Read value by value, `k = "a"`
`undef` taken as outside, the first would have no members, and `=` would
not be transitive. -/

/-- `Nat \ {"a"}`, which the evaluator marks infinite. -/
def natNoA : Val := .lazy (.diff (.lazy .nat) (.set [.str "a"]))

/-- `{x \in Nat \ {"a"} : TRUE}`, which it does not. -/
def natNoA' : Val := .lazy (.filter natNoA "x" (.bool true) [] St.empty)

/-- The members of `Nat`. -/
def natMem : Val → Bool
  | .int k => decide (0 ≤ k)
  | _ => false

section
variable (χ : (Val → Prop) → Val) (w : World) (n : Nat)

theorem equal_str (c : Ctx) (hO : c.O = .classical χ) (v t) :
    c.equal v (.str t) = .ok (match v with | .str s => s == t | _ => false) := by
  cases v <;> simp [Ctx.equal, Ctx.kinds, Val.isFcn, Val.isSet, hO, Oracle.classical, pure, Except.pure]

theorem mem_natNoA (v) : (tie (.classical χ) w (n + 3)).mem v natNoA = .ok (natMem v) := by
  show (do pure ((← (tie (.classical χ) w (n + 1)).member v (.lazy .nat)) &&
    !(← anyOf [(tie (.classical χ) w n).equal v (.str "a")])) : M Bool) = _
  rw [equal_str χ _ (tie_O ..)]
  cases v <;> simp [Ctx.member, natMem, anyOf, bind, Except.bind, pure, Except.pure]
  case str t => cases t == "a" <;> rfl
  all_goals rfl

theorem mem_natNoA' (v) : (tie (.classical χ) w (n + 4)).mem v natNoA' = .ok (natMem v) := by
  show (do
    if !(← (tie (.classical χ) w (n + 3)).mem v natNoA) then return false
    (tie (.classical χ) w (n + 3)).ev St.empty [("x", .val v)] (.bool true) >>= asBool : M Bool) = _
  rw [mem_natNoA]
  cases natMem v
  · rfl
  · simp [bind, Except.bind, pure, Except.pure, tie_ev, Ctx.eval, Val.canon, Functor.map, Except.map, asBool]

theorem natMem_int {v} (h : natMem v = true) : ∃ k, v = .int k := by
  cases v <;> simp [natMem] at h ⊢

/-- `Nat \ {"a"} = {x \in Nat \ {"a"} : TRUE}`. -/
theorem natNoA_eq_twin : (tie (.classical χ) w (n + 5)).eq natNoA natNoA' = .ok true := by
  show (tie (.classical χ) w (n + 4)).O.same (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA)
    (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA') = _
  simp [tie_O, classical_same, mem_natNoA, mem_natNoA', decided, known, pure, Except.pure]

/-- `{x \in Nat \ {"a"} : TRUE} = {}` is `FALSE`, and so is `Nat \ {"a"} = {}`. -/
theorem twin_ne_empty : (tie (.classical χ) w (n + 5)).eq natNoA' (.set []) = .ok false := by
  show (tie (.classical χ) w (n + 4)).O.same (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA')
    (fun v => anyOf []) = _
  simp [tie_O, classical_same, mem_natNoA', decided, known, anyOf, pure, Except.pure]
  exact ⟨.int 0, rfl⟩

theorem natNoA_ne_empty : (tie (.classical χ) w (n + 1)).eq natNoA (.set []) = .ok false := rfl

/-- `\A x \in Nat \ {"a"} : FALSE` is `FALSE`. -/
theorem all_natNoA : (tie (.classical χ) w (n + 4)).all natNoA (fun _ => .ok false) = .ok false := by
  show (tie (.classical χ) w (n + 4)).O.all (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA) _ = _
  simp only [tie_O, mem_natNoA]
  simp [Oracle.classical, decided, known, pure, Except.pure]
  exact fun h => absurd (h (.int 0)) (by decide)

theorem exists_above : ∀ l : List Val, ∃ k : Int, 0 ≤ k ∧ ∀ j, .int j ∈ l → j < k
  | [] => ⟨0, Int.le_refl 0, by simp⟩
  | u :: l => by
    obtain ⟨k, hk, h⟩ := exists_above l
    obtain ⟨i, hi⟩ : ∃ i : Int, ∀ j, u = .int j → j = i :=
      ⟨match u with | .int i => i | _ => 0, fun j e => by subst e; rfl⟩
    refine ⟨if i < k then k else i + 1, by split <;> omega, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with e | e
    · have := hi j e.symm; split <;> omega
    · have := h j e; split <;> omega

/-- `IsFiniteSet` is `FALSE` of both. -/
theorem isFiniteSet_natNoA : (tie (.classical χ) w n).strict1 "IsFiniteSet" natNoA = .ok (.bool false) := rfl

theorem isFiniteSet_twin : (tie (.classical χ) w (n + 5)).strict1 "IsFiniteSet" natNoA' = .ok (.bool false) := by
  show boolean (Val.bool <$> (tie (.classical χ) w (n + 5)).O.finite (tie (.classical χ) w (n + 5)).eq
    (fun v => (tie (.classical χ) w (n + 5)).mem v natNoA')) = _
  have he : decidedOn (tie (.classical χ) w (n + 5)).eq (fun v => (tie (.classical χ) w (n + 5)).mem v natNoA') := by
    intro v u hv hu
    simp only [mem_natNoA', Except.ok.injEq] at hv hu
    obtain ⟨j, rfl⟩ := natMem_int hv
    obtain ⟨k, rfl⟩ := natMem_int hu
    simp [known, tie_eq, Ctx.equal, pure, Except.pure]
  rw [tie_O, classical_finite_def, ite_eq_left ⟨fun v => by simp [mem_natNoA', known], he⟩]
  simp only [Functor.map, Except.map, pure, Except.pure, boolean_pure, Except.ok.injEq, Val.bool.injEq,
    decide_eq_false_iff_not]
  rintro ⟨l, -, hcover⟩
  obtain ⟨k, hk, habove⟩ := exists_above l
  obtain ⟨u, hu, e⟩ := hcover (.int k) (by simp [mem_natNoA', natMem, hk])
  cases u <;> simp [tie_eq, Ctx.equal, Ctx.kinds, Val.isFcn, Val.isSet, tie_O, Oracle.classical, pure, Except.pure] at e
  subst e
  exact absurd (habove _ hu) (Int.lt_irrefl _)

end


/-! Every expression has a value, if one TLA⁺ leaves open, so `e = e`. -/

/-- `e = e` is `TRUE`, and `e # e` `FALSE`, where `=` and `#` are TLA⁺'s. -/
theorem op_same (c : Ctx) (σ ρ o e) (h : c.lookup ρ o = none) (ho : o = "=" ∨ o = "#") :
    c.op σ ρ o [e, e] = pure (.bool (o == "=")) := by
  unfold Ctx.op; rw [h]
  rcases ho with rfl | rfl <;> simp [Expr.same_refl]

/-- `<<>>[x]`, which has no value TLA⁺ says for any `x`. -/
def emptyAt : Expr := .op "app" [.op "<<>>" [], .name "x"]

/-- `{x \in Nat : <<>>[x] = <<>>[x]}` is `Nat`. -/
theorem mem_emptyAt (O n v) : (tie O {} (n + 3)).mem v
    (.lazy (.filter (.lazy .nat) "x" (.op "=" [emptyAt, emptyAt]) [] St.empty)) =
      (tie O {} (n + 3)).mem v (.lazy .nat) := by
  have h : (tie O {} (n + 2)).ev St.empty [("x", .val v)] (.op "=" [emptyAt, emptyAt]) = .ok (.bool true) := by
    simp only [tie_ev, Ctx.eval]
    rw [op_same _ _ _ _ _ (by simp [Ctx.lookup, tie_w]) (.inl rfl)]
    simp [Val.canon]; rfl
  show (do
    if !(← (tie O {} (n + 2)).mem v (.lazy .nat)) then return false
    (tie O {} (n + 2)).ev St.empty [("x", .val v)] (.op "=" [emptyAt, emptyAt]) >>= asBool : M Bool) = _
  rw [h]
  cases v
  case int => simp [tie_mem, Ctx.member, bind, Except.bind, pure, Except.pure, asBool]; split <;> simp <;> omega
  all_goals simp only [tie_mem, Ctx.member, tie_O]; rcases O.apart _ with _ | ⟨_ | _⟩ <;> rfl

/-! ## Sets of sets: membership no depth decides -/

/-- `{} \cup {}` nested `k` times: a set whose membership is `unknown` at
depths up to `k`. -/
def deep : Nat → Val
  | 0 => .set []
  | k + 1 => .lazy (.cup (deep k) (deep k))

theorem deep_infinite : ∀ k, ∃ s, deep (k + 1) = .lazy s ∧ s.infinite = false
  | 0 => ⟨_, rfl, rfl⟩
  | k + 1 => by
    obtain ⟨s, e, hs⟩ := deep_infinite k
    exact ⟨_, rfl, by simp [deep] at e ⊢; rw [e]; simp [Lazy.infinite, hs]⟩

theorem anyOf_unknown {a : M Bool} {why} (h : a = .error (.unknown why)) :
    ∃ why', anyOf [a, a] = .error (.unknown why') := by
  subst h; exact ⟨why, rfl⟩

theorem mem_deep (O w u) : ∀ m k, m ≤ k → ∃ why, (tie O w m).mem u (deep (k + 1)) = .error (.unknown why)
  | 0, _, _ => ⟨_, rfl⟩
  | m + 1, k + 1, h => by
    obtain ⟨why, e⟩ := mem_deep O w u m k (by omega)
    exact anyOf_unknown e

/-- A result `FALSE` or `unknown`. -/
def Stuck (r : M Bool) : Prop := r = .ok false ∨ ∃ why, r = .error (.unknown why)

theorem anyOf_stuck : ∀ {l : List (M Bool)}, (∀ m ∈ l, Stuck m) → Stuck (anyOf l)
  | [], _ => .inl rfl
  | a :: l, h => by
    rw [anyOf_cons]
    have ih := anyOf_stuck fun m hm => h m (.tail _ hm)
    rcases h a (.head _) with rfl | ⟨_, rfl⟩
    · exact ih
    · rcases ih with e | ⟨_, e⟩ <;> rw [e] <;> simp [anyStep, Stuck]

theorem anyOf_unknown_of {l : List (M Bool)} (h : ∀ m ∈ l, Stuck m) {a why} (ha : a ∈ l)
    (e : a = .error (.unknown why)) : ¬ known (anyOf l) := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [anyOf_cons]
    have hl := anyOf_stuck fun m hm => h m (.tail _ hm)
    rcases List.mem_cons.1 ha with rfl | hl'
    · subst e
      intro k
      rcases hl with e | ⟨_, e⟩ <;> rw [e] at k <;> exact k _ rfl
    · rcases h b (.head _) with rfl | ⟨_, rfl⟩
      · exact ih (fun m hm => h m (.tail _ hm)) hl'
      · intro k
        rcases hl with e | ⟨_, e⟩ <;> rw [e] at k <;> exact k _ rfl

/-- `deep (n + 1) = A`, for `A` a set: `unknown` at depth `n`. -/
theorem equal_deep (χ w n) (A : Val) : Stuck ((tie (.classical χ) w n).equal (deep (n + 1)) A) ∧
    (A.isSet → ∃ why, (tie (.classical χ) w n).equal (deep (n + 1)) A = .error (.unknown why)) := by
  obtain ⟨s, e, hi⟩ := deep_infinite n
  have hs : (Val.lazy s).isSet := by rw [← e]; rfl
  have nd : ¬ decided fun v => (tie (.classical χ) w n).mem v (.lazy s) := fun d => by
    obtain ⟨why, h⟩ := mem_deep (.classical χ) w (.int 0) n n (Nat.le_refl _)
    rw [e] at h; exact d _ _ h
  have hu : A.isSet → ∃ why, (tie (.classical χ) w n).equal (deep (n + 1)) A = .error (.unknown why) := by
    intro hA
    rw [e, equal_lazy A hs hi, hA, tie_O, classical_same]
    simp [nd]
  refine ⟨?_, hu⟩
  cases hA : A.isSet
  · rw [e, equal_lazy A hs hi, hA, tie_O]; exact .inl rfl
  · exact .inr (hu hA)

/-- Where a member is a set, membership is not decided at any depth. -/
theorem not_decided (χ w n) {x : List Val} {a} (ha : a ∈ x) (hs : a.isSet) :
    ¬ decided (fun v => (tie (.classical χ) w (n + 2)).mem v (.set x)) := fun d => by
  obtain ⟨why, e⟩ := (equal_deep χ w n a).2 hs
  exact anyOf_unknown_of (l := x.map ((tie (.classical χ) w n).equal (deep (n + 1))))
    (fun m hm => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hm; exact (equal_deep χ w n b).1)
    (List.mem_map_of_mem ha) e (d (deep (n + 1)))

/-! ## One level of nesting: sets of sets of atoms -/

/-- The values `v = A` is proved to answer alike for twins `A`: an atom, an
enumerated set of atoms, a set kept unevaluated, or an enumerated set
with a set as a member. -/
def Probe (v : Val) : Prop :=
  v.atom ∨ (∃ x, v = .set x ∧ ∀ u ∈ x, u.atom) ∨
    (∃ u, v = .lazy u ∧ (Val.lazy u).isSet ∧ u.infinite = false) ∨
    ∃ x, v = .set x ∧ ∃ a ∈ x, a.isSet

section
variable {χ : (Val → Prop) → Val} {w : World} {n : Nat} {y : List Val} {s : Lazy}
  (hy : ∀ u ∈ y, u.atom) (hs : (Val.lazy s).isSet) (hi : s.infinite = false)
  (hm : SameMembers (tie (.classical χ) w (n + 2)) (.set y) (.lazy s))
include hy hs hi hm

open Classical in
/-- `v = A` and `v = B`, for `A` a set of atoms and `B` the same set kept
unevaluated. -/
theorem equal_twin {v} (hv : Probe v) :
    Agree ((tie (.classical χ) w (n + 2)).equal v (.set y)) ((tie (.classical χ) w (n + 2)).equal v (.lazy s)) := by
  rcases hv with hv | ⟨x, rfl, hx⟩ | ⟨u, rfl, hu, hj⟩ | ⟨x, rfl, a, ha, has⟩
  · have hf := isFcn_of_isSet hs
    cases v <;> simp [Val.atom] at hv <;> simp [Ctx.equal, Ctx.kinds, Ctx.strDiffers, Val.isFcn, Val.isSet] <;>
      first | exact Agree.refl | (split <;> first | exact Agree.refl | (exfalso; cases s <;> simp_all [Val.isFcn]))
  · rw [equal_lazy_right _ hs hi, tie_O]
    simp only [Val.isSet, ite_true]
    intro b1 b2 h1 h2
    rw [same_ok h2]
    have ex v : (tie (.classical χ) w (n + 2)).mem v (.set x) = .ok true ↔ v ∈ x :=
      mem_atoms _ _ _ (apart_classical χ) hx v
    have ey v : (tie (.classical χ) w (n + 2)).mem v (.lazy s) = .ok true ↔ v ∈ y :=
      mem_lazy_atoms hy hm v
    have key : (∀ v, (tie (.classical χ) w (n + 2)).mem v (.set x) = .ok true ↔
        (tie (.classical χ) w (n + 2)).mem v (.lazy s) = .ok true) ↔ ∀ v, v ∈ x ↔ v ∈ y :=
      forall_congr' fun v => by rw [ex, ey]
    rw [decide_eq_decide.2 key]
    cases b1
    · obtain ⟨m, hm', e⟩ := allOf_false h1
      rcases List.mem_cons.1 hm' with rfl | hm'
      · exact (decide_eq_false (sizes_false (eq_atom_self _ w (apart_classical χ) _) hx hy e)).symm
      rcases List.mem_append.1 hm' with h | h <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      · have : a ∉ y := fun h' => by
          have := (mem_atoms _ w n (apart_classical χ) hy a).2 h'; rw [e] at this; cases this
        exact (decide_eq_false fun h => this ((h a).1 ha)).symm
      · have : a ∉ x := fun h' => by
          have := (mem_atoms _ w n (apart_classical χ) hx a).2 h'; rw [e] at this; cases this
        exact (decide_eq_false fun h => this ((h a).2 ha)).symm
    · have h := allOf_true h1
      refine (decide_eq_true fun a => ⟨fun ha => ?_, fun ha => ?_⟩).symm
      · exact (mem_atoms _ _ _ (apart_classical χ) hy a).1 (h _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem ha))))
      · exact (mem_atoms _ _ _ (apart_classical χ) hx a).1 (h _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem ha))))
  · exact (equal_agree_lazy (tie_O ..) rfl hs hm hu hj).1
  · -- The definition does not answer `v = B`.
    rw [equal_lazy_right _ hs hi, tie_O]
    simp only [Val.isSet, ite_true]
    rw [classical_same, ite_eq_right fun h => not_decided χ w n ha has h.1]
    exact Agree.err_right

end

/-- `v \in {A1, ..., Ak}` and `v \in {B1, ..., Bk}`, each `Ai` a set of
atoms and `Bi` the same set kept unevaluated. -/
theorem mem_twins {χ w n} (ps : List (List Val × Lazy))
    (h : ∀ p ∈ ps, (∀ u ∈ p.1, u.atom) ∧ (Val.lazy p.2).isSet ∧ p.2.infinite = false ∧
      SameMembers (tie (.classical χ) w (n + 2)) (.set p.1) (.lazy p.2)) {v} (hv : Probe v) :
    Agree ((tie (.classical χ) w (n + 4)).mem v (.set (ps.map (.set ·.1))))
      ((tie (.classical χ) w (n + 4)).mem v (.set (ps.map (.lazy ·.2)))) := by
  show Agree (anyOf ((ps.map (.set ·.1)).map ((tie (.classical χ) w (n + 2)).equal v)))
    (anyOf ((ps.map (.lazy ·.2)).map ((tie (.classical χ) w (n + 2)).equal v)))
  apply Agree.rel.anyOf
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨hy, hs, hi, hm⟩ := h p (.head _)
    exact .cons (equal_twin hy hs hi hm hv) (ih fun q hq => h q (.tail _ hq))

/-! ## Quantifiers and `CHOOSE` over a family of twins -/

section
variable {α : Type} (A B : α → Val)

/-- `\A x \in {A1, ..., Ak} : P` and `\A x \in {B1, ..., Bk} : P`, where
`P` answers alike on `Ai` and `Bi`. -/
theorem all_twins (c : Ctx) {ps : List α} {p : Val → M Bool}
    (hp : ∀ q ∈ ps, Agree (p (A q)) (p (B q))) :
    Agree (c.all (.set (ps.map A)) p) (c.all (.set (ps.map B)) p) := by
  apply Agree.rel.strictAll
  simp only [List.map_map]
  exact Agree.rel.forall₂_map fun q hq => hp q hq

theorem any_twins (c : Ctx) {ps : List α} {p : Val → M Bool}
    (hp : ∀ q ∈ ps, Agree (p (A q)) (p (B q))) :
    Agree (c.any (.set (ps.map A)) p) (c.any (.set (ps.map B)) p) :=
  Agree.rel.map _ (all_twins A B c fun q hq => Agree.rel.map _ (hp q hq))

theorem filterAuxM_twins {f g : Val → M Bool} :
    ∀ {ps : List α} {qs : List α} {l1 l2 : List Val}, (∀ q ∈ ps, Agree (f (A q)) (g (B q))) →
      List.filterAuxM f (ps.map A) (qs.map A) = .ok l1 → List.filterAuxM g (ps.map B) (qs.map B) = .ok l2 →
      ∃ rs : List α, l1 = rs.map A ∧ l2 = rs.map B
  | [], qs, _, _, _, h1, h2 => by
    simp [List.filterAuxM, pure, Except.pure] at h1 h2; exact ⟨qs, h1.symm, h2.symm⟩
  | q :: ps, qs, _, _, hp, h1, h2 => by
    simp only [List.map_cons, List.filterAuxM] at h1 h2
    cases e1 : f (A q) with
    | error => simp [e1, bind, Except.bind] at h1
    | ok b1 =>
    cases e2 : g (B q) with
    | error => simp [e2, bind, Except.bind] at h2
    | ok b2 =>
    simp only [e1, e2, bind, Except.bind] at h1 h2
    cases hp q (.head _) b1 b2 e1 e2
    have hp' := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    cases b1
    · exact filterAuxM_twins hp' h1 h2
    · exact filterAuxM_twins (qs := q :: qs) hp' h1 h2

theorem filterM_twins {f g : Val → M Bool} {ps : List α} {l1 l2 : List Val}
    (hp : ∀ q ∈ ps, Agree (f (A q)) (g (B q))) (h1 : (ps.map A).filterM f = .ok l1)
    (h2 : (ps.map B).filterM g = .ok l2) : ∃ rs : List α, l1 = rs.map A ∧ l2 = rs.map B := by
  simp only [List.filterM, bind, Except.bind] at h1 h2
  cases e1 : List.filterAuxM f (ps.map A) [] <;> cases e2 : List.filterAuxM g (ps.map B) [] <;>
    simp only [e1, e2] at h1 h2
  · cases h1
  · cases h1
  · cases h2
  · obtain ⟨rs, rfl, rfl⟩ := filterAuxM_twins A B (qs := []) hp e1 e2
    simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
    exact ⟨rs.reverse, by simp [← h1], by simp [← h2]⟩

/-- `CHOOSE x \in {A1, ..., Ak} : P` is `Ai` where `CHOOSE x \in {B1, ...,
Bk} : P` is `Bi`, for `Bi` kept unevaluated and `P` answering alike on
`Ai` and `Bi`: one satisfies `P`, else the second has no value. -/
theorem choose_twins {χ} (c : Ctx) (hO : c.O = .classical χ) (hB : ∀ q, (B q).ground = false)
    {ps : List α} {σ ρ x body} (hp : ∀ q ∈ ps, Agree (c.ev σ ((x, .val (A q)) :: ρ) body >>= asBool)
      (c.ev σ ((x, .val (B q)) :: ρ) body >>= asBool)) {a b}
    (h1 : c.binder σ ρ .choose x (.set (ps.map A)) body = .ok a)
    (h2 : c.binder σ ρ .choose x (.set (ps.map B)) body = .ok b) : ∃ q, a = A q ∧ b = B q := by
  rw [binder_choose_set] at h1 h2
  cases e1 : (ps.map A).filterM (fun v => c.ev σ ((x, .val v) :: ρ) body >>= asBool) with
  | error => rw [e1] at h1; cases h1
  | ok l1 =>
  cases e2 : (ps.map B).filterM (fun v => c.ev σ ((x, .val v) :: ρ) body >>= asBool) with
  | error => rw [e2] at h2; cases h2
  | ok l2 =>
  rw [e1] at h1; rw [e2] at h2
  simp only [bind, Except.bind] at h1 h2
  obtain ⟨rs, rfl, rfl⟩ := filterM_twins A B hp e1 e2
  rw [hO] at h1 h2
  match rs with
  | [] => simp [Oracle.classical] at h1
  | [q] =>
    simp only [Oracle.classical, List.map, List.isEmpty, Bool.true_or, ite_true, pure, Except.pure,
      Except.ok.injEq] at h1 h2
    refine ⟨q, ?_, ?_⟩
    · rw [← h1]; simp only [List.find?]; split <;> rfl
    · rw [← h2]; simp only [List.find?]; split <;> rfl
  | q :: r :: _ => simp [Oracle.classical, hB] at h2

end

/-! ## Functions from atoms, enumerated or kept unevaluated -/

theorem strictAll_ok' : ∀ {l : List (M Bool)} {x}, strictAll l = .ok x →
    (∀ m ∈ l, ∃ b, m = .ok b) ∧ (x = true ↔ ∀ m ∈ l, m = .ok true)
  | [], x, h => by simp [strictAll, bind, Except.bind, pure, Except.pure] at h; simp [h]
  | a :: l, x, h => by
    rw [strictAll_cons] at h
    cases ha : a with
    | error => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases hr : strictAll l with
      | error => simp [ha, hr, bind, Except.bind] at h
      | ok r =>
        simp [ha, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        obtain ⟨hok, hiff⟩ := strictAll_ok' hr
        refine ⟨fun m hm => ?_, ?_⟩
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact ⟨b, rfl⟩
          · exact hok m hm
        · simp [hiff]

theorem Pointwise.left {R} : ∀ {l1 l2 : List (M Bool)}, Pointwise R l1 l2 → ∀ m ∈ l1, ∃ m' ∈ l2, R m m'
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab t, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .head _, hab⟩
    · obtain ⟨m', hm', r⟩ := Pointwise.left t m h; exact ⟨m', .tail _ hm', r⟩

theorem Pointwise.right {R} : ∀ {l1 l2 : List (M Bool)}, Pointwise R l1 l2 → ∀ m ∈ l2, ∃ m' ∈ l1, R m' m
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab t, m, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, .head _, hab⟩
    · obtain ⟨m', hm', r⟩ := Pointwise.right t m h; exact ⟨m', .tail _ hm', r⟩

/-- `allOf` and `strictAll` agree where their operands do. -/
theorem allOf_strictAll {l1 l2 : List (M Bool)} (h : Pointwise Agree l1 l2) :
    Agree (allOf l1) (strictAll l2) := by
  intro b1 b2 h1 h2
  obtain ⟨hok, hiff⟩ := strictAll_ok' h2
  cases b1
  · obtain ⟨m, hm, e⟩ := allOf_false h1
    obtain ⟨m', hm', r⟩ := h.left m hm
    obtain ⟨b, rfl⟩ := hok m' hm'
    cases r false b e rfl
    cases b2
    · rfl
    · cases (hiff.1 rfl) _ hm'
  · have := allOf_true h1
    refine (hiff.2 fun m' hm' => ?_).symm
    obtain ⟨m, hm, r⟩ := h.right m' hm'
    obtain ⟨b, rfl⟩ := hok m' hm'
    cases r true b (this m hm) rfl
    rfl

theorem lookupIn_ok (c : Ctx) {a v} : ∀ {g : List (Val × Val)}, c.lookupIn a g = .ok v →
    ∃ p ∈ g, c.eq a p.1 = .ok true ∧ v = p.2
  | [], h => by cases h
  | (k, u) :: g, h => by
    unfold Ctx.lookupIn at h
    cases e : c.eq a k with
    | error => simp [e, bind, Except.bind] at h
    | ok b =>
      cases b
      · obtain ⟨p, hp, r⟩ := lookupIn_ok c (by simpa [e, bind, Except.bind] using h)
        exact ⟨p, .tail _ hp, r⟩
      · simp [e, bind, Except.bind, pure, Except.pure] at h
        exact ⟨(k, u), .head _, e, h.symm⟩

theorem equal_atoms {χ} (c : Ctx) (hO : c.O = .classical χ) {u v : Val} (hu : u.atom) (hv : v.atom) :
    c.equal v u = .ok true ∨ c.equal v u = .ok false := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;> simp [Val.atom] at hv <;>
    simp [Ctx.equal, Ctx.kinds, Val.isFcn, Val.isSet, hO, Oracle.classical, pure, Except.pure] <;> exact Classical.em _

/-- `DOMAIN f` is the keys enumerated, `DOMAIN F` the domain `F` keeps. -/
theorem domain_twin (c : Ctx) (g D y e ρ σ) : c.strict1 "DOMAIN" (.fcn g) = .ok (.set (g.map Prod.fst)) ∧
    c.strict1 "DOMAIN" (.lazy (.fcn D y e ρ σ)) = .ok D := ⟨rfl, rfl⟩

section
variable {χ : (Val → Prop) → Val} {w : World} {n : Nat}

/-- An enumerated function with distinct atoms as keys maps each key to its value. -/
theorem lookupIn_mem : ∀ {h : List (Val × Val)}, (∀ p ∈ h, p.1.atom) → (h.map Prod.fst).Nodup →
    ∀ p ∈ h, (tie (.classical χ) w (n + 1)).lookupIn p.1 h = .ok p.2
  | [], _, _, _, hp => by cases hp
  | (k, u) :: h, ha, hn, p, hp => by
    unfold Ctx.lookupIn
    have hO : (tie (.classical χ) w n).O.Apart := by rw [tie_O]; exact apart_classical χ
    have hpk : p.1.atom := ha p hp
    have hk : k.atom := ha _ (.head _)
    rcases equal_atoms (tie (.classical χ) w n) (tie_O ..) hk hpk with e | e
    · have : p.1 = k := (equal_atom _ hO hk _).1 e
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hp with rfl | hp'
      · simp [tie_eq, e, bind, Except.bind, pure, Except.pure]
      · exact absurd (by rw [← this]; exact List.mem_map_of_mem (f := Prod.fst) (a := p) hp') hn.1
    · rcases List.mem_cons.1 hp with rfl | hp'
      · rw [(equal_atom _ hO hk _).2 rfl] at e; cases e
      · simp only [tie_eq, e, bind, Except.bind]
        rw [List.map_cons, List.nodup_cons] at hn
        exact lookupIn_mem (fun q hq => ha q (.tail _ hq)) hn.2 p hp'

variable {g : List (Val × Val)} {F : Val} (hk : ∀ p ∈ g, p.1.atom)
  (happ : ∀ p ∈ g, (tie (.classical χ) w (n + 2)).apply F p.1 = .ok p.2)
include hk happ

/-- `f[a]`, for `f` enumerated with atoms as keys and `F` mapping each
key as `f` does. -/
theorem apply_twin (a) :
    Agree ((tie (.classical χ) w (n + 2)).apply (.fcn g) a) ((tie (.classical χ) w (n + 2)).apply F a) := by
  intro x y h1 h2
  obtain ⟨p, hp, he, rfl⟩ := lookupIn_ok _ (show (tie (.classical χ) w (n + 2)).lookupIn a g = .ok x from h1)
  have hO : (tie (.classical χ) w (n + 1)).O.Apart := by rw [tie_O]; exact apart_classical χ
  have := (equal_atom _ hO (hk p hp) a).1 he
  subst this
  rw [happ p hp] at h2
  cases h2; rfl


/-- `v = f` and `v = F`, for `v` an enumerated function with distinct atoms
as keys, `f` enumerated with atoms as keys, and `F` kept unevaluated with
the same domain, mapping each key as `f` does. -/
theorem equal_fcn_twin {h : List (Val × Val)} {D : Lazy} {y e ρ σ}
    (hD : (Val.lazy D).isSet) (hi : D.infinite = false)
    (hm : SameMembers (tie (.classical χ) w (n + 2)) (.set (g.map Prod.fst)) (.lazy D))
    (hF : F = .lazy (.fcn (.lazy D) y e ρ σ))
    (hh : ∀ p ∈ h, p.1.atom) (hn : (h.map Prod.fst).Nodup) :
    Agree ((tie (.classical χ) w (n + 3)).equal (.fcn h) (.fcn g))
      ((tie (.classical χ) w (n + 3)).equal (.fcn h) F) := by
  subst hF
  show Agree (do
      if !(← (tie (.classical χ) w (n + 2)).equal (.set (h.map Prod.fst)) (.set (g.map Prod.fst))) then
        return false
      allOf (h.map fun (k, v) => do
        (tie (.classical χ) w (n + 2)).equal v (← part ((tie (.classical χ) w (n + 2)).apply (.fcn g) k))))
    (do
      if !(← (tie (.classical χ) w (n + 2)).equal (.set (h.map Prod.fst)) (.lazy D)) then return false
      strictAll ((h.map Prod.fst).map fun k => do
        (tie (.classical χ) w (n + 2)).equal (← part ((tie (.classical χ) w (n + 2)).apply (.fcn h) k))
          (← part ((tie (.classical χ) w (n + 2)).apply (.lazy (.fcn (.lazy D) y e ρ σ)) k))))
  refine Agree.bind (equal_twin (fun u hu => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact hk p hp) hD hi hm
    (.inr (.inl ⟨_, rfl, fun u hu => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact hh p hp⟩))) fun b => ?_
  cases b
  · exact Agree.refl
  · apply allOf_strictAll
    rw [List.map_map]
    apply Agree.rel.forall₂_map
    rintro ⟨k, v⟩ hp
    show Agree (_ >>= _) (_ >>= _)
    rw [show (tie (.classical χ) w (n + 2)).apply (.fcn h) k = .ok v from lookupIn_mem hh hn _ hp]
    show Agree (_ >>= _) (part ((tie (.classical χ) w (n + 2)).apply (.lazy (.fcn (.lazy D) y e ρ σ)) k) >>=
      fun b => (tie (.classical χ) w (n + 2)).equal v b)
    exact Agree.bind (Agree.soft _ (apply_twin hk happ k)) fun _ => Agree.refl

end

end Ref
