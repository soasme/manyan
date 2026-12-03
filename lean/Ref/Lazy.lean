import Ref.Sound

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
`cardinality_agree`).
-/
namespace Ref

section
variable (O : Oracle) (w : World) (n : Nat)
-- One level of `tie`.
theorem tie_ev : (tie O w (n + 1)).ev = fun σ ρ e => Val.canon <$> (tie O w n).eval σ ρ e := rfl
theorem tie_mem : (tie O w (n + 1)).mem = (tie O w n).member := rfl
theorem tie_eq : (tie O w (n + 1)).eq = (tie O w n).equal := rfl
theorem tie_w : (tie O w n).w = w := by cases n <;> rfl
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
  simp [Val.canon, Ctx.force, h3, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

open Classical in
theorem classical_same (χ a b) : (Oracle.classical χ).same a b =
    if decided a ∧ decided b then pure (decide (∀ v, a v = .ok true ↔ b v = .ok true))
    else undef "the equality of a set TLA⁺ leaves unspecified" := rfl

/-- `{x \in Nat : x < 2}`. -/
def lt2 : Val := .lazy (.filter (.lazy .nat) "x" (.op "<" [.name "x", .int 2]) [] St.empty)

/-- `{0, 1}`. -/
def pair : Val := .set [.int 0, .int 1]

theorem mem_lt2 (O n v) : (tie O {} (n + 4)).mem v lt2 =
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
  all_goals simp [Ctx.member, pure, Except.pure, bind, Except.bind]

theorem mem_pair (O w n v) : (tie O w (n + 2)).mem v pair =
    match v with | .int j => .ok (j == 0 || j == 1) | _ => undef "= between values of different kinds" := by
  rw [tie_mem]
  unfold pair Ctx.member
  simp only [tie_eq, List.map_cons, List.map_nil]
  cases v
  case int j => simp only [Ctx.equal, pure, Except.pure]; cases j == 0 <;> cases j == 1 <;> rfl
  case lazy s => cases s <;> simp [Ctx.equal, anyOf, Val.isFcn, Val.isSet, pure, Except.pure]
  all_goals simp [Ctx.equal, anyOf, Val.isFcn, Val.isSet, pure, Except.pure]

/-- The definition has `{x \in Nat : x < 2} = {0, 1}`. -/
theorem lt2_eq_pair (χ n) : (tie (.classical χ) {} (n + 5)).eq lt2 pair = .ok true := by
  rw [tie_eq]
  show (tie (.classical χ) {} (n + 4)).O.same (fun v => (tie (.classical χ) {} (n + 4)).mem v lt2)
    (fun v => (tie (.classical χ) {} (n + 4)).mem v pair) = _
  have d1 : decided fun v => (tie (.classical χ) {} (n + 4)).mem v lt2 := by
    intro v why; dsimp only; rw [mem_lt2]; simp
  have d2 : decided fun v => (tie (.classical χ) {} (n + 4)).mem v pair := by
    intro v why; dsimp only; rw [mem_pair]; cases v <;> simp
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

theorem classical_all {m1 m2 p1 p2 : Val → M Bool} (hm : ∀ v, m1 v = .ok true ↔ m2 v = .ok true)
    (hp : ∀ v, Agree (p1 v) (p2 v)) : Agree ((Oracle.classical χ).all m1 p1) ((Oracle.classical χ).all m2 p2) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
  rename_i c1 c2
  apply decide_eq_decide.2
  have e : ∀ v, m1 v = .ok true → p1 v = p2 v := fun v hv => by
    rcases c1.2 v hv with h | h <;> rcases c2.2 v ((hm v).1 hv) with h' | h' <;>
      first | (rw [h, h']; done) | exact absurd (hp v _ _ h h') (by decide)
  exact ⟨fun h v hv => (e v ((hm v).2 hv)) ▸ h v ((hm v).2 hv),
         fun h v hv => (e v hv).symm ▸ h v ((hm v).1 hv)⟩

theorem classical_same_left {a1 a2 b : Val → M Bool} (h : ∀ v, a1 v = .ok true ↔ a2 v = .ok true) :
    Agree ((Oracle.classical χ).same a1 b) ((Oracle.classical χ).same a2 b) := by
  intro x y h1 h2
  rw [classical_same] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [h v])

theorem classical_same_right {a b1 b2 : Val → M Bool} (h : ∀ v, b1 v = .ok true ↔ b2 v = .ok true) :
    Agree ((Oracle.classical χ).same a b1) ((Oracle.classical χ).same a b2) := by
  intro x y h1 h2
  rw [classical_same] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [h v])

theorem classical_finite {e} {m1 m2 : Val → M Bool} (h : ∀ v, m1 v = .ok true ↔ m2 v = .ok true) :
    Agree ((Oracle.classical χ).finite e m1) ((Oracle.classical χ).finite e m2) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
  exact decide_eq_decide.2 (exists_congr fun l => forall_congr' fun v => by rw [h v])

theorem choose_congr {α} {p q : α → Prop} (e : p = q) (hp : ∃ a, p a) (hq : ∃ a, q a) :
    Classical.choose hp = Classical.choose hq := by
  subst e; rfl

theorem classical_card {e} {m1 m2 : Val → M Bool} (h : ∀ v, m1 v = .ok true ↔ m2 v = .ok true) :
    Agree ((Oracle.classical χ).card e m1) ((Oracle.classical χ).card e m2) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
  rename_i c1 c2
  exact choose_congr (by funext k; simp only [h]) c1.2 c2.2

theorem classical_choose {s1 s2 : Val → M Bool} (h : ∀ v, s1 v = .ok true ↔ s2 v = .ok true) :
    Agree ((Oracle.classical χ).choose s1 none) ((Oracle.classical χ).choose s2 none) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h1 h2
  split at h1 <;> split at h2 <;> try (simp at h1 h2; done)
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  subst h1 h2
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
      else undef "= between values of different kinds" := by
  unfold Ctx.equal
  rw [isFcn_of_isSet h]
  cases C
  case lazy t => cases s <;> cases t <;> simp_all [Val.isSet, Lazy.infinite]
  all_goals cases s <;> simp_all [Val.isSet, Lazy.infinite]

theorem equal_lazy_right {c : Ctx} {s} (C : Val) (h : (Val.lazy s).isSet) (hs : s.infinite = false) :
    c.equal C (.lazy s) = if C.isSet then c.O.same (c.mem · C) (c.mem · (.lazy s))
      else undef "= between values of different kinds" := by
  unfold Ctx.equal
  rw [isFcn_of_isSet h]
  cases C
  case lazy t => cases s <;> cases t <;> simp_all [Val.isSet, Val.isFcn, Lazy.infinite]
  all_goals cases s <;> simp_all [Val.isSet, Val.isFcn, Lazy.infinite]

/-- `v \in S`, whether `S` is kept unevaluated or not. -/
theorem mem_agree {c : Ctx} {A B} (hm : SameMembers c A B) (v) : Agree (c.mem v A) (c.mem v B) :=
  agree_iff (hm v)

/-- `T \subseteq S`. -/
theorem subseteq_right {χ} {c : Ctx} (hO : c.O = .classical χ) {A B} (hm : SameMembers c A B) (C) :
    Agree (c.subseteq C A) (c.subseteq C B) := by
  unfold Ctx.subseteq Ctx.all
  split
  · exact Agree.strictAll (Agree.forall₂_map fun v _ => mem_agree hm v)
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
    .bool <$> c.O.finite c.eq (c.mem · (.lazy s)) := by
  show (if s.infinite then _ else if (Val.lazy s).isSet then _ else _) = _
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
  exact Agree.map _ (classical_finite hm)

theorem cardinality_agree : Agree (c.strict1 "Cardinality" (.lazy s)) (c.strict1 "Cardinality" (.lazy t)) := by
  rw [cardinality_lazy hs hi, cardinality_lazy ht hj, hO]
  exact Agree.map _ (classical_card hm)

/-- `S = C`. -/
theorem equal_agree (C) : Agree (c.equal (.lazy s) C) (c.equal (.lazy t) C) := by
  rw [equal_lazy C hs hi, equal_lazy C ht hj, hO]
  split
  · exact classical_same_left hm
  · exact Agree.refl

end

end Ref
