import Ref.Sound

namespace Ref

section
variable (O : Oracle) (w : World) (n : Nat)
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

end Ref
