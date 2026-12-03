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

Not of a set marked infinite: the definition has `Nat \ {"a"}` with no
members, equal to `{x \in Nat \ {"a"} : TRUE}`, which is equal to `{}`,
while `Nat \ {"a"}` is not (`eq_not_transitive`); `IsFiniteSet` answers
otherwise of the two (`isFiniteSet_natNoA`, `isFiniteSet_twin`), and
`\A x \in Nat \ {"a"} : FALSE` holds (`all_natNoA`). Reading a value
whose membership TLA⁺ leaves open as outside is one answer TLA⁺ allows
for each value, but not for all of them at once.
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

/-! ## Sets of atoms, enumerated or kept unevaluated

An enumerated set of atoms has its elements as members and no others,
as nothing else is equal to an atom. A set kept unevaluated with the
same members takes the same values in each, so `\A`, `\E`, `CHOOSE`,
`IsFiniteSet` and `Cardinality` answer alike of the two. -/

/-- A Boolean, number, string or model value: the only value equal to it is itself. -/
def Val.atom : Val → Bool
  | .bool _ | .int _ | .str _ | .model _ => true
  | _ => false

theorem equal_atom (c : Ctx) {u : Val} (hu : u.atom) (v) : c.equal v u = .ok true ↔ v = u := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;>
    simp [Ctx.equal, Val.isFcn, Val.isSet, pure, Except.pure]

theorem feq_atom_iff {u : Val} (hu : u.atom) (v) : v.feq u = true ↔ v = u := by
  cases u <;> simp [Val.atom] at hu <;> cases v <;> simp [Val.feq]

theorem anyOf_of_mem : ∀ {l : List (M Bool)}, .ok true ∈ l → anyOf l = .ok true
  | a :: l, h => by
    rw [Agree.anyOf_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · have := anyOf_of_mem h
      rcases a with _ | ⟨_ | _⟩ <;> simp [Agree.anyStep, this]

theorem mem_atoms (O w n) {l : List Val} (hl : ∀ u ∈ l, u.atom) (v) :
    (tie O w (n + 2)).mem v (.set l) = .ok true ↔ v ∈ l := by
  rw [tie_mem]; unfold Ctx.member; rw [tie_eq]
  constructor
  · intro h
    obtain ⟨m, hm, e⟩ := anyOf_true h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    rw [equal_atom _ (hl u hu)] at e
    exact e ▸ hu
  · intro h
    exact anyOf_of_mem (List.mem_map.2 ⟨v, h, (equal_atom _ (hl v h) v).2 rfl⟩)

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

theorem filterAuxM_ok {p : Val → M Bool} : ∀ {l acc r : List Val}, List.filterAuxM p l acc = .ok r →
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

theorem filterM_ok {p : Val → M Bool} {l r : List Val} (h : l.filterM p = .ok r) (v) :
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
  simp only [Oracle.classical] at h2
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h2
    subst h2
    apply bool_of_iff
    rw [strictAll_ok h1]
    simp only [decide_eq_true_eq, hm]
  · cases h2

open Classical in
theorem classical_finite_list {eq : Val → Val → M Bool} {m : Val → M Bool} (hm : ∀ v, m v = .ok true ↔ v ∈ l)
    (he : ∀ v ∈ l, eq v v = .ok true) : Agree (pure true) ((Oracle.classical χ).finite eq m) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h2
  split at h2
  · simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
    subst h1 h2
    exact (decide_eq_true ⟨l, fun v hv => ⟨v, (hm v).1 hv, he v ((hm v).1 hv)⟩⟩).symm
  · cases h2

/-- Lists of atoms without duplicates, with the same elements, are as long. -/
theorem classical_card_list {eq : Val → Val → M Bool} {m : Val → M Bool} (hm : ∀ v, m v = .ok true ↔ v ∈ l)
    (ha : ∀ u ∈ l, u.atom) (he : ∀ v u, u.atom → (eq v u = .ok true ↔ v = u)) (hn : l.Nodup) :
    Agree (pure l.length) ((Oracle.classical χ).card eq m) := by
  intro x y h1 h2
  simp only [Oracle.classical] at h2
  split at h2
  case isFalse => cases h2
  rename_i h
  simp only [pure, Except.pure, Except.ok.injEq] at h1 h2
  obtain ⟨l', hk, hin, hcover, hp⟩ := Classical.choose_spec h.2
  have sub : l' ⊆ l := fun w hw => (hm w).1 (hin w hw)
  have sup : l ⊆ l' := fun v hv => by
    obtain ⟨w, hw, e⟩ := hcover v ((hm v).2 hv)
    exact ((he v w (ha w (sub hw))).1 e) ▸ hw
  have hn' : l'.Nodup := List.Pairwise.imp_of_mem
    (fun ha' _ hab e => by subst e; rw [(he _ _ (ha _ (sub ha'))).2 rfl] at hab; cases hab) hp
  rw [← h1, ← h2, ← hk]
  exact Nat.le_antisymm (hn.length_le_of_subset sup) (hn'.length_le_of_subset sub)

/-- `CHOOSE` among the atoms `l`, as enumerated and as kept unevaluated,
for a choice function `χ`. -/
theorem classical_choose_list (hχ : ∀ P : Val → Prop, (∃ v, P v) → P (χ P)) (ha : ∀ u ∈ l, u.atom)
    {sat sat' : Val → M Bool} (hs : ∀ v, sat' v = .ok true ↔ v ∈ l) :
    Agree ((Oracle.classical χ).choose sat (some l)) ((Oracle.classical χ).choose sat' none) := by
  intro a b h1 h2
  simp only [Oracle.classical] at h2
  split at h2
  case isFalse => cases h2
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  subst h2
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
  (hm v).symm.trans (mem_atoms _ _ _ hl v)

include hs

/-- `\A x \in S : P`. -/
theorem all_atoms (p) : Agree ((tie (.classical χ) w (n + 2)).all (.set l) p)
    ((tie (.classical χ) w (n + 2)).all (.lazy s) p) := by
  rw [all_lazy hs, tie_O]
  exact classical_all_list (mem_lazy_atoms hl hm)

/-- `\E x \in S : P`. -/
theorem any_atoms (p) : Agree ((tie (.classical χ) w (n + 2)).any (.set l) p)
    ((tie (.classical χ) w (n + 2)).any (.lazy s) p) :=
  Agree.map _ (all_atoms hl hs hm _)

/-- `IsFiniteSet(S)`, for `S` not marked infinite. -/
theorem isFiniteSet_atoms (hi : s.infinite = false) :
    Agree ((tie (.classical χ) w (n + 2)).strict1 "IsFiniteSet" (.set l))
      ((tie (.classical χ) w (n + 2)).strict1 "IsFiniteSet" (.lazy s)) := by
  rw [isFiniteSet_lazy hs hi, tie_O]
  refine Agree.map Val.bool (classical_finite_list (mem_lazy_atoms hl hm) fun v hv => ?_)
  rw [tie_eq]
  exact (equal_atom _ (hl v hv) v).2 rfl

/-- `Cardinality(S)`, for `S` not marked infinite and `l` without duplicates. -/
theorem cardinality_atoms (hi : s.infinite = false) (hn : l.Nodup) :
    Agree ((tie (.classical χ) w (n + 2)).strict1 "Cardinality" (.set l))
      ((tie (.classical χ) w (n + 2)).strict1 "Cardinality" (.lazy s)) := by
  rw [cardinality_lazy hs hi, tie_O, tie_eq]
  exact Agree.map (fun k : Nat => Val.int k)
    (classical_card_list (mem_lazy_atoms hl hm) hl (fun v _ hu => equal_atom _ hu v) hn)

/-- `CHOOSE x \in S : P`, for a choice function `χ`. -/
theorem choose_atoms (hχ : ∀ P : Val → Prop, (∃ v, P v) → P (χ P)) (σ ρ x body) :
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

`Nat \ {"a"}` is marked infinite, so it is not `{}`. But `k = "a"` is
`undef` for a number `k`, so the definition reads each `k` as outside
it, and it has no members: its twin `{x \in Nat \ {"a"} : TRUE}` is
equal both to it and to `{}`. TLA⁺ has at most one number equal to
`"a"`, so the set is infinite, yet `\A x \in Nat \ {"a"} : FALSE` holds. -/

/-- `Nat \ {"a"}`, which the evaluator marks infinite. -/
def natNoA : Val := .lazy (.diff (.lazy .nat) (.set [.str "a"]))

/-- `{x \in Nat \ {"a"} : TRUE}`, which it does not. -/
def natNoA' : Val := .lazy (.filter natNoA "x" (.bool true) [] St.empty)

/-- Read as outside a set: `FALSE`, or `undef`. -/
def Outside (r : M Bool) : Prop := r = .ok false ∨ ∃ why, r = .error (.undef why)

theorem equal_str (c : Ctx) (v t) : c.equal v (.str t) =
    match v with | .str s => .ok (s == t) | _ => undef "= between values of different kinds" := by
  cases v <;> simp [Ctx.equal, Val.isFcn, Val.isSet, pure, Except.pure]

/-- Every natural number `k` is outside `Nat \ {"a"}`, since `k = "a"` is `undef`. -/
theorem mem_natNoA (O w n v) : Outside ((tie O w (n + 3)).mem v natNoA) := by
  show Outside (do pure ((← (tie O w (n + 1)).member v (.lazy .nat)) &&
    !(← anyOf [(tie O w n).equal v (.str "a")])))
  rw [equal_str]
  cases v
  case int k =>
    show Outside (do pure ((← pure (decide (k ≥ 0))) && !(← anyOf [undef _])))
    simp [Outside, anyOf, pure, Except.pure, bind, Except.bind]
  case str t =>
    show Outside (do pure ((← pure false) && !(← anyOf [.ok (t == "a")])))
    cases t == "a" <;> simp [Outside, anyOf, pure, Except.pure, bind, Except.bind]
  all_goals
    show Outside (do pure ((← pure false) && !(← anyOf [undef _])))
    simp [Outside, anyOf, pure, Except.pure, bind, Except.bind]

theorem Outside.not_true {r : M Bool} (h : Outside r) : r ≠ .ok true := by
  rcases h with h | ⟨_, h⟩ <;> rw [h] <;> simp

theorem Outside.not_unknown {r : M Bool} (h : Outside r) (why) : r ≠ .error (.unknown why) := by
  rcases h with h | ⟨_, h⟩ <;> rw [h] <;> simp

theorem mem_natNoA' (O w n v) : Outside ((tie O w (n + 4)).mem v natNoA') := by
  show Outside ((do
    if !(← (tie O w (n + 3)).mem v natNoA) then return false
    (tie O w (n + 3)).ev St.empty [("x", .val v)] (.bool true) >>= asBool) : M Bool)
  rcases mem_natNoA O w n v with h | ⟨why, h⟩ <;> rw [h] <;>
    simp [Outside, pure, Except.pure, bind, Except.bind]

theorem decided_outside {m : Val → M Bool} (h : ∀ v, Outside (m v)) : decided m :=
  fun v => (h v).not_unknown

section
variable (χ : (Val → Prop) → Val) (w : World) (n : Nat)

/-- `Nat \ {"a"} = {x \in Nat \ {"a"} : TRUE}`. -/
theorem natNoA_eq_twin : (tie (.classical χ) w (n + 5)).eq natNoA natNoA' = .ok true := by
  show (tie (.classical χ) w (n + 4)).O.same (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA)
    (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA') = _
  rw [tie_O, classical_same, ite_eq_left ⟨decided_outside fun v => mem_natNoA _ _ (n + 1) v,
    decided_outside fun v => mem_natNoA' _ _ n v⟩]
  simp [pure, Except.pure, (mem_natNoA _ _ (n + 1) _).not_true, (mem_natNoA' _ _ n _).not_true]

/-- `{x \in Nat \ {"a"} : TRUE} = {}`. -/
theorem twin_eq_empty : (tie (.classical χ) w (n + 5)).eq natNoA' (.set []) = .ok true := by
  show (tie (.classical χ) w (n + 4)).O.same (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA')
    (fun v => anyOf []) = _
  rw [tie_O, classical_same, ite_eq_left ⟨decided_outside fun v => mem_natNoA' _ _ n v,
    decided_outside fun v => .inl rfl⟩]
  simp [pure, Except.pure, anyOf, (mem_natNoA' _ _ n _).not_true]

/-- `Nat \ {"a"} = {}` is `FALSE`: the set is marked infinite. -/
theorem natNoA_eq_empty : (tie (.classical χ) w (n + 1)).eq natNoA (.set []) = .ok false := rfl

/-- `\A x \in Nat \ {"a"} : P` holds of every `P`. -/
theorem all_natNoA (p) : (tie (.classical χ) w (n + 4)).all natNoA p = .ok true := by
  show (tie (.classical χ) w (n + 4)).O.all (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA) p = _
  rw [tie_O]
  simp only [Oracle.classical]
  rw [ite_eq_left ⟨decided_outside fun v => mem_natNoA _ _ (n + 1) v,
    fun v h => absurd h (mem_natNoA _ _ (n + 1) v).not_true⟩]
  simp [pure, Except.pure, (mem_natNoA _ _ (n + 1) _).not_true]

/-- So `=` is not transitive. -/
theorem eq_not_transitive : (tie (.classical χ) w (n + 5)).eq natNoA natNoA' = .ok true ∧
    (tie (.classical χ) w (n + 5)).eq natNoA' (.set []) = .ok true ∧
    (tie (.classical χ) w (n + 5)).eq natNoA (.set []) = .ok false :=
  ⟨natNoA_eq_twin χ w n, twin_eq_empty χ w n, natNoA_eq_empty χ w (n + 4)⟩

/-- And `IsFiniteSet` answers otherwise of sets it has equal. -/
theorem isFiniteSet_natNoA : (tie (.classical χ) w n).strict1 "IsFiniteSet" natNoA = .ok (.bool false) := rfl

theorem isFiniteSet_twin : (tie (.classical χ) w (n + 4)).strict1 "IsFiniteSet" natNoA' = .ok (.bool true) := by
  show Val.bool <$> (tie (.classical χ) w (n + 4)).O.finite (tie (.classical χ) w (n + 4)).eq
    (fun v => (tie (.classical χ) w (n + 4)).mem v natNoA') = _
  rw [tie_O]
  simp only [Oracle.classical]
  rw [ite_eq_left (decided_outside fun v => mem_natNoA' _ _ n v)]
  simp [pure, Except.pure, Functor.map, Except.map, (mem_natNoA' _ _ n _).not_true]

end

end Ref
