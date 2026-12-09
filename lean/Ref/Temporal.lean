import Ref.Graph
import Ref.Const

/-!
# Temporal formulas, as *Specifying Systems* defines them

`TSat` is what a temporal formula means of a behavior: `[]`, and `<>`,
`~>`, `WF` and `SF` as Lamport defines them from it, its parts that are
not temporal true of the behavior's first step as ref evaluates them.
`toLtl_sat`: the formula `toLtl` writes (negation normal form, constants
folded, definitions expanded) holds of a behavior just where the
formula means it does, of a behavior whose steps give its atoms values.
-/
namespace Ref

/-- An atom of a step, as `Model.atom` evaluates it. -/
def atomOf (c : Ctx) (a : Expr × Env) (s t : State) : M Bool := holds c s (some t) a.2 a.1

/-- `e` is true of `b`'s first step. -/
def Atom (c : Ctx) (ρ : Env) (e : Expr) (b : Nat → State) : Prop := atomOf c (e, ρ) (b 0) (b 1) = .ok true

/-- Every atom of a formula. -/
def Ltl.All (P : α → Prop) : Ltl α → Prop
  | .atom a _ => P a
  | .tt | .ff => True
  | .and f g | .or f g => f.All P ∧ g.All P
  | .always f | .eventually f => f.All P

/-- The atom has a value at each step of `b`. -/
def Valued (c : Ctx) (b : Nat → State) (a : Expr × Env) : Prop := ∀ k, ∃ v, atomOf c a (b k) (b (k + 1)) = .ok v

/-- What the temporal formula `e` means of the behavior `b`. -/
def TSat (c : Ctx) (ρ : Env) (e : Expr) (depth : Nat) (b : Nat → State) : Prop :=
  if !temporal c ρ 64 e then Atom c ρ e b else
  if _h : depth > 1000 then False else
  match e with
  | .op "~" [a] => ¬ TSat c ρ a depth b
  | .op "/\\" [a, g] => TSat c ρ a depth b ∧ TSat c ρ g depth b
  | .op "\\/" [a, g] => TSat c ρ a depth b ∨ TSat c ρ g depth b
  | .op "=>" [a, g] => TSat c ρ a depth b → TSat c ρ g depth b
  | .op "<=>" [a, g] => (TSat c ρ a depth b ↔ TSat c ρ g depth b)
  | .op "[]" [a] => ∀ i, TSat c ρ a depth fun k => b (i + k)
  -- `<>F == ~[]~F`
  | .op "<>" [a] => ¬ ∀ i, ¬ TSat c ρ a depth fun k => b (i + k)
  -- `F ~> G == [](F => <>G)`
  | .op "~>" [a, g] => ∀ i, TSat c ρ a depth (fun k => b (i + k)) →
      ¬ ∀ j, ¬ TSat c ρ g depth fun k => b (i + (j + k))
  -- `WF_v(A) == []([]ENABLED <<A>>_v => <><<A>>_v)`
  | .op "WF_" [v, a] => ∀ i, (∀ j, Atom c ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ¬ ∀ j, ¬ Atom c ρ (.op "<<A>>_" [a, v]) fun k => b (i + (j + k))
  -- `SF_v(A) == []<>ENABLED <<A>>_v => []<><<A>>_v`
  | .op "SF_" [v, a] => (∀ i, ¬ ∀ j, ¬ Atom c ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (i + (j + k))) →
      ∀ i, ¬ ∀ j, ¬ Atom c ρ (.op "<<A>>_" [a, v]) fun k => b (i + (j + k))
  | .op "IF" [p, a, g] => (Atom c ρ p b → TSat c ρ a depth b) ∧ (¬ Atom c ρ p b → TSat c ρ g depth b)
  -- `CASE` on guards of constant level: the arm of the one guard TRUE, or `OTHER`.
  | .case arms other => match caseArm c ρ arms other, @caseArm_lt c ρ arms other with
    | some a, lt => have := lt rfl; TSat c ρ a depth b
    | none, _ => False
  | .letIn x ps d body => TSat c ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) body depth b
  | .bind .all x s body => ∀ vs, (c.ev .empty ρ s >>= asSet) = .ok vs → ∀ v ∈ vs, TSat c ((x, .val v) :: ρ) body depth b
  | .bind .ex x s body => ∀ vs, (c.ev .empty ρ s >>= asSet) = .ok vs → ∃ v ∈ vs, TSat c ((x, .val v) :: ρ) body depth b
  | .name x => match c.lookup ρ x with
    | some (.expr d ρ') | some (.op [] d ρ') => TSat c ρ' d (depth + 1) b
    | _ => False
  | .op f args => match c.lookup ρ f with
    | some (.op ps body ρ') => ps.length = args.length ∧ TSat c (ps.zip (args.map (c.arg ρ)) ++ ρ') body (depth + 1) b
    | _ => False
  | _ => False
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; simp; omega)

section
variable {α σ : Type} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} {P : α → Prop}

theorem Ltl.conj_sat (f g : Ltl α) : (Ltl.conj f g).Sat I b ↔ f.Sat I b ∧ g.Sat I b := by
  unfold Ltl.conj; split <;> simp_all [Ltl.Sat]

theorem Ltl.disj_sat (f g : Ltl α) : (Ltl.disj f g).Sat I b ↔ f.Sat I b ∨ g.Sat I b := by
  unfold Ltl.disj; split <;> simp_all [Ltl.Sat]

/-- The atoms of `f /\ g` are those of both, or one side is false and decides it. -/
theorem Ltl.conj_all {f g : Ltl α} (h : (Ltl.conj f g).All P) :
    f.All P ∧ g.All P ∨ (f = .ff ∨ g = .ff) := by
  unfold Ltl.conj at h; split at h <;> simp_all [Ltl.All]

theorem Ltl.disj_all {f g : Ltl α} (h : (Ltl.disj f g).All P) :
    f.All P ∧ g.All P ∨ (f = .tt ∨ g = .tt) := by
  unfold Ltl.disj at h; split at h <;> simp_all [Ltl.All]

theorem Ltl.All.imp {Q : α → Prop} (hPQ : ∀ a, P a → Q a) {f : Ltl α} (h : f.All P) : f.All Q := by
  induction f with
  | atom => exact hPQ _ h
  | tt | ff => trivial
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | always _ ih | eventually _ ih => exact ih h
end

theorem Valued.shift {c : Ctx} {b : Nat → State} {a} (h : Valued c b a) (i : Nat) :
    Valued c (fun k => b (i + k)) a := fun k => by
  obtain ⟨v, hv⟩ := h (i + k); exact ⟨v, by simpa [Nat.add_assoc] using hv⟩

/-- A part of constant level is the same at every step. -/
theorem constBool_atom {O w n} {ρ e g} (h : constBool (tie O w n) ρ e = some g) (s t : State) :
    atomOf (tie O w n) (e, ρ) s t = .ok g := by
  unfold constBool at h
  split at h
  · rename_i hk
    unfold atomOf holds
    rw [tie_const O w n 100 ρ e hk _ St.empty]
    revert h; cases (tie O w n).ev St.empty ρ e >>= asBool <;> simp [Except.toOption]
  · cases h

/-- A part not temporal: its atom, or the constant it is. -/
theorem leaf_sat {O w n} {ρ e pos} {b : Nat → State} (h : (leaf (tie O w n) ρ pos e).All (Valued (tie O w n) b)) :
    (leaf (tie O w n) ρ pos e).Sat (evalAtoms (atomOf (tie O w n))) b ↔ (Atom (tie O w n) ρ e b ↔ pos) := by
  unfold Atom
  unfold leaf at h ⊢
  cases hg : constBool (tie O w n) ρ e with
  | some g =>
    rw [constBool_atom hg]
    cases g <;> cases pos <;> simp [Ltl.Sat]
  | none =>
    rw [hg] at h
    obtain ⟨v, hv⟩ := h 0
    simp only [Ltl.Sat, evalAtoms]
    rw [hv]; cases v <;> cases pos <;> simp

/-- `R` of the lists' elements, one by one. -/
inductive Pairs {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop
  | nil : Pairs R [] []
  | cons {x y l r} : R x y → Pairs R l r → Pairs R (x :: l) (y :: r)

section
variable {α σ : Type} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} {P : α → Prop}

/-- `f /\ g` means both sides', a side false deciding it whatever the other's atoms. -/
theorem conj_iff {F G : Ltl α} {A B : Prop} (hF : F.All P → (F.Sat I b ↔ A)) (hG : G.All P → (G.Sat I b ↔ B))
    (h : (Ltl.conj F G).All P) : (Ltl.conj F G).Sat I b ↔ A ∧ B := by
  rw [Ltl.conj_sat]
  rcases Ltl.conj_all h with ⟨h1, h2⟩ | rfl | rfl
  · rw [hF h1, hG h2]
  · have hA := hF trivial
    simp only [Ltl.Sat, false_iff, false_and] at hA ⊢; exact fun ⟨a, _⟩ => hA a
  · have hB := hG trivial
    simp only [Ltl.Sat, false_iff, and_false] at hB ⊢; exact fun ⟨_, a⟩ => hB a

theorem disj_iff {F G : Ltl α} {A B : Prop} (hF : F.All P → (F.Sat I b ↔ A)) (hG : G.All P → (G.Sat I b ↔ B))
    (h : (Ltl.disj F G).All P) : (Ltl.disj F G).Sat I b ↔ A ∨ B := by
  rw [Ltl.disj_sat]
  rcases Ltl.disj_all h with ⟨h1, h2⟩ | rfl | rfl
  · rw [hF h1, hG h2]
  · have hA := hF trivial
    simp only [Ltl.Sat, true_iff, true_or] at hA ⊢; exact .inl hA
  · have hB := hG trivial
    simp only [Ltl.Sat, true_iff, or_true] at hB ⊢; exact .inr hB

theorem fold_conj {β} {l : List β} {parts : List (Ltl α)} {A : β → Prop}
    (h2 : Pairs (fun x f => f.All P → (f.Sat I b ↔ A x)) l parts) :
    ∀ {acc : Ltl α} {B : Prop}, (acc.All P → (acc.Sat I b ↔ B)) → (parts.foldl Ltl.conj acc).All P →
      ((parts.foldl Ltl.conj acc).Sat I b ↔ B ∧ ∀ x ∈ l, A x) := by
  induction h2 with
  | nil => intro acc B hacc h; simp only [List.foldl_nil] at h ⊢; rw [hacc h]; simp
  | cons hxf _ ih =>
    intro acc B hacc h
    simp only [List.foldl_cons] at h ⊢
    rw [ih (fun h' => conj_iff hacc hxf h') h]
    simp [and_assoc]

theorem fold_disj {β} {l : List β} {parts : List (Ltl α)} {A : β → Prop}
    (h2 : Pairs (fun x f => f.All P → (f.Sat I b ↔ A x)) l parts) :
    ∀ {acc : Ltl α} {B : Prop}, (acc.All P → (acc.Sat I b ↔ B)) → (parts.foldl Ltl.disj acc).All P →
      ((parts.foldl Ltl.disj acc).Sat I b ↔ B ∨ ∃ x ∈ l, A x) := by
  induction h2 with
  | nil => intro acc B hacc h; simp only [List.foldl_nil] at h ⊢; rw [hacc h]; simp
  | cons hxf _ ih =>
    intro acc B hacc h
    simp only [List.foldl_cons] at h ⊢
    rw [ih (fun h' => disj_iff hacc hxf h') h]
    simp [or_assoc]
end

theorem Bools : (true == false) = false ∧ (false == true) = false ∧ (true == true) = true ∧ (false == false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bind_ok {β γ} {x : M β} {k : β → M γ} {r : γ} (h : (x >>= k) = .ok r) : ∃ a, x = .ok a ∧ k a = .ok r := by
  cases hx : x with
  | error => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

theorem pairs_of_mapM {β γ} {f : β → M γ} {R : β → γ → Prop} (hR : ∀ x y, f x = .ok y → R x y) :
    ∀ {l : List β} {r : List γ}, l.mapM f = .ok r → Pairs R l r
  | [], r, h => by simp [pure, Except.pure] at h; subst h; exact .nil
  | x :: l, r, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    split at h
    · cases h
    next y hy =>
      split at h
      · cases h
      next ys hys =>
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        exact .cons (hR x y hy) (pairs_of_mapM hR hys)

/-- `WF`, as `toLtl` writes it, `[]<>~E \/ []<>A`, is `[]([]E => <>A)`. -/
theorem wf_logic (E A : Nat → Prop) :
    ((∀ i, ∃ j, ¬ E (i + j)) ∨ ∀ i, ∃ j, A (i + j)) ↔ ∀ i, (∀ j, E (i + j)) → ¬ ∀ j, ¬ A (i + j) := by
  constructor
  · rintro (h | h) i hE hA
    · obtain ⟨j, hj⟩ := h i; exact hj (hE j)
    · obtain ⟨j, hj⟩ := h i; exact hA j hj
  · intro h
    by_cases hc : ∀ i, ∃ j, ¬ E (i + j)
    · exact .inl hc
    · right; intro i
      obtain ⟨i0, hi0⟩ := Classical.not_forall.1 hc
      have hall : ∀ j, E (i0 + i + j) := fun j => Classical.byContradiction fun hn =>
        hi0 ⟨i + j, by rwa [Nat.add_assoc] at hn⟩
      obtain ⟨j, hj⟩ := Classical.not_forall_not.1 (h (i0 + i) hall)
      exact ⟨i0 + j, by rw [show i + (i0 + j) = i0 + i + j by omega]; exact hj⟩

/-- `SF`, as `toLtl` writes it, `<>[]~E \/ []<>A`, is `[]<>E => []<>A`. -/
theorem sf_logic (E A : Nat → Prop) :
    ((∃ i, ∀ j, ¬ E (i + j)) ∨ ∀ i, ∃ j, A (i + j)) ↔ ((∀ i, ¬ ∀ j, ¬ E (i + j)) → ∀ i, ¬ ∀ j, ¬ A (i + j)) := by
  constructor
  · rintro (⟨i, hi⟩ | h) hE k hA
    · exact hE i hi
    · obtain ⟨j, hj⟩ := h k; exact hA j hj
  · intro h
    by_cases hc : ∀ i, ¬ ∀ j, ¬ E (i + j)
    · right; intro i; exact Classical.not_forall_not.1 (h hc i)
    · left; obtain ⟨i, hi⟩ := Classical.not_forall.1 hc; exact ⟨i, Classical.not_not.1 hi⟩

/-- The formula `toLtl` writes of `e` (of `~e`, if not `pos`) holds of a
behavior just where `e` means it does (does not), as *Specifying
Systems* defines the temporal operators: of a behavior along which its
atoms have values. -/
theorem TSat_case {c ρ arms other a depth b} (ht : temporal c ρ 64 (.case arms other) = true)
    (hd : ¬ depth > 1000) (ha : caseArm c ρ arms other = some a) :
    TSat c ρ (.case arms other) depth b ↔ TSat c ρ a depth b := by
  rw [TSat]; simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
  split
  · next h _ => rw [ha] at h; cases h; rfl
  · next h _ => rw [ha] at h; cases h

theorem toLtl_sat {O w n} (ρ : Env) (pos : Bool) (e : Expr) (depth : Nat) {f : Formula} (b : Nat → State)
    (h : toLtl (tie O w n) ρ pos e depth = .ok f) (hv : f.All (Valued (tie O w n) b)) :
    f.Sat (evalAtoms (atomOf (tie O w n))) b ↔ (TSat (tie O w n) ρ e depth b ↔ pos) := by
  unfold toLtl at h
  unfold TSat
  cases ht : temporal (tie O w n) ρ 64 e
  · simp only [ht, Bool.not_false, ite_true, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; exact leaf_sat hv
  simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
  by_cases hd : depth > 1000
  · simp [hd, unknown, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hd, dite_false] at h ⊢
  have sh : ∀ {g : Formula} i, g.All (Valued (tie O w n) b) → g.All (Valued (tie O w n) fun k => b (i + k)) :=
    fun i h => h.imp fun _ h => h.shift i
  split at h
  · -- ~a
    next a =>
    try dsimp only
    rw [toLtl_sat ρ (!pos) a depth b h hv]; cases pos <;> simp
  · -- a /\ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have iF := fun hv => toLtl_sat ρ pos a depth b hF hv
    have iG := fun hv => toLtl_sat ρ pos g depth b hG hv
    try dsimp only at hv ⊢
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at hv ⊢; rw [disj_iff iF iG hv]
      by_cases hA : TSat (tie O w n) ρ a depth b <;> simp [hA]
    · simp only [ite_true] at hv ⊢; rw [conj_iff iF iG hv]; simp
  · -- a \/ g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have iF := fun hv => toLtl_sat ρ pos a depth b hF hv
    have iG := fun hv => toLtl_sat ρ pos g depth b hG hv
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at hv ⊢; rw [conj_iff iF iG hv]; simp
    · simp only [ite_true] at hv ⊢; rw [disj_iff iF iG hv]; simp
  · -- a => g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have iF := fun hv => toLtl_sat ρ (!pos) a depth b hF hv
    have iG := fun hv => toLtl_sat ρ pos g depth b hG hv
    cases pos
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv iF ⊢; rw [conj_iff iF iG hv]; simp
    · simp only [ite_true, Bool.not_true] at hv iF ⊢; rw [disj_iff iF iG hv]
      by_cases hA : TSat (tie O w n) ρ a depth b <;> simp [hA]
  · -- a <=> g
    next a g =>
    obtain ⟨F1, hF1, h⟩ := bind_ok h
    obtain ⟨G1, hG1, h⟩ := bind_ok h
    obtain ⟨F2, hF2, h⟩ := bind_ok h
    obtain ⟨G2, hG2, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i1 := fun hv => toLtl_sat ρ (!pos) a depth b hF1 hv
    have i2 := fun hv => toLtl_sat ρ pos g depth b hG1 hv
    have i3 := fun hv => toLtl_sat ρ (!pos) g depth b hF2 hv
    have i4 := fun hv => toLtl_sat ρ pos a depth b hG2 hv
    cases pos
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv i1 i3 ⊢
      rw [disj_iff (fun h => conj_iff i1 i2 h) (fun h => conj_iff i3 i4 h) hv]
      by_cases hA : TSat (tie O w n) ρ a depth b <;> by_cases hB : TSat (tie O w n) ρ g depth b <;> simp [hA, hB]
    · simp only [ite_true, Bool.not_true] at hv i1 i3 ⊢
      rw [conj_iff (fun h => disj_iff i1 i2 h) (fun h => disj_iff i3 i4 h) hv]
      by_cases hA : TSat (tie O w n) ρ a depth b <;> by_cases hB : TSat (tie O w n) ρ g depth b <;> simp [hA, hB]
  · -- []a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_sat ρ pos a depth (fun k => b (j + k)) hF
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at hv ⊢
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp [i _ (sh _ hv)]
    · simp only [ite_true] at hv ⊢
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp [i _ (sh _ hv)]
  · -- <>a
    next a =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have i := fun j => toLtl_sat ρ pos a depth (fun k => b (j + k)) hF
    cases pos
    · simp only [Bool.false_eq_true, ite_false] at hv ⊢
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp [i _ (sh _ hv)]
    · simp only [ite_true] at hv ⊢
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp [i _ (sh _ hv)]
  · -- a ~> g
    next a g =>
    obtain ⟨F, hF, h⟩ := bind_ok h
    obtain ⟨G, hG, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have iF := fun j => toLtl_sat ρ (!pos) a depth (fun k => b (j + k)) hF
    have iG := fun j l => toLtl_sat ρ pos g depth (fun k => b (j + (l + k))) hG
    cases pos
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv iF iG ⊢
      have hG' : ∀ j, (Ltl.always G).All (Valued (tie O w n) fun k => b (j + k)) →
          ((Ltl.always G).Sat (evalAtoms (atomOf (tie O w n))) (fun k => b (j + k)) ↔
            ∀ l, ¬ TSat (tie O w n) ρ g depth fun k => b (j + (l + k))) := by
        intro j h; simp only [Ltl.Sat, Ltl.All] at h ⊢
        exact forall_congr' fun l => by rw [iG j l (h.imp fun _ h => h.shift l)]; simp
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp only [conj_iff (iF _) (hG' _) (sh _ hv)]
      simp
    · simp only [ite_true, Bool.not_true] at hv iF iG ⊢
      have hG' : ∀ j, (Ltl.eventually G).All (Valued (tie O w n) fun k => b (j + k)) →
          ((Ltl.eventually G).Sat (evalAtoms (atomOf (tie O w n))) (fun k => b (j + k)) ↔
            ∃ l, TSat (tie O w n) ρ g depth fun k => b (j + (l + k))) := by
        intro j h; simp only [Ltl.Sat, Ltl.All] at h ⊢
        exact exists_congr fun l => by rw [iG j l (h.imp fun _ h => h.shift l)]; simp
      simp only [Ltl.Sat, Ltl.All] at hv ⊢
      simp only [disj_iff (iF _) (hG' _) (sh _ hv)]
      simp [Classical.or_iff_not_imp_left]
  · -- WF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have ix : ∀ (X : Expr) p {i j}, (leaf (tie O w n) ρ p X).All (Valued (tie O w n) b) →
        ((leaf (tie O w n) ρ p X).Sat (evalAtoms (atomOf (tie O w n))) (fun k => b (i + (j + k))) ↔
          (Atom (tie O w n) ρ X (fun k => b (i + j + k)) ↔ p)) := by
      intro X p i j hx
      rw [leaf_sat (hx.imp fun _ h => (h.shift i).shift j)]; simp only [Nat.add_assoc]
    have ha : ∀ X {i j}, Atom (tie O w n) ρ X (fun k => b (i + (j + k))) ↔ Atom (tie O w n) ρ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    simp only [ha]
    cases pos
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv ⊢
      rw [conj_iff (A := ∃ i, ∀ j, Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (fun k => b (i + j + k)))
        (B := ∃ i, ∀ j, ¬ Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) (fun k => b (i + j + k)))
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h])
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h]) hv]
      have := wf_logic (fun m => Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
        (fun m => Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) fun k => b (m + k))
      simp only [iff_false]; rw [← this]; simp only [not_or, Classical.not_forall, not_exists, Classical.not_not]
    · simp only [ite_true, Bool.not_true] at hv ⊢
      rw [disj_iff (A := ∀ i, ∃ j, ¬ Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (fun k => b (i + j + k)))
        (B := ∀ i, ∃ j, Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) (fun k => b (i + j + k)))
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h])
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h]) hv]
      rw [wf_logic (fun m => Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
        (fun m => Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) fun k => b (m + k))]
      simp
  · -- SF_v(a)
    next v a =>
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have ix : ∀ (X : Expr) p {i j}, (leaf (tie O w n) ρ p X).All (Valued (tie O w n) b) →
        ((leaf (tie O w n) ρ p X).Sat (evalAtoms (atomOf (tie O w n))) (fun k => b (i + (j + k))) ↔
          (Atom (tie O w n) ρ X (fun k => b (i + j + k)) ↔ p)) := by
      intro X p i j hx
      rw [leaf_sat (hx.imp fun _ h => (h.shift i).shift j)]; simp only [Nat.add_assoc]
    have ha : ∀ X {i j}, Atom (tie O w n) ρ X (fun k => b (i + (j + k))) ↔ Atom (tie O w n) ρ X (fun k => b (i + j + k)) := by
      intro X i j; simp only [Nat.add_assoc]
    simp only [ha]
    cases pos
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv ⊢
      rw [conj_iff (A := ∀ i, ∃ j, Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (fun k => b (i + j + k)))
        (B := ∃ i, ∀ j, ¬ Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) (fun k => b (i + j + k)))
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h])
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h]) hv]
      have := sf_logic (fun m => Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
        (fun m => Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) fun k => b (m + k))
      simp only [iff_false]; rw [← this]; simp only [not_or, Classical.not_forall, not_exists, Classical.not_not]
    · simp only [ite_true, Bool.not_true] at hv ⊢
      rw [disj_iff (A := ∃ i, ∀ j, ¬ Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (fun k => b (i + j + k)))
        (B := ∀ i, ∃ j, Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) (fun k => b (i + j + k)))
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h])
        (fun h => by simp only [Ltl.Sat, Ltl.All] at h ⊢; simp [ix _ _ h]) hv]
      rw [sf_logic (fun m => Atom (tie O w n) ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) fun k => b (m + k))
        (fun m => Atom (tie O w n) ρ (.op "<<A>>_" [a, v]) fun k => b (m + k))]
      simp
  · -- IF p THEN a ELSE g
    next p a g =>
    split at h
    · next q hq =>
      have hp : ∀ b : Nat → State, Atom (tie O w n) ρ p b ↔ q = true := fun b => by
        unfold Atom; rw [constBool_atom hq]; cases q <;> simp
      rw [toLtl_sat ρ pos _ depth b h hv]
      cases q <;> simp [hp]
    · obtain ⟨A, hA, h⟩ := bind_ok h
      obtain ⟨G, hG, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      have iA := fun hv => toLtl_sat ρ pos a depth b hA hv
      have iG := fun hv => toLtl_sat ρ pos g depth b hG hv
      have iP := fun p' (hv : (leaf (tie O w n) ρ p' p).All (Valued (tie O w n) b)) => leaf_sat hv
      cases pos
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at hv iA iG ⊢
        rw [conj_iff (fun h => disj_iff (iP _) iA h) (fun h => disj_iff (iP _) iG h) hv]
        by_cases hq : Atom (tie O w n) ρ p b <;> simp [hq]
      · simp only [ite_true, Bool.not_true] at hv iA iG ⊢
        rw [disj_iff (fun h => conj_iff (iP _) iA h) (fun h => conj_iff (iP _) iG h) hv]
        by_cases hq : Atom (tie O w n) ρ p b <;> simp [hq]
  · -- CASE, its arm
    next arms other =>
    split at h
    · next a ha =>
      have := caseArm_lt ha
      rw [toLtl_sat ρ pos a depth b h hv, ← TSat_case ht hd ha]
      conv => lhs; lhs; rw [TSat]
      simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · -- LET
    next x ps d body =>
    exact toLtl_sat _ pos body depth b h hv
  · -- \A x \in s : body
    next x s body =>
    obtain ⟨S, hS, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨parts, hparts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hev : ((tie O w n).ev St.empty ρ s >>= asSet) = .ok vs := by rw [hS]; exact hvs
    have h2 : Pairs (fun v f => f.All (Valued (tie O w n) b) →
        (f.Sat (evalAtoms (atomOf (tie O w n))) b ↔ (TSat (tie O w n) ((x, .val v) :: ρ) body depth b ↔ pos))) vs parts :=
      pairs_of_mapM (fun v y hy hv => toLtl_sat _ pos body depth b hy hv) hparts
    have hQ : (∀ vs', ((tie O w n).ev St.empty ρ s >>= asSet) = .ok vs' →
        ∀ v ∈ vs', TSat (tie O w n) ((x, .val v) :: ρ) body depth b) ↔
        ∀ v ∈ vs, TSat (tie O w n) ((x, .val v) :: ρ) body depth b :=
      ⟨fun h => h vs hev, fun h vs' h' => by rw [hev] at h'; cases h'; exact h⟩
    dsimp only; rw [hQ]
    cases pos
    · simp only [Bools, Bool.false_eq_true, ite_false] at hv ⊢
      rw [fold_disj (B := False) h2 (fun _ => by simp [Ltl.Sat]) hv]; simp
    · simp only [Bools, ite_true] at hv ⊢
      rw [fold_conj (B := True) h2 (fun _ => by simp [Ltl.Sat]) hv]; simp
  · -- \E x \in s : body
    next x s body =>
    obtain ⟨S, hS, h⟩ := bind_ok h
    obtain ⟨vs, hvs, h⟩ := bind_ok h
    obtain ⟨parts, hparts, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hev : ((tie O w n).ev St.empty ρ s >>= asSet) = .ok vs := by rw [hS]; exact hvs
    have h2 : Pairs (fun v f => f.All (Valued (tie O w n) b) →
        (f.Sat (evalAtoms (atomOf (tie O w n))) b ↔ (TSat (tie O w n) ((x, .val v) :: ρ) body depth b ↔ pos))) vs parts :=
      pairs_of_mapM (fun v y hy hv => toLtl_sat _ pos body depth b hy hv) hparts
    have hQ : (∀ vs', ((tie O w n).ev St.empty ρ s >>= asSet) = .ok vs' →
        ∃ v ∈ vs', TSat (tie O w n) ((x, .val v) :: ρ) body depth b) ↔
        ∃ v ∈ vs, TSat (tie O w n) ((x, .val v) :: ρ) body depth b :=
      ⟨fun h => h vs hev, fun h vs' h' => by rw [hev] at h'; cases h'; exact h⟩
    dsimp only; rw [hQ]
    cases pos
    · simp only [Bools, Bool.false_eq_true, ite_true] at hv ⊢
      rw [fold_conj (B := True) h2 (fun _ => by simp [Ltl.Sat]) hv]; simp
    · simp only [Bools, Bool.false_eq_true, ite_false] at hv ⊢
      rw [fold_disj (B := False) h2 (fun _ => by simp [Ltl.Sat]) hv]; simp
  · -- a definition's name
    next x =>
    split at h
    · next d ρ' hx => simp only [hx]; exact toLtl_sat ρ' pos d (depth + 1) b h hv
    · next d ρ' hx => simp only [hx]; exact toLtl_sat ρ' pos d (depth + 1) b h hv
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · -- an operator's definition applied
    next o args h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    split
    -- the special forms, which `o` and `args` are not; and the forms `.op` is not
    all_goals try (exfalso; first
      | (obtain ⟨rfl, rfl⟩ := Expr.op.inj ‹Expr.op o args = Expr.op _ _›
         first
         | exact h1 _ rfl rfl
         | exact h2 _ _ rfl rfl
         | exact h3 _ _ rfl rfl
         | exact h4 _ _ rfl rfl
         | exact h5 _ _ rfl rfl
         | exact h6 _ rfl rfl
         | exact h7 _ rfl rfl
         | exact h8 _ _ rfl rfl
         | exact h9 _ _ rfl rfl
         | exact h10 _ _ rfl rfl
         | exact h11 _ _ _ rfl rfl)
      | exact Expr.noConfusion ‹Expr.op o args = _›
      | exact ‹∀ (f : String) (args_1 : List Expr), Expr.op o args = Expr.op f args_1 → False› _ _ rfl)
    next f' args' _ _ _ _ _ _ _ _ _ _ _ heq =>
    obtain ⟨rfl, rfl⟩ := Expr.op.inj heq
    split at h
    · next ps body ρ' hx =>
      simp only [hx]
      split at h
      · cases h
      · next hl =>
        have hl' : ps.length = args.length := by simpa using hl
        simp only [hl', true_and]
        exact toLtl_sat _ pos body (depth + 1) b h hv
    · next hx =>
      simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at h
termination_by (1001 - depth, sizeOf e)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; assumption) | (apply Prod.Lex.right; split <;> simp <;> omega) | (apply Prod.Lex.right; simp; omega))

theorem foldl_and_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (l : List (Ltl α)) (f : Ltl α), (l.foldl .and f).Sat I b ↔ f.Sat I b ∧ ∀ g ∈ l, g.Sat I b
  | [], f => by simp
  | g :: l, f => by rw [List.foldl_cons, foldl_and_sat l]; simp [Ltl.Sat, and_assoc]

/-- Where `ref model` says a property holds, it holds, as *Specifying
Systems* defines its temporal operators (`TSat`), of every run of the
system it searched that satisfies the fairness, from an initial state
and step by step, along which the property's atoms have values. -/
theorem Model.check_holds_tsat {md : Model} {O w n} (hc : md.c = tie O w n) {v} (h : md.check = .ok v) {x}
    (hm : (x, .ok true) ∈ v.properties) :
    ∃ e init outside f, (x, e) ∈ md.properties ∧ md.initial = .ok (init, outside) ∧
      toLtl md.c [] false e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (∀ g ∈ md.fairness, g.Sat (evalAtoms md.atom) run) → f.All (Valued md.c run) →
        TSat md.c [] e 0 run := by
  obtain ⟨e, init, outside, f, hxe, hi, hf, hn⟩ := Model.check_holds h hm
  refine ⟨e, init, outside, f, hxe, hi, hf, fun run h0 hs hfair hv => ?_⟩
  have hsat := toLtl_sat (O := O) (w := w) (n := n) [] false e 0 run (hc ▸ hf) (hc ▸ hv)
  have hatom : md.atom = atomOf (tie O w n) := by funext a s t; simp [Model.atom, atomOf, hc]
  have := hn run h0 hs
  rw [foldl_and_sat, hatom] at this
  rw [hatom] at hfair
  rw [hc]
  exact Classical.byContradiction fun ht => this ⟨hsat.2 (by simpa using ht), hfair⟩

theorem conjuncts_sat {σ} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (f : Formula), f.Sat I b → ∀ g ∈ f.conjuncts, g.Sat I b
  | .and f g, h, x, hx => by
    simp only [Ltl.conjuncts, List.mem_append] at hx
    rcases hx with hx | hx
    · exact conjuncts_sat f h.1 x hx
    · exact conjuncts_sat g h.2 x hx
  | .tt, _, x, hx => by simp [Ltl.conjuncts] at hx
  | .atom .., h, x, hx | .ff, h, x, hx | .or .., h, x, hx | .always _, h, x, hx
  | .eventually _, h, x, hx => by
    simp only [Ltl.conjuncts, List.mem_singleton] at hx; exact hx ▸ h

/-- The fairness of the model of a specification is of the conjuncts of
the formula `toLtl` writes of it, in the model's context, which is the
evaluator's. -/
theorem mkModel_fairness {m cfg univ md s} (h : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s) :
    (∃ w, md.c = world .exec w) ∧
      ∃ F, toLtl md.c [] true (.name s) = .ok F ∧ ∀ g ∈ md.fairness, g ∈ F.conjuncts := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    exact ⟨⟨_, rfl⟩, _, ‹toLtl _ _ _ _ _ = _›, fun g hg => (List.mem_filter.1 hg).1⟩

/-- Where `ref model` says a property of a specification holds, it holds,
as *Specifying Systems* defines its temporal operators, of every run of
the system it searched that satisfies the specification, fairness and
all, along which the atoms of both have values. -/
theorem Model.check_holds_spec {m cfg univ md s} (hm : mkModel m cfg univ = .ok md) (hs : cfg.spec = some s)
    {v} (h : md.check = .ok v) {x} (hx : (x, .ok true) ∈ v.properties) :
    ∃ e init outside F f, (x, e) ∈ md.properties ∧ md.initial = .ok (init, outside) ∧
      toLtl md.c [] true (.name s) = .ok F ∧ toLtl md.c [] false e = .ok f ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        TSat md.c [] (.name s) 0 run → F.All (Valued md.c run) → f.All (Valued md.c run) →
        TSat md.c [] e 0 run := by
  obtain ⟨⟨w, hc⟩, F, hF, hfair⟩ := mkModel_fairness hm hs
  obtain ⟨e, init, outside, f, hxe, hi, hf, hn⟩ := Model.check_holds_tsat hc h hx
  refine ⟨e, init, outside, F, f, hxe, hi, hF, hf, fun run h0 hst hspec hvF hvf => hn run h0 hst ?_ hvf⟩
  have hatom : md.atom = atomOf md.c := by funext a s t; simp [Model.atom, atomOf]
  have hc' : md.c = tie .exec w fuel := hc
  rw [hatom, hc']
  rw [hc'] at hF hvF hspec
  have := (toLtl_sat [] true (.name s) 0 run hF hvF).2 (by simpa using hspec)
  exact fun g hg => conjuncts_sat F this g (hfair g hg)

/-- A violation `ref model` and `ref trace` report is of a lasso that
violates the property, as *Specifying Systems* defines its temporal
operators, where the property's atoms have values along it. -/
theorem Model.validate_violates {md : Model} {O w n} (hc : md.c = tie O w n) {trace : List State} {j : Nat}
    {e : Expr} (hv : md.validate trace (some j) (some e) true = .ok true) :
    ∃ (hj : j < trace.length) (f : Formula), toLtl md.c [] false e = .ok f ∧
      (checked (fun s => md.init.allM (·.holdsInit md.c s)) md.step).Behaves (lasso trace j hj) ∧
      (∀ i (hi : i < trace.length), lasso trace j hj i = trace[i]) ∧
      (∀ g ∈ md.fairness, g.Sat (evalAtoms md.atom) (lasso trace j hj)) ∧
      (f.All (Valued md.c (lasso trace j hj)) → ¬ TSat md.c [] e 0 (lasso trace j hj)) := by
  obtain ⟨hj, f, hf, hb, hl, hs⟩ := Model.validate_sound hv
  rw [foldl_and_sat] at hs
  refine ⟨hj, f, hf, hb, hl, hs.2, fun hval ht => ?_⟩
  have hatom : md.atom = atomOf md.c := by funext a s t; simp [Model.atom, atomOf]
  rw [hatom, hc] at hs
  rw [hc] at hf hval ht
  exact Bool.false_ne_true ((toLtl_sat [] false e 0 _ hf hval).1 hs.1 |>.1 ht)

end Ref
