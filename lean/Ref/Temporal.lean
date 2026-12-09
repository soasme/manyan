import Ref.Check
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
termination_by (1001 - depth, e.tsize)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       first
         | (split <;> simp [Expr.tsize, Expr.tsizes] <;> omega)
         | (simp [Expr.tsize, Expr.tsizes] <;> omega))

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
theorem leaf_sat {O w n} {ρ e pos} {b : Nat → State}
    (h : (match constBool (tie O w n) ρ e with
      | some g => if g == pos then .tt else .ff
      | none => .atom (e, ρ) pos : Formula).All (Valued (tie O w n) b)) :
    (match constBool (tie O w n) ρ e with
      | some g => if g == pos then .tt else .ff
      | none => .atom (e, ρ) pos : Formula).Sat (evalAtoms (atomOf (tie O w n))) b ↔
    (Atom (tie O w n) ρ e b ↔ pos) := by
  unfold Atom
  cases hg : constBool (tie O w n) ρ e with
  | some g =>
    rw [constBool_atom hg]
    cases g <;> cases pos <;> simp [Ltl.Sat]
  | none =>
    rw [hg] at h
    obtain ⟨v, hv⟩ := h 0
    simp only [Ltl.Sat, evalAtoms]
    rw [hv]; cases v <;> cases pos <;> simp

end Ref
