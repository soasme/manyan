import Ref.Twin
import Ref.Canon

/-!
# A fragment: sets of atoms

The evaluator's answers for a fragment of the language, by induction
over its expressions. The fragment (`Den`) is names bound to sets of
atoms and `\cup`, `\cap` and `\` of the fragment; a name's set may be
enumerated or kept unevaluated, as `{1, 2}` or `{x \in 1..9 : x < 3}`.
Its theorem (`Den.atoms`): where such an expression has a value, at any
depth, the value is a set of atoms with membership decided from some
depth on (`Atoms`), with the members its denotation gives. So, where
the evaluator answers, `\in`, `\subseteq` and `=` of such values
answer by their denotations (`Atoms.mem`, `Atoms.subseteq`,
`Atoms.equal`), and an expression over two environments of twins has
values `=` to each other (`Den.twins`).

Answers lift with depth (`ok_le`, by `tie_mono`): an answer at one depth
is the answer at every deeper one, so an operator's arguments, each
decided from its own depth on, are decided together deep enough.
-/
namespace Ref

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- An answer at one depth is the answer at every deeper one. -/
theorem ok_le {α} {f : Ctx → M α}
    (hf : ∀ k, Refines (f (tie (.classical χ) w k)) (f (tie (.classical χ) w (k + 1))))
    {j k a} (hjk : j ≤ k) (h : f (tie (.classical χ) w j) = .ok a) : f (tie (.classical χ) w k) = .ok a := by
  induction hjk with
  | refl => exact h
  | @step m _ ih => have := hf m; rw [ih] at this; exact this

theorem strict2_le {o A B j k R} (hjk : j ≤ k) (h : (tie (.classical χ) w j).strict2 o A B = .ok R) :
    (tie (.classical χ) w k).strict2 o A B = .ok R :=
  ok_le (f := (·.strict2 o A B)) (fun k => Ctx.strict2_rel (tie_mono _ w (mono_classical χ) k) o A B) hjk h

variable (χ w) in
/-- `S` is a set of atoms, those `P` holds of, with membership decided
from some depth on. -/
def Atoms (S : Val) (P : Val → Prop) : Prop :=
  ∃ x d, (∀ v, v ∈ x ↔ P v) ∧ DAtomSet (tie (.classical χ) w d) S x

theorem Atoms.cup {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) {m R}
    (h : (tie (.classical χ) w m).strict2 "\\cup" A B = .ok R) : Atoms χ w R fun v => P v ∨ Q v := by
  obtain ⟨x, d, hx, hA⟩ := hA
  obtain ⟨y, e, hy, hB⟩ := hB
  obtain ⟨z, hz, hm⟩ := cup_dAtomSet (n := m + d + e) (hA.le (by omega)) (hB.le (by omega))
    (strict2_le (by omega) h)
  exact ⟨z, _, fun v => by rw [hm, hx, hy], hz⟩

theorem Atoms.cap {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) {m R}
    (h : (tie (.classical χ) w m).strict2 "\\cap" A B = .ok R) : Atoms χ w R fun v => P v ∧ Q v := by
  obtain ⟨x, d, hx, hA⟩ := hA
  obtain ⟨y, e, hy, hB⟩ := hB
  obtain ⟨z, hz, hm⟩ := cap_dAtomSet (n := m + d + e) (hA.le (by omega)) (hB.le (by omega))
    (strict2_le (by omega) h)
  exact ⟨z, _, fun v => by rw [hm, hx, hy], hz⟩

theorem Atoms.diff {A B P Q} (hA : Atoms χ w A P) (hB : Atoms χ w B Q) {m R}
    (h : (tie (.classical χ) w m).strict2 "\\" A B = .ok R) : Atoms χ w R fun v => P v ∧ ¬ Q v := by
  obtain ⟨x, d, hx, hA⟩ := hA
  obtain ⟨y, e, hy, hB⟩ := hB
  obtain ⟨z, hz, hm⟩ := diff_dAtomSet (n := m + d + e) (hA.le (by omega)) (hB.le (by omega))
    (strict2_le (by omega) h)
  exact ⟨z, _, fun v => by rw [hm, hx, hy], hz⟩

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
  obtain ⟨x, d, hx, hS⟩ := h
  cases S with
  | set l =>
    cases hS.1.2.2.2.1 l rfl
    have hl := hS.1.1
    rw [canon_set]
    exact ⟨_, 2, fun v => by rw [mem_canon_atoms hl, hx],
      dAtomSet_set (n := 0) fun u hu => hl u ((mem_canon_atoms hl u).1 hu)⟩
  | lazy s => unfold Val.canon; exact ⟨x, d, hx, hS⟩
  | _ => cases hS.1.2.1

theorem Atoms.isSet {S P} (h : Atoms χ w S P) : S.isSet := by
  obtain ⟨_, _, _, h⟩ := h; exact h.1.2.1

theorem force_set (c : Ctx) {S : Val} (h : S.isSet) : c.force S = pure S := by
  unfold Ctx.force; split
  · simp [Val.isSet] at h
  · rfl

/-- `o` is TLA⁺'s, not a definition's. -/
def Builtin (w : World) (ρ : Env) (o : String) : Prop := ρ.lookup o = none ∧ w.defs.lookup o = none

/-- A built-in operator of two arguments, one level deeper than they. -/
theorem sem_op2 {ρ o a b n σ R} (hl : Builtin w ρ o) (ho : o = "\\cup" ∨ o = "\\cap" ∨ o = "\\")
    (h : sem (.classical χ) w (n + 1) σ ρ (.op o [a, b]) = .ok R) :
    ∃ A B, sem (.classical χ) w n σ ρ a = .ok A ∧ sem (.classical χ) w n σ ρ b = .ok B ∧
      (do let A ← (tie (.classical χ) w n).force A; let B ← (tie (.classical χ) w n).force B
          Val.canon <$> (tie (.classical χ) w n).strict o [A, B]) = .ok R := by
  have hl' : (tie (.classical χ) w n).lookup ρ o = none := by
    unfold Ctx.lookup; rw [tie_w, hl.1, hl.2]; rfl
  simp only [sem, tie_ev, Ctx.eval] at h
  unfold Ctx.op at h
  rw [hl'] at h
  rcases ho with rfl | rfl | rfl <;> simp [Ctx.op.strictOp] at h
  all_goals
    cases ea : sem (.classical χ) w n σ ρ a with
    | error => simp only [sem] at ea; rw [ea] at h; cases h
    | ok A =>
      cases eb : sem (.classical χ) w n σ ρ b with
      | error => simp only [sem] at ea eb; rw [ea, eb] at h; cases h
      | ok B => simp only [sem] at ea eb; rw [ea, eb] at h; exact ⟨A, B, rfl, rfl, h⟩

variable (χ w) in
/-- The fragment of sets of atoms: names bound to them, and `\cup`,
`\cap` and `\` of the fragment; `P` holds of the members. -/
inductive Den (ρ : Env) : Expr → (Val → Prop) → Prop
  | name {x V P} : ρ.lookup x = some (.val V) → Atoms χ w V P → Den ρ (.name x) P
  | cup {a b P Q} : Builtin w ρ "\\cup" → Den ρ a P → Den ρ b Q →
      Den ρ (.op "\\cup" [a, b]) fun v => P v ∨ Q v
  | cap {a b P Q} : Builtin w ρ "\\cap" → Den ρ a P → Den ρ b Q →
      Den ρ (.op "\\cap" [a, b]) fun v => P v ∧ Q v
  | diff {a b P Q} : Builtin w ρ "\\" → Den ρ a P → Den ρ b Q →
      Den ρ (.op "\\" [a, b]) fun v => P v ∧ ¬ Q v

theorem map_ok {α β} {f : α → β} {m : M α} {b} (h : f <$> m = .ok b) : ∃ a, m = .ok a ∧ b = f a := by
  cases m with
  | error => cases h
  | ok a => exact ⟨a, rfl, (Except.ok.inj h).symm⟩

theorem op2_atoms {ρ o a b P Q} {T : Val → Prop} (hl : Builtin w ρ o)
    (ho : o = "\\cup" ∨ o = "\\cap" ∨ o = "\\")
    (ha : ∀ {n σ R}, sem (.classical χ) w n σ ρ a = .ok R → Atoms χ w R P)
    (hb : ∀ {n σ R}, sem (.classical χ) w n σ ρ b = .ok R → Atoms χ w R Q)
    (hop : ∀ {A B m R}, Atoms χ w A P → Atoms χ w B Q →
      (tie (.classical χ) w m).strict2 o A B = .ok R → Atoms χ w R T) :
    ∀ {n σ R}, sem (.classical χ) w n σ ρ (.op o [a, b]) = .ok R → Atoms χ w R T
  | 0, _, _, h => by cases h
  | n + 1, σ, R, h => by
    obtain ⟨A, B, ea, eb, h⟩ := sem_op2 hl ho h
    have hA := ha ea
    have hB := hb eb
    rw [force_set _ hA.isSet, force_set _ hB.isSet] at h
    have : (tie (.classical χ) w n).strict o [A, B] = (tie (.classical χ) w n).strict2 o A B := by
      rcases ho with rfl | rfl | rfl <;> rfl
    simp only [pure_bind, this] at h
    obtain ⟨R', e, rfl⟩ := map_ok h
    exact (hop hA hB e).canon

/-- An expression of the fragment, where it has a value, is a set of atoms
with membership decided from some depth on: those `P` holds of. -/
theorem Den.atoms {ρ e P} (h : Den χ w ρ e P) :
    ∀ {n σ R}, sem (.classical χ) w n σ ρ e = .ok R → Atoms χ w R P := by
  induction h with
  | name hx hV =>
    intro n σ R hR
    cases n with
    | zero => cases hR
    | succ n =>
      simp only [sem, tie_ev, Ctx.eval, Ctx.lookup, hx] at hR
      obtain ⟨_, e, rfl⟩ := map_ok hR
      cases e
      exact hV.canon
  | cup hl _ _ iha ihb => exact op2_atoms hl (.inl rfl) iha ihb fun hA hB h => hA.cup hB h
  | cap hl _ _ iha ihb => exact op2_atoms hl (.inr (.inl rfl)) iha ihb fun hA hB h => hA.cap hB h
  | diff hl _ _ iha ihb => exact op2_atoms hl (.inr (.inr rfl)) iha ihb fun hA hB h => hA.diff hB h

/-! ## Where the evaluator answers -/

theorem Atoms.mem {S P} (hS : Atoms χ w S P) {k v b} (h : (tie (.classical χ) w k).mem v S = .ok b) :
    b = true ↔ P v := by
  obtain ⟨x, d, hx, hS⟩ := hS
  have h' := ok_le (f := (·.mem v S)) (fun k => (tie_mono _ w (mono_classical χ) k).mem v S)
    (Nat.le_add_right k d) h
  obtain ⟨b', hb, hiff⟩ := (hS.le (Nat.le_add_left d k)).mem v
  rw [h', Except.ok.injEq] at hb
  rw [hb, hiff, hx]

open Classical in
theorem Atoms.subseteq {S T P Q} (hS : Atoms χ w S P) (hT : Atoms χ w T Q) {k b}
    (h : (tie (.classical χ) w k).subseteq S T = .ok b) : b = decide (∀ v, P v → Q v) := by
  obtain ⟨x, d, hx, hS⟩ := hS
  obtain ⟨y, e, hy, hT⟩ := hT
  have h' := ok_le (f := (·.subseteq S T)) (fun k => Ctx.subseteq_rel (tie_mono _ w (mono_classical χ) k) S T)
    (by omega : k ≤ k + d + e) h
  rw [subseteq_atomSet (hS.le (by omega)).1 (hT.le (by omega)).1 h']
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [hx, hy])

open Classical in
theorem Atoms.equal {S T P Q} (hS : Atoms χ w S P) (hT : Atoms χ w T Q) {k b}
    (h : (tie (.classical χ) w k).equal S T = .ok b) : b = decide (∀ v, P v ↔ Q v) := by
  obtain ⟨x, d, hx, hS⟩ := hS
  obtain ⟨y, e, hy, hT⟩ := hT
  have h' := ok_le (f := (·.equal S T)) (fun k => Ctx.equal_rel (tie_mono _ w (mono_classical χ) k) S T)
    (by omega : k ≤ k + d + e) h
  rw [equal_atomSet (hS.le (by omega)).1 (hT.le (by omega)).1 h']
  exact decide_eq_decide.2 (forall_congr' fun v => by rw [hx, hy])

/-- Twins: an expression of the fragment, over two environments whose
names stand for the same atoms however written, has values `=` to each
other, where `=` answers. -/
theorem Den.twins {ρ₁ ρ₂ e P} (h₁ : Den χ w ρ₁ e P) (h₂ : Den χ w ρ₂ e P) {n₁ n₂ σ₁ σ₂ R₁ R₂}
    (e₁ : sem (.classical χ) w n₁ σ₁ ρ₁ e = .ok R₁) (e₂ : sem (.classical χ) w n₂ σ₂ ρ₂ e = .ok R₂)
    {k b} (h : (tie (.classical χ) w k).equal R₁ R₂ = .ok b) : b = true := by
  rw [(h₁.atoms e₁).equal (h₂.atoms e₂) h]; simp


end

end Ref
