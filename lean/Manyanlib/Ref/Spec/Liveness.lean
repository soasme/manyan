import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Context

/-! # Liveness: WF1

*Specifying Systems* §8.9.1, as TLAPS has it: of an action `A` weakly
fair in a specification of next-state action `N`,

    P /\ [N]_v => P' \/ Q'
    P /\ <<N /\ A>>_v => Q'
    P => ENABLED <<A>>_v
    ------------------------------
    [][N]_v /\ WF_v(A) => (P ~> Q)

of the behaviors `b` of `[N]_v`'s steps: `WF_v(A)` of `b` being §8.4's
`[]<>~ENABLED <<A>>_v \/ []<><<A>>_v`, and `P ~> Q` that each state of `P`
has one of `Q` at or after it. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

/-- `WF_v(A)` of the behavior `b`: if `<<A>>_v` is enabled from some
state on, it is taken at or after each. -/
def WF (M : Model U) (A v : Exp U) (b : _root_.Nat → _root_.String → U) : Prop :=
  (∃ i, ∀ j, i ≤ j → M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j))) →
    ∀ i, ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j))

/-- `SF_v(A)` of the behavior `b`: if `<<A>>_v` is enabled at or after each
state, it is taken at or after each. -/
def SF (M : Model U) (A v : Exp U) (b : _root_.Nat → _root_.String → U) : Prop :=
  (∀ i, ∃ j, i ≤ j ∧ M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j))) →
    ∀ i, ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j))

/-- Strong fairness is weak fairness and more. -/
theorem sf_wf {A v : Exp U} {b : _root_.Nat → _root_.String → U} (h : M.SF A v b) : M.WF A v b :=
  fun ⟨i, hi⟩ => h fun k => ⟨max i k, Nat.le_max_right _ _, hi _ (Nat.le_max_left _ _)⟩

/-- `P ~> Q` of the behavior `b`: each state of `P` has one of `Q` at or after it. -/
def LeadsTo (M : Model U) (P Q : Exp U) (b : _root_.Nat → _root_.String → U) : Prop :=
  ∀ i, M.holds (P (stepAt b i)) → ∃ j, i ≤ j ∧ M.holds (Q (stepAt b j))

/-- The rule WF1 and SF1 share: where `P` holds from some state on,
`<<A>>_v` is taken. -/
theorem progress_rule {P Q N A v : Exp U} (hP : StatePred P) (hQ : StatePred Q)
    (h1 : ∀ s t, M.holds (P { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [N, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [P] { cur := s, nxt := t }) ∨ M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "<<A>>_" [fun m => M.conj (N m) (A m), v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.prim "[A]_" [N, v] (stepAt b i)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (P (stepAt b j))) → ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j))) :
    M.LeadsTo P Q b := by
  -- `e'` of a step is `e` of the next
  have next : ∀ {e : Exp U}, StatePred e → ∀ i, M.holds (M.prim "'" [e] (stepAt b i)) ↔ M.holds (e (stepAt b (i + 1))) :=
    fun {e} he i => by
      show M.holds (e { cur := b (i + 1), nxt := b (i + 1), primed := true }) ↔ _
      exact iff_of_eq (congrArg _ (he { cur := b (i + 1), nxt := b (i + 1), primed := true } (stepAt b (i + 1)) rfl))
  intro i hPi
  refine Classical.byContradiction fun hno => ?_
  have nq : ∀ j, i ≤ j → ¬ M.holds (Q (stepAt b j)) := fun j hj hq => hno ⟨j, hj, hq⟩
  have allP : ∀ k, M.holds (P (stepAt b (i + k))) := fun k => by
    induction k with
    | zero => exact hPi
    | succ k ih =>
      rcases h1 _ _ ih (hb (i + k)) with e | e
      · exact (next hP _).1 e
      · exact absurd ((next hQ _).1 e) (nq _ (by omega))
  have allP' : ∀ j, i ≤ j → M.holds (P (stepAt b j)) := fun j hj => by
    have := allP (j - i); rwa [show i + (j - i) = j by omega] at this
  obtain ⟨j, hj, ha⟩ := hfair i allP'
  have hn := hb j
  simp only [prim, holds_conj, holds_disj, holds_not] at ha hn
  have hN : M.holds (N (stepAt b j)) := hn.resolve_right ha.2
  have := h2 _ _ (allP' j hj) (by simp only [prim, holds_conj, holds_not]; exact ⟨⟨hN, ha.1⟩, ha.2⟩)
  exact nq (j + 1) (by omega) ((next hQ _).1 this)

/-- Of `P => ENABLED <<A>>_v` and `WF_v(A)`: `<<A>>_v` is taken where `P` holds from some state on. -/
theorem fair_wf {P A v : Exp U} {b : _root_.Nat → _root_.String → U}
    (h3 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] { cur := s, nxt := t })) (hwf : M.WF A v b) :
    ∀ i, (∀ j, i ≤ j → M.holds (P (stepAt b j))) → ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j)) :=
  fun i hall => hwf ⟨i, fun j hj => h3 _ _ (hall j hj)⟩ i

/-- **SF1**, its premise `P ~> ENABLED <<A>>_v`: `<<A>>_v` is taken where
`P` holds from some state on. -/
theorem fair_sf {P A v : Exp U} {b : _root_.Nat → _root_.String → U}
    (h3 : M.LeadsTo P (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]]) b) (hsf : M.SF A v b) :
    ∀ i, (∀ j, i ≤ j → M.holds (P (stepAt b j))) → ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [A, v] (stepAt b j)) :=
  fun i hall => hsf (fun k => (h3 (max i k) (hall _ (Nat.le_max_left _ _))).imp
    fun _ ⟨hj, he⟩ => ⟨Nat.le_trans (Nat.le_max_right _ _) hj, he⟩) i

/-- **WF1.** -/
theorem wf1_rule {P Q N A v : Exp U} (hP : StatePred P) (hQ : StatePred Q)
    (h1 : ∀ s t, M.holds (P { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [N, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [P] { cur := s, nxt := t }) ∨ M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "<<A>>_" [fun m => M.conj (N m) (A m), v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Q] { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (P { cur := s, nxt := t }) →
      M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.prim "[A]_" [N, v] (stepAt b i)))
    (hwf : M.WF A v b) :
    ∀ i, M.holds (P (stepAt b i)) → ∃ j, i ≤ j ∧ M.holds (Q (stepAt b j)) :=
  progress_rule hP hQ h1 h2 b hb (fair_wf h3 hwf)

/-- WF1 of expressions, read in a scope `ρ` that gives none of the
operators it uses another meaning. -/
theorem wf1_den {ρ : Scope U} {P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"], ρ.lookup o = none)
    (hP : StatePred (M.den ρ P)) (hQ : StatePred (M.den ρ Q))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]], .op "\\/" [.op "'" [P], .op "'" [Q]]])
      { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]], .op "'" [Q]])
      { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (M.den ρ (.op "=>" [P, .op "ENABLED" [.op "<<A>>_" [A, v]]]) { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hwf : M.WF (M.den ρ A) (M.den ρ v) b) :
    ∀ i, M.holds (M.den ρ P (stepAt b i)) → ∃ j, i ≤ j ∧ M.holds (M.den ρ Q (stepAt b j)) := by
  have l1 : ∀ o, ρ.lookup o = none → ∀ a, M.den ρ (.op o [a]) = M.prim o [M.den ρ a] :=
    fun o ho a => by funext m; rw [den, ho]; rfl
  have l2 : ∀ o, ρ.lookup o = none → ∀ a b, M.den ρ (.op o [a, b]) = M.prim o [M.den ρ a, M.den ρ b] :=
    fun o ho a b => by funext m; rw [den, ho]; rfl
  have n : ∀ o, o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"] → ρ.lookup o = none := hρ
  simp only [l1 _ (n "'" (by decide)), l1 _ (n "ENABLED" (by decide)), l2 _ (n "=>" (by decide)),
    l2 _ (n "/\\" (by decide)), l2 _ (n "\\/" (by decide)), l2 _ (n "[A]_" (by decide)),
    l2 _ (n "<<A>>_" (by decide))] at h1 h2 h3 hb
  refine wf1_rule hP hQ (fun s t hp hn => ?_) (fun s t hp ha => ?_) (fun s t hp => ?_) b hb hwf
  · exact holds_disj.1 (holds_imp.1 (h1 s t) (holds_conj.2 ⟨hp, hn⟩))
  · exact holds_imp.1 (h2 s t) (holds_conj.2 ⟨hp, ha⟩)
  · exact holds_imp.1 (h3 s t) hp

/-! ## As the checker reads a temporal formula

The checker's verdicts of temporal properties in a model
(`property_holds_model`) are of `Ltl.Sat`, its atoms read so: an
expression true (`pos`) or false of the step from `s` to `t`. `toLtl`
writes `[]P` as `[]P`, `P ~> Q` as `[](~P \/ <>Q)`, `WF_v(A)` as
`[]<>(~ENABLED <<A>>_v \/ <<A>>_v)` and `SF_v(A)` as
`<>[]~ENABLED <<A>>_v \/ []<><<A>>_v`. The prover's `WF`, `SF` and
`LeadsTo` are those formulas (`wf_sat`, `sf_sat`, `leadsTo_sat`), and
`Spec/ToLtl.lean` proves `toLtl` writes them. -/

/-- An atom: what an expression means of a step, as `property_holds_model` reads one. -/
def stepI (M : Model U) (e : Exp U) (s t : _root_.String → U) (pos : Bool) : Prop :=
  M.holds (e ⟨s, t, false⟩) ↔ pos = true

/-- `[]P`, as `toLtl` writes it. -/
def ltlBox (P : Exp U) : Ltl (Exp U) := .always (.atom P true)

/-- `P ~> Q`, as `toLtl` writes it. -/
def ltlLeadsTo (P Q : Exp U) : Ltl (Exp U) := .always (.or (.atom P false) (.eventually (.atom Q true)))

/-- `WF_v(A)`, as `toLtl` writes it. -/
noncomputable def ltlWF (M : Model U) (A v : Exp U) : Ltl (Exp U) :=
  .always (.eventually (.or (.atom (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]]) false) (.atom (M.prim "<<A>>_" [A, v]) true)))

/-- `SF_v(A)`, as `toLtl` writes it. -/
noncomputable def ltlSF (M : Model U) (A v : Exp U) : Ltl (Exp U) :=
  .or (.eventually (.always (.atom (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]]) false)))
    (.always (.eventually (.atom (M.prim "<<A>>_" [A, v]) true)))

theorem and_sat {f g : Ltl (Exp U)} {b : _root_.Nat → _root_.String → U} :
    (Ltl.and f g).Sat (stepI M) b ↔ f.Sat (stepI M) b ∧ g.Sat (stepI M) b := Iff.rfl

theorem atom_sat {P : Exp U} {b : _root_.Nat → _root_.String → U} :
    (Ltl.atom P true).Sat (stepI M) b ↔ M.holds (P (stepAt b 0)) := by
  simp [Ltl.Sat, stepI, stepAt]

theorem box_sat {P : Exp U} {b : _root_.Nat → _root_.String → U} :
    (ltlBox P).Sat (stepI M) b ↔ ∀ k, M.holds (P (stepAt b k)) := by
  simp [ltlBox, Ltl.Sat, stepI, stepAt]

/-- `[]P` holds of `b`, and `P => Q` is valid: `Q` holds at the first step of `b`. -/
theorem now_of_box {ρ : Scope U} {P Q : Expr} (hρ : ρ.lookup "=>" = none)
    (h : ∀ s t, M.holds (M.den ρ (.op "=>" [P, Q]) { cur := s, nxt := t }))
    {b : _root_.Nat → _root_.String → U} (H : (ltlBox (M.den ρ P)).Sat (stepI M) b) :
    M.holds (M.den ρ Q (stepAt b 0)) := by
  have l : M.den ρ (.op "=>" [P, Q]) (stepAt b 0) = M.prim "=>" [M.den ρ P, M.den ρ Q] (stepAt b 0) := by
    rw [den, hρ]; rfl
  have := h (b 0) (b 1)
  rw [show ({ cur := b 0, nxt := b 1 } : Moment U) = stepAt b 0 from rfl, l] at this
  exact holds_imp.1 this (box_sat.1 H 0)

theorem leadsTo_sat {P Q : Exp U} {b : _root_.Nat → _root_.String → U} :
    (ltlLeadsTo P Q).Sat (stepI M) b ↔ ∀ k, M.holds (P (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (Q (stepAt b j)) := by
  simp only [ltlLeadsTo, Ltl.Sat, stepI, Nat.add_zero, Bool.false_eq_true, iff_false, iff_true]
  refine forall_congr' fun k => ⟨fun h hp => ?_, fun h => ?_⟩
  · rcases h with h | ⟨j, hj⟩
    · exact absurd hp h
    · exact ⟨k + j, Nat.le_add_right _ _, by simpa [stepAt, Nat.add_assoc] using hj⟩
  · by_cases hp : M.holds (P (stepAt b k))
    · obtain ⟨j, hj, hq⟩ := h hp
      refine .inr ⟨j - k, ?_⟩
      have e1 : k + (j - k) = j := Nat.add_sub_cancel' hj
      have e2 : k + (j - k + 1) = j + 1 := by omega
      simpa [stepAt, e1, e2] using hq
    · exact .inl (by simpa [stepAt] using hp)

theorem wf_sat {A v : Exp U} {b : _root_.Nat → _root_.String → U} :
    (ltlWF M A v).Sat (stepI M) b ↔ M.WF A v b := by
  simp only [ltlWF, Ltl.Sat, stepI, Bool.false_eq_true, iff_false, iff_true, WF]
  have e : ∀ i j, (⟨b (i + (j + 0)), b (i + (j + 1)), false⟩ : Moment U) = stepAt b (i + j) := fun i j => by
    simp [stepAt, Nat.add_assoc]
  simp only [e]
  constructor
  · rintro h ⟨i, hi⟩ k
    obtain ⟨j, hj | hj⟩ := h (max i k)
    · exact absurd (hi _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))) hj
    · exact ⟨max i k + j, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _), hj⟩
  · intro h i
    refine Classical.byContradiction fun hn => ?_
    have hall : ∀ j, ¬ ((¬ M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b (i + j)))) ∨
        M.holds (M.prim "<<A>>_" [A, v] (stepAt b (i + j)))) := fun j hj => hn ⟨j, hj⟩
    obtain ⟨j, hj, ha⟩ := h ⟨i, fun j hj => Classical.byContradiction fun he => by
      have := hall (j - i); rw [Nat.add_sub_cancel' hj] at this; exact this (.inl he)⟩ i
    have := hall (j - i); rw [Nat.add_sub_cancel' hj] at this; exact this (.inr ha)

theorem sf_sat {A v : Exp U} {b : _root_.Nat → _root_.String → U} :
    (ltlSF M A v).Sat (stepI M) b ↔ M.SF A v b := by
  simp only [ltlSF, Ltl.Sat, stepI, Bool.false_eq_true, iff_false, iff_true, SF]
  have e : ∀ i j, (⟨b (i + (j + 0)), b (i + (j + 1)), false⟩ : Moment U) = stepAt b (i + j) := fun i j => by
    simp [stepAt, Nat.add_assoc]
  simp only [e]
  constructor
  · rintro (⟨i, hi⟩ | h) hE k
    · obtain ⟨j, hj, he⟩ := hE i
      exact absurd he (by have := hi (j - i); rwa [Nat.add_sub_cancel' hj] at this)
    · obtain ⟨j, hj⟩ := h k
      exact ⟨k + j, Nat.le_add_right _ _, hj⟩
  · intro h
    by_cases hE : ∀ i, ∃ j, i ≤ j ∧ M.holds (M.prim "ENABLED" [M.prim "<<A>>_" [A, v]] (stepAt b j))
    · refine .inr fun i => ?_
      obtain ⟨j, hj, ha⟩ := h hE i
      exact ⟨j - i, by rwa [Nat.add_sub_cancel' hj]⟩
    · refine .inl ?_
      obtain ⟨i, hi⟩ := Classical.not_forall.1 hE
      exact ⟨i, fun j he => hi ⟨i + j, Nat.le_add_right _ _, he⟩⟩

/-- An operator of one argument no definition in `ρ` names: the prelude's. -/
theorem den_prim1 {ρ : Scope U} {o : _root_.String} (ho : ρ.lookup o = none) (a : Expr) :
    M.den ρ (.op o [a]) = M.prim o [M.den ρ a] := by
  funext m; rw [den, ho]; rfl

/-- An operator of two arguments no definition in `ρ` names: the prelude's. -/
theorem den_prim2 {ρ : Scope U} {o : _root_.String} (ho : ρ.lookup o = none) (a b : Expr) :
    M.den ρ (.op o [a, b]) = M.prim o [M.den ρ a, M.den ρ b] := by
  funext m; rw [den, ho]; rfl

/-- The progress rule of expressions, read in a scope `ρ` that gives none
of the operators it uses another meaning. -/
theorem progress_den {ρ : Scope U} {P Q N A v : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"], ρ.lookup o = none)
    (hP : StatePred (M.den ρ P)) (hQ : StatePred (M.den ρ Q))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "[A]_" [N, v]], .op "\\/" [.op "'" [P], .op "'" [Q]]])
      { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [P, .op "<<A>>_" [.op "/\\" [N, A], v]], .op "'" [Q]])
      { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den ρ P (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den ρ A, M.den ρ v] (stepAt b j))) :
    M.LeadsTo (M.den ρ P) (M.den ρ Q) b := by
  have n : ∀ o, o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"] → ρ.lookup o = none := hρ
  simp only [den_prim1 (n "'" (by decide)), den_prim2 (n "=>" (by decide)),
    den_prim2 (n "/\\" (by decide)), den_prim2 (n "\\/" (by decide)), den_prim2 (n "[A]_" (by decide)),
    den_prim2 (n "<<A>>_" (by decide))] at h1 h2 hb
  refine progress_rule hP hQ (fun s t hp hn => ?_) (fun s t hp ha => ?_) b hb hfair
  · exact holds_disj.1 (holds_imp.1 (h1 s t) (holds_conj.2 ⟨hp, hn⟩))
  · exact holds_imp.1 (h2 s t) (holds_conj.2 ⟨hp, ha⟩)

/-! ## Refinement, its safety part

Of an invariant `Inv` of `Init /\ [][N]_v` under which each step of
`[N]_v` is one of `[AN]_w`, and `Init => AInit`: each behavior of
`Init /\ [][N]_v` is one of `AInit /\ [][AN]_w`. -/

/-- **Refinement.** -/
theorem refine_rule {Init N v Inv AInit AN w : Exp U} (hI : StatePred Inv)
    (h1 : ∀ s t, M.holds (Init { cur := s, nxt := t }) → M.holds (AInit { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (Init { cur := s, nxt := t }) → M.holds (Inv { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [N, v] { cur := s, nxt := t }) →
      M.holds (M.prim "'" [Inv] { cur := s, nxt := t }))
    (h4 : ∀ s t, M.holds (Inv { cur := s, nxt := t }) → M.holds (M.prim "[A]_" [N, v] { cur := s, nxt := t }) →
      M.holds (M.prim "[A]_" [AN, w] { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.prim "[A]_" [N, v] (stepAt b i))) :
    M.holds (AInit (stepAt b 0)) ∧ ∀ k, M.holds (M.prim "[A]_" [AN, w] (stepAt b k)) :=
  ⟨h1 _ _ hb0, fun k => h4 _ _ (inv_rule hI h2 h3 (fun _ _ h => h) b hb0 hb k) (hb k)⟩

/-- Refinement of expressions, read in a scope `ρ` that gives none of the
operators it uses another meaning. -/
theorem refine_den {ρ : Scope U} {Init N v Inv AInit AN w : Expr}
    (hρ : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], ρ.lookup o = none) (hI : StatePred (M.den ρ Inv))
    (h1 : ∀ s t, M.holds (M.den ρ (.op "=>" [Init, AInit]) { cur := s, nxt := t }))
    (h2 : ∀ s t, M.holds (M.den ρ (.op "=>" [Init, Inv]) { cur := s, nxt := t }))
    (h3 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [Inv, .op "[A]_" [N, v]], .op "'" [Inv]]) { cur := s, nxt := t }))
    (h4 : ∀ s t, M.holds (M.den ρ (.op "=>" [.op "/\\" [Inv, .op "[A]_" [N, v]], .op "[A]_" [AN, w]])
      { cur := s, nxt := t }))
    (b : _root_.Nat → _root_.String → U) (hb0 : M.holds (M.den ρ Init (stepAt b 0)))
    (hb : ∀ i, M.holds (M.den ρ (.op "[A]_" [N, v]) (stepAt b i))) :
    M.holds (M.den ρ AInit (stepAt b 0)) ∧ ∀ k, M.holds (M.den ρ (.op "[A]_" [AN, w]) (stepAt b k)) := by
  have l1 : ∀ o, ρ.lookup o = none → ∀ a, M.den ρ (.op o [a]) = M.prim o [M.den ρ a] :=
    fun o ho a => by funext m; rw [den, ho]; rfl
  have l2 : ∀ o, ρ.lookup o = none → ∀ a b, M.den ρ (.op o [a, b]) = M.prim o [M.den ρ a, M.den ρ b] :=
    fun o ho a b => by funext m; rw [den, ho]; rfl
  have n : ∀ o, o ∈ ["=>", "/\\", "'", "[A]_"] → ρ.lookup o = none := hρ
  simp only [l1 _ (n "'" (by decide)), l2 _ (n "=>" (by decide)), l2 _ (n "/\\" (by decide)),
    l2 _ (n "[A]_" (by decide))] at h1 h2 h3 h4 hb ⊢
  exact refine_rule hI (fun s t h => holds_imp.1 (h1 s t) h) (fun s t h => holds_imp.1 (h2 s t) h)
    (fun s t hi hn => holds_imp.1 (h3 s t) (holds_conj.2 ⟨hi, hn⟩))
    (fun s t hi hn => holds_imp.1 (h4 s t) (holds_conj.2 ⟨hi, hn⟩)) b hb0 hb

/-- `\A x \in s : b` (`\A x : b`, `s` being `$any`). -/
theorem holds_den_all {ρ : Scope U} {x : _root_.String} {s b : Expr} {m : Moment U} :
    M.holds (M.den ρ (.bind .all x s b) m) ↔
      ∀ u, (s ≠ .name "$any" → M.holds (M.mem u (M.den ρ s m))) →
        M.holds (M.den ((x, .exp fun _ => u) :: ρ) b m) := by
  by_cases hs : s = .name "$any"
  · subst hs; conv => lhs; unfold den
    simp only [↓reduceIte, holds_All]
    exact ⟨fun h u _ => h u, fun h u => h u fun h => absurd rfl h⟩
  · have e : (match s with | .name "$any" => true | _ => false) = false := by split <;> simp_all
    conv => lhs; unfold den
    simp only [e, Bool.false_eq_true, ↓reduceIte, holds_bAll]
    exact ⟨fun h u hu => h u (hu hs), fun h u hu => h u fun _ => hu⟩

/-- Modus ponens of a context: what it assumes, `A => G` and `A` give `G`. -/
theorem closeE_mp {hs : List Hyp} {ρ : Scope U} {A G : Expr} (hρ : ρ.lookup "=>" = none)
    (hx : ∀ x s, Hyp.new x s ∈ hs → x ≠ "=>") (m : Moment U)
    (h1 : M.holds (M.den ρ (closeE hs (.op "=>" [A, G])) m))
    (h2 : M.holds (M.den ρ (closeE hs A) m)) : M.holds (M.den ρ (closeE hs G) m) := by
  induction hs generalizing ρ with
  | nil =>
    simp only [closeE] at h1 h2 ⊢
    rw [den_prim2 hρ] at h1; exact holds_imp.1 h1 h2
  | cons h hs ih =>
    have hx1 : ∀ x s, Hyp.new x s ∈ hs → x ≠ "=>" := fun x s hm => hx x s (.tail _ hm)
    cases h with
    | fact a =>
      simp only [closeE] at h1 h2 ⊢
      rw [den_prim2 hρ] at h1 h2 ⊢
      exact holds_imp.2 fun ha => ih hρ hx1 (holds_imp.1 h1 ha) (holds_imp.1 h2 ha)
    | new x s =>
      simp only [closeE] at h1 h2 ⊢
      have hx' : x ≠ "=>" := hx x s (.head _)
      have hρ' : ∀ u : Exp U, (((x, Meaning.exp u) :: ρ) : Scope U).lookup "=>" = none := fun u => by
        have : (("=>" : _root_.String) == x) = false := by simpa using Ne.symm hx'
        simp only [List.lookup, this, hρ]
      rw [holds_den_all] at h1 h2 ⊢
      exact fun u hu => ih (hρ' _) hx1 (h1 u hu) (h2 u hu)

/-- `a => a`, of a context. -/
theorem closeE_imp_self {hs : List Hyp} {ρ : Scope U} {a : Expr} (hρ : ρ.lookup "=>" = none)
    (hx : ∀ x s, Hyp.new x s ∈ hs → x ≠ "=>") (m : Moment U) :
    M.holds (M.den ρ (closeE hs (.op "=>" [a, a])) m) := by
  induction hs generalizing ρ with
  | nil => simp only [closeE]; rw [den_prim2 hρ]; exact holds_imp.2 id
  | cons h hs ih =>
    have hx1 : ∀ x s, Hyp.new x s ∈ hs → x ≠ "=>" := fun x s hm => hx x s (.tail _ hm)
    cases h with
    | fact b => simp only [closeE]; rw [den_prim2 hρ]; exact holds_imp.2 fun _ => ih hρ hx1
    | new x s =>
      simp only [closeE]
      have hx' : x ≠ "=>" := hx x s (.head _)
      have hρ' : ∀ u : Exp U, (((x, Meaning.exp u) :: ρ) : Scope U).lookup "=>" = none := fun u => by
        have : (("=>" : _root_.String) == x) = false := by simpa using Ne.symm hx'
        simp only [List.lookup, this, hρ]
      exact holds_den_all.2 fun u _ => ih (hρ' _) hx1

end Manyanlib.Ref.Spec.Model
