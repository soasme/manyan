import Manyanlib.Ref.Graph
import Manyanlib.Ref.Const

/-!
# What `toLtl`'s formulas and `ref model`'s fairness are made of

Lemmas of the formulas `toLtl` writes: their connectives, their folds,
and the conjuncts of a specification (`mkModel_fairness`). What a
temporal formula means is `tden` (`Manyanlib/Ref/Spec/Temporal.lean`).
-/
namespace Manyanlib.Ref

/-- An atom of a step, as `Model.atom` evaluates it. -/
def atomOf (c : Ctx) (a : Expr × Env) (s t : State) : M Bool := holds c s (some t) a.2 a.1

section
variable {α σ : Type _} {I : α → σ → σ → Bool → Prop} {b : Nat → σ}

theorem Ltl.disj_sat (f g : Ltl α) : (Ltl.disj f g).Sat I b ↔ f.Sat I b ∨ g.Sat I b := by
  unfold Ltl.disj; split <;> simp_all [Ltl.Sat]

end

/-- `R` of the lists' elements, one by one. -/
inductive Pairs {β γ : Type} (R : β → γ → Prop) : List β → List γ → Prop
  | nil : Pairs R [] []
  | cons {x y l r} : R x y → Pairs R l r → Pairs R (x :: l) (y :: r)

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

/-- `WF`, as `toLtl` writes it, `[]<>(~E \/ A)`, is `[]([]E => <>A)`. -/
theorem wf_logic (E A : Nat → Prop) :
    (∀ i, ∃ j, ¬ E (i + j) ∨ A (i + j)) ↔ ∀ i, (∀ j, E (i + j)) → ¬ ∀ j, ¬ A (i + j) := by
  constructor
  · intro h i hE hA
    obtain ⟨j, hj | hj⟩ := h i
    · exact hj (hE j)
    · exact hA j hj
  · intro h i
    refine Classical.byContradiction fun hn => h i (fun j => ?_) fun j hA => hn ⟨j, .inr hA⟩
    exact Classical.byContradiction fun hE => hn ⟨j, .inl hE⟩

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

theorem foldl_and_sat {α σ} {I : α → σ → σ → Bool → Prop} {b : Nat → σ} :
    ∀ (l : List (Ltl α)) (f : Ltl α), (l.foldl .and f).Sat I b ↔ f.Sat I b ∧ ∀ g ∈ l, g.Sat I b
  | [], f => by simp
  | g :: l, f => by rw [List.foldl_cons, foldl_and_sat l]; simp [Ltl.Sat, and_assoc]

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
      ∃ ps, tlcParts md.c [] (.name s) = .ok ps ∧
        ∀ g ∈ md.fairness, ∃ p ∈ ps, ∃ F, toLtl md.c p.2.1 true p.1 p.2.2 = .ok F ∧ g ∈ F.conjuncts := by
  unfold mkModel at h
  simp only [bind, Except.bind, hs, pure, Except.pure] at h
  repeat (split at h <;> try contradiction)
  all_goals (try revert h; split <;> intro h <;> try contradiction)
  all_goals
    cases h
    obtain ⟨ps, hps, hq⟩ := specParts_mem ‹specParts _ _ = _›
    refine ⟨⟨_, rfl⟩, ps, hps, fun g hg => ?_⟩
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hg
    exact hq q (List.mem_filter.1 hq').1


/-! ## What `CASE` of guards that change is, as formulas -/

section Case
variable {σ : Type _} {I : Expr × Env → σ → σ → Bool → Prop} {b : Nat → σ}

theorem pand_sat (pos : Bool) (f g : Formula) :
    (Ltl.pand pos f g).Sat I b ↔ if pos then (f.Sat I b ∧ g.Sat I b) else (f.Sat I b ∨ g.Sat I b) := by
  cases pos <;> simp [Ltl.pand, Ltl.conj_sat, Ltl.disj_sat]

theorem por_sat (pos : Bool) (f g : Formula) :
    (Ltl.por pos f g).Sat I b ↔ if pos then (f.Sat I b ∨ g.Sat I b) else (f.Sat I b ∧ g.Sat I b) := by
  cases pos <;> simp [Ltl.por, Ltl.conj_sat, Ltl.disj_sat]

theorem rand_sat (pos : Bool) (f g : Formula) :
    (Ltl.rand pos f g).Sat I b ↔ if pos then (f.Sat I b ∧ g.Sat I b) else (f.Sat I b ∨ g.Sat I b) := by
  cases pos <;> rfl

theorem ror_sat (pos : Bool) (f g : Formula) :
    (Ltl.ror pos f g).Sat I b ↔ if pos then (f.Sat I b ∨ g.Sat I b) else (f.Sat I b ∧ g.Sat I b) := by
  cases pos <;> rfl

/-- `CASE`'s value, the first true guard's arm, else `OTHER` `o`, of guards and
arms as propositions. -/
def caseFirst : List (Prop × Prop) → Prop → Prop
  | [], o => o
  | (g, a) :: gs, o => (g ∧ a) ∨ (¬ g ∧ caseFirst gs o)

/-- What `caseFormula` writes holds just where the guards and arms are those
of `caseFirst`. -/
theorem caseFormula_sat {c : Ctx} {ρ : Env} {G A : Expr → Prop} {O : Prop} (pos : Bool) {o : Formula}
    (ho : o.Sat I b ↔ (O ↔ pos = true))
    {arms : List (Expr × Expr)} {fs : List Formula} (hp : Pairs (fun q f => f.Sat I b ↔ (A q.2 ↔ pos = true)) arms fs)
    (hg : ∀ (p : Bool), ∀ q ∈ arms, (leaf c ρ p q.1).Sat I b ↔ (G q.1 ↔ p = true)) :
    (caseFormula c ρ pos arms fs o).Sat I b ↔ (caseFirst (arms.map fun q => (G q.1, A q.2)) O ↔ pos = true) := by
  revert hg
  induction hp with
  | nil => intro _; simpa [caseFormula, caseFirst] using ho
  | @cons q f arms fs hf hp ih =>
    intro hg
    obtain ⟨g, a⟩ := q
    have ih := ih fun p q hq => hg p q (.tail _ hq)
    have hg1 : (leaf c ρ pos g).Sat I b ↔ (G g ↔ pos = true) := hg pos (g, a) (.head _)
    have hg2 : (leaf c ρ (!pos) g).Sat I b ↔ (G g ↔ (!pos) = true) := hg (!pos) (g, a) (.head _)
    have hf' : f.Sat I b ↔ (A a ↔ pos = true) := hf
    rw [caseFormula, por_sat, pand_sat, pand_sat, hg1, hg2, hf', ih]
    simp only [List.map_cons, caseFirst]
    generalize caseFirst (arms.map fun q => (G q.1, A q.2)) O = C
    cases pos <;> by_cases h1 : G g <;> by_cases h2 : A a <;> by_cases h4 : C <;> simp_all

/-- Where the guards of a `CASE` leave no value open: the first guard that
holds has every later one that holds say the same arm, or none holds and
there is an `OTHER` (`other`). -/
def SettledE (G : Expr → Prop) : List (Expr × Expr) → Bool → Prop
  | [], other => other = true
  | (g, a) :: arms, other => (G g ∧ ∀ q ∈ arms, ¬ q.2.same a = true → ¬ G q.1) ∨ (¬ G g ∧ SettledE G arms other)

/-- What `settledF` writes holds just where the guards leave no value open. -/
theorem settledF_sat {c : Ctx} {ρ : Env} {G : Expr → Prop} (pos other : Bool) :
    ∀ {arms : List (Expr × Expr)}, (∀ (p : Bool), ∀ q ∈ arms, (leaf c ρ p q.1).Sat I b ↔ (G q.1 ↔ p = true)) →
      ((settledF c ρ other pos arms).Sat I b ↔ (SettledE G arms other ↔ pos = true))
  | [], _ => by cases pos <;> cases other <;> simp [settledF, SettledE, Ltl.Sat]
  | (g, a) :: arms, hg => by
    have ih := settledF_sat (c := c) (ρ := ρ) (G := G) pos other (arms := arms) fun p q hq => hg p q (.tail _ hq)
    have hg1 : (leaf c ρ pos g).Sat I b ↔ (G g ↔ pos = true) := hg pos (g, a) (.head _)
    have hg2 : (leaf c ρ (!pos) g).Sat I b ↔ (G g ↔ (!pos) = true) := hg (!pos) (g, a) (.head _)
    -- the later guards that disagree with `a`, as a formula
    have hN : ∀ l : List (Expr × Expr), (∀ q ∈ l, q ∈ arms) →
        ((l.foldr (fun q r => if q.2.same a then r else Ltl.rand pos (leaf c ρ (!pos) q.1) r)
          (if pos then Ltl.tt else Ltl.ff)).Sat I b ↔ ((∀ q ∈ l, ¬ q.2.same a = true → ¬ G q.1) ↔ pos = true)) := by
      intro l
      induction l with
      | nil => intro _; cases pos <;> simp [Ltl.Sat]
      | cons q l ih =>
        intro hl
        have ih := ih fun x hx => hl x (.tail _ hx)
        have hq := hg (!pos) q (.tail _ (hl q (.head _)))
        simp only [List.foldr_cons]
        by_cases hs : q.2.same a = true
        · simp only [hs, ite_true, ih, List.mem_cons, forall_eq_or_imp]; simp
        · simp only [hs, Bool.false_eq_true, ite_false, rand_sat, hq, ih, List.mem_cons, forall_eq_or_imp]
          cases pos <;> by_cases h1 : G q.1 <;> by_cases h2 : ∀ x ∈ l, ¬ x.2.same a = true → ¬ G x.1 <;> simp_all
    have hn := hN arms fun q hq => hq
    unfold settledF
    rw [ror_sat, rand_sat, rand_sat, hg1, hg2, hn, ih]
    simp only [SettledE]
    generalize (∀ q ∈ arms, ¬ q.2.same a = true → ¬ G q.1) = N
    generalize SettledE G arms other = C
    cases pos <;> by_cases h1 : G g <;> by_cases h3 : N <;> by_cases h4 : C <;> simp_all


/-- The atoms of a part, `leaf`, are those of either polarity. -/
theorem leaf_all {P : Expr × Env → Prop} {c : Ctx} {ρ : Env} {e : Expr} (p q : Bool) :
    (leaf c ρ p e).All P ↔ (leaf c ρ q e).All P := by
  unfold leaf; cases constBool c ρ e with
  | none => rfl
  | some v => simp only []; split <;> split <;> simp [Ltl.All]

theorem rand_all {P : Expr × Env → Prop} (pos : Bool) (f g : Formula) :
    (Ltl.rand pos f g).All P ↔ f.All P ∧ g.All P := by cases pos <;> rfl

theorem ror_all {P : Expr × Env → Prop} (pos : Bool) (f g : Formula) :
    (Ltl.ror pos f g).All P ↔ f.All P ∧ g.All P := by cases pos <;> rfl

theorem agree_all {P : Expr × Env → Prop} {c : Ctx} {ρ : Env} (pos : Bool) (a : Expr) (init : Formula) :
    ∀ l : List (Expr × Expr), (l.foldr (fun q r => if q.2.same a then r else Ltl.rand pos (leaf c ρ (!pos) q.1) r) init).All P ↔
        init.All P ∧ ∀ q ∈ l, ¬ q.2.same a = true → (leaf c ρ true q.1).All P
  | [] => by simp
  | q :: l => by
    have ih := agree_all (P := P) (c := c) (ρ := ρ) pos a init l
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp]
    by_cases hs : q.2.same a = true
    · simp [hs, ih]
    · simp only [hs, Bool.false_eq_true, ite_false]
      rw [rand_all, ih, leaf_all (!pos) true]
      simp only [hs, not_false_eq_true, forall_const]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

/-- A formula that reads the guards of a `CASE` reads each of them: those of
`settledF` are those of the arms. -/
theorem settledF_all {P : Expr × Env → Prop} {c : Ctx} {ρ : Env} (other pos : Bool) :
    ∀ arms : List (Expr × Expr), (settledF c ρ other pos arms).All P ↔ ∀ q ∈ arms, (leaf c ρ true q.1).All P
  | [] => by simp [settledF]; split <;> simp [Ltl.All]
  | (g, a) :: arms => by
    have ih := settledF_all (c := c) (ρ := ρ) (P := P) other pos arms
    unfold settledF
    rw [ror_all, rand_all, rand_all, agree_all, ih, leaf_all pos true, leaf_all (!pos) true]
    simp only [List.mem_cons, forall_eq_or_imp]
    have : (if pos then Ltl.tt else Ltl.ff : Formula).All P := by cases pos <;> simp [Ltl.All]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, -, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h4⟩; exact ⟨⟨h1, this, fun q hq _ => h4 q hq⟩, h1, h4⟩


/-- A guard holds of a step, as `atom` evaluates it where it is not of constant level. -/
def Guard (c : Ctx) (ρ : Env) (atom : Expr × Env → State → State → M Bool) (s t : State) (e : Expr) : Prop :=
  match constBool c ρ e with
  | some v => v = true
  | none => atom (e, ρ) s t = .ok true

/-- A part, `leaf`, holds of a step as its guard does, where `atom` evaluates its atom there. -/
theorem leaf_sat_eval {atom : Expr × Env → State → State → M Bool} {c : Ctx} {ρ : Env} {e : Expr} {b : Nat → State}
    (hv : (leaf c ρ true e).All (fun a => ∃ v, atom a (b 0) (b 1) = .ok v)) (p : Bool) :
    (leaf c ρ p e).Sat (evalAtoms atom) b ↔ (Guard c ρ atom (b 0) (b 1) e ↔ p = true) := by
  unfold leaf at hv ⊢
  unfold Guard
  cases hc : constBool c ρ e with
  | none =>
    simp only [hc, Ltl.All] at hv ⊢
    obtain ⟨v, hv⟩ := hv
    simp only [Ltl.Sat, evalAtoms, hv]
    cases v <;> cases p <;> simp
  | some v =>
    simp only [hc]
    cases v <;> cases p <;> simp [Ltl.Sat]

/-- Where the search finds no run that reaches a step where a `CASE`'s guards leave a value
open, each guard evaluates at each step of each run, and they leave none open there. -/
theorem Graph.settledAt_sound {md : Model} {levels outside} (hx : md.explore = .ok (levels, outside))
    {ρ : Env} {arms : List (Expr × Expr)} {other : Bool} (h : Graph.settledAt md.c (graph levels) ρ arms other = .ok true) :
    ∃ init, md.initial = .ok (init, outside) ∧
      ∀ run : Nat → State, run 0 ∈ init → (∀ k, (searched md.successors init).step (run k) (run (k + 1))) →
        (settledF md.c ρ other true arms).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) ∧
        ∀ k, (settledF md.c ρ other true arms).Sat (evalAtoms md.atom) (fun i => run (k + i)) := by
  unfold Graph.settledAt at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next r hr =>
  simp only [pure, Except.pure, Except.ok.injEq] at h
  cases r with
  | some => cases h
  | none =>
  obtain ⟨init, hi, hn⟩ := Model.unsat_run hx hr
  refine ⟨init, hi, fun run h0 hs => ?_⟩
  obtain ⟨hall, hsat⟩ := hn run h0 hs
  have hall' : (settledF md.c ρ other true arms).All (fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) := by
    rw [settledF_all]; exact (settledF_all (P := fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) other false arms).1 hall
  refine ⟨hall', fun k => ?_⟩
  have hl : ∀ q ∈ arms, (leaf md.c ρ true q.1).All (fun a => ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) := by
    intro q hq
    have := ((settledF_all (P := fun a => ∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) other true arms).1 hall' q hq)
    exact (by
      generalize leaf md.c ρ true q.1 = f at this ⊢
      induction f with
      | atom a _ => exact this k
      | tt => trivial
      | ff => trivial
      | and f g hf hg => exact ⟨hf this.1, hg this.2⟩
      | or f g hf hg => exact ⟨hf this.1, hg this.2⟩
      | always f hf => exact hf this
      | eventually f hf => exact hf this)
  have hg : ∀ p : Bool, ∀ q ∈ arms, (leaf md.c ρ p q.1).Sat (evalAtoms md.atom) (fun i => run (k + i)) ↔
      (Guard md.c ρ md.atom (run k) (run (k + 1)) q.1 ↔ p = true) := fun p q hq =>
    leaf_sat_eval (b := fun i => run (k + i)) (hl q hq) p
  have h1 := settledF_sat (I := evalAtoms md.atom) (b := fun i => run (k + i)) (c := md.c) (ρ := ρ)
    (G := Guard md.c ρ md.atom (run k) (run (k + 1))) false other (arms := arms) (fun p q hq => by
      have := hg p q hq; exact this)
  have h2 := settledF_sat (I := evalAtoms md.atom) (b := fun i => run (k + i)) (c := md.c) (ρ := ρ)
    (G := Guard md.c ρ md.atom (run k) (run (k + 1))) true other (arms := arms) (fun p q hq => by
      have := hg p q hq; exact this)
  have hno : ¬ (settledF md.c ρ other false arms).Sat (evalAtoms md.atom) (fun i => run (k + i)) := fun hs' =>
    hsat ⟨k, hs'⟩
  rw [h2]
  rw [h1] at hno
  simpa using hno

end Case

end Manyanlib.Ref
