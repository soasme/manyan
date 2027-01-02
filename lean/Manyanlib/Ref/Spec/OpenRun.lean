import Manyanlib.Ref.OpenCheck
import Manyanlib.Ref.Spec.TemporalRun
import Manyanlib.Ref.Spec.Laws

/-!
# `F -+-> G` of a model's behaviors

`While.check` decides `F -+-> G` (`OpenCheck.lean`) of ref's states. Here
what it finds is carried to the behaviors of the specification in every
model of TLAPS's axioms, `F` and `G` read by `tden` (`Spec.Model.WhilePlus`,
`Open.lean`).

What it checks shows `F -+-> G` of any reading of the atoms that agrees
with ref's at the images of ref's states (`Reads`; `whileBy_of_closed`,
`not_whileBy`), and `tden` of `F` and `G` is such a reading
(`parts_tsem`).
-/
namespace Manyanlib.Ref.While
universe u

/-! ## Of any reading of the atoms -/
section
variable {X : Type u}

/-- What `parts` says of a formula, its atoms read by `I`. -/
def SaysBy (I : A → X → X → Prop) (p : List A × List A) (τ : Nat → X) : Prop :=
  (∀ a ∈ p.1, I a (τ 0) (τ 1)) ∧ ∀ a ∈ p.2, ∀ i, I a (τ i) (τ (i + 1))

/-- `Φ` of some behavior of states of `Q` that begins with the first `n`
states of `σ`. -/
def PrefixBy (Q : X → Prop) (Φ : (Nat → X) → Prop) (n : Nat) (σ : Nat → X) : Prop :=
  ∃ τ : Nat → X, (∀ k, Q (τ k)) ∧ (∀ i < n, τ i = σ i) ∧ Φ τ

/-- `σ |= F -+-> G`, `F` and `G` the properties `Φ` and `Ψ`. -/
def WhileBy (Q : X → Prop) (Φ Ψ : (Nat → X) → Prop) (σ : Nat → X) : Prop :=
  (Φ σ → Ψ σ) ∧ ∀ n, PrefixBy Q Φ n σ → PrefixBy Q Ψ (n + 1) σ

/-- `I` reads the atoms `as` as ref does, at the images `img` of ref's
states of `P`: true where ref finds them true, false where false, and a
state predicate ref finds of the state alone, of every next state. -/
structure Reads (c : Ctx) (I : A → X → X → Prop) (P : State → Prop) (img : State → X) (as : List A) : Prop where
  on_ : ∀ a ∈ as, ∀ s t, P s → P t → on c a s t = true → I a (img s) (img t)
  off_ : ∀ a ∈ as, ∀ s t, P s → P t → off c a s t = true → ¬ I a (img s) (img t)
  now : ∀ a ∈ as, ∀ s, P s → ∀ b x, at_ c a s = some b → (I a (img s) x ↔ b = true)

variable {c : Ctx} {I : A → X → X → Prop} {P : State → Prop} {img : State → X} {Q : X → Prop}
  {F G : List A × List A}

theorem Reads.not_false (h : Reads c I P img (F.1 ++ F.2)) {a} (ha : a ∈ F.1 ++ F.2) {s} (hs : P s) {x}
    (hI : I a (img s) x) : at_ c a s ≠ some false := fun e => by
  have := (h.now a ha s hs false x e).1 hI; cases this

/-- Stuttering after the `n`th state satisfies what `Stays` says. -/
theorem saysBy_stutter (hF : Reads c I P img (F.1 ++ F.2)) {σ : Nat → State} (hP : ∀ i, P (σ i)) {n}
    (h : Stays c F σ (n + 1)) : SaysBy I F fun i => img (σ (min i n)) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Nat.add_sub_cancel] at h2 h3
  refine ⟨fun a ha => ?_, fun a ha i => ?_⟩
  · simp only [Nat.zero_min]
    exact (hF.now a (List.mem_append_left _ ha) _ (hP 0) true _ (h1 a ha)).2 rfl
  · by_cases hi : i < n
    · simp only [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left (show i + 1 ≤ n by omega)]
      exact hF.on_ a (List.mem_append_right _ ha) _ _ (hP _) (hP _) (h2 a ha i hi)
    · simp only [Nat.min_eq_right (show n ≤ i by omega), Nat.min_eq_right (show n ≤ i + 1 by omega)]
      exact hF.on_ a (List.mem_append_right _ ha) _ _ (hP _) (hP _) (h3 a ha)

/-- A prefix on which `F` stays and after which `G` fails refutes
`F -+-> G`, however the behavior goes on. -/
theorem not_whileBy (hF : Reads c I P img (F.1 ++ F.2)) (hG : Reads c I P img (G.1 ++ G.2))
    (hQ : ∀ s, P s → Q (img s)) {σ : Nat → State} (hP : ∀ i, P (σ i)) {k : Nat}
    (hFk : match k with
      | 0 => ∃ s, P s ∧ Stays c F (fun _ => s) 1
      | n + 1 => Stays c F σ (n + 1))
    (hGk : Fails c G σ k) : ¬ WhileBy Q (SaysBy I F) (SaysBy I G) fun i => img (σ i) := by
  intro ⟨_, h⟩
  have pF : PrefixBy Q (SaysBy I F) k fun i => img (σ i) := by
    cases k with
    | zero =>
      obtain ⟨s, hs, h⟩ := hFk
      exact ⟨fun _ => img s, fun _ => hQ _ hs, fun i hi => absurd hi (Nat.not_lt_zero _),
        saysBy_stutter (σ := fun _ => s) (n := 0) hF (fun _ => hs) h⟩
    | succ n =>
      exact ⟨_, fun i => hQ _ (hP _), fun i hi => by simp only [Nat.min_eq_left (show i ≤ n by omega)],
        saysBy_stutter hF hP hFk⟩
  obtain ⟨τ, _, heq, g1, g2⟩ := h k pF
  have no : ∀ {a}, a ∈ G.1 ++ G.2 → ∀ {i x}, at_ c a (σ i) = some false → I a (img (σ i)) x → False :=
    fun {a} ha {i x} e hI => by have := (hG.now _ ha _ (hP i) false x e).1 hI; cases this
  rcases hGk with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ | ⟨a, ha, i, hi, e⟩
  · exact no (List.mem_append_left _ ha) e (heq 0 (by omega) ▸ g1 a ha)
  · exact no (List.mem_append_right _ ha) e (heq k (by omega) ▸ g2 a ha k)
  · have := g2 a ha i
    rw [heq i (by omega), heq (i + 1) (by omega)] at this
    exact hG.off_ a (List.mem_append_right _ ha) _ _ (hP _) (hP _) e this

/-- A set of states closed under `F`'s steps shows `F -+-> G` of each run
of `next`. -/
theorem whileBy_of_closed {init : List State} {next : State → List State} {R : State → Prop}
    (hc : Closed c F G init next R) (hF : Reads c I P img (F.1 ++ F.2)) (hG : Reads c I P img (G.1 ++ G.2))
    (hQ : ∀ s, P s → Q (img s)) {r : Nat → State} (hP : ∀ k, P (r k)) (h0 : r 0 ∈ init)
    (hn : ∀ k, r (k + 1) ∈ next (r k)) : WhileBy Q (SaysBy I F) (SaysBy I G) fun k => img (r k) := by
  have memF1 : ∀ {a}, a ∈ F.1 → a ∈ F.1 ++ F.2 := List.mem_append_left _
  have memF2 : ∀ {a}, a ∈ F.2 → a ∈ F.1 ++ F.2 := List.mem_append_right _
  -- `G`'s atoms, where `F`'s first `n` states are not yet refuted
  have key : ∀ τ : Nat → X, SaysBy I F τ → ∀ n, (∀ i < n, τ i = img (r i)) →
      (∀ a ∈ G.2, ∀ i < n, on c a (r i) (r (i + 1)) = true) ∧ ∀ a ∈ G.2, on c a (r n) (r n) = true := by
    intro τ ⟨t1, t2⟩ n heq
    cases n with
    | zero => exact ⟨fun _ _ i hi => absurd hi (Nat.not_lt_zero _), (hc.initial _ h0).2⟩
    | succ m =>
      have hstart : R (r 0) := hc.start _ h0 fun a ha =>
        hF.not_false (memF1 ha) (hP 0) (heq 0 (by omega) ▸ t1 a ha)
      have good : ∀ i < m, ∀ a ∈ F.2, off c a (r i) (r (i + 1)) = false := fun i hi a ha => by
        have := t2 a ha i; rw [heq i (by omega), heq (i + 1) (by omega)] at this
        exact Bool.eq_false_iff.2 fun e => hF.off_ a (memF2 ha) _ _ (hP _) (hP _) e this
      have inR : ∀ i ≤ m, R (r i) := by
        intro i
        induction i with
        | zero => exact fun _ => hstart
        | succ i ih => exact fun hi => hc.closed _ (ih (by omega)) _ (hn i) fun a ha => good i (by omega) a ha
      have live : ∀ i ≤ m, ∀ a ∈ F.2, at_ c a (r i) ≠ some false := fun i hi a ha => by
        have := t2 a ha i; rw [heq i (by omega)] at this; exact hF.not_false (memF2 ha) (hP i) this
      have step : ∀ i ≤ m, ∀ a ∈ G.2, on c a (r i) (r (i + 1)) = true ∧ on c a (r (i + 1)) (r (i + 1)) = true :=
        fun i hi => hc.keeps _ (inR i hi) (live i hi) _ (hn i)
      exact ⟨fun a ha i hi => (step i (by omega) a ha).1, fun a ha => (step m (by omega) a ha).2⟩
  have init1 : ∀ x, ∀ a ∈ G.1, I a (img (r 0)) x := fun x a ha =>
    (hG.now a (List.mem_append_left _ ha) _ (hP 0) true x ((hc.initial _ h0).1 a ha)).2 rfl
  have onG : ∀ {a}, a ∈ G.2 → ∀ {s t}, P s → P t → on c a s t = true → I a (img s) (img t) :=
    fun {a} ha {s t} hs ht e => hG.on_ _ (List.mem_append_right _ ha) s t hs ht e
  refine ⟨fun hF' => ⟨init1 _, fun a ha i => ?_⟩, fun n ⟨τ, _, heq, sF⟩ => ?_⟩
  · exact onG ha (hP _) (hP _) ((key _ hF' (i + 1) fun _ _ => rfl).1 a ha i (by omega))
  · have ⟨k1, k2⟩ := key τ sF n heq
    refine ⟨fun i => img (r (min i n)), fun i => hQ _ (hP _),
      fun i hi => by simp only [Nat.min_eq_left (show i ≤ n by omega)],
      fun a ha => by simp only [Nat.zero_min]; exact init1 _ a ha, fun a ha i => ?_⟩
    by_cases hi : i < n
    · simp only [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left (show i + 1 ≤ n by omega)]
      exact onG ha (hP _) (hP _) (k1 a ha i hi)
    · simp only [Nat.min_eq_right (show n ≤ i by omega), Nat.min_eq_right (show n ≤ i + 1 by omega)]
      exact onG ha (hP _) (hP _) (k2 a ha)

end

/-! ## `parts` and `toLtl` -/

/-- Where `parts` reads a formula and folds none of its atoms, `toLtl`
writes it as their conjunction, `[]` on the atoms of steps. -/
theorem parts_toLtl (c : Ctx) : ∀ ρ e depth p, parts c ρ e depth = some p →
    (∀ a ∈ p.1 ++ p.2, constBool c a.2 a.1 = none ∧ a.2.any (·.2.isClosure) = false) →
    ∃ fl, toLtl c ρ true e depth = .ok fl ∧
      ∀ {X : Type u} (I : A → X → X → Bool → Prop) (b : Nat → X), fl.Sat I b ↔ SaysBy (fun a s t => I a s t true) p b := by
  intro ρ e depth
  induction ρ, e, depth using parts.induct c with
  | case1 ρ e depth ht =>
    intro p h hc
    rw [parts.eq_def, ite_eq_left ht] at h; cases h
    have hb : constBool c ρ e = none := (hc (e, ρ) (by simp)).1
    have hρ : ρ.any (·.2.isClosure) = false := (hc (e, ρ) (by simp)).2
    refine ⟨_, by rw [toLtl.eq_def]; simp only [ht, ↓reduceIte]; rfl, fun I b => ?_⟩
    simp [leafAtom, hb, leafAtomOf, hρ, Ltl.Sat, SaysBy]
  | case2 ρ e depth ht hd =>
    intro p h; rw [parts.eq_def, ite_eq_right ht, dite_eq_left hd] at h; cases h
  | case3 ρ depth hd a g ht iha ihg =>
    intro p h hc
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h
    simp only [bind, Option.bind] at h
    cases hx : parts c ρ a depth with
    | none => rw [hx] at h; cases h
    | some x =>
    rw [hx] at h; dsimp only at h
    cases hy : parts c ρ g depth with
    | none => rw [hy] at h; cases h
    | some y =>
    rw [hy] at h; dsimp only [pure] at h
    cases h
    obtain ⟨fa, ea, ia⟩ := iha x hx fun q hq => hc q (by
      simp only [List.mem_append] at hq ⊢; rcases hq with hq | hq
      · exact .inl (.inl hq)
      · exact .inr (.inl hq))
    obtain ⟨fg, eg, ig⟩ := ihg y hy fun q hq => hc q (by
      simp only [List.mem_append] at hq ⊢; rcases hq with hq | hq
      · exact .inl (.inr hq)
      · exact .inr (.inr hq))
    refine ⟨Ltl.conj fa fg, by rw [toLtl.eq_def]; simp [ht, hd, ea, eg, bind, Except.bind, pure, Except.pure], fun I b => ?_⟩
    rw [Ltl.conj_sat, ia, ig]
    simp only [SaysBy, List.mem_append, or_imp, forall_and]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  | case4 ρ depth hd a ha ht =>
    intro p h hc
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h
    simp only [ite_eq_left ha, Option.some.injEq] at h; subst h
    have hb : constBool c ρ a = none := (hc (a, ρ) (by simp)).1
    have hρ : ρ.any (·.2.isClosure) = false := (hc (a, ρ) (by simp)).2
    have ea : toLtl c ρ true a depth = .ok (.atom (a, ρ) true) := by
      rw [toLtl.eq_def]; simp only [ha, ↓reduceIte]; simp [leafAtom, hb, leafAtomOf, hρ]; rfl
    refine ⟨.always (.atom (a, ρ) true), by rw [toLtl.eq_def]; simp [ht, hd, ea, bind, Except.bind, pure, Except.pure], fun I b => ?_⟩
    simp [Ltl.Sat, SaysBy, Nat.add_comm]
  | case5 ρ depth hd a ha ht =>
    intro p h; rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [ite_eq_right ha] at h; cases h
  | case6 ρ depth hd x d ρ' hx ht ih =>
    intro p h hc
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [hx] at h
    obtain ⟨f, ef, i⟩ := ih p h hc
    exact ⟨f, by rw [toLtl.eq_def]; simp [ht, hd, hx, ef], i⟩
  | case7 ρ depth hd x d ρ' hx ht ih =>
    intro p h hc
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd] at h; simp only [hx] at h
    obtain ⟨f, ef, i⟩ := ih p h hc
    exact ⟨f, by rw [toLtl.eq_def]; simp [ht, hd, hx, ef], i⟩
  | case8 ρ depth hd x h1 h2 ht =>
    intro p
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd]
    show (match c.lookup ρ x with
      | some (.expr d ρ') | some (.op [] d ρ') => parts c ρ' d (depth + 1)
      | _ => none) = some p → _
    split
    · exact (h1 _ _ (by assumption)).elim
    · exact (h2 _ _ (by assumption)).elim
    · intro h; cases h
  | case9 ρ e depth ht hd h1 h2 h3 =>
    intro p
    rw [parts.eq_def, ite_eq_right ht, dite_eq_right hd]
    split
    · exact (h1 _ _ rfl).elim
    · exact (h2 _ rfl).elim
    · exact (h3 _ rfl).elim
    · intro h; cases h

end Manyanlib.Ref.While

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref Manyanlib.Ref.While
universe u

/-- The atoms `parts` reads of a formula: none with values bound, each of
the fragment, none `toLtl` folds to a constant. -/
def atomsOk? (c : Ctx) (θ : Kinds) (O Rs : List _root_.String) (p : List A × List A) : Bool :=
  (p.1 ++ p.2).all fun a => a.2.isEmpty && core? θ O Rs a.1 && (constBool c a.2 a.1).isNone

/-- Whether the theorems of `F -+-> G` cover it: `tsemOk?` covers `F` and
`G`, and `parts` reads them, their atoms as `atomsOk?` asks. -/
def whileOk? (c : Ctx) (θ : Kinds) (O Rs : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (f g : Expr) : Bool :=
  tsemOk? c θ O Rs defs true f && tsemOk? c θ O Rs defs true g && match parts c [] f 0, parts c [] g 0 with
  | some F, some G => atomsOk? c θ O Rs F && atomsOk? c θ O Rs G
  | _, _ => false

theorem atomsOk?_sound {c : Ctx} {θ : Kinds} {O Rs : List _root_.String} {p : List A × List A}
    (h : atomsOk? c θ O Rs p = true) : ∀ a ∈ p.1 ++ p.2, a.2 = [] ∧ Core θ O Rs a.1 ∧ constBool c a.2 a.1 = none :=
  fun a ha => by
    have := List.all_eq_true.1 h a ha
    simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at this
    exact ⟨this.1.1, core?_sound this.1.2, this.2⟩

variable {U : Type u} {M : Model U}

/-- A state of ref's as a state of a model. -/
noncomputable def ofState (M : Model U) (ι : _root_.String → U) (s : State) : _root_.String → U :=
  (M.moment ι s s).cur

theorem stateOf_ofState {ι : _root_.String → U} {vars : List _root_.String} {s : State} (hs : StateOk M ι vars s) :
    M.StateOf vars (M.ofState ι s) := fun x hx => by
  simp [ofState, Model.moment, stateOk_none hs hx]

theorem whileOk?_tsem {c : Ctx} {θ : Kinds} {O Rs : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {f g : Expr} (h : whileOk? c θ O Rs defs f g = true) :
    tsemOk? c θ O Rs defs true f = true ∧ tsemOk? c θ O Rs defs true g = true := by
  simp only [whileOk?, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2⟩

/-- A state `sound` (`OpenCheck.lean`) has values every model has. -/
theorem stateOk_of_sound (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {vars : List _root_.String}
    {s : State} (h : sound vars s = true) : StateOk M ι vars s := by
  intro q hq
  simp only [sound, State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := h
  have g := hg q hq
  have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
  have gq := ground_of_canon _ cn g
  exact ⟨hk ▸ List.mem_map_of_mem (f := (·.1)) hq, gq, wf_of_apart hM hι gq (ha q hq)⟩

/-- `-+->` of `tden`, where `tden` of `F` and of `G` are `Φ` and `Ψ`. -/
theorem whilePlus_iff {vars : List _root_.String} {ρ : Scope U} {τ : TScope U} {f g : Expr} {Φ Ψ : Behavior U → Prop}
    (hf : ∀ b, M.tden ρ τ f b ↔ Φ b) (hg : ∀ b, M.tden ρ τ g b ↔ Ψ b) (σ : Behavior U) :
    M.WhilePlus vars ρ τ f g σ ↔ WhileBy (M.StateOf vars) Φ Ψ σ := by
  simp only [WhilePlus, WhileBy, PrefixSat, PrefixBy, hf, hg]

/-- `WhileBy` of properties that agree. -/
theorem whileBy_congr {X : Type u} {Q : X → Prop} {Φ Ψ Φ' Ψ' : (_root_.Nat → X) → Prop} (hf : ∀ b, Φ b ↔ Φ' b)
    (hg : ∀ b, Ψ b ↔ Ψ' b) (σ : _root_.Nat → X) : WhileBy Q Φ Ψ σ ↔ WhileBy Q Φ' Ψ' σ := by
  simp only [WhileBy, PrefixBy, hf, hg]

/-- `-+->` of `tden` (`law_tWhile_def`), where `tden` of `F` and of `G` are `Φ` and `Ψ`: `WhileBy` of
any behavior, not only of the variables `vars`. -/
theorem tdenWhile_iff {ρ : Scope U} {τ : TScope U} {f g : Expr} {Φ Ψ : Behavior U → Prop}
    (hτ : τ.lookup "-+->" = none) (hf : ∀ b, M.tden ρ τ f b ↔ Φ b) (hg : ∀ b, M.tden ρ τ g b ↔ Ψ b)
    (σ : Behavior U) : M.tden ρ τ (.op "-+->" [f, g]) σ ↔ WhileBy (fun _ => True) Φ Ψ σ := by
  rw [law_tWhile_def hτ]
  simp only [WhileBy, PrefixBy, hf, hg, true_and, implies_true]

/-- `tsemOk?` covers a module's formula: its temporal scope has no definition of `-+->`. -/
theorem tscopeOf_while {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (ι : _root_.String → U) (mo : ModOk θ Γ defs vars S Rs) {c : Ctx}
    {O : List _root_.String} {pos : Bool} {e : Expr} (h : tsemOk? c θ O Rs defs pos e = true) :
    (M.tscopeOf (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs).lookup "-+->" = none := by
  simp only [tsemOk?, Bool.and_eq_true] at h
  obtain ⟨hW, -⟩ := tscopeOf_wscope M (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) mo h.1
  cases hW with
  | mk sc _ hc _ _ _ => exact hc "-+->" (by simp [connectives])

section
variable (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
  {θ : Kinds} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
  {w : World} (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
  (hE : EnabledOk M ι θ w.defs w)
  {n : _root_.Nat}

include hM hι mo hw hwd hwv hE in
/-- What `tsem` says of a formula `parts` reads is what its atoms say, as
`atomIn` reads them. -/
theorem parts_tsem {f : Expr} {p : List A × List A} (hp : parts (tie Oracle.exec w n) [] f 0 = some p)
    (hpc : ∀ a ∈ p.1 ++ p.2, constBool (tie Oracle.exec w n) a.2 a.1 = none ∧ a.2.any (·.2.isClosure) = false)
    (hb : tsemOk? (tie Oracle.exec w n) θ (opsOf defs S) Rs defs true f = true) (b : Behavior U) :
    M.tsem (M.constScope ι Γ) defs f b ↔ SaysBy (fun a s t => AtomSat M ι (M.constScope ι Γ) defs a s t true) p b := by
  obtain ⟨fl, e, i⟩ := parts_toLtl _ [] f 0 p hp hpc
  rw [← i, toLtl_tsem hM hι mo hw hwd hwv hE e hb b (CalmIn.never _ _ _ _ _ _ _)]; simp

include hM hι mo hw hwd hwv hE in
/-- `atomIn` reads atoms of the fragment, with no values bound, as ref
does, at the images of ref's states. -/
theorem reads_model {md : Ref.Model} (hc : md.c = tie Oracle.exec w n) {as : List A}
    (ha : ∀ a ∈ as, a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1) :
    Reads md.c (fun a s t => AtomSat M ι (M.constScope ι Γ) defs a s t true) (StateOk M ι vars) (M.ofState ι) as := by
  have key : ∀ a ∈ as, ∀ {σ : St} {x y : _root_.String → U}, StRep M ι σ ⟨x, y, false⟩ → ∀ {b : Bool},
      (md.c.ev σ a.2 a.1 >>= asBool) = .ok b → (AtomSat M ι (M.constScope ι Γ) defs a x y true ↔ b = true) := by
    intro a ha' σ x y hs b ev
    obtain ⟨h2, ce⟩ := ha a ha'
    obtain ⟨e, ρ⟩ := a
    simp only at h2 ce ev; subst h2
    rw [hc] at ev
    simp only [AtomSat, atomIn_atomE mo (.core ce), semIn_nil, iff_true]
    exact fragment_holds hM hι mo hw hwd hwv hE hs ce ev
  refine ⟨fun a ha' s t hs ht e => ?_, fun a ha' s t hs ht e => ?_, fun a ha' s hs b x e => ?_⟩
  · rw [on_iff] at e; unfold atomOf Ref.holds at e
    exact (key a ha' (stRep_step hs ht) e).2 rfl
  · rw [off_iff] at e; unfold atomOf Ref.holds at e
    intro hI; have := (key a ha' (stRep_step hs ht) e).1 hI; cases this
  · have e' : atomOf md.c a s [] = .ok b := by
      unfold at_ at e; revert e; cases atomOf md.c a s [] <;> simp [Except.toOption]
    unfold atomOf Ref.holds at e'
    have hs' : StRep M ι (.mk s (some []) false) ⟨M.ofState ι s, x, false⟩ := by
      refine ⟨fun h => (by cases h), fun _ _ e => stateOk_lookup hs (by simpa using e), fun _ t' et _ _ e => ?_⟩
      cases et; simp at e
    exact key a ha' hs' e'

end

section
variable {θ : Kinds}

/-- The explored states of a model `ref model` checks: each reachable
state has its successors. -/
theorem check_reachable {md : Ref.Model} {r} (h : md.check = .ok r) {init outside : List State}
    (hin : md.initial = .ok (init, outside)) :
    ∀ s, (searched md.successors init).Reachable s → ∃ x, md.successors s = .ok x := by
  unfold Model.check at h
  obtain ⟨⟨levels, out⟩, hx, -⟩ := bind_ok (soft_ok h)
  obtain ⟨init', hin', hall⟩ := Model.explore_reachable hx
  rw [hin] at hin'; cases hin'
  intro s hs
  obtain ⟨k, vv, -, -, hsucc⟩ := hall s hs
  exact ⟨_, hsucc⟩

/-- `whilePlus_holds_model`, of any property `Q` of states of the behaviors that extend a prefix, `Q` of the
images of ref's states: what `While.check` finds is `WhileBy Q`. -/
theorem whileBy_holds_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {f g : Expr} (hck : While.check md [] f g = .ok .holds)
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ Q : (_root_.String → V) → Prop, (∀ s, StateOk M ι vars s → Q (M.ofState ι s)) →
      WhileBy Q (M.tsem (M.constScope ι Γ) defs f) (M.tsem (M.constScope ι Γ) defs g) b := by
  intro V M hM ι hι hΓw b hb0 hbs Q hQ
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨-, hcon, hacon, F, G, init, outside, hf, hg, hin, R, hR⟩ := check_cert hck
  obtain ⟨run, h0, hs, hrun⟩ := behavior_run mo hc hwd hwv hu hi hb hin (check_reachable h hin) hM hι hE hΓw
    (fun e he => by rw [hcon] at he; cases he) (fun e he => by rw [hacon] at he; cases he) hb0 hbs
  have hbr : b = fun k => M.ofState ι (run k) := funext fun k => (hrun k).2
  simp only [whileOk?, hf, hg, Bool.and_eq_true] at hok
  obtain ⟨⟨htf, htg⟩, haF, haG⟩ := hok
  have aF := atomsOk?_sound haF
  have aG := atomsOk?_sound haG
  rw [hc] at hf hg htf htg aF aG
  rw [hbr, whileBy_congr (fun b => parts_tsem hM hι mo hΓw hwd hwv hE hf (fun a ha => ⟨(aF a ha).2.2, by rw [(aF a ha).1]; rfl⟩) htf b)
    (fun b => parts_tsem hM hι mo hΓw hwd hwv hE hg (fun a ha => ⟨(aG a ha).2.2, by rw [(aG a ha).1]; rfl⟩) htg b)]
  exact whileBy_of_closed (holdsCert_closed hR)
    (reads_model hM hι mo hΓw hwd hwv hE hc fun a ha => ⟨(aF a ha).1, (aF a ha).2.1⟩)
    (reads_model hM hι mo hΓw hwd hwv hE hc fun a ha => ⟨(aG a ha).1, (aG a ha).2.1⟩)
    hQ (fun k => (hrun k).1) h0 fun k => nextOf_step (hs k)


/-- Where `While.check` says `F -+-> G` holds, of a module and
specification of the fragment, no universe, and `F` and `G` as
`whileOk?` asks: each behavior of the specification in a model of
TLAPS's axioms, where the constants are as ref has them, satisfies
`F -+-> G`, `F` and `G` read as `tsem` reads them (`WhilePlus`). -/
theorem whilePlus_holds_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {f g : Expr} (hck : While.check md [] f g = .ok .holds)
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      M.WhilePlus vars (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (M.tscopeOf (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs) f g b := by
  intro V M hM ι hι hΓw b hb0 hbs
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  exact (whilePlus_iff (Φ := M.tsem (M.constScope ι Γ) defs f) (Ψ := M.tsem (M.constScope ι Γ) defs g)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) b).2
    (whileBy_holds_model mo hc hwd hwv hu hi hb h hck hok V M hM ι hι hΓw b hb0 hbs _ fun s hs => stateOf_ofState hs)

/-- `whilePlus_holds_model` of `tden`, `F -+-> G` read as `tden` reads it, of every behavior with no restriction to
`vars` on the extension of a prefix (`law_tWhile_def`). -/
theorem tWhile_holds_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {f g : Expr} (hck : While.check md [] f g = .ok .holds)
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      M.tden (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (M.tscopeOf (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs) (.op "-+->" [f, g]) b := by
  intro V M hM ι hι hΓw b hb0 hbs
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  have hτ := tscopeOf_while (M := M) ι mo (whileOk?_tsem hok).1
  exact (tdenWhile_iff hτ (Φ := M.tsem (M.constScope ι Γ) defs f) (Ψ := M.tsem (M.constScope ι Γ) defs g)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) b).2
    (whileBy_holds_model mo hc hwd hwv hu hi hb h hck hok V M hM ι hι hΓw b hb0 hbs _ fun _ _ => trivial)

/-- `whilePlus_violated_model`, of any property `Q` of states of the behaviors that extend a prefix, `Q` of the
images of ref's states: the lasso's behavior is not `WhileBy Q`. -/
theorem whileBy_violated_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {f g : Expr} {trace : List State} {j k : _root_.Nat} (hck : While.check md [] f g = .ok (.violated trace j k))
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∃ hj : j < trace.length,
      ((md.fairness.foldl Ltl.and Ltl.tt).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      let b := fun i => M.ofState ι (lasso trace j hj i)
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ∧
      ∀ Q : (_root_.String → V) → Prop, (∀ s, StateOk M ι vars s → Q (M.ofState ι s)) →
        ¬ WhileBy Q (M.tsem (M.constScope ι Γ) defs f) (M.tsem (M.constScope ι Γ) defs g) b) := by
  obtain ⟨-, hcon, hacon, F, G, init, outside, hf, hg, hin, s, hs⟩ := check_cert hck
  obtain ⟨hj, h0, hsteps, hsound, hfair, hGk, hFk⟩ := lassoCert_parts hs
  refine ⟨hj, fun hfc V M hM ι hι hΓw => ?_⟩
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  have hvars : md.c.w.vars = vars := by rw [hc, tie_w, hwv]
  rw [hvars] at hsound hFk
  have ok : ∀ i, StateOk M ι vars (lasso trace j hj i) := fun i => stateOk_of_sound hM hι (hsound i)
  obtain ⟨is, his, hinit⟩ := Model.initial_iff hin
  have h0' : lasso trace j hj 0 ∈ is := ((hinit _).1.1 h0).1
  have stepsOf : ∀ i, ∃ ss, md.steps (lasso trace j hj i) = .ok ss ∧ lasso trace j hj (i + 1) ∈ ss := fun i => by
    obtain ⟨ts, x, e, ht⟩ := hsteps i
    unfold Model.successors at e
    cases hss : md.steps (lasso trace j hj i) with
    | error => rw [hss] at e; cases e
    | ok ss => rw [hss] at e; exact ⟨ss, rfl, (partitionM_sub e).1 _ ht⟩
  have rs := fun i => run_sound mo hc hwd hwv hu hi hb his (k := i + 1) (p := lasso trace j hj) h0'
    (fun i' _ => stepsOf i') V M hM ι hι hΓw (fun i' _ q hq => (ok i' q hq).2.2)
  simp only [whileOk?, hf, hg, Bool.and_eq_true] at hok
  obtain ⟨⟨htf, htg⟩, haF, haG⟩ := hok
  have aF := atomsOk?_sound haF
  have aG := atomsOk?_sound haG
  rw [hc] at hf hg htf htg aF aG
  refine ⟨⟨fun x hx => by simp [ofState, Model.moment, stateOk_none (ok 0) hx], (rs 0).2.1,
      fun e he => by rw [hcon] at he; cases he⟩,
    fun i => ⟨fun x hx => by simp [ofState, Model.moment, stateOk_none (ok (i + 1)) hx],
      fun e he => (rs i).2.2 i (by omega) e he,
      fun e he => (by rw [hcon] at he; cases he), fun e he => (by rw [hacon] at he; cases he)⟩, ?_, ?_⟩
  · refine Ltl.sat_mono (I := evalAtoms md.atom) (M.ofState ι) _ hfc (fun a ha i pos hp => ?_) hfair
    exact propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i) (ok (i + 1))
      ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp
  · intro Q hQ
    rw [whileBy_congr (fun b => parts_tsem hM hι mo hΓw hwd hwv hE hf (fun a ha => ⟨(aF a ha).2.2, by rw [(aF a ha).1]; rfl⟩) htf b)
      (fun b => parts_tsem hM hι mo hΓw hwd hwv hE hg (fun a ha => ⟨(aG a ha).2.2, by rw [(aG a ha).1]; rfl⟩) htg b)]
    refine not_whileBy (reads_model hM hι mo hΓw hwd hwv hE hc fun a ha => ⟨(aF a ha).1, (aF a ha).2.1⟩)
      (reads_model hM hι mo hΓw hwd hwv hE hc fun a ha => ⟨(aG a ha).1, (aG a ha).2.1⟩)
      hQ ok (k := k) ?_ hGk
    cases k with
    | zero => obtain ⟨s, hs, h⟩ := hFk; exact ⟨s, stateOk_of_sound hM hι hs, h⟩
    | succ k => exact hFk


/-- Where `While.check` says `F -+-> G` violated, of a module and
specification of the fragment, no universe, and `F` and `G` as
`whileOk?` asks: it has a lasso of states that, in every model of
TLAPS's axioms where the constants are as ref has them, draws a behavior
of the specification where the fairness holds (its atoms of `PropAtom`,
meaning what `atomIn` has them mean) and `F -+-> G`, `F` and `G` read as
`tsem` reads them, does not. -/
theorem whilePlus_violated_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {f g : Expr} {trace : List State} {j k : _root_.Nat} (hck : While.check md [] f g = .ok (.violated trace j k))
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∃ hj : j < trace.length,
      ((md.fairness.foldl Ltl.and Ltl.tt).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      let b := fun i => M.ofState ι (lasso trace j hj i)
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ∧
      ¬ M.WhilePlus vars (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (M.tscopeOf (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs) f g b) := by
  obtain ⟨hj, hn⟩ := whileBy_violated_model mo hc hwd hwv hu hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hi hb hck hok
  exact ⟨hj, fun hfc V M hM ι hι hΓw => by
    obtain ⟨h1, h2, h3, h4⟩ := hn hfc V M hM ι hι hΓw
    exact ⟨h1, h2, h3, (not_congr (whilePlus_iff (Φ := M.tsem (M.constScope ι Γ) defs f)
      (Ψ := M.tsem (M.constScope ι Γ) defs g) (fun _ => Iff.rfl) (fun _ => Iff.rfl) _)).2
      (h4 _ fun s hs => stateOf_ofState hs)⟩⟩

/-- `whilePlus_violated_model` of `tden`: the behavior does not satisfy `F -+-> G` as `tden` reads it, of every
behavior with no restriction to `vars` on the extension of a prefix (`law_tWhile_def`). -/
theorem tWhile_violated_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {f g : Expr} {trace : List State} {j k : _root_.Nat} (hck : While.check md [] f g = .ok (.violated trace j k))
    (hok : whileOk? md.c θ (opsOf defs S) Rs defs f g = true) :
    ∃ hj : j < trace.length,
      ((md.fairness.foldl Ltl.and Ltl.tt).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      let b := fun i => M.ofState ι (lasso trace j hj i)
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (AtomSat M ι (M.constScope ι Γ) defs) b ∧
      ¬ M.tden (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
        (M.tscopeOf (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) defs) (.op "-+->" [f, g]) b) := by
  obtain ⟨hj, hn⟩ := whileBy_violated_model mo hc hwd hwv hu hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hi hb hck hok
  exact ⟨hj, fun hfc V M hM ι hι hΓw => by
    obtain ⟨h1, h2, h3, h4⟩ := hn hfc V M hM ι hι hΓw
    exact ⟨h1, h2, h3, (not_congr (tdenWhile_iff (tscopeOf_while (M := M) ι mo (whileOk?_tsem hok).1)
      (Φ := M.tsem (M.constScope ι Γ) defs f) (Ψ := M.tsem (M.constScope ι Γ) defs g)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) _)).2 (h4 _ fun _ _ => trivial)⟩⟩


/-- Where `ref model` says `g` holds (`propertyHolds`), of a module and specification of the fragment, no
universe, and `tsemOk?` covering `g`: the formula `toLtl` writes of `g`, with each `CASE` it reads taken at the
steps the search reached, where its atoms are of `PropAtom`, is satisfied by no behavior of the specification in
a model of TLAPS's axioms, fair and within the constraints, so each satisfies `g`, as `tsem` reads it. -/
theorem property_tsem_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {g : Expr} (hp : propertyHolds md g = .ok true)
    (ht : tsemOk? md.c θ (opsOf defs S) Rs defs false g = true) :
    ∃ (G : Formula) (Z : Calm), toLtl md.c [] false g 0 Z = .ok G ∧
      ((md.fairness.foldl .and G).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      (∀ q ∈ md.fairness, q.Sat (AtomSat M ι (M.constScope ι Γ) defs) b) →
      M.tsem (M.constScope ι Γ) defs g b ∧ ∀ k, M.StateOf vars (b k)) := by
  obtain ⟨levels, outside, hx, hv⟩ := propertyHolds_true hp
  obtain ⟨init, hin, hall⟩ := Model.explore_reachable hx
  obtain ⟨init', G, hin', hG', hn⟩ := Model.violatedIn_false hx hv
  rw [hin] at hin'; cases hin'
  obtain ⟨Z, hGZ, hZ⟩ : ∃ Z, toLtl md.c [] false g 0 Z = .ok G ∧
      ∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true := by
    rcases Model.negated_ok hG' with hf | hf
    · exact ⟨Calm.never, hf, fun ρ arms other hz => by simp [Calm.never, pure, Except.pure] at hz⟩
    · exact ⟨_, hf, fun _ _ _ hz => hz⟩
  refine ⟨G, Z, hGZ, fun hfc V M hM ι hι hΓw b hb0 hbs hfair => ?_⟩
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨run, h0, hs, hrun⟩ := behavior_run mo hc hwd hwv hu hi hb hin
    (fun s hs => by obtain ⟨k, vv, -, rfl, hsucc⟩ := hall s hs; exact ⟨_, hsucc⟩) hM hι hE hΓw hkM hakM hb0 hbs
  have hbr : b = fun k => M.ofState ι (run k) := funext fun k => (hrun k).2
  obtain ⟨hva, hns⟩ := hn run h0 hs
  -- what ref finds of an atom at a step of the run, the model finds
  have hcong : ∀ a : Expr × Env, ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1 →
      (∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) →
      ∀ j pos, evalAtoms md.atom a (run j) (run (j + 1)) pos ↔ AtomSat M ι (M.constScope ι Γ) defs a (b j) (b (j + 1)) pos := by
    intro a ⟨ha2, hap, ca⟩ hva j pos
    obtain ⟨v, ev⟩ := hva j
    show md.atom a (run j) (run (j + 1)) = .ok pos ↔
      (M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true)
    have hm : M.moment ι (run j) (run (j + 1)) = ⟨b j, b (j + 1), false⟩ := by
      rw [(hrun j).2, (hrun (j + 1)).2]; rfl
    rw [ev, ← hm, propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (hrun j).1 (hrun (j + 1)).1 ⟨⟨ha2, ha2.wf hM hι hap⟩, ca⟩ ev]
    cases v <;> cases pos <;> simp
  -- the `CASE`s the search read leave no value open at any moment of the behavior
  have hCalm : CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b := by
    intro ρ arms other hz hP k
    obtain ⟨init2, hi2, hn2⟩ := Graph.settledAt_sound hx (hZ _ _ _ hz)
    obtain rfl : init2 = init := (Prod.mk.inj (Except.ok.inj (hi2.symm.trans hin))).1
    obtain ⟨hall2, hsat2⟩ := hn2 run h0 hs
    refine (Ltl.sat_congr _ (r := fun i => run (k + i)) (b := fun i => b (k + i)) ?_).1 (hsat2 k)
    refine (Ltl.All.and hall2 ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)).imp
      fun a ⟨hva, hp⟩ j pos => hcong a hp hva (k + j) pos
  have hg : M.tsem (M.constScope ι Γ) defs g b := by
    refine Classical.byContradiction fun hng => hns ?_
    rw [hc] at hGZ ht hCalm
    have hGs := (toLtl_tsem hM hι mo hΓw hwd hwv hE hGZ ht b hCalm).2 (by simpa using hng)
    have hsat : (md.fairness.foldl .and G).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b :=
      (foldl_and_sat _ _).2 ⟨hGs, hfair⟩
    refine (Ltl.sat_congr _ ?_).2 hsat
    exact (Ltl.All.and hva hfc).imp fun a ⟨hva, hp⟩ j pos => hcong a hp hva j pos
  exact ⟨hg, fun k => by rw [hbr]; exact stateOf_ofState (hrun k).1⟩

end

/-- `whilePlus_holds_model`, where the checkers find the module and what
`ref model` checks of it: where `While.check` says `F -+-> G` holds, and
`whileOk?` covers it, each behavior of the specification in a model of
TLAPS's axioms, where the constants are as ref has them, satisfies it,
`F` and `G` read as `tsem` reads them. -/
theorem model_whilePlus_holds {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {f g : Expr} (hck : While.check md [] f g = .ok .holds)
    (hwk : whileOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) f g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      M.WhilePlus m.vars (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) f g b := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => whilePlus_holds_model (modOk?_sound hok) hc hwd hv hu hi hb h hck hwk V M hM ι hι
    ((modOk?_sound hok).wf hM hι)

/-- `model_whilePlus_holds` of `tden`: `F -+-> G` as `tden` reads it, `F` and `G` too, of every behavior of the
specification. -/
theorem model_tWhile_holds {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {f g : Expr} (hck : While.check md [] f g = .ok .holds)
    (hwk : whileOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) f g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      M.tden (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (.op "-+->" [f, g]) b := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => tWhile_holds_model (modOk?_sound hok) hc hwd hv hu hi hb h hck hwk V M hM ι hι
    ((modOk?_sound hok).wf hM hι)

/-- `whilePlus_violated_model`, where the checkers find the module, what
`ref model` checks of it, and the fairness's atoms of `PropAtom`: where
`While.check` says `F -+-> G` violated, and `whileOk?` covers it, its
lasso draws, in every model of TLAPS's axioms where the constants are as
ref has them, a fair behavior of the specification that does not satisfy
it, `F` and `G` read as `tsem` reads them. -/
theorem model_whilePlus_violated {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {f g : Expr} {trace : List State} {j k : _root_.Nat} (hck : While.check md [] f g = .ok (.violated trace j k))
    (hwk : whileOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) f g = true) :
    ∃ hj : j < trace.length,
      ((md.fairness.foldl Ltl.and Ltl.tt).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i => M.ofState ι (lasso trace j hj i)
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧ (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b ∧
      ¬ M.WhilePlus m.vars (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) f g b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨hj, hn⟩ := whilePlus_violated_model (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb hck hwk
  exact ⟨hj, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

/-- `model_whilePlus_violated` of `tden`: its lasso draws a fair behavior of the specification that does not
satisfy `F -+-> G` as `tden` reads it. -/
theorem model_tWhile_violated {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {f g : Expr} {trace : List State} {j k : _root_.Nat} (hck : While.check md [] f g = .ok (.violated trace j k))
    (hwk : whileOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) f g = true) :
    ∃ hj : j < trace.length,
      ((md.fairness.foldl Ltl.and Ltl.tt).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      let b := fun i => M.ofState ι (lasso trace j hj i)
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) ∧ (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) ∧
      (md.fairness.foldl Ltl.and Ltl.tt).Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b ∧
      ¬ M.tden (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (.op "-+->" [f, g]) b) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, -, -⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨hj, hn⟩ := tWhile_violated_model (modOk?_sound hok) hc hwd hv hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hi hb hck hwk
  exact ⟨hj, fun ha V M hM ι hι => hn (ha.imp fun _ ⟨h1, h2⟩ =>
    ⟨valsOk?_sound h1, valsOk?_apart h1, propAtomOk?_sound h2⟩) V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

/-- Where `ref model` says `g` holds (`propertyHolds`), of a module and specification of the
fragment, no universe, the formula `toLtl` writes of `g`, each `CASE` of it taken to leave no value open
(which it does where `toLtl` writes one with fewer, `toLtl_mono`), with atoms of `propAtomOk?`, and `tsemOk?`
covering `g`: each behavior of the specification in a model of TLAPS's axioms, where the constants are as ref
has them and the fairness holds, satisfies `F -+-> g` for any `F`, its constraints too. `g` holds of the
behavior, so it is the behavior that extends each of its prefixes. -/
theorem model_whilePlus_of_property {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {f g : Expr} {G : Formula} (hp : propertyHolds md g = .ok true) (hG : toLtl md.c [] false g 0 Calm.assumed = .ok G)
    (ha : (md.fairness.foldl .and G).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true))
    (ht : tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      (∀ q ∈ md.fairness, q.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) →
      M.WhilePlus m.vars (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) f g b := by
  intro V M hM ι hι b hb0 hbs hfair
  obtain ⟨w', n, hc, hv', hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  have mo := modOk?_sound hok
  obtain ⟨G', Z, hG', k⟩ := property_tsem_model mo hc hwd hv' hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb hp ht
  -- `toLtl` writes the same formula with each `CASE` taken to leave no value open
  have hle := toLtl_mono (c := md.c) (Z₁ := Z) (Z₂ := Calm.assumed) (fun _ _ _ _ => rfl) [] false g 0 G' hG'
  rw [hG] at hle; cases hle
  obtain ⟨hg, hSt⟩ := k (ha.imp fun _ h => ⟨valsOk?_sound h.1, valsOk?_apart h.1, propAtomOk?_sound h.2⟩) V M hM ι hι
    (mo.wf hM hι) b hb0 hbs hfair
  exact ⟨fun _ => hg, fun n _ => ⟨b, hSt, fun _ _ => rfl, hg⟩⟩

/-- `model_whilePlus_of_property` of `tden`: `F -+-> g` as `tden` reads it, for any `F`. -/
theorem model_tWhile_of_property {θ : Kinds} {m : Module} {cfg : Config}
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {f g : Expr} {G : Formula} (hp : propertyHolds md g = .ok true) (hG : toLtl md.c [] false g 0 Calm.assumed = .ok G)
    (ha : (md.fairness.foldl .and G).All (fun a => valsOk? Rs a.2 = true ∧
          propAtomOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs m.vars
            (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a.2 a.1 = true))
    (ht : tsemOk? md.c θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) false g = true) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      (∀ q ∈ md.fairness, q.Sat (AtomSat M ι (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) b) →
      M.tden (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
        (M.tscopeOf (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) (.op "-+->" [f, g]) b := by
  intro V M hM ι hι b hb0 hbs hfair
  obtain ⟨w', n, hc, hv', hu, hwd⟩ := model_world hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, (modOk?_sound hok).depth, hd''.symm, hv''.symm, rfl, hen₁⟩
  have mo := modOk?_sound hok
  obtain ⟨G', Z, hG', k⟩ := property_tsem_model mo hc hwd hv' hu hst hen (modOk?_sound hok).depth hd''.symm hv''.symm rfl hen₁ hk hak hi hb hp ht
  -- `toLtl` writes the same formula with each `CASE` taken to leave no value open
  have hle := toLtl_mono (c := md.c) (Z₁ := Z) (Z₂ := Calm.assumed) (fun _ _ _ _ => rfl) [] false g 0 G' hG'
  rw [hG] at hle; cases hle
  obtain ⟨hg, hSt⟩ := k (ha.imp fun _ h => ⟨valsOk?_sound h.1, valsOk?_apart h.1, propAtomOk?_sound h.2⟩) V M hM ι hι
    (mo.wf hM hι) b hb0 hbs hfair
  exact (law_tWhile_def (tscopeOf_while (M := M) ι mo ht)).2 ⟨fun _ => hg, fun n _ => ⟨b, fun _ _ => rfl, hg⟩⟩


end Manyanlib.Ref.Spec.Model
