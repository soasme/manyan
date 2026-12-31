import Manyanlib.Ref.Spec.Uniq
import Manyanlib.Ref.Spec.Decide

/-!
# What `manyan-sem` proves of the renamed module holds of the original

`kindsAt` (`Decide.lean`) guesses the kinds of an operator's parameters by
its name, so two `LET`s of one name that need different kinds have no one
guess. `Module.uniq` writes each definition's body with each `LET` under a
name of its own (`Expr.uniqAt`, `Uniq.lean`), the proof route runs its
checks and `ref` on that module, and `model_invariant_holds_uniq` and
`model_invariant_violated_uniq` carry what the theorems of `Decide.lean`
say of it back to the module as written: what a definition means is
unchanged by `den_uniq`, so `M.sem` of the renamed definitions is `M.sem`
of the original (`sem_uniq`), where neither has a definition mention one
after it. Nothing is said of `ev` on the renamed module beyond what the
theorems already say of it: the verdict `r` they are about is the renamed
module's.

Of the configuration, the carry back takes one that names `INIT` and `NEXT`,
whose model formulas (`mkModel_nospec`) are the names it gives, the same in
either module; a `SPECIFICATION` is `toLtl` of the definitions' bodies.
-/
namespace Manyanlib.Ref

/-- Longer than every name a definition or assumption of `m` writes, and than
the names it defines. -/
def Module.uniqBound (m : Module) : Nat :=
  ((specials ++ m.defs.flatMap (fun q => q.1 :: q.2.1 ++ q.2.2.written) ++
    m.assumes.flatMap Expr.written).map String.length).sum + 1

/-- `m` with each `LET` of each definition and assumption its own name: a definition's
`LET`s are named by the definition and where they stand. -/
def Module.uniq (m : Module) : Module :=
  { m with
    defs := m.defs.map fun q => (q.1, q.2.1, q.2.2.uniqAt m.uniqBound id q.1)
    assumes := m.assumes.zipIdx.map fun (a, i) => a.uniqAt m.uniqBound id ("$assume" ++ toString i) }

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `d'` is `d` with each `LET` under a name of its own. -/
def UniqOf (d' d : Expr) : Prop :=
  ∃ (L : _root_.Nat) (path : _root_.String), (∀ x ∈ specials ++ d.written, x.length < L) ∧ d' = d.uniqAt L id path

omit M in
theorem UniqOf.den (M : Model U) {d' d : Expr} (h : UniqOf d' d) (ρ : Scope U) : M.den ρ d' = M.den ρ d := by
  obtain ⟨L, path, hL, rfl⟩ := h
  exact den_uniqAt hL (fun _ hs => List.mem_append_left _ hs) d (m := id) (path := path)
    (fun _ hx => List.mem_append_right _ hx) ⟨fun _ _ => Or.inl rfl, fun _ _ => rfl⟩ (URel.id _ ρ)

/-- Definitions `l'` that are `l`, each body `UniqOf` the other's. -/
inductive DefsUniq : List (_root_.String × List _root_.String × Expr) →
    List (_root_.String × List _root_.String × Expr) → Prop
  | nil : DefsUniq [] []
  | cons {a b : _root_.String × List _root_.String × Expr} {l l'} :
      a.1 = b.1 → a.2.1 = b.2.1 → UniqOf a.2.2 b.2.2 → DefsUniq l' l → DefsUniq (a :: l') (b :: l)

theorem DefsUniq.append {a' a b' b} (h : DefsUniq a' a) (h' : DefsUniq b' b) : DefsUniq (a' ++ b') (a ++ b) := by
  induction h with
  | nil => exact h'
  | cons h1 h2 h3 _ ih => exact .cons h1 h2 h3 ih

theorem defsUniq_map (L : _root_.Nat) (path : _root_.String × List _root_.String × Expr → _root_.String) :
    ∀ l : List (_root_.String × List _root_.String × Expr),
    (∀ q ∈ l, ∀ x ∈ specials ++ q.2.2.written, x.length < L) →
    DefsUniq (l.map fun q => (q.1, q.2.1, q.2.2.uniqAt L id (path q))) l
  | [], _ => .nil
  | q :: l, h =>
    .cons rfl rfl ⟨L, path q, h _ (List.mem_cons_self ..), rfl⟩
      (defsUniq_map L path l fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem defsUniq_uniq (m : Module) : DefsUniq m.uniq.defs m.defs := by
  refine defsUniq_map m.uniqBound _ m.defs fun q hq x hx => ?_
  have hmem : x ∈ specials ++ m.defs.flatMap (fun q => q.1 :: q.2.1 ++ q.2.2.written) ++ m.assumes.flatMap Expr.written := by
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ hx)
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp [hx]⟩))
  have := length_le_sum hmem
  simp only [Module.uniqBound]
  omega

/-- What `laterOk?` checks is what `scopeRec_flat` asks. -/
theorem flat_of_laterOk {defs : List (_root_.String × List _root_.String × Expr)} (h : laterOk? defs = true) :
    ∀ pre q post, defs = pre ++ q :: post →
      (∀ y ∈ post.map (·.1), ¬ Uses y q) ∧ (q.2.1 = [] → ¬ Mentions q.1 q.2.2) :=
  fun pre q post e => ⟨fun y hy hu => (laterOk?_sound h pre q post e).1 y hy hu.1, (laterOk?_sound h pre q post e).2⟩

theorem DefsUniq.find {l' l} (h : DefsUniq l' l) (x : _root_.String) :
    (l'.find? (·.1 == x) = none ∧ l.find? (·.1 == x) = none) ∨
    ∃ q' q, l'.find? (·.1 == x) = some q' ∧ l.find? (·.1 == x) = some q ∧ q'.1 = q.1 ∧ q'.2.1 = q.2.1 ∧
      UniqOf q'.2.2 q.2.2 := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b l l' h1 h2 h3 _ ih =>
    by_cases hx : (a.1 == x) = true
    · have hx' : (b.1 == x) = true := by rw [← h1]; exact hx
      exact .inr ⟨a, b, by simp [hx], by simp [hx'], h1, h2, h3⟩
    · have hx' : (b.1 == x) = false := by rw [← h1]; simpa using hx
      have hx : (a.1 == x) = false := by simpa using hx
      simpa [List.find?_cons, hx, hx'] using ih

theorem DefsUniq.substDefs {l' l} (h : DefsUniq l' l) (substs : List (_root_.String × _root_.String)) :
    DefsUniq (substDefs substs l') (substDefs substs l) := by
  induction substs with
  | nil => exact .nil
  | cons p substs ih =>
    unfold Manyanlib.Ref.Spec.Model.substDefs at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    rcases h.find p.2 with ⟨h1, h2⟩ | ⟨q', q, h1, h2, h3, h4, h5⟩
    · simp only [h1, h2, Option.map_none]; exact ih
    · simp only [h1, h2, Option.map_some]
      exact .cons rfl h4 h5 ih

theorem DefsUniq.reorder {l' l} (h : DefsUniq l' l) (order : List _root_.String) :
    DefsUniq (reorder l' order) (reorder l order) := by
  induction order with
  | nil => exact .nil
  | cons x order ih =>
    unfold Manyanlib.Ref.Spec.Model.reorder at ih ⊢
    rw [List.filterMap_cons, List.filterMap_cons]
    rcases h.find x with ⟨h1, h2⟩ | ⟨q', q, h1, h2, h3, h4, h5⟩
    · simp only [h1, h2]; exact ih
    · simp only [h1, h2]; exact .cons h3 h4 h5 ih

/-- Definitions that are another's with each `LET` named apart, where neither has one mention
one after it, mean what the other's do. -/
theorem sem_uniq {defs' defs : List (_root_.String × List _root_.String × Expr)} (h : DefsUniq defs' defs)
    (hl : laterOk? defs = true) (hl' : laterOk? defs' = true) (κ : Scope U) (e : Expr) :
    M.sem κ defs' e = M.sem κ defs e := by
  unfold Model.sem
  rw [scopeRec_flat (flat_of_laterOk hl'), scopeRec_flat (flat_of_laterOk hl)]
  have key : ∀ {l' l : List (_root_.String × List _root_.String × Expr)}, DefsUniq l' l →
      ∀ ρ : Scope U, M.scopeOf ρ l' = M.scopeOf ρ l := by
    intro l' l h
    induction h with
    | nil => intro ρ; rfl
    | @cons a b l l' h1 h2 h3 _ ih =>
      intro ρ
      obtain ⟨x, ps, d⟩ := a
      obtain ⟨x', ps', d'⟩ := b
      simp only at h1 h2 h3
      subst h1 h2
      unfold scopeOf at ih ⊢
      simp only [List.foldl_cons]
      have e1 : M.den ρ d = M.den ρ d' := h3.den M ρ
      have e2 : M.opOf ρ x ps d = M.opOf ρ x ps d' := by
        unfold opOf opMean
        have : (fun ρr => [(x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρr ++ ρ) d)]) =
            fun ρr => [(x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρr ++ ρ) d')] := by
          funext ρr
          simp only [h3.den M]
        rw [this]
      rw [e1, e2]
      exact ih _
  rw [key h]

/-- With `INIT` and `NEXT` and no `SPECIFICATION`, `mkModel` writes what the model checks as names. -/
theorem mkModel_nospec {m : Module} {cfg : Config} {md : Ref.Model} (hs : cfg.spec = none)
    (h : mkModel m cfg none = .ok md) :
    ∃ i n, cfg.init = some i ∧ cfg.next = some n ∧ md.init = [Ltl.atom (Expr.name i, ([] : Env)) true] ∧
      md.box = [(Expr.op "[A]_" [.name n, Expr.op "<<>>" (m.vars.map Expr.name)], ([] : Env))] ∧
      md.constraints = cfg.constraints.map Expr.name ∧ md.actionConstraints = cfg.actionConstraints.map Expr.name ∧
      md.invariants = cfg.invariants.map (fun x => (x, Expr.name x)) := by
  unfold mkModel at h
  obtain ⟨w, -, h⟩ := bind_ok h
  obtain ⟨states, -, h⟩ := bind_ok h
  split at h
  · rename_i s _ _ hc
    rw [hs] at hc; cases hc
  · rename_i _ _ _ i n _ hi hn
    cases h
    exact ⟨i, n, hi, hn, rfl, rfl, rfl, rfl, rfl⟩
  · exfalso; revert h; simp [undef, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The definitions `ref model` reads of `m` under `cfg`, in `order`. -/
abbrev readDefs (m : Module) (cfg : Config) (order : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) :=
  reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order

theorem defsUniq_readDefs (m : Module) (cfg : Config) (order : List _root_.String) :
    DefsUniq (readDefs m.uniq cfg order) (readDefs m cfg order) :=
  ((defsUniq_uniq m).substDefs cfg.allSubsts |>.append (defsUniq_uniq m)).reorder order

universe u

/-- `model_invariant_holds` of the renamed module `m.uniq`, said of `m`: the invariant `x` holds in
every model of TLAPS's axioms along each behavior of `md`, where `ref model` finds no violation of it in
the renamed module (`h`, `hx`). `m`'s definitions, as `m.uniq`'s, mention none after them (`hl`, `hl'`),
and the constants have the values the renamed module's world gives them (`w'`: nothing says the module's own world would give the same). -/
theorem model_invariant_holds_uniq {θ : Kinds} {m : Module} {cfg : Config} (hs : cfg.spec = none) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.uniq.defs.map (·.1))) = true)
    {w' : World} (hw' : mkWorld m.uniq cfg = .ok w') {md' : Ref.Model} (hmd' : mkModel m.uniq cfg none = .ok md')
    {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
      (readDefs m.uniq cfg order) m.uniq.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefs m.uniq cfg order) S) Rs (readDefs m.uniq cfg order) md' = true)
    (hl : laterOk? (readDefs m cfg order) = true) (hl' : laterOk? (readDefs m.uniq cfg order) = true)
    {r} (h : md'.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invOk? θ (opsOf (readDefs m.uniq cfg order) S) Rs (readDefs m.uniq cfg order) e = true)
    (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
        (readDefs m cfg order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
        (readDefs m cfg order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length))
        (readDefs m cfg order) e ⟨b k, b k, false⟩) := by
  obtain ⟨i, n, hi0, hn0, hi, hb, hc, hac, hinvs⟩ := mkModel_nospec hs hmd
  obtain ⟨i', n', hi0', hn0', hi', hb', hc', hac', hinvs'⟩ := mkModel_nospec hs hmd'
  obtain rfl : i' = i := Option.some.inj (hi0'.symm.trans hi0)
  obtain rfl : n' = n := Option.some.inj (hn0'.symm.trans hn0)
  have hv : m.uniq.vars = m.vars := rfl
  have hdefs := defsUniq_readDefs m cfg order
  have hxe' : (x, e) ∈ md'.invariants := by rw [hinvs']; rw [hinvs] at hxe; exact hxe
  intro V M hM ι hι b hinit hstep k
  have key := model_invariant_holds (θ := θ) h3 hsub hw' hmd' hord hok hspec h hxe' hinv hx V M hM ι hι b ?_ ?_ k
  · rw [sem_uniq hdefs hl hl'] at key
    exact key
  · unfold modelInit at hinit ⊢
    rw [hi] at hinit; rw [hc] at hinit
    rw [hi', hc', hv]
    simp only [sem_uniq hdefs hl hl']
    exact hinit
  · intro j
    rcases hstep j with h1 | h1
    · exact .inl h1
    · refine .inr ?_
      unfold modelStep at h1 ⊢
      rw [hb, hc, hac] at h1
      rw [hb', hc', hac', hv]
      simp only [sem_uniq hdefs hl hl']
      exact h1

/-- `model_invariant_violated` of the renamed module `m.uniq`, said of `m`: where `ref model` reports
the invariant `x` violated of the renamed module, a behavior of `md` reaches a state it fails at, in every
model of TLAPS's axioms. -/
theorem model_invariant_violated_uniq {θ : Kinds} {m : Module} {cfg : Config} (hs : cfg.spec = none) (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.uniq.defs.map (·.1))) = true)
    {w' : World} (hw' : mkWorld m.uniq cfg = .ok w') {md' : Ref.Model} (hmd' : mkModel m.uniq cfg none = .ok md')
    {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
      (readDefs m.uniq cfg order) m.uniq.vars S Rs = true)
    (hspec : specOk? θ (opsOf (readDefs m.uniq cfg order) S) Rs (readDefs m.uniq cfg order) md' = true)
    (hl : laterOk? (readDefs m cfg order) = true) (hl' : laterOk? (readDefs m.uniq cfg order) = true)
    {x d} (h : md'.ReportsInvariant x d)
    (hinv : ∀ e, (x, e) ∈ md'.invariants → invOk? θ (opsOf (readDefs m.uniq cfg order) S) Rs (readDefs m.uniq cfg order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
        (readDefs m cfg order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
        (readDefs m cfg order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length))
        (readDefs m cfg order) e (M.moment ι (p k) (p k))) := by
  obtain ⟨i, n, hi0, hn0, hi, hb, hc, hac, hinvs⟩ := mkModel_nospec hs hmd
  obtain ⟨i', n', hi0', hn0', hi', hb', hc', hac', hinvs'⟩ := mkModel_nospec hs hmd'
  obtain rfl : i' = i := Option.some.inj (hi0'.symm.trans hi0)
  obtain rfl : n' = n := Option.some.inj (hn0'.symm.trans hn0)
  have hdefs := defsUniq_readDefs m cfg order
  obtain ⟨e, hxe, k, p, hk⟩ := model_invariant_violated (θ := θ) h3 hsub hw' hmd' hord hok hspec h hinv
  refine ⟨e, by rw [hinvs]; rw [hinvs'] at hxe; exact hxe, k, p, fun V M hM ι hι => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hk V M hM ι hι
  have hsys : specSys M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length)
      (readDefs m.uniq cfg order) md' =
      specSys M ι (constsOf w'.defs (substDefs cfg.allSubsts m.uniq.defs ++ m.uniq.defs).length) (readDefs m cfg order) md := by
    have hv : m.uniq.vars = m.vars := rfl
    unfold specSys
    rw [hi', hb', hi, hb, hv]
    simp only [sem_uniq hdefs hl hl']
  rw [hsys] at k1 k2
  rw [sem_uniq hdefs hl hl'] at k3
  exact ⟨k1, k2, k3⟩

end Manyanlib.Ref.Spec.Model
