import Manyanlib.Ref.Spec.Fragment
import Manyanlib.Ref.Spec.Runs

/-!
# Two functions that apply each other

`f1[n \in Nat] == f2[n]` before `f2[y \in Nat] == IF y = 0 THEN a ELSE b` (or `IF y < c`) are
definitions without parameters that apply each other: a run of `den`'s `knot`. Where `b` applies `f1`
only at `y - j`, `1 <= j <= c`, both are the function strong recursion on `y` makes (`fixRun_fun`), and it
satisfies the run (`fixRun_exists`). `FixRun` is what `ModOk` asks of such a run, and `span_runs`
finds each run of a module that applies its own definitions to be operators or that pair.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

/-- A scope that reads each name ref reserves as the prelude does. -/
def GoodScope (M : Model U) (ρ : Scope U) : Prop := ∀ o ∈ reserved, ρ.lookup o = M.preludeScope.lookup o

theorem GoodScope.core {ρ : Scope U} (g : GoodScope M ρ) {o : _root_.String} (ho : o ∈ coreOps) : ρ.lookup o = none := by
  rw [g o (reserved_of_core ho), preludeScope_none (core_not_prelude o ho)]

theorem GoodScope.nat {ρ : Scope U} (g : GoodScope M ρ) : ρ.lookup "Nat" = none := by
  rw [g "Nat" (by simp [reserved]), preludeScope_none (by decide)]

theorem GoodScope.append {ρ : Scope U} (g : GoodScope M ρ) (l : Scope U) (hl : ∀ p ∈ l, p.1 ∉ reserved) :
    GoodScope M (l ++ ρ) := fun o ho => by
  rw [List.lookup_append, g o ho]
  have : l.lookup o = none := lookup_none_iff.2 fun h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact hl p hp ho
  rw [this]; rfl

/-- The expressions the existence of two functions that apply each other reads: integers, the
name `y`, `+`, `-` and `*` of them, and `f[y - j]`, `1 <= j <= k`. -/
inductive FixE (f y : _root_.String) (k : _root_.Nat) : Expr → Prop
  | int (n : _root_.Int) : FixE f y k (.int n)
  | name : FixE f y k (.name y)
  | arith {o : _root_.String} {a b : Expr} : o ∈ ["+", "-", "*"] → FixE f y k a → FixE f y k b → FixE f y k (.op o [a, b])
  | app {j : _root_.Nat} : 1 ≤ j → j ≤ k → FixE f y k (.op "app" [.name f, .op "-" [.name y, .int (j : _root_.Int)]])

theorem den_fixE {f y : _root_.String} {k : _root_.Nat} {e : Expr} (fe : FixE f y k e)
    {σ σ' : Scope U} (l : ∀ o ∈ coreOps, σ.lookup o = none) (l' : ∀ o ∈ coreOps, σ'.lookup o = none)
    {E E' : Exp U} {u : U} (lf : σ.lookup f = some (.exp E)) (lf' : σ'.lookup f = some (.exp E'))
    (ly : σ.lookup y = some (.exp fun _ => u)) (ly' : σ'.lookup y = some (.exp fun _ => u))
    (hE : ∀ j : _root_.Nat, 1 ≤ j → j ≤ k → ∀ m, M.fapply (E m) (M.subint u (M.ofInt (j : _root_.Int))) =
      M.fapply (E' m) (M.subint u (M.ofInt (j : _root_.Int)))) :
    M.den σ e = M.den σ' e := by
  induction fe with
  | int n => simp only [den]
  | name => funext m; simp only [den, ly, ly']
  | @arith o a b ho _ _ iha ihb =>
    have ho' : o ∈ coreOps := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> decide
    funext m
    rw [den_coreOp ho' (l o ho') m, den_coreOp ho' (l' o ho') m]
    simp only [List.map_cons, List.map_nil]
    rw [iha, ihb]
  | @app j hj hjk =>
    funext m
    have e1 : M.den σ (.name f) m = E m := by simp only [den, lf]
    have e1' : M.den σ' (.name f) m = E' m := by simp only [den, lf']
    have e2 : ∀ (s : Scope U), s.lookup y = some (.exp fun _ => u) → s.lookup "-" = none →
        M.den s (.op "-" [.name y, .int (j : _root_.Int)]) m = M.subint u (M.ofInt (j : _root_.Int)) := by
      intro s hs hm
      rw [den_coreOp (by decide) hm m]
      simp only [List.map_cons, List.map_nil, den, hs]
      rfl
    rw [den_coreOp (by decide) (l "app" (by decide)) m, den_coreOp (by decide) (l' "app" (by decide)) m]
    simp only [List.map_cons, List.map_nil]
    rw [e1, e1', e2 σ ly (l "-" (by decide)), e2 σ' ly' (l' "-" (by decide))]
    exact hE j hj hjk m

open Classical in
/-- The index of a numeral. -/
noncomputable def natIdx (M : Model U) (n : U) : _root_.Nat :=
  if hn : ∃ j, n = M.numeral j then Classical.choose hn else 0

theorem natIdx_numeral (h : M.Axioms) (j : _root_.Nat) : M.natIdx (M.numeral j) = j := by
  have hn : ∃ i, M.numeral j = M.numeral i := ⟨j, rfl⟩
  simp only [natIdx, hn, dite_true]
  exact (numeral_inj h (Classical.choose_spec hn)).symm

/-- What `IF guard THEN a ELSE b` tests of `x = u`. -/
def natGd (M : Model U) (γ : NatGuard) (u : U) : U :=
  match γ with
  | .zero => M.eq u (M.ofInt 0)
  | .lt c => M.less u (M.ofInt (c : _root_.Int))

theorem den_natIf {S : Scope U} {y : _root_.String} {γ : NatGuard} {a b : Expr} {u : U}
    (lI : S.lookup "IF" = none) (lE : S.lookup "=" = none) (lL : S.lookup "<" = none)
    (ly : S.lookup y = some (.exp fun _ => u)) (m : Moment U) :
    M.den S (natIf y γ a b) m = M.cond (M.natGd γ u) (M.den S a m) (M.den S b m) := by
  have hx' : M.den S (.name y) m = u := by simp [den, ly]
  unfold natIf
  rw [den_coreOp (by decide) lI m]
  simp only [List.map_cons, List.map_nil]
  cases γ with
  | zero =>
    simp only [NatGuard.expr]
    rw [den_coreOp (by decide) lE m]
    simp only [List.map_cons, List.map_nil]
    rw [hx']; rfl
  | lt c =>
    simp only [NatGuard.expr]
    rw [den_coreOp (by decide) lL m]
    simp only [List.map_cons, List.map_nil]
    rw [hx']; rfl

theorem holds_natGd (h : M.Axioms) (γ : NatGuard) (n : _root_.Nat) : M.holds (M.natGd γ (M.numeral n)) ↔ n < γ.bound := by
  cases γ with
  | zero =>
    show M.holds (M.eq (M.numeral n) (M.ofInt 0)) ↔ n < 1
    rw [holds_eq]
    constructor
    · intro e; have := numeral_inj h (m := 0) e; omega
    · intro e; have : n = 0 := by omega
      subst this; rfl
  | lt c =>
    show M.holds (M.less (M.numeral n) (M.ofInt (c : _root_.Int))) ↔ n < c
    rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, holds_less_ofInt h]; omega

/-- `IF guard THEN a ELSE b` at `x = u`, where `f` is `E`, in the scope `ρ`. -/
noncomputable def fixGv (M : Model U) (ρ : Scope U) (f y : _root_.String) (γ : NatGuard) (a b : Expr) (E : Exp U) (u : U)
    (m : Moment U) : U :=
  M.cond (M.natGd γ u) (M.den ((y, .exp fun _ => u) :: (f, .exp E) :: ρ) a m)
    (M.den ((y, .exp fun _ => u) :: (f, .exp E) :: ρ) b m)

theorem fixGv_den {ρ : Scope U} (gd : GoodScope M ρ) {f y : _root_.String} (hf : f ∉ reserved) (hy : y ∉ reserved)
    (hyf : y ≠ f) {γ : NatGuard} {a b : Expr} (fa : FixE f y 0 a) (fb : FixE f y γ.bound b)
    {σ : Scope U} (l : ∀ o ∈ coreOps, σ.lookup o = none) {E : Exp U} {u : U}
    (lf : σ.lookup f = some (.exp E)) (ly : σ.lookup y = some (.exp fun _ => u)) (m : Moment U) :
    M.den σ (natIf y γ a b) m = M.fixGv ρ f y γ a b E u m := by
  have l0 : ∀ o ∈ coreOps, ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup o = none := fun o ho => by
    have h1 : (o == y) = false := by simp; rintro rfl; exact hy (reserved_of_core ho)
    have h2 : (o == f) = false := by simp; rintro rfl; exact hf (reserved_of_core ho)
    simp only [List.lookup, h1, h2]; exact gd.core ho
  have lf0 : ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup f = some (.exp E) := by
    have : (f == y) = false := by simp; exact Ne.symm hyf
    simp [List.lookup, this]
  have ly0 : ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup y = some (.exp fun _ => u) := by
    simp [List.lookup]
  rw [den_natIf (l _ (by decide)) (l _ (by decide)) (l _ (by decide)) ly m]
  unfold fixGv
  rw [congrFun (den_fixE fa l l0 lf lf0 ly ly0 (fun j h1 h2 => absurd h2 (by omega))) m,
    congrFun (den_fixE fb l l0 lf lf0 ly ly0 (fun _ _ _ _ => rfl)) m]

theorem fixGv_congr (h : M.Axioms) {ρ : Scope U} (gd : GoodScope M ρ) {f y : _root_.String} (hf : f ∉ reserved)
    (hy : y ∉ reserved) (hyf : y ≠ f) {γ : NatGuard} {a b : Expr}
    (fa : FixE f y 0 a) (fb : FixE f y γ.bound b) {E E' : Exp U} (n : _root_.Nat)
    (hE : ∀ j, 1 ≤ j → j ≤ γ.bound → j ≤ n → ∀ m, M.fapply (E m) (M.numeral (n - j)) = M.fapply (E' m) (M.numeral (n - j)))
    (m : Moment U) :
    M.fixGv ρ f y γ a b E (M.numeral n) m = M.fixGv ρ f y γ a b E' (M.numeral n) m := by
  have l0 : ∀ (E : Exp U) (u : U), ∀ o ∈ coreOps, ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup o = none :=
    fun E u o ho => by
      have h1 : (o == y) = false := by simp; rintro rfl; exact hy (reserved_of_core ho)
      have h2 : (o == f) = false := by simp; rintro rfl; exact hf (reserved_of_core ho)
      simp only [List.lookup, h1, h2]; exact gd.core ho
  have lf0 : ∀ (E : Exp U) (u : U), ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup f = some (.exp E) :=
    fun E u => by
      have : (f == y) = false := by simp; exact Ne.symm hyf
      simp [List.lookup, this]
  have ly0 : ∀ (E : Exp U) (u : U), ((y, Meaning.exp fun _ => u) :: (f, Meaning.exp E) :: ρ).lookup y =
      some (.exp fun _ => u) := fun E u => by simp [List.lookup]
  unfold fixGv
  by_cases hn : n < γ.bound
  · rw [cond_pos ((holds_natGd h γ n).2 hn), cond_pos ((holds_natGd h γ n).2 hn)]
    exact congrFun (den_fixE fa (l0 E _) (l0 E' _) (lf0 E _) (lf0 E' _) (ly0 E _) (ly0 E' _)
      (fun j h1 h2 => absurd h2 (by omega))) m
  · have hne : ¬ M.holds (M.natGd γ (M.numeral n)) := fun e => hn ((holds_natGd h γ n).1 e)
    rw [cond_neg hne, cond_neg hne]
    refine congrFun (den_fixE fb (l0 E _) (l0 E' _) (lf0 E _) (lf0 E' _) (ly0 E _) (ly0 E' _)
      (fun j hj1 hjb m' => ?_)) m
    have hjn : j ≤ n := by omega
    rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, subint_ofInt h,
      show (n : _root_.Int) - j = ((n - j : _root_.Nat) : _root_.Int) by omega]
    exact hE j hj1 hjb hjn m'

/-- The function `f` is, as a function of the moment: at `n`, what `IF guard THEN a ELSE b` gives
where `f` is it, and so only its values below `n` matter. -/
theorem fixRun_fun (h : M.Axioms) {ρ : Scope U} (gd : GoodScope M ρ) {f y : _root_.String} (hf : f ∉ reserved)
    (hy : y ∉ reserved) (hyf : y ≠ f) {γ : NatGuard} {a b : Expr}
    (fa : FixE f y 0 a) (fb : FixE f y γ.bound b) :
    ∃ F : Exp U, ∀ m, M.Fcn M.Nat (fun u => M.fixGv ρ f y γ a b F u m) = F m := by
  let V : _root_.Nat → Exp U := WellFounded.fix (C := fun _ => Exp U) Nat.lt_wfRel.wf fun n ih => fun m =>
    M.fixGv ρ f y γ a b (fun m' => M.Fcn M.Nat fun k => if hk : M.natIdx k < n then ih (M.natIdx k) hk m' else M.emptyset)
      (M.numeral n) m
  let F : Exp U := fun m => M.Fcn M.Nat fun u => V (M.natIdx u) m
  have key : ∀ n m, M.fixGv ρ f y γ a b F (M.numeral n) m = V n m := fun n m => by
    have e : V n m = M.fixGv ρ f y γ a b (fun m' => M.Fcn M.Nat fun k =>
        if hk : M.natIdx k < n then V (M.natIdx k) m' else M.emptyset) (M.numeral n) m :=
      congrFun (WellFounded.fix_eq _ _ n) m
    rw [e]
    refine fixGv_congr h gd hf hy hyf fa fb n (fun j hj1 hjb hjn m' => ?_) m
    have hlt : n - j < n := by omega
    simp only [F]
    rw [Fcn_apply h (numeral_mem_Nat h _), Fcn_apply h (numeral_mem_Nat h _), natIdx_numeral h, dif_pos hlt]
  refine ⟨F, fun m => Fcn_congr h fun u hu => ?_⟩
  obtain ⟨j, rfl⟩ := Nat_numeral h hu
  rw [key, natIdx_numeral h]

/-- `f1[n \in Nat] == f2[n]`. -/
def fixFcn (f2 n : _root_.String) : Expr := .bind .fcn n (.name "Nat") (.op "app" [.name f2, .name n])

/-- `f2[y \in Nat] == IF guard THEN a ELSE b`, as a function the module writes down. -/
def fixLit (y : _root_.String) (γ : NatGuard) (a b : Expr) : Expr := .bind .fcn y (.name "Nat") (natIf y γ a b)

/-- The run `f1[n \in Nat] == f2[n]`, `f2[y \in Nat] == IF guard THEN a ELSE b`. -/
def fixRunDefs (f1 f2 n y : _root_.String) (γ : NatGuard) (a b : Expr) :
    List (_root_.String × List _root_.String × Expr) :=
  [(f1, [], fixFcn f2 n), (f2, [], fixLit y γ a b)]

theorem lookup_cons_ne {z x : _root_.String} (h : z ≠ x) (μ : Meaning U) (r : Scope U) :
    ((x, μ) :: r).lookup z = r.lookup z := by
  have : (z == x) = false := by simpa using h
  simp [List.lookup, this]

theorem fixRun_exists (h : M.Axioms) {ρ : Scope U} (gd : GoodScope M ρ) {f1 f2 n y : _root_.String}
    (hf1 : f1 ∉ reserved) (hf2 : f2 ∉ reserved) (hn : n ∉ reserved) (hy : y ∉ reserved)
    (h12 : f1 ≠ f2) (hnf : n ≠ f2) (hyf1 : y ≠ f1) {γ : NatGuard} {a b : Expr}
    (fa : FixE f1 y 0 a) (fb : FixE f1 y γ.bound b) :
    ∃ H, ∀ c, H c = M.knotBody (M.runMean ρ (fixRunDefs f1 f2 n y γ a b)) H c := by
  obtain ⟨F, hF⟩ := fixRun_fun h gd hf1 hy hyf1 fa fb
  refine ⟨fun c => if c.1 < 2 then F c.2.2 else M.default, fun c => ?_⟩
  obtain ⟨i, as, m⟩ := c
  have hk : knotKinds (M.runMean ρ (fixRunDefs f1 f2 n y γ a b)) = [(f2, false), (f1, false)] := by
    simp [knotKinds, runMean, fixRunDefs, plainMeaning, Meaning.isOp]
  unfold knotBody
  rw [hk]
  simp [readOff, readOffAt, runMean, fixRunDefs, plainMeaning]
  have hself : ∀ x ∈ reserved, x ≠ f1 ∧ x ≠ f2 ∧ x ≠ n ∧ x ≠ y := fun x hx =>
    ⟨fun e => hf1 (e ▸ hx), fun e => hf2 (e ▸ hx), fun e => hn (e ▸ hx), fun e => hy (e ▸ hx)⟩
  -- the scope the run is read in: its functions both `F`
  let ρG : Scope U := (f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ
  have lG : ∀ o ∈ reserved, ρG.lookup o = M.preludeScope.lookup o := fun o ho => by
    obtain ⟨a1, a2, -, -⟩ := hself o ho
    simp only [ρG]; rw [lookup_cons_ne a2, lookup_cons_ne a1]; exact gd o ho
  have gG : GoodScope M ρG := lG
  have hFA : ∀ m, F m = M.Fcn M.Nat (fun u => M.fixGv ρ f1 y γ a b F u m) := fun m => (hF m).symm
  have hself' : ("$self" : _root_.String) ∈ reserved := by simp [reserved]
  -- `f2` in any scope that reads `f1` as `F`
  have dnat : ∀ σ : Scope U, (∀ o ∈ coreOps, σ.lookup o = none) → σ.lookup "Nat" = none →
      σ.lookup f1 = some (.exp F) → M.den σ (fixLit y γ a b) m = F m := by
    intro σ l lN lf
    have hNat : M.den σ (.name "Nat") m = M.Nat := by simp [den, lN, free]
    have hbody : ∀ u, M.den ((y, Meaning.exp fun _ => u) :: σ) (natIf y γ a b) m = M.fixGv ρ f1 y γ a b F u m := fun u => by
      refine fixGv_den gd hf1 hy hyf1 fa fb (fun o ho => ?_) ?_ ?_ m
      · rw [lookup_cons_ne (by rintro rfl; exact hy (reserved_of_core ho))]
        exact l o ho
      · rw [lookup_cons_ne hyf1.symm]; exact lf
      · simp [List.lookup]
    have hD : M.den σ (fixLit y γ a b) m = M.Fcn M.Nat fun u => M.den ((y, Meaning.exp fun _ => u) :: σ) (natIf y γ a b) m := by
      unfold fixLit; rw [den]; simp only [hNat]
    rw [hD]
    simp only [hbody]
    exact (hFA m).symm
  rcases i with _ | _ | i
  · -- `f2`
    simp only [Nat.zero_lt_succ, ↓reduceIte, List.getElem?_cons_zero, Option.map_some, Meaning.at, Option.getD_some]
    refine (dnat _ (fun o ho => ?_) ?_ ?_).symm
    · rw [lookup_cons_ne (hself o (reserved_of_core ho)).2.1, lookup_cons_ne (hself o (reserved_of_core ho)).1,
        lookup_cons_ne (hself o (reserved_of_core ho)).1]
      exact gd.core ho
    · rw [lookup_cons_ne (hself "Nat" (by simp [reserved])).2.1, lookup_cons_ne (hself "Nat" (by simp [reserved])).1,
        lookup_cons_ne (hself "Nat" (by simp [reserved])).1]
      exact gd.nat
    · rw [lookup_cons_ne h12]; simp [List.lookup]
  · -- `f1`
    rw [if_pos (by omega)]
    simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Meaning.at, Option.getD_some]
    have lA : ∀ o ∈ coreOps, ((f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ).lookup o = none := fun o ho => by
      rw [lookup_cons_ne (hself o (reserved_of_core ho)).2.1, lookup_cons_ne (hself o (reserved_of_core ho)).1]
      exact gd.core ho
    have hNat : M.den ((f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ) (.name "Nat") m = M.Nat := by
      have : ((f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ).lookup "Nat" = none := by
        rw [lookup_cons_ne (hself "Nat" (by simp [reserved])).2.1, lookup_cons_ne (hself "Nat" (by simp [reserved])).1]
        exact gd.nat
      simp [den, this, free]
    have hD : M.den ((f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ) (fixFcn f2 n) m = M.Fcn M.Nat (fun u =>
        M.den ((n, Meaning.exp fun _ => u) :: (f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ)
          (.op "app" [.name f2, .name n]) m) := by
      unfold fixFcn; rw [den]; simp only [hNat]
    rw [hD, hFA m]
    refine Fcn_congr h fun u hu => ?_
    have lS : ∀ o ∈ coreOps, ((n, Meaning.exp fun _ => u) :: (f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ).lookup o
        = none := fun o ho => by
      rw [lookup_cons_ne (hself o (reserved_of_core ho)).2.2.1]; exact lA o ho
    rw [den_coreOp (by decide) (lS "app" (by decide)) m]
    simp only [List.map_cons, List.map_nil]
    have e1 : M.den ((n, Meaning.exp fun _ => u) :: (f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ) (.name f2) m = F m := by
      rw [den, lookup_cons_ne hnf.symm]; simp [List.lookup]
    have e2 : M.den ((n, Meaning.exp fun _ => u) :: (f2, Meaning.exp F) :: (f1, Meaning.exp F) :: ρ) (.name n) m = u := by
      simp [den, List.lookup]
    rw [e1, e2, hFA m]
    show _ = M.fapply _ _
    exact (Fcn_apply h (e := fun u => M.fixGv ρ f1 y γ a b F u m) hu).symm
  · rw [if_neg (by omega)]; simp

/-- A run of two functions that apply each other (`fixRun_exists`): the names are the module's
(none reserved, `y` neither function's, `n` not `f2`), `a` and `b` of `FixE`. -/
def FixData (g : List (_root_.String × List _root_.String × Expr)) : Prop :=
  ∃ (f1 f2 n y : _root_.String) (γ : NatGuard) (a b : Expr), g = fixRunDefs f1 f2 n y γ a b ∧
    f1 ∉ reserved ∧ f2 ∉ reserved ∧ n ∉ reserved ∧ y ∉ reserved ∧ f1 ≠ f2 ∧ n ≠ f2 ∧ y ≠ f1 ∧
    FixE f1 y 0 a ∧ FixE f1 y γ.bound b

theorem FixData.names {g : List (_root_.String × List _root_.String × Expr)} (fd : FixData g) :
    ∀ q ∈ g, q.1 ∉ reserved := by
  obtain ⟨f1, f2, n, y, γ, a, b, rfl, hf1, hf2, -⟩ := fd
  intro q hq
  simp only [fixRunDefs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> assumption

theorem FixData.nil {g : List (_root_.String × List _root_.String × Expr)} (fd : FixData g) :
    ∀ q ∈ g, q.2.1 = [] := by
  obtain ⟨f1, f2, n, y, γ, a, b, rfl, -⟩ := fd
  intro q hq
  simp only [fixRunDefs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

theorem fixData_exists (h : M.Axioms) {ρ : Scope U} (gd : GoodScope M ρ) {g : List (_root_.String × List _root_.String × Expr)}
    (fd : FixData g) : ∃ H, ∀ c, H c = M.knotBody (M.runMean ρ g) H c := by
  obtain ⟨f1, f2, n, y, γ, a, b, rfl, hf1, hf2, hn, hy, h12, hnf, hyf1, fa, fb⟩ := fd
  exact fixRun_exists h gd hf1 hf2 hn hy h12 hnf hyf1 fa fb

theorem readOffAt_lookup_exp (G : _root_.Nat × List (Arg U) × Moment U → U) (x : _root_.String)
    (B : List (_root_.String × Bool)) : ∀ (i : _root_.Nat) (A : List (_root_.String × Bool)), x ∉ A.map (·.1) →
    (readOffAt G i (A ++ (x, false) :: B)).lookup x = some (.exp fun m => G (i + A.length, [], m))
  | i, [], _ => by simp [readOffAt, List.lookup]
  | i, (y, b) :: A, hx => by
    have hy : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (.head _)
    rw [List.cons_append, readOffAt, List.lookup, hy, readOffAt_lookup_exp G x B (i + 1) A fun h => hx (.tail _ h)]
    simp only [List.length_cons, show i + 1 + A.length = i + (A.length + 1) by omega]

/-- Of a run with distinct names, `g = g1 ++ q :: g2`, bound to `H`, `q` without parameters is `H` at index
`g2.length`. -/
theorem knotScope_lookup_exp (M : Model U) (ρ : Scope U) {g1 g2 : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr} (hn : ((g1 ++ q :: g2).map (·.1)).Nodup) (hq : q.2.1 = [])
    (H : _root_.Nat × List (Arg U) × Moment U → U) :
    (M.knotScope ρ (g1 ++ q :: g2) H).lookup q.1 = some (.exp fun m => H (g2.length, [], m)) := by
  obtain ⟨A, hA, hl⟩ := M.runMean_at ρ [] g1 g2 q
  have hnames := M.runMean_names ρ [] (g1 ++ q :: g2)
  rw [hA] at hnames
  simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hnames
  have hA1 : A.map (·.1) = (g2.map (·.1)).reverse :=
    (List.append_inj hnames (by simp [hl])).1
  have hx : q.1 ∉ A.map (·.1) := by
    rw [hA1, List.mem_reverse]
    intro h
    simp only [List.map_append, List.map_cons] at hn
    exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 h
  have hop : (M.plainMeaning ([] ++ M.runMean ρ g1 [] ++ ρ) q.2.1 q.2.2).isOp = false := by
    simp [plainMeaning, hq, Meaning.isOp]
  unfold knotScope readOff knotKinds
  simp only [hA, List.map_append, List.map_cons, hop]
  rw [readOffAt_lookup_exp H q.1 _ 0 _ (by simpa [List.map_map, Function.comp_def] using hx)]
  simp [hl]

/-- And `knotBody` of the run at that index is `q`'s body, in the scope of the run bound to `H`. -/
theorem knotBody_at_exp (M : Model U) (ρ : Scope U) {g1 g2 : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr} (hq : q.2.1 = [])
    (H : _root_.Nat × List (Arg U) × Moment U → U) (a : List (Arg U) × Moment U) :
    M.knotBody (M.runMean ρ (g1 ++ q :: g2)) H (g2.length, a) =
      M.den (M.knotScope ρ (g1 ++ q :: g2) H ++ M.runMean ρ g1 (M.knotScope ρ (g1 ++ q :: g2) H) ++ ρ) q.2.2 a.2 := by
  obtain ⟨A, hA, hl⟩ := M.runMean_at ρ (M.knotScope ρ (g1 ++ q :: g2) H) g1 g2 q
  unfold knotBody
  rw [show readOff (knotKinds (M.runMean ρ (g1 ++ q :: g2))) H = M.knotScope ρ (g1 ++ q :: g2) H from rfl, hA,
    List.getElem?_append_right (by omega), hl, Nat.sub_self]
  simp [plainMeaning, hq, Meaning.at, List.append_assoc]

/-- The run of two functions that apply each other, as `ModOk` asks of it: `FixData`, and what
`DefsRep` asks of each function. -/
def FixRun (θ : Kinds) (O R : List _root_.String) (g : List (_root_.String × List _root_.String × Expr)) : Prop :=
  ∃ (f1 f2 n y : _root_.String) (γ : NatGuard) (a b : Expr), g = fixRunDefs f1 f2 n y γ a b ∧
    f1 ∉ reserved ∧ f2 ∉ reserved ∧ n ∉ reserved ∧ y ∉ reserved ∧ f1 ≠ f2 ∧ n ≠ f2 ∧ y ≠ f1 ∧
    FixE f1 y 0 a ∧ FixE f1 y γ.bound b ∧ FcnLit θ O R y (.name "Nat") (natIf y γ a b) ∧
    FcnLit θ O R n (.name "Nat") (.op "app" [.name f2, .name n]) ∧ θ.fcns f1 = true ∧ θ.fcns f2 = true ∧
    f1 ∈ O ∧ f1 ∈ R ∧ f2 ∈ O ∧ f2 ∈ R

theorem FixRun.data {θ : Kinds} {O R : List _root_.String} {g : List (_root_.String × List _root_.String × Expr)}
    (fr : FixRun θ O R g) : FixData g := by
  obtain ⟨f1, f2, n, y, γ, a, b, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := fr
  exact ⟨f1, f2, n, y, γ, a, b, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- Each unit of a run but its first, at `p`, is joined to the unit before it: some unit before `p` mentions
a definition at or after `p`, all within the run, which sits in `l` from `s`. -/
theorem runsBy_conn {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) :
    ∀ (l : List τ), ∀ g ∈ runsBy d m l, ∃ s, (∀ k (hk : k < g.length), l[s + k]? = some g[k]) ∧
      ∀ p, 1 ≤ p → ∀ (hp : p < g.length), ∃ i j, ∃ (hi : i < g.length) (hj : j < g.length), i < p ∧ p ≤ j ∧
        ∃ y ∈ d g[j], m y g[i]
  | [], g, hg => by simp [runsBy] at hg
  | u :: post, g, hg => by
    rw [runsBy_cons] at hg
    have hspec := cutBy_spec d m [u] post
    have hmin := cutBy_min d m [u] post
    generalize cutBy d m [u] post = c at hspec hmin hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨0, fun k hk => ?_, fun p hp1 hp => ?_⟩
      · cases k with
        | zero => simp
        | succ k =>
          have : k < c := by simp at hk; omega
          simp
      · have hpc : p - 1 < c := by simp at hp; omega
        obtain ⟨u', hu', y, hy, hm⟩ := hmin (p - 1) hpc
        have hu'G : u' ∈ (u :: post.take c).take p := by
          have : (u :: post.take c).take p = [u] ++ post.take (p - 1) := by
            obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
            simp [List.take_take, show min q c = q by omega]
          rw [this]; exact hu'
        obtain ⟨i, hi, hiu⟩ := List.mem_take_iff_getElem.1 hu'G
        have hiG : i < (u :: post.take c).length := by simp at hi ⊢; omega
        have hiu' : (u :: post.take c)[i] = u' := by rw [← hiu]
        obtain ⟨w, hw, hyw⟩ := List.mem_flatMap.1 hy
        obtain ⟨t, ht, hwt⟩ := List.mem_drop_iff_getElem.1 hw
        have htc : p - 1 + t < c := by
          by_cases hcon : p - 1 + t < c
          · exact hcon
          exfalso
          refine hspec u' (by rw [← hiu']; simp) y (List.mem_flatMap.2 ⟨w, ?_, hyw⟩) hm
          rw [← hwt]
          exact List.mem_drop_iff_getElem.2 ⟨p - 1 + t - c, by omega, by congr 1; omega⟩
        have hjG : p + t < (u :: post.take c).length := by simp only [List.length_cons, List.length_take]; omega
        refine ⟨i, p + t, hiG, hjG, by simp at hi; omega, by omega, y, ?_, by rw [hiu']; exact hm⟩
        have : (u :: post.take c)[p + t] = w := by
          rw [← hwt]
          obtain ⟨q, hq⟩ : ∃ q, p + t = q + 1 := ⟨p - 1 + t, by omega⟩
          simp only [hq, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
          congr 1; omega
        rw [this]; exact hyw
    · obtain ⟨s, hs, hc⟩ := runsBy_conn d m (post.drop c) g hg
      refine ⟨c + 1 + s, fun k hk => ?_, hc⟩
      rw [show c + 1 + s + k = (c + s + k) + 1 by omega]
      simp only [List.getElem?_cons_succ]
      rw [← hs k hk]
      simp [show c + (s + k) = c + s + k by omega]
termination_by l => l.length
decreasing_by simp; omega

/-- Where each unit that mentions a definition at or after it, to that definition, is `ok` from it to there, or
is one of two units `fx` takes (a pair no unit of which is `ok`, none of two pairs sharing a unit), a run
that mentions one of its own definitions is all `ok`, or that pair. -/
theorem span_runs {τ : Type v} (d : τ → List _root_.String) (m : _root_.String → τ → Prop) (ok : τ → Prop)
    (fx : τ → τ → Prop) (hfx1 : ∀ u v, fx u v → ¬ ok u ∧ ¬ ok v) (hfx2 : ∀ u v w, fx u v → fx v w → False)
    (l : List τ)
    (hs : ∀ i j (hj : j < l.length) (hij : i ≤ j), (∃ y ∈ d l[j], m y (l[i]'(by omega))) →
      (∀ k (hk : k < l.length), i ≤ k → k ≤ j → ok l[k]) ∨ (j = i + 1 ∧ fx (l[i]'(by omega)) l[j])) :
    ∀ g ∈ runsBy d m l, (∃ u ∈ g, ∃ y ∈ g.flatMap d, m y u) → (∀ v ∈ g, ok v) ∨ ∃ A B, g = [A, B] ∧ fx A B := by
  intro g hg hint
  obtain ⟨s, hsg, hconn⟩ := runsBy_conn d m l g hg
  have hge : ∀ k (hk : k < g.length), ∃ hl : s + k < l.length, l[s + k]'hl = g[k] := fun k hk => by
    have := hsg k hk
    rw [List.getElem?_eq_some_iff] at this
    exact this
  by_cases hlen : g.length ≤ 1
  · left
    obtain ⟨u, hu, y, hy, hm⟩ := hint
    obtain ⟨a, g', rfl⟩ : ∃ a g', g = a :: g' := by
      cases g with
      | nil => simp at hu
      | cons a g' => exact ⟨a, g', rfl⟩
    have hg' : g' = [] := by simpa using hlen
    subst hg'
    simp only [List.mem_singleton] at hu
    subst hu
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hy
    obtain ⟨hl, hlg⟩ := hge 0 (by simp)
    have hlt : s < l.length := by simpa using hl
    have hlu : l[s]'hlt = u := by simpa using hlg
    rcases hs s s hlt (Nat.le_refl _) ⟨y, by rw [hlu]; simpa using hy, by rw [hlu]; exact hm⟩ with hk | ⟨h1, -⟩
    · intro v hv
      simp only [List.mem_singleton] at hv; subst hv
      rw [← hlu]
      exact hk s hlt (Nat.le_refl _) (Nat.le_refl _)
    · omega
  · have hlen' : 2 ≤ g.length := by omega
    have edge : ∀ p (hp1 : 1 ≤ p) (hp : p < g.length), (ok g[p - 1] ∧ ok g[p]) ∨ fx g[p - 1] g[p] := by
      intro p hp1 hp
      obtain ⟨i, j, hi, hj, hip, hpj, y, hy, hm⟩ := hconn p hp1 hp
      obtain ⟨hli, hlgi⟩ := hge i hi
      obtain ⟨hlj, hlgj⟩ := hge j hj
      rcases hs (s + i) (s + j) hlj (by omega) ⟨y, by rw [hlgj]; exact hy, by rw [hlgi]; exact hm⟩ with hk | ⟨h1, h2⟩
      · left
        obtain ⟨hl1, hlg1⟩ := hge (p - 1) (by omega)
        obtain ⟨hl2, hlg2⟩ := hge p hp
        exact ⟨by rw [← hlg1]; exact hk _ hl1 (by omega) (by omega), by rw [← hlg2]; exact hk _ hl2 (by omega) (by omega)⟩
      · right
        have hi' : i = p - 1 := by omega
        have hj' : j = p := by omega
        subst hj'
        have : fx g[i] g[j] := by rw [← hlgi, ← hlgj]; exact h2
        subst hi'
        exact this
    by_cases hex : ∃ p, ∃ (hp1 : 1 ≤ p) (hp : p < g.length), fx g[p - 1] g[p]
    · right
      obtain ⟨p, hp1, hp, hfxp⟩ := hex
      have hp1' : p = 1 := by
        rcases Nat.lt_or_ge 1 p with h2 | h2
        · exfalso
          rcases edge (p - 1) (by omega) (by omega) with ⟨ha, hb⟩ | hf
          · exact (hfx1 _ _ hfxp).1 hb
          · exact hfx2 _ _ _ hf hfxp
        · omega
      subst hp1'
      have hlen2 : g.length = 2 := by
        rcases Nat.lt_or_ge 2 g.length with h3 | h3
        · exfalso
          rcases edge 2 (by omega) (by omega) with ⟨ha, hb⟩ | hf
          · exact (hfx1 _ _ hfxp).2 ha
          · exact hfx2 _ _ _ hfxp hf
        · omega
      obtain ⟨a, b, rfl⟩ : ∃ a b, g = [a, b] := by
        match g, hlen2 with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      exact ⟨a, b, rfl, hfxp⟩
    · left
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
      by_cases hk0 : k = 0
      · subst hk0
        rcases edge 1 (by omega) (by omega) with ⟨ha, -⟩ | hf
        · exact ha
        · exact absurd ⟨1, by omega, by omega, hf⟩ hex
      · rcases edge k (by omega) hk with ⟨-, hb⟩ | hf
        · exact hb
        · exact absurd ⟨k, by omega, hk, hf⟩ hex

/-- Whether a definition without parameters, `f1[n \in Nat] == f2[n]`, is followed by `f2[y \in Nat] == IF ...`:
the shape of a run `FixRun` asks of. -/
def adjFix? : List (_root_.String × List _root_.String × Expr) → Bool
  | A :: B :: rest => (A.2.1.isEmpty && B.2.1.isEmpty && (match A.2.2, B.2.2 with
      | .bind .fcn n (.name "Nat") (.op "app" [.name f2, .name n']),
        .bind .fcn _ (.name "Nat") (.op "IF" [_, _, _]) => n == n' && f2 == B.1
      | _, _ => false)) || adjFix? (B :: rest)
  | _ => false

theorem adjFix?_of_at {A B : _root_.String × List _root_.String × Expr} (hA : A.2.1.isEmpty = true) (hB : B.2.1.isEmpty = true)
    (hs : (match A.2.2, B.2.2 with
      | .bind .fcn n (.name "Nat") (.op "app" [.name f2, .name n']),
        .bind .fcn _ (.name "Nat") (.op "IF" [_, _, _]) => n == n' && f2 == B.1
      | _, _ => false) = true) :
    ∀ (defs : List (_root_.String × List _root_.String × Expr)) (s : _root_.Nat), defs[s]? = some A → defs[s + 1]? = some B →
      adjFix? defs = true
  | [], s, h, _ => by simp at h
  | [_], s, _, h => by simp at h
  | C :: D :: rest, s, h1, h2 => by
    cases s with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Nat.zero_add] at h2
      subst h1 h2
      simp [adjFix?, hA, hB, hs]
    | succ s =>
      have := adjFix?_of_at hA hB hs (D :: rest) s (by simpa using h1) (by simpa using h2)
      simp [adjFix?, this]

theorem FixRun.adj {θ : Kinds} {O R : List _root_.String} {g : List (_root_.String × List _root_.String × Expr)}
    (fr : FixRun θ O R g) {d : (_root_.String × List _root_.String × Expr) → List _root_.String}
    {m : _root_.String → (_root_.String × List _root_.String × Expr) → Prop}
    {defs : List (_root_.String × List _root_.String × Expr)} (hg : g ∈ runsBy d m defs) : adjFix? defs = true := by
  obtain ⟨s, hs, -⟩ := runsBy_conn d m defs g hg
  obtain ⟨f1, f2, n, y, γ, a, b, rfl, -⟩ := fr
  have h0 := hs 0 (by simp [fixRunDefs])
  have h1 := hs 1 (by simp [fixRunDefs])
  simp only [fixRunDefs, Nat.add_zero] at h0 h1
  exact adjFix?_of_at (A := (f1, [], fixFcn f2 n)) (B := (f2, [], fixLit y γ a b)) rfl rfl
    (by simp [fixFcn, fixLit, natIf]) defs s (by simpa using h0) (by simpa using h1)

end Manyanlib.Ref.Spec.Model
