import Manyanlib.Ref.Spec.Fragment
import Manyanlib.Ref.Spec.Runs

/-!
# Two functions that apply each other

`f1[n \in Nat] == f2[n]` defined before `f2[n \in Nat] == IF n = 0 THEN a ELSE b`,
with `RECURSIVE f2`, are parameterless definitions that apply each other: a run
of `den`'s `knot`. Their functions satisfy the definitions together
(`fixRun_exists`): `f2` is the function `CHOOSE` picks where `b` applies `f1` only at
`n - j`, and `f1` is that function.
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

/-- The run `f1[n \in Nat] == f2[n]`, `f2[y \in Nat] == IF guard THEN a ELSE b`. -/
def fixRunDefs (f1 f2 n y : _root_.String) (γ : NatGuard) (a b : Expr) :
    List (_root_.String × List _root_.String × Expr) :=
  [(f1, [], fixFcn f2 n), (f2, [], natRec f2 y γ a b)]

theorem lookup_cons_ne {z x : _root_.String} (h : z ≠ x) (μ : Meaning U) (r : Scope U) :
    ((x, μ) :: r).lookup z = r.lookup z := by
  have : (z == x) = false := by simpa using h
  simp [List.lookup, this]

theorem fixRun_exists (h : M.Axioms) {ρ : Scope U} (gd : GoodScope M ρ) {f1 f2 n y : _root_.String}
    (hf1 : f1 ∉ reserved) (hf2 : f2 ∉ reserved) (hn : n ∉ reserved) (hy : y ∉ reserved)
    (h12 : f1 ≠ f2) (hnf : n ≠ f2) (hyf1 : y ≠ f1) (hyf2 : y ≠ f2) {γ : NatGuard} {a b : Expr}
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
      σ.lookup f1 = some (.exp F) → M.den σ (natRec f2 y γ a b) m = F m := by
    intro σ l lN lf
    have hNat : M.den σ (.name "Nat") m = M.Nat := by simp [den, lN, free]
    have hbody : ∀ f u, M.den ((y, Meaning.exp fun _ => u) :: ("$self", Meaning.exp fun _ => f) :: σ)
        (.letIn f2 [] (.name "$self") (natIf y γ a b)) m = M.fixGv ρ f1 y γ a b F u m := fun f u => by
      have e1 : M.den ((y, Meaning.exp fun _ => u) :: ("$self", Meaning.exp fun _ => f) :: σ) (.name "$self") =
          fun _ => f := by
        rw [den, lookup_cons_ne (hself "$self" hself').2.2.2 _ _]
        simp [List.lookup]
      rw [den]
      simp only [List.isEmpty_nil, ↓reduceIte, e1]
      refine fixGv_den gd hf1 hy hyf1 fa fb (fun o ho => ?_) ?_ ?_ m
      · have := hself o (reserved_of_core ho)
        rw [lookup_cons_ne this.2.1, lookup_cons_ne (by rintro rfl; exact hy (reserved_of_core ho)),
          lookup_cons_ne (core_ne_self ho)]
        exact l o ho
      · rw [lookup_cons_ne h12, lookup_cons_ne hyf1.symm, lookup_cons_ne (hself "$self" hself').1.symm]; exact lf
      · rw [lookup_cons_ne hyf2]; simp [List.lookup]
    have hD : M.den σ (natRec f2 y γ a b) m = M.Choice fun f => M.eq f (M.Fcn M.Nat fun u =>
        M.den ((y, Meaning.exp fun _ => u) :: ("$self", Meaning.exp fun _ => f) :: σ)
          (.letIn f2 [] (.name "$self") (natIf y γ a b)) m) := by
      unfold natRec; rw [den]; simp only [hNat]
    rw [hD]
    simp only [hbody]
    rw [← hFA m]
    exact holds_eq.1 (M.chooseI (fun f => M.eq f (F m)) (F m) (holds_eq.2 rfl))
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

end Manyanlib.Ref.Spec.Model
