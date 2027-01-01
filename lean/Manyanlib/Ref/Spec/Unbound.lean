import Manyanlib.Ref.Spec.Fragment
import Manyanlib.Ref.Spec.Sets
import Manyanlib.Ref.Unbind

/-!
# `\E x : x \in S /\ p` and `\E x : x = e /\ p` mean the quantifier over a set

An unbounded `\E`, `\A` or `CHOOSE` whose body opens with `x \in S` (or
`x = e`, `e = x`: `x \in {e}`, the one-point rules) means what the
quantifier over that set means, in every model of TLAPS's axioms
(`den_unbind`): `bEx`, `bAll` and `bChoose` are defined so
(`Spec/Logic.lean`), and `x = e` holds of just the `x` that `{e}` has.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

omit M in
theorem mentions?_complete {x : _root_.String} {e : Expr} (h : Mentions x e) : mentions? x e = true := by
  induction h with
  | name => unfold mentions?; simp
  | op => unfold mentions?; simp
  | arg ha _ ih => unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨⟨_, ha⟩, by simp, ih⟩
  | bindSet _ ih => unfold mentions?; simp [ih]
  | bindBody hne _ ih => unfold mentions?; simp [ih, hne]
  | select hx => unfold mentions?; subst hx; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]; exact .inr ⟨by decide, trivial⟩
  | param hx => unfold mentions?; simp [hx]
  | letDef _ ih => unfold mentions?; simp [ih]
  | letBody hne _ ih => unfold mentions?; simp [ih, hne]
  | field hm _ ih => unfold mentions?; simp only [List.any_eq_true]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | fieldSet hm _ ih => unfold mentions?; simp only [List.any_eq_true]; exact ⟨⟨_, hm⟩, by simp, ih⟩
  | exceptFcn _ ih => unfold mentions?; simp [ih]
  | exceptKey hq hk _ ih =>
    unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨⟨_, hq⟩, by simp, .inl ⟨⟨_, hk⟩, by simp, ih⟩⟩
  | exceptVal hq _ ih =>
    unfold mentions?; simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨⟨_, hq⟩, by simp, .inr ih⟩
  | @guard arms other a ha _ ih =>
    have hA : (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) = true := by
      simp only [List.any_eq_true]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold mentions?; simp only [hA, Bool.true_or])
  | @arm arms other a ha _ ih =>
    have hA : (arms.attach.any fun ⟨a, _⟩ => mentions? x a.1 || mentions? x a.2) = true := by
      simp only [List.any_eq_true]; exact ⟨⟨_, ha⟩, by simp, by simp [ih]⟩
    cases other <;> (unfold mentions?; simp only [hA, Bool.true_or])
  | other _ ih => unfold mentions?; simp [ih]
  | lamParam hx => unfold mentions?; simp [hx]
  | lamBody _ ih => unfold mentions?; simp [ih]

/-- Binding a name `e` does not mention changes nothing. -/
theorem den_cons_unm {ρ : Scope U} {x : _root_.String} (w : Meaning U) {e : Expr} (hm : mentions? x e = false) :
    M.den ((x, w) :: ρ) e = M.den ρ e :=
  den_agree e fun z hz => by
    have hzx : (z == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [mentions?_complete hz] at hm; cases hm
    simp [List.lookup, hzx]

theorem eq_bool (a b : U) : M.eq a b = M.TRUE ∨ M.eq a b = M.FALSE := by
  by_cases hh : M.holds (M.eq a b)
  · exact .inl hh
  · exact .inr (M.eqBoolean a b hh)

theorem conj_bool (A B : U) : M.conj A B = M.TRUE ∨ M.conj A B = M.FALSE := by
  unfold Model.conj
  by_cases hA : M.holds A
  · rw [cond_pos hA]
    by_cases hB : M.holds B
    · rw [cond_pos hB]; exact .inl rfl
    · rw [cond_neg hB]; exact .inr rfl
  · rw [cond_neg hA]; exact .inr rfl

theorem bool_ext {A B : U} (hA : A = M.TRUE ∨ A = M.FALSE) (hB : B = M.TRUE ∨ B = M.FALSE)
    (h : M.holds A ↔ M.holds B) : A = B := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · rw [hA, hB]
  · exact absurd (hB.symm.trans (h.1 hA)) M.falseE
  · exact absurd (hA.symm.trans (h.2 hB)) M.falseE
  · rw [hA, hB]

theorem conj_congr {A A' B : U} (h : M.holds A ↔ M.holds A') : M.conj A B = M.conj A' B := by
  unfold Model.conj
  by_cases hA : M.holds A
  · rw [cond_pos hA, cond_pos (h.1 hA)]
  · rw [cond_neg hA, cond_neg (fun h' => hA (h.2 h'))]

theorem imp_congr {A A' B : U} (h : M.holds A ↔ M.holds A') : M.imp A B = M.imp A' B := by
  unfold Model.imp
  by_cases hA : M.holds A
  · rw [cond_pos hA, cond_pos (h.1 hA)]
  · rw [cond_neg hA, cond_neg (fun h' => hA (h.2 h'))]

theorem conj_true {A : U} (hA : A = M.TRUE ∨ A = M.FALSE) : M.conj A M.TRUE = A := by
  unfold Model.conj
  rcases hA with hA | hA
  · rw [hA, cond_pos rfl, cond_pos rfl]
  · rw [hA, cond_neg M.falseE, ← hA]

/-- `den` of an operator of two arguments no scope names. -/
theorem den_prim2' {ρ : Scope U} {o : _root_.String} (ho : ρ.lookup o = none) (a b : Expr) :
    M.den ρ (.op o [a, b]) = M.prim o [M.den ρ a, M.den ρ b] := by
  funext m; rw [den, ho]; rfl

theorem den_prim1' {ρ : Scope U} {o : _root_.String} (ho : ρ.lookup o = none) (a : Expr) :
    M.den ρ (.op o [a]) = M.prim o [M.den ρ a] := by
  funext m; rw [den, ho]; rfl

omit M in
theorem lookup_cons_of_ne {ρ : Scope U} {x o : _root_.String} (w : Meaning U) (h : o ≠ x) :
    ((x, w) :: ρ).lookup o = ρ.lookup o := by
  simp [List.lookup, beq_false_of_ne h]

/-- The conjunct `x \in S` or `x = e` holds of just the members of the set the bounded quantifier ranges over. -/
theorem den_point (h : M.Axioms) {ρ : Scope U} {x : _root_.String} {m s : Expr} {el : Bool}
    (hp : pointOf? x m = some (s, el)) (hρ : ρ.lookup "=" = none ∧ ρ.lookup "\\in" = none ∧ ρ.lookup "{}" = none)
    (hx : x ≠ "=" ∧ x ≠ "\\in") (u : U) (mo : Moment U) :
    (M.den ((x, .exp fun _ => u) :: ρ) m mo = M.TRUE ∨ M.den ((x, .exp fun _ => u) :: ρ) m mo = M.FALSE) ∧
    (M.holds (M.den ((x, .exp fun _ => u) :: ρ) m mo) ↔
      M.holds (M.mem u (M.den ρ (if el then s else .op "{}" [s]) mo))) := by
  have l1 : ((x, Meaning.exp fun _ => u) :: ρ).lookup "=" = none := by
    rw [lookup_cons_of_ne _ (Ne.symm hx.1), hρ.1]
  have l2 : ((x, Meaning.exp fun _ => u) :: ρ).lookup "\\in" = none := by
    rw [lookup_cons_of_ne _ (Ne.symm hx.2), hρ.2.1]
  obtain ⟨hm, hshape⟩ := pointOf?_eq hp
  have hxu : M.den ((x, Meaning.exp fun _ => u) :: ρ) (.name x) = fun _ => u := by
    rw [den]; simp [List.lookup]
  rcases hshape with ⟨rfl, rfl⟩ | ⟨rfl, hm' | hm'⟩
  · rw [den_prim2' l2, hxu, den_cons_unm _ hm]
    exact ⟨mem_bool h _ _, Iff.rfl⟩
  · rw [hm', den_prim2' l1, hxu, den_cons_unm _ hm, if_neg (by simp), den_prim1' hρ.2.2]
    refine ⟨eq_bool _ _, ?_⟩
    show M.holds (M.eq u _) ↔ M.holds (M.mem u (M.enum [_]))
    rw [holds_eq, holds_mem_enum h]; simp
  · rw [hm', den_prim2' l1, hxu, den_cons_unm _ hm, if_neg (by simp), den_prim1' hρ.2.2]
    refine ⟨eq_bool _ _, ?_⟩
    show M.holds (M.eq _ u) ↔ M.holds (M.mem u (M.enum [_]))
    rw [holds_eq, holds_mem_enum h]; simp [eq_comm]


theorem den_any_ex {ρ : Scope U} {x : _root_.String} {body : Expr} {mo : Moment U} :
    M.den ρ (.bind .ex x (.name "$any") body) mo = M.Ex fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; rfl

theorem den_any_all {ρ : Scope U} {x : _root_.String} {body : Expr} {mo : Moment U} :
    M.den ρ (.bind .all x (.name "$any") body) mo = M.All fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; rfl

theorem den_any_choose {ρ : Scope U} {x : _root_.String} {body : Expr} {mo : Moment U} :
    M.den ρ (.bind .choose x (.name "$any") body) mo = M.Choice fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; rfl

theorem den_set_ex {ρ : Scope U} {x : _root_.String} {S body : Expr} {mo : Moment U} (hS : S ≠ .name "$any") :
    M.den ρ (.bind .ex x S body) mo = M.bEx (M.den ρ S mo) fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; simp; exact hS

theorem den_set_all {ρ : Scope U} {x : _root_.String} {S body : Expr} {mo : Moment U} (hS : S ≠ .name "$any") :
    M.den ρ (.bind .all x S body) mo = M.bAll (M.den ρ S mo) fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; simp; exact hS

theorem den_set_choose {ρ : Scope U} {x : _root_.String} {S body : Expr} {mo : Moment U} (hS : S ≠ .name "$any") :
    M.den ρ (.bind .choose x S body) mo = M.bChoose (M.den ρ S mo) fun u => M.den ((x, .exp fun _ => u) :: ρ) body mo := by
  rw [den]; simp; exact hS


/-- `\E x : x \in S /\ p`, `\A x : x \in S => p` and `CHOOSE x : x \in S /\ p`, and these with `x = e` for
`x \in {e}`, mean the quantifier over that set. -/
theorem den_unbind (h : M.Axioms) {b : Binder} {x : _root_.String} {body s p : Expr} {el : Bool} {ρ : Scope U}
    (hu : unbindParts? b x body = some (s, el, p)) (hS : (if el then s else .op "{}" [s]) ≠ .name "$any")
    (hρ : ∀ o ∈ ["/\\", "=>", "=", "\\in", "{}"], ρ.lookup o = none)
    (hx : x ∉ ["/\\", "=>", "=", "\\in", "{}"]) :
    M.den ρ (.bind b x (.name "$any") body) = M.den ρ (.bind b x (if el then s else .op "{}" [s]) p) := by
  funext mo
  have lk : ∀ o ∈ ["/\\", "=>", "=", "\\in", "{}"], ∀ w : Meaning U, ((x, w) :: ρ).lookup o = none :=
    fun o ho w => by
      rw [lookup_cons_of_ne _ (fun e => hx (by rw [← e]; exact ho)), hρ o ho]
  have hxp : x ≠ "=" ∧ x ≠ "\\in" := ⟨fun e => hx (by simp [e]), fun e => hx (by simp [e])⟩
  have pt : ∀ {m : Expr}, pointOf? x m = some (s, el) → ∀ u : U,
      (M.den ((x, .exp fun _ => u) :: ρ) m mo = M.TRUE ∨ M.den ((x, .exp fun _ => u) :: ρ) m mo = M.FALSE) ∧
      (M.holds (M.den ((x, .exp fun _ => u) :: ρ) m mo) ↔
        M.holds (M.mem u (M.den ρ (if el then s else .op "{}" [s]) mo))) :=
    fun hp u => den_point h hp ⟨hρ _ (by simp), hρ _ (by simp), hρ _ (by simp)⟩ hxp u mo
  have ht : ∀ u : U, M.den ((x, Meaning.exp fun _ => u) :: ρ) (.bool true) mo = M.TRUE := fun _ => rfl
  unfold unbindParts? at hu
  split at hu
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hpm, he⟩ := Option.map_eq_some_iff.1 hu
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    rw [den_any_ex, den_set_ex hS]
    unfold Model.bEx; congr 1; funext u
    rw [den_prim2' (lk _ (by simp) _)]
    exact conj_congr (pt hpm u).2
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hpm, he⟩ := Option.map_eq_some_iff.1 hu
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    rw [den_any_choose, den_set_choose hS]
    unfold Model.bChoose; congr 1; funext u
    rw [den_prim2' (lk _ (by simp) _)]
    exact conj_congr (pt hpm u).2
  · rename_i m q
    obtain ⟨⟨s', el'⟩, hpm, he⟩ := Option.map_eq_some_iff.1 hu
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl⟩ := he
    rw [den_any_all, den_set_all hS]
    unfold Model.bAll; congr 1; funext u
    rw [den_prim2' (lk _ (by simp) _)]
    exact imp_congr (pt hpm u).2
  · rename_i m
    split at hu
    · rename_i s' hpm
      simp only [Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl, rfl⟩ := hu
      rw [den_any_ex, den_set_ex hS]
      unfold Model.bEx; congr 1; funext u
      show _ = M.conj _ (M.den ((x, Meaning.exp fun _ => u) :: ρ) (.bool true) mo)
      rw [ht]
      exact bool_ext (pt hpm u).1 (conj_bool _ _) ((pt hpm u).2.trans (by rw [holds_conj]; exact ⟨fun hh => ⟨hh, rfl⟩, fun hh => hh.1⟩))
    · cases hu
  · rename_i m
    split at hu
    · rename_i s' hpm
      simp only [Option.some.injEq, Prod.mk.injEq] at hu; obtain ⟨rfl, rfl, rfl⟩ := hu
      rw [den_any_choose, den_set_choose hS]
      unfold Model.bChoose; congr 1; funext u
      show _ = M.conj _ (M.den ((x, Meaning.exp fun _ => u) :: ρ) (.bool true) mo)
      rw [ht]
      exact bool_ext (pt hpm u).1 (conj_bool _ _) ((pt hpm u).2.trans (by rw [holds_conj]; exact ⟨fun hh => ⟨hh, rfl⟩, fun hh => hh.1⟩))
    · cases hu
  · cases hu

end Manyanlib.Ref.Spec.Model
