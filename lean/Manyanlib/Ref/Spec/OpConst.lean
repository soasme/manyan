import Manyanlib.Ref.Spec.InstParams

/-!
# Operator constants substituted

What `ref`'s flattening defines for an operator constant `Op(_, ..)` of
`k` arguments that an instance substitutes (`substDef`): `I!$Op(#p0, …)
== LET q0 == #p0 IN … e` for `Op <- LAMBDA q0, … : e`, and `I!$Op(#p0,
…) == y(LET #z == #p0 IN #z, …)` for `Op <- y`. Each means what the
substitution does (`substMeaning`): an operator of `k` arguments, each
read as a value (`lambdaEntry_meaning` with `subst_of_plain`;
`nameEntry_meaning`, whatever `y` is bound to: a definition, or a
parameter of the instance).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

omit M in
/-- `letsOf`, unfolded from the outermost `LET`. -/
def letsR : List (_root_.String × _root_.String) → Expr → Expr
  | [], b => b
  | (q, p) :: l, b => .letIn q [] (.name p) (letsR l b)

omit M in
theorem letsR_concat : ∀ (l : List (_root_.String × _root_.String)) (x : _root_.String × _root_.String) (b : Expr),
    letsR (l ++ [x]) b = letsR l (.letIn x.1 [] (.name x.2) b)
  | [], _, _ => rfl
  | (q, p) :: l, x, b => by simp only [List.cons_append, letsR, letsR_concat l x b]

omit M in
theorem letsOf_eq : ∀ (l : List (_root_.String × _root_.String)) (b : Expr), letsOf l b = letsR l.reverse b
  | [], _ => rfl
  | x :: l, b => by
    unfold letsOf at *
    rw [List.foldl_cons, List.reverse_cons, letsR_concat]
    exact letsOf_eq l _

theorem den_letIn_nil (ρ : Scope U) (x : _root_.String) (d b : Expr) :
    M.den ρ (.letIn x [] d b) = M.den ((x, .exp (M.den ρ d)) :: ρ) b := by
  rw [den]; simp only [List.isEmpty_nil, ite_true]

/-- Under the `LET`s, each `q` is bound to what its `p` means outside them. -/
theorem den_letsR (σ : Scope U) (b : Expr) : ∀ (L : List (_root_.String × _root_.String)) (l : Scope U),
    (∀ qp ∈ L, qp.2 ∉ l.map (·.1) ∧ qp.2 ∉ L.map (·.1)) →
    M.den (l ++ σ) (letsR L b) = M.den ((L.map fun qp => (qp.1, Meaning.exp (M.den σ (.name qp.2)))).reverse ++ l ++ σ) b
  | [], l, _ => by simp [letsR]
  | (q, p) :: L, l, h => by
    have hp := h (q, p) (.head _)
    have hv : M.den (l ++ σ) (.name p) = M.den σ (.name p) := by
      rw [den, den, lookup_app_not hp.1]
    rw [letsR, den_letIn_nil, hv]
    have ih := den_letsR σ b L ((q, .exp (M.den σ (.name p))) :: l) fun qp hq => by
      have h1 := h qp (.tail _ hq)
      refine ⟨fun hm => ?_, fun hm => h1.2 (List.mem_cons_of_mem _ hm)⟩
      rcases List.mem_cons.1 hm with he | hm
      · exact h1.2 (by simp [he])
      · exact h1.1 hm
    rw [List.cons_append] at ih
    rw [ih]
    simp [List.append_assoc]

/-- Parameters `qs` bound to the values of parameters `ps` (as many) read
in `σ`: `qs` bound to the arguments' values. -/
theorem bindParams_norm {ρ : Scope U} {qs ps : List _root_.String} (as : List (Arg U))
    (hlen : ps.length = qs.length) (hnd : ps.Nodup) :
    qs.zip (ps.map fun p => Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) =
      M.bindParams qs ((as.map (Arg.toExp M)).map .exp) := by
  rw [bindParams_eq qs]
  apply List.ext_getElem
  · have := length_padded (M := M) qs.length ((as.map (Arg.toExp M)).map .exp)
    simp at this ⊢; omega
  · intro i h1 h2
    have hq : i < qs.length := by simp at h1; omega
    have hp : i < ps.length := by omega
    simp only [List.getElem_zip, List.getElem_map]
    congr 1
    rw [den_param hnd i hp]
    unfold padded
    by_cases ha : i < as.length
    · rw [List.getElem_append_left (by simpa using ha), List.getElem_append_left (by simpa using ha)]
      simp [argBind]
    · rw [List.getElem_append_right (by simpa using ha), List.getElem_append_right (by simpa using ha)]
      simp [argBind, Arg.toExp]

/-- `Op <- LAMBDA qs : b`, flattened. -/
theorem lambdaEntry_meaning {ρ : Scope U} {qs ps : List _root_.String} {b : Expr}
    (hlen : ps.length = qs.length) (hq : qs ≠ []) (hnd : ps.Nodup) (hps : ∀ p ∈ ps, p ∉ qs)
    (hb : ∀ z, Mentions z b → z ∉ ps) :
    M.plainMeaning ρ ps (letsOf (qs.zip ps) b) = M.argMeaning ρ (.lambda qs b) := by
  have hp : ps ≠ [] := fun e => hq (List.eq_nil_of_length_eq_zero (by rw [← hlen, e]; rfl))
  unfold plainMeaning argMeaning
  simp only [List.isEmpty_iff, hp, ite_false, denArgs]
  congr 1; funext as
  rw [letsOf_eq]
  have := den_letsR (M := M) (M.bindParams ps as ++ ρ) b (qs.zip ps).reverse [] fun qp hm => by
    refine ⟨by simp, fun hk => ?_⟩
    have h2 : qp.2 ∈ ps := (List.of_mem_zip (List.mem_reverse.1 hm)).2
    rw [List.map_reverse, List.map_fst_zip (by omega), List.mem_reverse] at hk
    exact hps _ h2 hk
  rw [List.nil_append] at this
  rw [this, List.append_nil, List.map_reverse, List.reverse_reverse]
  have hz : (qs.zip ps).map (fun qp => (qp.1, Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name qp.2)))) =
      qs.zip (ps.map fun p => Meaning.exp (M.den (M.bindParams ps as ++ ρ) (.name p))) := by
    rw [List.zip_map_right]; rfl
  rw [hz, bindParams_norm as hlen hnd]
  refine den_agree b fun z hz' => ?_
  by_cases hk : z ∈ (M.bindParams qs ((as.map (Arg.toExp M)).map .exp)).map (·.1)
  · rw [lookup_app_mem hk, lookup_app_mem hk]
  · rw [lookup_app_not hk, lookup_app_not hk, lookup_app_not (by rw [bindParams_keys]; exact hb z hz')]

/-- A definition of parameters `ps` meaning what `e` does as an argument
means what `e` does substituted for a constant of as many arguments. -/
theorem subst_of_plain {ρ : Scope U} {ps : List _root_.String} {body e : Expr} (hp : ps ≠ [])
    (h : M.plainMeaning ρ ps body = M.argMeaning ρ e) : M.plainMeaning ρ ps body = M.substMeaning ps.length ρ e := by
  have hk : ps.length ≠ 0 := fun e => hp (List.length_eq_zero_iff.1 e)
  unfold substMeaning
  rw [if_neg hk, ← h]
  unfold plainMeaning
  rw [if_neg (by simpa [List.isEmpty_iff] using hp)]
  dsimp only
  congr 1; funext as; rw [bindParams_fit]

/-- `Op <- y`, `y` bound to anything, flattened: `y` applied to the
values of the arguments, as many as `Op` takes. -/
theorem nameEntry_meaning {ρ : Scope U} {y : _root_.String} {ps : List _root_.String} {m : Meaning U}
    (hp : ps ≠ []) (hnd : ps.Nodup) (hy : y ∉ ps) (hl : ρ.lookup y = some m) :
    M.plainMeaning ρ ps (.op y (ps.map fun p => .letIn "#z" [] (.name p) (.name "#z"))) =
      M.substMeaning ps.length ρ (.name y) := by
  have hk : ps.length ≠ 0 := fun e => hp (List.length_eq_zero_iff.1 e)
  unfold plainMeaning substMeaning argMeaning
  rw [if_neg (by simpa [List.isEmpty_iff] using hp), if_neg hk]
  simp only [denArgs, hl]
  have hargs : ∀ as (l : List _root_.String), M.denArgs (M.bindParams ps as ++ ρ)
      (l.map fun p => .letIn "#z" [] (.name p) (.name "#z")) =
      l.map fun p => Arg.exp (M.den (M.bindParams ps as ++ ρ) (.name p)) := by
    intro as l
    induction l with
    | nil => rw [List.map_nil, denArgs]; rfl
    | cons p l ih =>
      simp only [List.map_cons, denArgs, ih, den_letIn_nil]
      congr 2
  have hne : (ps.map fun p => Expr.letIn "#z" [] (.name p) (.name "#z")).isEmpty = false := by
    cases ps with
    | nil => exact absurd rfl hp
    | cons => rfl
  cases m with
  | exp v =>
    dsimp only
    congr 1; funext as
    have hy' : y ∉ (M.bindParams ps as).map (·.1) := by rw [bindParams_keys]; exact hy
    rw [den, lookup_app_not hy', hl]
    simp only [hne, Bool.false_eq_true, ite_false]
  | op g =>
    dsimp only
    congr 1; funext as
    have hy' : y ∉ (M.bindParams ps as).map (·.1) := by rw [bindParams_keys]; exact hy
    rw [den, lookup_app_not hy', hl]
    dsimp only
    rw [hargs]
    congr 1
    have hf : (M.fitArgs ps.length as).length = ps.length := by unfold fitArgs; simp; omega
    apply List.ext_getElem
    · simp [hf]
    · intro i h1 h2
      have hi : i < ps.length := by simpa using h1
      simp only [List.getElem_map]
      rw [den_param hnd i hi]
      congr 1
      simp only [padded, fitArgs, List.getElem_take]
