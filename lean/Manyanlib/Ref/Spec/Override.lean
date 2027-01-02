import Manyanlib.Ref.Spec.Params
import Manyanlib.Ref.Spec.Splice
import Manyanlib.Ref.Spec.OnePoint

/-!
# An override of the configuration, as a constant

`x <- y` where `x` is an operator of the language, as `Nat <- NatOverride`,
has `ref` check the module with `y` written in place of `x` (`overrides`).
Where `ref` finds `y`'s value, that is the module as written with the
constant `x` of that value: what TLC checks. `overConsts?` finds the
definitions as written, `x` back in place of `y`; `scopeOf_overConsts`
proves that they, `x` the value, and the definitions `ref` read mean
alike, but at `x`.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

omit M in
/-- The renaming of an override `x <- y`: `x` written as `y`. -/
def overR (x y : _root_.String) (z : _root_.String) : Option _root_.String := if z = x then some y else none

omit M in
/-- The definition `q` as `ref` reads it where `x <- y`. -/
def renDef (x y : _root_.String) (q : _root_.String × List _root_.String × Expr) : _root_.String × List _root_.String × Expr :=
  (q.1, q.2.1, q.2.2.rename (renamer (overR x y)) q.2.1)

omit M in
/-- Whether neither `x` nor `y` nor `q`'s name is bound in `q` or one of
the names renaming leaves alone, and `q` does not mention `y`: so
renaming `x` to `y` in it keeps its meaning (`den_rename`). -/
def overDef? (x y : _root_.String) (q : _root_.String × List _root_.String × Expr) : Bool :=
  let S := ["@", "$self", "$any", "SelectSeq"]
  [x, y, q.1].all (fun z => !S.contains z && !q.2.1.contains z && !q.2.2.binders.contains z) && !mentions? y q.2.2

omit M in
/-- Whether each definition before `y`'s does not mention `x`, nor `y`'s. -/
def beforeY? (x y : _root_.String) : List (_root_.String × List _root_.String × Expr) → Bool
  | [] => true
  | q :: L => !mentions? x q.2.2 && (q.1 == y || beforeY? x y L)

omit M in
theorem beforeY?_sound {x y : _root_.String} : ∀ {L : List (_root_.String × List _root_.String × Expr)},
    beforeY? x y L = true → ∀ pre q post, L = pre ++ q :: post → Mentions x q.2.2 → y ∈ pre.map (·.1)
  | [], _, pre, _, _, e, _ => by cases pre <;> cases e
  | q0 :: L, h, pre, q, post, e, hm => by
    simp only [beforeY?, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
    cases pre with
    | nil =>
      cases e
      rw [mentions?_complete hm] at h; cases h.1
    | cons p pre =>
      cases e
      rcases h.2 with h2 | h2
      · simp [h2]
      · exact .tail _ (beforeY?_sound h2 pre q post rfl hm)

theorem untouched_over {x y : _root_.String} {S : List _root_.String} (hx : x ∉ S) (hy : y ∉ S) :
    Untouched (overR x y) S :=
  ⟨fun z hz => by simp only [overR]; rw [if_neg fun (e : z = x) => hx (e ▸ hz)],
   fun a a' h => by simp only [overR] at h; split at h <;> cases h; exact hy⟩

theorem untouched_overExt {x y w : _root_.String} {S : List _root_.String} (hx : x ∉ S) (hy : y ∉ S) (hw : w ∉ S) :
    Untouched (extR (overR x y) w w) S := by
  refine ⟨fun z hz => ?_, fun a a' h => ?_⟩
  · simp only [extR, overR]
    rw [if_neg fun (e : z = w) => hw (e ▸ hz), if_neg fun (e : z = x) => hx (e ▸ hz)]
  · simp only [extR, overR] at h
    split at h
    · cases h; exact hw
    · split at h <;> cases h; exact hy

omit M in
theorem overDef?_parts {x y : _root_.String} {q : _root_.String × List _root_.String × Expr} (h : overDef? x y q = true) :
    (∀ z ∈ [x, y, q.1], z ∉ ["@", "$self", "$any", "SelectSeq"] ∧ z ∉ q.2.1 ∧ z ∉ q.2.2.binders) ∧
      ¬ Mentions y q.2.2 := by
  simp only [overDef?, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun z hz => ?_, fun hm => by rw [mentions?_complete hm] at h; cases h.2⟩
  have := h.1 z hz
  obtain ⟨⟨a, b⟩, c⟩ := this
  exact ⟨by simpa using a, by simpa using b, by simpa using c⟩

/-- Two definitions that mean alike under each binding of their
parameters and their name mean alike. -/
theorem meaningOf_ext {F T : Scope U} {x : _root_.String} {ps : List _root_.String} {d' d : Expr}
    (k1 : ∀ (G : List (Arg U) → Exp U) as,
      M.den (M.bindParams ps as ++ (x, .op G) :: F) d' = M.den (M.bindParams ps as ++ (x, .op G) :: T) d)
    (k2 : ∀ as, M.den (M.bindParams ps as ++ F) d' = M.den (M.bindParams ps as ++ T) d)
    (k0 : ps = [] → M.den F d' = M.den T d) :
    M.meaningOf F x ps d' = M.meaningOf T x ps d := by
  by_cases hp : ps = []
  · subst hp
    unfold meaningOf
    simp only [List.isEmpty_nil, ite_true, k0 rfl]
  · unfold meaningOf
    rw [M.opOf_ext k1]
    simp only [List.isEmpty_iff, hp, ite_false]

/-- The parts of `q`, renamed `x` to `y` where `ref` read it, mean in `F`
what they mean in `T`, where those agree but at `x`, and, where `q`
mentions `x`, `F` has at `y` what `T` has at `x`. -/
theorem over_keys {F T : Scope U} {x y : _root_.String} {q : _root_.String × List _root_.String × Expr}
    (hq : overDef? x y q = true) (hqx : q.1 ≠ x)
    (h1 : ∀ z, z ≠ x → F.lookup z = T.lookup z)
    (h2 : Mentions x q.2.2 → q.1 ≠ y ∧ F.lookup y = T.lookup x ∧ (F.lookup y).isSome) :
    (∀ (G : List (Arg U) → Exp U) as, M.den (M.bindParams q.2.1 as ++ (q.1, .op G) :: F) (renDef x y q).2.2 =
      M.den (M.bindParams q.2.1 as ++ (q.1, .op G) :: T) q.2.2) ∧
    (∀ as, M.den (M.bindParams q.2.1 as ++ F) (renDef x y q).2.2 = M.den (M.bindParams q.2.1 as ++ T) q.2.2) ∧
    (q.2.1 = [] → M.den F (renDef x y q).2.2 = M.den T q.2.2) := by
  obtain ⟨hS, hy⟩ := overDef?_parts hq
  obtain ⟨hxs, hxp, hxb⟩ := hS x (by simp)
  obtain ⟨hys, hyp, hyb⟩ := hS y (by simp)
  obtain ⟨hqs, hqp, hqb⟩ := hS q.1 (by simp)
  obtain ⟨w, ps, d⟩ := q
  simp only [renDef] at *
  by_cases hm : Mentions x d
  · -- `x` renamed to `y`, where `F` has at `y` what `T` has at `x`
    obtain ⟨hwy, hl, hs⟩ := h2 hm
    have hR : Ren (overR x y) F T := ⟨fun z hz hi => h1 z fun e => by simp [overR, e] at hz,
      fun a a' h => by
        simp only [overR] at h
        split at h
        · next e => cases h; subst e; exact ⟨hl, hs⟩
        · cases h⟩
    have hc : Untouched (overR x y) ["@", "$self", "$any", "SelectSeq"] := untouched_over hxs hys
    have hI : ∀ z, Mentions z d → overR x y z = none → ∀ a, overR x y a ≠ some z := fun z hz _ a h => by
      simp only [overR] at h; split at h
      · cases h; exact hy hz
      · cases h
    have hB : ∀ z ∈ ps, overR x y z = none := (untouched_over hxp hyp).1
    have hU : Untouched (overR x y) d.binders := untouched_over hxb hyb
    have hx' : overR x y w = none := by simp [overR, hqx]
    have hwi : ∀ a, overR x y a ≠ some w := fun a h => by
      simp only [overR] at h; split at h
      · cases h; exact hwy rfl
      · cases h
    have he : d.rename (renamer (extR (overR x y) w w)) ps = d.rename (renamer (overR x y)) ps :=
      rename_congr d ps fun z _ _ a => by
        by_cases hzw : z = w
        · subst hzw; cases a <;> simp [renameAct, renamer, extR, overR, hqx]
        · exact congrFun (renameAct_of_eq (by simp [renamer, extR, hzw])) a
    refine ⟨fun G as => ?_, fun as => ?_, fun hp => ?_⟩
    · rw [← he]
      refine den_rename (untouched_overExt hxs hys hqs) d
        ((hR.consRen (.op G) hx' hwi).push _ ((untouched_overExt hxp hyp hqp).mono fun z hz => keys_zip hz))
        (untouched_overExt hxp hyp hqp).1 (untouched_overExt hxb hyb hqb) fun z hz hzn a ha => ?_
      simp only [extR, overR] at hzn ha
      split at ha
      · cases ha; split at hzn <;> cases hzn; next h => exact h rfl
      · split at ha
        · cases ha; exact hy hz
        · cases ha
    · exact den_rename hc d (hR.push _ ((untouched_over hxp hyp).mono fun z hz => keys_zip hz)) hB hU hI
    · subst hp
      exact den_rename hc d hR (fun _ h => by cases h) hU hI
  · -- `x` not mentioned: renaming leaves it as it is
    have he : d.rename (renamer (overR x y)) ps = d := by
      rw [rename_congr d ps (g := renamer fun _ => none) fun z _ hz a => congrFun (renameAct_of_eq (by
        have hzx : z ≠ x := fun e => hm (e ▸ hz)
        simp [renamer, overR, hzx])) a]
      exact Expr.rename_self _ d ps fun _ _ _ => by simp [renamer]
    have hA : Agree F T d := fun z hz => h1 z fun e => hm (e ▸ hz)
    rw [he]
    exact ⟨fun G as => den_agree d ((hA.cons w _).append _), fun as => den_agree d (hA.append _),
      fun _ => den_agree d hA⟩

/-- Of an override `x <- y`, at definitions `pre` as written and as `ref`
read them, above `F0` and `T0`: the scopes agree but at `x`, and once `y`
is defined, `F` has at `y` what `T` has at `x`. -/
def OverInv (M : Model U) (x y : _root_.String) (F0 T0 : Scope U) (pre : List (_root_.String × List _root_.String × Expr)) : Prop :=
  (∀ z, z ≠ x → (M.scopeOf F0 (pre.map (renDef x y))).lookup z = (M.scopeOf T0 pre).lookup z) ∧
  (y ∈ pre.map (·.1) → (M.scopeOf F0 (pre.map (renDef x y))).lookup y = (M.scopeOf T0 pre).lookup x ∧
    ((M.scopeOf F0 (pre.map (renDef x y))).lookup y).isSome)

theorem scopeOf_single (ρ : Scope U) (q : _root_.String × List _root_.String × Expr) :
    M.scopeOf ρ [q] = (q.1, M.meaningOf ρ q.1 q.2.1 q.2.2) :: ρ := rfl

theorem overInv_step {x y : _root_.String} {F0 T0 : Scope U} {μ : Meaning U}
    {D₀ pre rest : List (_root_.String × List _root_.String × Expr)} {q : _root_.String × List _root_.String × Expr}
    (e : D₀ = pre ++ q :: rest) (hall : ∀ q ∈ D₀, overDef? x y q = true) (hxD : x ∉ D₀.map (·.1))
    (hnd : (D₀.map (·.1)).Nodup) (hbef : beforeY? x y D₀ = true) (hxy : x ≠ y)
    (hTx : T0.lookup x = some μ)
    (hμ : ∀ pre ps d post, D₀ = pre ++ (y, ps, d) :: post →
      M.meaningOf (M.scopeOf F0 (pre.map (renDef x y))) y ps (renDef x y (y, ps, d)).2.2 = μ)
    (h : OverInv M x y F0 T0 pre) : OverInv M x y F0 T0 (pre ++ [q]) := by
  have hqD : q ∈ D₀ := by rw [e]; simp
  have hqx : q.1 ≠ x := fun h' => hxD (List.mem_map.2 ⟨q, hqD, h'⟩)
  obtain ⟨hqpre, -, -⟩ := names_split e hnd
  have h2 : Mentions x q.2.2 → q.1 ≠ y ∧ (M.scopeOf F0 (pre.map (renDef x y))).lookup y =
      (M.scopeOf T0 pre).lookup x ∧ ((M.scopeOf F0 (pre.map (renDef x y))).lookup y).isSome := fun hm => by
    have hyp := beforeY?_sound hbef pre q rest e hm
    exact ⟨fun h' => hqpre (h' ▸ hyp), h.2 hyp⟩
  obtain ⟨k1, k2, k0⟩ := over_keys (hall q hqD) hqx h.1 h2
  have hmq := meaningOf_ext k1 k2 k0
  refine ⟨fun z hz => ?_, fun hy => ?_⟩
  · rw [List.map_append, List.map_singleton, scopeOf_append, scopeOf_append, scopeOf_single, scopeOf_single]
    simp only [List.lookup]
    split
    · next he =>
      have : z = q.1 := by simpa [renDef] using he
      subst this
      simp only [renDef, beq_self_eq_true] at hmq ⊢
      rw [hmq]
    · next he =>
      have : (z == (renDef x y q).1) = false := by simpa using he
      simp only [renDef] at this
      rw [this]; exact h.1 z hz
  · rw [List.map_append, List.map_singleton, scopeOf_append, scopeOf_append, scopeOf_single, scopeOf_single]
    simp only [List.lookup, renDef, beq_false_of_ne hqx.symm]
    by_cases hqy : q.1 = y
    · -- `y`'s own definition: it means what `x` does
      obtain ⟨w, ps, d⟩ := q
      simp only at hqy
      subst hqy
      simp only [beq_self_eq_true]
      have hxp : x ∉ pre.map (·.1) := fun h' => hxD (by rw [e]; simp only [List.map_append, List.mem_append]; exact .inl h')
      rw [scopeOf_lookup hxp, hTx, ← hμ pre ps d rest e]
      exact ⟨rfl, rfl⟩
    · have hyp : y ∈ pre.map (·.1) := by
        rw [List.map_append, List.mem_append] at hy
        rcases hy with h' | h'
        · exact h'
        · simp at h'; exact absurd h'.symm hqy
      simp only [beq_false_of_ne (Ne.symm hqy)]
      exact h.2 hyp

theorem overInv_all {x y : _root_.String} {F0 T0 : Scope U} {μ : Meaning U}
    {D₀ : List (_root_.String × List _root_.String × Expr)}
    (hall : ∀ q ∈ D₀, overDef? x y q = true) (hxD : x ∉ D₀.map (·.1))
    (hnd : (D₀.map (·.1)).Nodup) (hbef : beforeY? x y D₀ = true) (hxy : x ≠ y)
    (hTx : T0.lookup x = some μ)
    (hμ : ∀ pre ps d post, D₀ = pre ++ (y, ps, d) :: post →
      M.meaningOf (M.scopeOf F0 (pre.map (renDef x y))) y ps (renDef x y (y, ps, d)).2.2 = μ)
    (h0 : ∀ z, z ≠ x → F0.lookup z = T0.lookup z) :
    ∀ (post pre : List (_root_.String × List _root_.String × Expr)), D₀ = pre ++ post → OverInv M x y F0 T0 pre →
      ∀ a b, post = a ++ b → OverInv M x y F0 T0 (pre ++ a)
  | [], pre, _, h, a, b, e => by
    have : a = [] := (List.append_eq_nil_iff.1 e.symm).1
    subst this; simpa using h
  | q :: post, pre, e, h, a, b, e' => by
    cases a with
    | nil => simpa using h
    | cons q' a =>
      cases e'
      have := overInv_step e hall hxD hnd hbef hxy hTx hμ h
      have ih := overInv_all hall hxD hnd hbef hxy hTx hμ h0 (a ++ b) (pre ++ [q]) (by rw [e]; simp) this a b rfl
      simpa using ih

theorem rename_over_self {x y : _root_.String} {d : Expr} (hm : ¬ Mentions x d) (ps : List _root_.String) :
    d.rename (renamer (overR x y)) ps = d := by
  rw [rename_congr d ps (g := renamer fun _ => none) fun z _ hz a => congrFun (renameAct_of_eq (by
    have hzx : z ≠ x := fun e => hm (e ▸ hz)
    simp [renamer, overR, hzx])) a]
  exact Expr.rename_self _ d ps fun _ _ _ => by simp [renamer]

theorem plainMeaning_congr {ρ ρ' : Scope U} {ps : List _root_.String} {d : Expr} (h : Agree ρ ρ' d) :
    M.plainMeaning ρ ps d = M.plainMeaning ρ' ps d := by
  unfold plainMeaning
  split
  · rw [den_agree d h]
  · exact congrArg Meaning.op (funext fun as => den_agree d (h.append _))

theorem meaningOf_plain {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} (hx : ¬ Mentions x d) :
    M.meaningOf ρ x ps d = M.plainMeaning ρ ps d := by
  unfold meaningOf plainMeaning
  split
  · rfl
  · rw [opOf_plain (.inl hx)]


omit M in
/-- `U` with `x` defined as `y` is, just before `y`'s definition:
`x(ps) == d`, `y(ps) == d`. -/
def withOp (x y : _root_.String) (U : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  U.flatMap fun q => if q.1 == y then [(x, q.2.1, q.2.2), q] else [q]

omit M in
theorem flatMap_withOp {x y : _root_.String} :
    ∀ {L : List (_root_.String × List _root_.String × Expr)}, y ∉ L.map (·.1) →
      L.flatMap (fun q => if q.1 == y then [(x, q.2.1, q.2.2), q] else [q]) = L
  | [], _ => rfl
  | q :: L, h => by
    have hq : (q.1 == y) = false := beq_false_of_ne fun e => h (by simp [e])
    simp only [List.flatMap_cons, hq, Bool.false_eq_true, ite_false, List.singleton_append, List.cons.injEq, true_and]
    exact flatMap_withOp fun h' => h (List.mem_cons_of_mem _ h')

omit M in
theorem withOp_split {x y : _root_.String} {A B : List (_root_.String × List _root_.String × Expr)}
    {ps : List _root_.String} {d : Expr} (hA : y ∉ A.map (·.1)) (hB : y ∉ B.map (·.1)) :
    withOp x y (A ++ (y, ps, d) :: B) = A ++ (x, ps, d) :: (y, ps, d) :: B := by
  simp only [withOp, List.flatMap_append, flatMap_withOp hA, flatMap_withOp hB, List.flatMap_cons,
    beq_self_eq_true, ite_true, List.nil_append, List.cons_append]

/-- The definitions after `y`'s, renamed `x` to `y`, mean in `F` what they
do in `T`, where `T` has at `x` what `F` has at `y`, and they agree but at `x`. -/
theorem scopeOf_post {x y : _root_.String} :
    ∀ (B : List (_root_.String × List _root_.String × Expr)) {F T : Scope U},
    (∀ q ∈ B, overDef? x y q = true) → x ∉ B.map (·.1) → y ∉ B.map (·.1) →
    (∀ z, z ≠ x → F.lookup z = T.lookup z) → F.lookup y = T.lookup x → (F.lookup y).isSome →
    ∀ z, z ≠ x → (M.scopeOf F (B.map (renDef x y))).lookup z = (M.scopeOf T B).lookup z
  | [], F, T, _, _, _, h1, _, _, z, hz => h1 z hz
  | (w, ps, d) :: B, F, T, hall, hxB, hyB, h1, h2, hs, z, hz => by
    have hwx : w ≠ x := fun e => hxB (by simp [e])
    have hwy : w ≠ y := fun e => hyB (by simp [e])
    obtain ⟨k1, k2, k0⟩ := over_keys (M := M) (hall (w, ps, d) (.head _)) hwx h1 (fun _ => ⟨hwy, h2, hs⟩)
    have hmq := meaningOf_ext (M := M) k1 k2 k0
    simp only [List.map_cons, renDef, scopeOf_cons] at hmq ⊢
    refine scopeOf_post B (fun q hq => hall q (.tail _ hq)) (fun h' => hxB (.tail _ h'))
      (fun h' => hyB (.tail _ h')) (fun z' hz' => ?_) ?_ ?_ z hz
    · simp only [List.lookup]
      by_cases hzw : z' = w
      · subst hzw; simp [hmq]
      · simp only [beq_false_of_ne hzw]; exact h1 z' hz'
    · simp only [List.lookup, beq_false_of_ne (Ne.symm hwy), beq_false_of_ne (Ne.symm hwx)]; exact h2
    · simp only [List.lookup, beq_false_of_ne (Ne.symm hwy)]; exact hs

/-- Of definitions `D`, and `U'` with `x` written for `y`: `U'` with `x`
defined as `y` is, just before it, means what `D` does but at `x`. -/
theorem scopeOf_withOp {ρ : Scope U} {x y : _root_.String} {D U' : List (_root_.String × List _root_.String × Expr)}
    (hxy : x ≠ y) (hD : U'.map (renDef x y) = D) (hall : ∀ q ∈ U', overDef? x y q = true)
    (hxD : x ∉ U'.map (·.1)) (hnd : (U'.map (·.1)).Nodup) (hbef : beforeY? x y U' = true)
    {ps : List _root_.String} {d : Expr} (hf : (y, ps, d) ∈ D) :
    ∀ z, z ≠ x → (M.scopeOf ρ D).lookup z = (M.scopeOf ρ (withOp x y U')).lookup z := by
  rw [← hD] at hf
  obtain ⟨⟨w, ps', dq⟩, hq, hqe⟩ := List.mem_map.1 hf
  simp only [renDef, Prod.mk.injEq] at hqe
  obtain ⟨hw, hps, hdq⟩ := hqe
  subst hw hps
  obtain ⟨A, B, eAB⟩ := List.append_of_mem hq
  obtain ⟨hA, hB, -⟩ := names_split eAB hnd
  simp only at hA hB
  have hnm : ∀ pre q post, U' = pre ++ q :: post → w ∉ pre.map (·.1) → ¬ Mentions x q.2.2 :=
    fun pre q post e hy hm => hy (beforeY?_sound hbef pre q post e hm)
  have hmA : ∀ q ∈ A, ¬ Mentions x q.2.2 := fun q hqA => by
    obtain ⟨a1, a2, e'⟩ := List.append_of_mem hqA
    refine hnm a1 q (a2 ++ (w, ps', dq) :: B) (by rw [eAB, e', List.append_assoc]; rfl) fun h => hA ?_
    rw [e']; simp [h]
  have hmq : ¬ Mentions x dq := hnm A (w, ps', dq) B eAB hA
  have hmy : ¬ Mentions w dq := (overDef?_parts (hall _ hq)).2
  have hdq' : d = dq := hdq.symm.trans (rename_over_self (y := w) hmq ps')
  subst hdq'
  have hAr : A.map (renDef x w) = A := by
    conv => rhs; rw [← List.map_id A]
    exact List.map_congr_left fun q hqA => by
      simp only [renDef, rename_over_self (hmA q hqA), id]
  have hDe : D = A ++ (w, ps', d) :: B.map (renDef x w) := by
    rw [← hD, eAB, List.map_append, List.map_cons, hAr]
    simp only [renDef, rename_over_self hmq]
  rw [hDe, eAB, withOp_split hA hB]
  have hxB : x ∉ B.map (·.1) := fun h => hxD (by rw [eAB]; simp [h])
  have hxF : x ≠ w := hxy
  simp only [scopeOf_append, scopeOf_cons]
  refine scopeOf_post B (fun q hqB => hall q (by rw [eAB]; simp [hqB])) hxB hB (fun z hz => ?_) ?_ ?_
  · by_cases hzw : z = w
    · subst hzw
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq]
      rw [meaningOf_plain hmy, meaningOf_plain hmy]
      refine plainMeaning_congr fun v hv => ?_
      have hvx : v ≠ x := fun e => hmq (e ▸ hv)
      simp [List.lookup, beq_false_of_ne hvx]
    · simp only [List.lookup, beq_false_of_ne hzw, beq_false_of_ne hz]
  · simp only [List.lookup, beq_self_eq_true, beq_false_of_ne hxF]
    rw [meaningOf_plain hmy, meaningOf_plain hmq]
  · simp [List.lookup]

omit M in
/-- The definitions `D`, `y` written back as `x`. -/
def unren (x y : _root_.String) (D : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  D.map fun q => (q.1, q.2.1, q.2.2.rename (renamer (overR y x)) q.2.1)

omit M in
/-- Of each override `x <- y`, after those of `X`, where `D` has `y`
defined: the definitions as written, `x` in place of `y`, and `x` a
constant of the value `val` finds of `y`'s definition where it takes no
arguments (`Nat <- NatOverride`); else an operator `x(ps) == d` defined
just before `y(ps) == d` (`Seq <- LimitedSeq`), which `opSubsts?` takes for
an operator constant. -/
def overConsts? (val : Expr → Option Val) (Γ X : List _root_.String) : List (_root_.String × _root_.String) →
    List (_root_.String × List _root_.String × Expr) →
    Option (List (_root_.String × Val) × List (_root_.String × List _root_.String × Expr))
  | [], D => some ([], D)
  | (x, y) :: O, D => match D.find? (·.1 == y) with
    | some (_, ps, d) =>
      if !Γ.contains x && x != y && !(D.map (·.1)).contains x && decide (D.map (·.1)).Nodup && laterOk? D &&
          (unren x y D).all (overDef? x y) && beforeY? x y (unren x y D) &&
          sameDefs? ((unren x y D).map (renDef x y)) D && X.all (fun z => !mentions? z d) then
        match ps, val d with
        | [], some v => (overConsts? val (Γ ++ [x]) (X ++ [x]) O (unren x y D)).map fun (vs, D') => ((x, v) :: vs, D')
        | _, _ => overConsts? val Γ (X ++ [x]) O (withOp x y (unren x y D))
      else none
    | none => none

/-- Where `val` is right of the definitions `D₀` above constants `Γ₀`,
and `D` above `Γ` means as they do but at `X`: what `overConsts?` makes
of them means as they do but at `X` and the overrides. -/
theorem scopeOf_overConsts {ι : _root_.String → U} {val : Expr → Option Val} {Γ₀ : List (_root_.String × Val)}
    {D₀ : List (_root_.String × List _root_.String × Expr)}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀) d m = M.ofVal ι v) :
    ∀ (O : List (_root_.String × _root_.String)) (Γ : List (_root_.String × Val)) (X : List _root_.String)
    (D : List (_root_.String × List _root_.String × Expr)) {vs D'},
    (∀ z, z ∉ X → (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀).lookup z =
      (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup z) →
    overConsts? val (Γ.map (·.1)) X O D = some (vs, D') →
    (∀ z, z ∉ X → z ∉ O.map (·.1) → (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀).lookup z =
      (M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope) D').lookup z)
  | [], Γ, X, D, vs, D', hinv, h => by
    simp only [overConsts?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.append_nil]
    exact fun z hz _ => hinv z hz
  | (x, y) :: O, Γ, X, D, vs, D', hinv, h => by
    unfold overConsts? at h
    split at h
    · next w ps d hf =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hΓ, hxy⟩, hxD⟩, hnd⟩, hl⟩, hall⟩, hbef⟩, hsame⟩, hX⟩ := hc
        have hwy : w = y := by simpa using List.find?_some hf
        subst hwy
        have hD : (unren x w D).map (renDef x w) = D := sameDefs?_sound hsame
        have hnames : (unren x w D).map (·.1) = D.map (·.1) := by simp [unren]
        have hxD' : x ∉ (unren x w D).map (·.1) := by rw [hnames]; simpa using hxD
        have hnd' : ((unren x w D).map (·.1)).Nodup := by rw [hnames]; simpa using hnd
        have hxy' : x ≠ w := by simpa using hxy
        have hall' : ∀ q ∈ unren x w D, overDef? x w q = true := List.all_eq_true.1 hall
        have hxΓ : x ∉ Γ.map (·.1) := by simpa using hΓ
        have hcm : (M.constScope ι Γ).map (·.1) = Γ.map (·.1) := by simp [constScope]
        split at h
        · next v hv =>
          obtain ⟨⟨vs', D''⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          -- `x` beneath the definitions as written, its value; else the scopes are one
          have h0 : ∀ z, z ≠ x → (M.constScope ι Γ ++ M.preludeScope).lookup z =
              (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup z := fun z hz => by
            rw [constScope_append, List.append_assoc]
            by_cases hzΓ : z ∈ (M.constScope ι Γ).map (·.1)
            · rw [lookup_app_mem hzΓ, lookup_app_mem hzΓ]
            · rw [lookup_app_not hzΓ, lookup_app_not hzΓ, lookup_app_not (by simp [constScope]; exact hz)]
          have hTx : (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup x = some (.exp fun _ => M.ofVal ι v) := by
            rw [constScope_append, List.append_assoc, lookup_app_not (by rw [hcm]; exact hxΓ)]
            simp [constScope]
          -- where `y` is defined, it means `x`'s value
          have hμ : ∀ pre ps d0 post, unren x w D = pre ++ (w, ps, d0) :: post →
              M.meaningOf (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) (pre.map (renDef x w))) w ps
                (renDef x w (w, ps, d0)).2.2 = .exp fun _ => M.ofVal ι v := fun pre ps d0 post e => by
            have eD : D = pre.map (renDef x w) ++ renDef x w (w, ps, d0) :: post.map (renDef x w) := by
              rw [← hD, e]; simp
            have hmem : renDef x w (w, ps, d0) ∈ D := by rw [eD]; simp
            have hfm : (w, [], d) ∈ D := List.mem_of_find?_eq_some hf
            have heq : renDef x w (w, ps, d0) = (w, [], d) := by
              obtain ⟨A, B, eAB⟩ := List.append_of_mem hfm
              obtain ⟨hnA, hnB, -⟩ := names_split eAB (by simpa using hnd)
              rw [eAB, List.mem_append, List.mem_cons] at hmem
              rcases hmem with h' | h' | h'
              · exact absurd (List.mem_map.2 ⟨_, h', rfl⟩) hnA
              · exact h'
              · exact absurd (List.mem_map.2 ⟨_, h', rfl⟩) hnB
            have hps : ps = [] := by have := congrArg (·.2.1) heq; simpa [renDef] using this
            subst hps
            rw [heq]
            have eD' : D = pre.map (renDef x w) ++ (w, [], d) :: post.map (renDef x w) := by rw [eD, heq]
            have hlx := laterOk?_sound hl _ _ _ eD'
            unfold meaningOf
            simp only [List.isEmpty_nil, ite_true, Meaning.exp.injEq]
            funext m
            rw [← hval d v hv m]
            refine congrFun (den_agree d fun z hz => ?_) m
            have hzw : z ≠ w := fun e' => hlx.2 rfl (e' ▸ hz)
            have hzB : z ∉ (post.map (renDef x w)).map (·.1) := fun h' => hlx.1 z h' hz
            have hzX : z ∉ X := fun h' => by
              have := List.all_eq_true.1 hX z h'
              rw [mentions?_complete hz] at this; cases this
            rw [hinv z hzX, eD', scopeOf_append, scopeOf_cons, scopeOf_lookup hzB]
            simp only [List.lookup, beq_false_of_ne hzw]
          have hall0 := overInv_all (M := M) hall' hxD' hnd' hbef hxy' hTx hμ h0
          have hpre : ∀ a b, unren x w D = a ++ b →
              OverInv M x w (M.constScope ι Γ ++ M.preludeScope) (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope) a :=
            fun a b e => by
              have := hall0 (unren x w D) [] rfl ⟨fun z hz => h0 z hz, fun h' => by simp at h'⟩ a b e
              simpa using this
          have hfull := (hpre (unren x w D) [] (by simp)).1
          rw [hD] at hfull
          have hΓ' : (Γ ++ [(x, v)]).map (·.1) = Γ.map (·.1) ++ [x] := by simp
          rw [← hΓ'] at hr
          have ih1 := scopeOf_overConsts hval O (Γ ++ [(x, v)]) (X ++ [x]) (unren x w D)
            (fun z hz => by
              have hzX : z ∉ X := fun h' => hz (List.mem_append_left _ h')
              have hzx : z ≠ x := fun h' => hz (List.mem_append_right _ (by simp [h']))
              rw [hinv z hzX, hfull z hzx]) hr
          intro z hzX hzO
          have hzx : z ≠ x := fun h' => hzO (by simp [h'])
          rw [ih1 z (by simpa [hzx] using hzX) (fun h' => hzO (by simp at h' ⊢; exact .inr h')), List.append_assoc]
          rfl
        · -- an operator: `x` defined as `y` is, just before it
          have ih1 := scopeOf_overConsts hval O Γ (X ++ [x]) (withOp x w (unren x w D))
            (fun z hz => by
              have hzX : z ∉ X := fun h' => hz (List.mem_append_left _ h')
              have hzx : z ≠ x := fun h' => hz (List.mem_append_right _ (by simp [h']))
              rw [hinv z hzX]
              exact scopeOf_withOp hxy' hD hall' hxD' hnd' hbef (List.mem_of_find?_eq_some hf) z hzx) h
          intro z hzX hzO
          have hzx : z ≠ x := fun h' => hzO (by simp [h'])
          exact ih1 z (by simpa [hzx] using hzX) (fun h' => hzO (by simp at h' ⊢; exact .inr h'))
      · cases h
    · cases h

omit M in
/-- The configuration's substitutions `Ns` and overrides `O`, each as a
constant of the value `val` finds: `substConsts?`, then `overConsts?`;
of definitions none of which mentions a later one (`laterOk?`). -/
def writtenConsts? (val : Expr → Option Val) (Γ Ns : List _root_.String) (O : List (_root_.String × _root_.String))
    (D : List (_root_.String × List _root_.String × Expr)) :
    Option (List (_root_.String × Val) × List (_root_.String × List _root_.String × Expr)) :=
  if !laterOk? D then none else
  match substConsts? val Γ Ns D with
  | some (vs, D') => (overConsts? val (Γ ++ vs.map (·.1)) [] O D').map fun (vo, D'') => (vs ++ vo, D'')
  | none => none

/-- What `writtenConsts?` makes of the definitions `D` and constants `Γ`
means as they do, but at the overridden operators. -/
theorem scopeOf_writtenConsts {ι : _root_.String → U} {val : Expr → Option Val} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) d m = M.ofVal ι v)
    {Ns : List _root_.String} {O : List (_root_.String × _root_.String)} {vs D'}
    (h : writtenConsts? val (Γ.map (·.1)) Ns O D = some (vs, D')) :
    (∀ z, z ∉ O.map (·.1) → (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup z =
      (M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope) D').lookup z) := by
  unfold writtenConsts? at h
  split at h
  · cases h
  split at h
  · next vs1 D1 hsc =>
    obtain ⟨⟨vo, D2⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hs := scopeOf_substConsts hval Ns Γ D (fun _ => rfl) hsc
    rw [show Γ.map (·.1) ++ vs1.map (·.1) = (Γ ++ vs1).map (·.1) by simp] at hr
    have ho := scopeOf_overConsts hval O (Γ ++ vs1) [] D1 (fun z _ => hs z) hr
    rw [List.append_assoc] at ho
    exact fun z hz => ho z (by simp) hz
  · cases h

omit M in
theorem writtenConsts?_later {val : Expr → Option Val} {Γ Ns : List _root_.String} {O : List (_root_.String × _root_.String)}
    {D : List (_root_.String × List _root_.String × Expr)} {r} (h : writtenConsts? val Γ Ns O D = some r) : Later D := by
  unfold writtenConsts? at h
  split at h
  · cases h
  · next hl => exact fun pre q post e => (laterOk?_sound (by simpa using hl) pre q post e).imp_left fun h y hy hu => h y hy hu.1

omit M in
/-- Whether `writtenOk?` reads `m` with the module it extends first written
in its place (`splice`): that module is one `flatOk?` does not take as
extended (it instantiates a module of its own), and `splices?` holds. -/
def splicesWritten? (mods : List Module) (m : Module) : Bool :=
  !(m.extends_.all fun x => match mods.find? (·.name == x) with
      | some n => plainL? mods mods.length n
      | none => true) && splices? mods (mods.length - 1) m

omit M in
/-- `flatOk?` of `e` in `m` as written: where `splicesWritten?`, in `m` with
the module it extends first written in its place, which `ref` flattens to the
same definitions as `fm`'s (those of `fm` all in `D`, those of the spliced
flattening in `D` and `D`'s in it, by `flatOk?`). -/
def writtenFlat? (mods : List Module) (m fm : Module) (D : List (_root_.String × List _root_.String × Expr))
    (Γ Θ : List _root_.String) (e : Expr) : Bool :=
  if splicesWritten? mods m then
    match flattenParts mods (splice mods m) [] (mods.length + 1) false with
    | .ok fm' => flatOk? mods mods.length (splice mods m) fm' D Γ Θ e && fm.defs.all (hasDef? D)
    | .error _ => false
  else flatOk? mods mods.length m fm D Γ Θ e

/-- A module `m` that is read spliced means the same as its splice. -/
theorem defined_splicesWritten {mods : List Module} {m : Module} (h : splicesWritten? mods m = true)
    (σ : Scope U) : M.defined mods (mods.length + 1) m σ = M.defined mods (mods.length + 1) (splice mods m) σ := by
  unfold splicesWritten? at h
  simp only [Bool.and_eq_true] at h
  have hs := h.2
  obtain ⟨n, hn⟩ : ∃ n, mods.length = n + 1 := by
    cases hl : mods.length with
    | zero =>
      have : mods = [] := List.length_eq_zero_iff.1 hl
      subst this
      simp [splices?] at hs
    | succ n => exact ⟨n, rfl⟩
  rw [hn, Nat.add_sub_cancel] at hs
  have f := unitsFlat_splice hs
  rw [hn]
  show M.defined mods (n + 2) m σ = M.defined mods (n + 2) (splice mods m) σ
  rw [M.defined_seq f.1, M.defined_seq f.2, M.definedSeq_splice hs]

omit M in
/-- What `writtenFlat?` gives of the definitions `D`. -/
theorem writtenFlat?_defs {mods : List Module} {m fm : Module} {D : List (_root_.String × List _root_.String × Expr)}
    {Γ Θ : List _root_.String} {e : Expr} (h : writtenFlat? mods m fm D Γ Θ e = true) :
    (D.map (·.1)).Nodup ∧ fm.defs.all (hasDef? D) = true ∧ laterUses? D = true := by
  unfold writtenFlat? at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true] at h
      have hf := h.1
      simp only [flatOk?, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hndu⟩, -⟩, -⟩, -⟩, hlu⟩, -⟩ := hf.1
      exact ⟨hndu, h.2, hlu⟩
    · cases h
  · simp only [flatOk?, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hndu⟩, -⟩, hfmD⟩, -⟩, hlu⟩, -⟩ := h.1
    exact ⟨hndu, hfmD, hlu⟩

/-- Where `writtenFlat?` holds, `e` means in `m` as written, with the
constants `κ` (each of `Γ` a value, or any meaning where `m` is read as it is
and has no instances), what it means in the definitions `D`. -/
theorem writtenFlat?_at {mods : List Module} {m fm : Module} {κ : Scope U} {Γ Θ : List _root_.String} {e : Expr}
    (hκ : ValScope κ Γ Θ ∨ (m.instances = [] ∧ splicesWritten? mods m = false))
    (hfl : flattenParts mods m [] (mods.length + 1) = .ok fm)
    {D : List (_root_.String × List _root_.String × Expr)} (h : writtenFlat? mods m fm D Γ Θ e = true) (P : Scope U) :
    M.den (P ++ ((M.defined mods (mods.length + 1) m (κ ++ M.preludeScope)).map (·.2) ++ κ ++ M.preludeScope)) e =
      M.den (P ++ M.scopeOf (κ ++ M.preludeScope) D) e := by
  unfold writtenFlat? at h
  by_cases hs : splicesWritten? mods m = true
  · rw [if_pos hs] at h
    cases hf' : flattenParts mods (splice mods m) [] (mods.length + 1) false with
    | error _ => rw [hf'] at h; cases h
    | ok fm' =>
      rw [hf'] at h
      simp only [Bool.and_eq_true] at h
      have hκ' : ValScope κ Γ Θ := hκ.resolve_right fun h' => by rw [hs] at h'; exact absurd h'.2 (by simp)
      rw [defined_splicesWritten hs]
      exact flatOk?_at (.inl hκ') hf' h.1 P
  · have hs' : splicesWritten? mods m = false := by simpa using hs
    rw [if_neg hs] at h
    exact flatOk?_at (hκ.imp_right fun h' => h'.1) hfl h P

omit M in
/-- The definition `q` with the forms in its body written as their bounded form
(`Module.rewriteForms`). -/
def rwDef (q : _root_.String × List _root_.String × Expr) : _root_.String × List _root_.String × Expr :=
  (q.1, q.2.1, q.2.2.rewriteForms)

omit M in
/-- Whether the constants `Γ` and operator constants `Θ` and each definition of `defs` (the
module as written) are none of the operators the forms are read by, and each of `D` (`ref`'s
definitions, with the forms written as their bounded form) has a name of `defs`. -/
def formsOk? (defs : List (_root_.String × List _root_.String × Expr)) (Γ Θ : List _root_.String)
    (D : List (_root_.String × List _root_.String × Expr)) : Bool :=
  (Γ ++ Θ).all (!onePointOps.contains ·) &&
    (D.all (fun q => defs.any (·.1 == q.1)) &&
      defs.all fun p => !onePointOps.contains p.1 && p.2.1.all (!onePointOps.contains ·))

/-- Definitions whose names and parameters are none of the operators the forms are read by mean
what they do with the forms written as their bounded form, above a scope that binds none of them. -/
theorem scopeOf_map_rw (h : M.Axioms) {D : List (_root_.String × List _root_.String × Expr)}
    (hD : ∀ p ∈ D, p.1 ∉ onePointOps ∧ ∀ y ∈ p.2.1, y ∉ onePointOps) {ρ : Scope U} (hρ : OnePointFree ρ) :
    M.scopeOf ρ (D.map rwDef) = M.scopeOf ρ D := by
  induction D generalizing ρ with
  | nil => rfl
  | cons q D ih =>
    obtain ⟨x, ps, d⟩ := q
    obtain ⟨hx, hps⟩ := hD _ (List.mem_cons_self ..)
    have hm : M.meaningOf ρ x ps d.rewriteForms = M.meaningOf ρ x ps d := by
      unfold meaningOf
      split
      · exact congrArg Meaning.exp (den_rewriteForms h hρ _)
      · refine congrArg Meaning.op (M.opOf_ext fun G as => ?_)
        exact den_rewriteForms h ((hρ.cons hx (.op G)).append _ fun r hr => hps _ (List.of_mem_zip hr).1) _
    rw [List.map_cons, rwDef, scopeOf_cons, scopeOf_cons, hm]
    exact ih (fun p hp => hD p (List.mem_cons_of_mem _ hp)) (hρ.cons hx _)

omit M in
theorem unapart_map_rw {defs D : List (_root_.String × List _root_.String × Expr)}
    (h : D.all (fun q => defs.any (·.1 == q.1)) = true) :
    D.map (unapart (defs.map rwDef)) = (D.map (unapart defs)).map rwDef := by
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have hq' := List.any_eq_true.1 (List.all_eq_true.1 h q hq)
  unfold unapart
  rw [Function.comp, List.find?_map]
  cases hf : defs.find? (·.1 == q.1) with
  | some p =>
    rw [show ((fun x : _root_.String × List _root_.String × Expr => x.1 == q.1) ∘ rwDef) = fun x => x.1 == q.1 from rfl, hf]
    rfl
  | none =>
    obtain ⟨x, hx, hx'⟩ := hq'
    exact absurd hx' (by simpa using List.find?_eq_none.1 hf x hx)

/-- `scopeOf_unapart` of definitions `ref` wrote the forms of as their bounded form: the
definitions as written, named back, mean what they do. -/
theorem scopeOf_forms (h : M.Axioms) {defs D : List (_root_.String × List _root_.String × Expr)} {ρ : Scope U}
    (hρ : OnePointFree ρ) (hap : D.all (fun q => apartOk? (unapart (defs.map rwDef) q) q) = true)
    (hf : (D.all (fun q => defs.any (·.1 == q.1)) &&
      defs.all fun p => !onePointOps.contains p.1 && p.2.1.all (!onePointOps.contains ·)) = true) :
    M.scopeOf ρ D = M.scopeOf ρ (D.map (unapart defs)) := by
  obtain ⟨hD, hd⟩ := Bool.and_eq_true _ _ ▸ hf
  rw [scopeOf_unapart hap, unapart_map_rw hD]
  refine scopeOf_map_rw h (fun p hp => ?_) hρ
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 (List.all_eq_true.1 hD q hq)
  have : unapart defs q ∈ defs := by
    unfold unapart
    cases hf : defs.find? (·.1 == q.1) with
    | some p => exact List.mem_of_find?_eq_some hf
    | none => exact absurd hx' (by simpa using List.find?_eq_none.1 hf x hx)
  have := List.all_eq_true.1 hd _ this
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at this
  refine ⟨fun hm => ?_, fun y hy hm => ?_⟩
  · rw [List.contains_iff_mem.2 hm] at this; cases this.1
  · have := this.2 y hy; rw [List.contains_iff_mem.2 hm] at this; cases this

/-- Constants and operator constants that are none of the operators the forms are read by, above
the prelude, bind none of them. -/
theorem onePointFree_val {κ : Scope U} {Γ Θ : List _root_.String} (hκ : ValScope κ Γ Θ)
    (hg : (Γ ++ Θ).all (!onePointOps.contains ·) = true) : OnePointFree (κ ++ M.preludeScope) := fun o ho => by
  have hn : o ∉ Γ ++ Θ := fun hm => by
    have := List.all_eq_true.1 hg o hm
    rw [List.contains_iff_mem.2 ho] at this; cases this
  rw [List.lookup_append, hκ.none (fun h => hn (List.mem_append_left _ h)) (fun h => hn (List.mem_append_right _ h)),
    Option.none_or]
  exact onePointFree_prelude o ho

/-- A variable, which no definition, constant or operator of the prelude is named as, is no operator of the scope
the definitions are read in: `Expr.onePoint` takes it as a name bound to a value (`bs`). -/
theorem scopeOf_notOp {κ : Scope U} {Γ Θ : List _root_.String} {D : List (_root_.String × List _root_.String × Expr)}
    {y : _root_.String} (hκ : ValScope κ Γ Θ) (h : unbound? D (Γ ++ Θ) y = true) :
    NotOp (M.scopeOf (κ ++ M.preludeScope) D) y :=
  fun f hf => by rw [unbound?_val hκ h] at hf; cases hf

omit M in
/-- `flatOk?` of `e`, which names none of the overridden operators, in
the definitions `D` with each parameter `ref` named apart named back and each form it wrote as
its bounded form written again,
over the constants `Γ` and the operator constants `Θ`. -/
def writtenOk? (mods : List Module) (m fm : Module) (D : List (_root_.String × List _root_.String × Expr))
    (Γ Θ : List _root_.String) (O : List (_root_.String × _root_.String)) (e : Expr) : Bool :=
  (D.all (fun q => apartOk? (unapart (fm.defs.map rwDef) q) q) && formsOk? fm.defs Γ Θ D) &&
    writtenFlat? mods m fm (D.map (unapart fm.defs)) Γ Θ e && avoids? (O.map (·.1)) e

end Manyanlib.Ref.Spec.Model
