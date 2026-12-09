import Ref.Spec.Eval

/-!
# Sets ref keeps unevaluated, in every model

Ref keeps a set it does not enumerate unevaluated, as `Nat`, `SUBSET S`
or `[S -> T]`, and asks of it only `\in` (a quantifier over it, or `=`
with it, is `unknown`). Such a value stands for a set as `\in` answers
of it (`MemRep`): what ref answers of a value with nothing kept
unevaluated holds in every model of TLAPS's axioms.
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U}

/-- `v` stands for the set `S` as `\in` asks of it, at every depth. -/
def MemRep (M : Model U) (ι : _root_.String → U) (w : World) (v : Val) (S : U) : Prop :=
  ∀ n a r, Ground a → M.Wf ι a → (tie Oracle.exec w n).mem a v = .ok r →
    (r = true ↔ M.holds (M.mem (M.ofVal ι a) S))

variable (h : M.Axioms) {w : World}
include h

theorem memRep_of_rep {v : Val} {S : U} (hι : ∀ x y, ι x = ι y → x = y) (r : Rep M ι v S) : MemRep M ι w v S :=
  fun _ _ _ ga wa e => (holds_of_rep (mem_rep h hι ⟨ga, wa, rfl⟩ r e)).symm

omit h in
theorem tie_mem_succ (k : _root_.Nat) : (tie Oracle.exec w (k + 1)).mem = (tie Oracle.exec w k).member := rfl

omit h in
theorem tie_mem_zero {a v : Val} {r : Bool} (e : (tie Oracle.exec w 0).mem a v = .ok r) : False := by
  simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e

omit h in
/-- What `apart` answers is never a value. -/
theorem apart_not_ok {n : _root_.Nat} {why : _root_.String} {r : Bool} :
    (tie Oracle.exec w n).O.apart why ≠ .ok r := by
  simp [tie_O, Oracle.exec, undef, throw, throwThe, MonadExceptOf.throw]

theorem memRep_nat : MemRep M ι w (.lazy .nat) M.Nat := fun n a r ga _ e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      rw [ofVal_int, ofInt_mem_Nat h]; simp
    | _ => exact absurd e apart_not_ok

theorem memRep_int : MemRep M ι w (.lazy .int) M.Int := fun n a r ga _ e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      simp only [ofVal_int, ofInt_mem_Int h]
    | _ => exact absurd e apart_not_ok

omit h in
/-- `\A x \in l : x \in S` of an enumerated set, as `\in` answers of `S`. -/
theorem all_memRep {v : Val} {S : U} (r : MemRep M ι w v S) {k : _root_.Nat} {l : List Val}
    (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : strictAll (l.map ((tie Oracle.exec w k).mem · v)) = .ok b) :
    (b = true ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S)) := by
  rw [strictAll_ok e]
  refine forall₂_congr fun u hu => ?_
  obtain ⟨t, et⟩ := strictAll_total e u hu
  rw [et, ← r k u t (gl u hu).1 (gl u hu).2 et]; simp

theorem memRep_subset {v : Val} {S : U} (r : MemRep M ι w v S) : MemRep M ι w (.lazy (.subset v)) (M.SUBSET S) :=
  fun n a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | @set l gl =>
      simp only [Val.isSet, ↓reduceIte, Ctx.subseteq, Ctx.all] at e
      rw [all_memRep r (fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩) e, ofVal_set, holds_mem_SUBSET h]
      simp only [holds_mem_enum h, List.mem_map]
      constructor
      · rintro hl x ⟨u, hu, rfl⟩; exact hl u hu
      · intro hx u hu; exact hx _ ⟨u, hu, rfl⟩
    | _ => simp only [Val.isSet, Bool.false_eq_true, ↓reduceIte] at e; exact absurd e apart_not_ok

omit h in
theorem notFcn_not_ok {n : _root_.Nat} {v : Val} (hv : v.isFcn = false) {r : Bool} :
    (tie Oracle.exec w n).notFcn v ≠ .ok r := fun e => by
  unfold Ctx.notFcn at e
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at e
  split at e
  · exact apart_not_ok (soft_ok e)
  · exact apart_not_ok e

theorem memRep_funSet (hι : ∀ x y, ι x = ι y → x = y) {a b : Val} {A B : U} (ra : Rep M ι a A)
    (rb : MemRep M ι w b B) : MemRep M ι w (.lazy (.funSet a b)) (M.FuncSet A B) := fun n f r gf wf e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases gf with
    | @fcn g g1 g2 g3 =>
      simp only [Val.isFcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ctx.domain, pure, Except.pure,
        bind, Except.bind] at e
      rcases et : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) a with _ | t
      · rw [et] at e; cases e
      rw [et] at e
      have hdom := eq_sound h hι w k (.set fun u hu => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact g1 p hp) ra.1 (wf_keys wf) ra.2.1 et
      rw [ofVal_keys h, ← ra.2.2] at hdom
      rw [holds_mem_FuncSet h]
      cases t
      · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at e; subst e
        simp only [Bool.false_eq_true, false_iff]
        intro hm; exact absurd hm.2.1 (by simpa using hdom)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      have hd : M.DOMAIN (M.ofVal ι (.fcn g)) = A := hdom.1 rfl
      obtain ⟨ga, wa, rfl⟩ := ra
      cases ga with
      | @set l gl =>
        simp only [Ctx.all] at e
        have wl := wf_set.1 wa
        rw [strictAll_ok e]
        have isF : M.holds (M.isAFcn (M.ofVal ι (.fcn g))) := by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _
        simp only [isF, hd, true_and, ofVal_set, holds_mem_enum h, List.mem_map]
        constructor
        · rintro hl x ⟨u, hu, rfl⟩
          obtain ⟨y, ey, em⟩ := bind_ok (hl u hu)
          have ry := app_rep h hι ⟨.fcn g1 g2 g3, wf, rfl⟩ ⟨gl u hu, wl u hu, rfl⟩ ey
          rw [ry.2.2]; exact (rb k y true ry.1 ry.2.1 em).1 rfl
        · intro hx u hu
          obtain ⟨t, et'⟩ := strictAll_total e u hu
          obtain ⟨y, ey, em⟩ := bind_ok et'
          have ry := app_rep h hι ⟨.fcn g1 g2 g3, wf, rfl⟩ ⟨gl u hu, wl u hu, rfl⟩ ey
          have := (rb k y t ry.1 ry.2.1 em).2 (by rw [← ry.2.2]; exact hx _ ⟨u, hu, rfl⟩)
          subst this; rw [ey]; exact em
      | _ => simp [Ctx.all, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | _ => simp only [Val.isFcn, Bool.not_false, ↓reduceIte] at e; exact absurd e (notFcn_not_ok rfl)

end Ref.Spec.Model
