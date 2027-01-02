/-
The set a `\A x \in s` of a `<Thm>_spec` is over, `s` any set the module
defines: ref's value of `s` is what `s` means.

ref's checks of the fragment (`modOk?`) are of no temporal definition, so
soundness is of the module without them (`timeless`), which nothing kept
mentions.
-/
import Manyanlib.Ref.Spec.Decide
import Manyanlib.Ref.Spec.FlatCheck

namespace Manyanlib.Ref.Spec.Model

universe u
variable {U : Type u} {M : Model U} {ι : _root_.String → U}

/-- The definitions but those `T` names. -/
def timeless (T : List _root_.String) (D : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  D.filter fun q => !T.contains q.1

/-- Definitions no kept one mentions: without them, each other name means
the same. -/
theorem scopeOf_timeless (T : List _root_.String) :
    ∀ (D : List (_root_.String × List _root_.String × Expr)) {ρa ρb : Scope U},
      (∀ y, y ∉ T → ρa.lookup y = ρb.lookup y) → (∀ q ∈ timeless T D, ∀ y, Mentions y q.2.2 → y ∉ T) →
      ∀ y, y ∉ T → (M.scopeOf ρa D).lookup y = (M.scopeOf ρb (timeless T D)).lookup y
  | [], _, _, h, _, y, hy => h y hy
  | (x, ps, d) :: D, ρa, ρb, h, hm, y, hy => by
    by_cases hx : x ∈ T
    · have e : timeless T ((x, ps, d) :: D) = timeless T D := by simp [timeless, hx]
      rw [e] at hm ⊢
      refine scopeOf_timeless T D (ρa := (x, _) :: ρa) (fun z hz => ?_) hm y hy
      have : (z == x) = false := beq_false_of_ne fun e => hz (e ▸ hx)
      rw [List.lookup, this]
      exact h z hz
    · have e : timeless T ((x, ps, d) :: D) = (x, ps, d) :: timeless T D := by simp [timeless, hx]
      rw [e] at hm ⊢
      have hd : ∀ z, Mentions z d → ρa.lookup z = ρb.lookup z := fun z hz => h z (hm _ (.head _) z hz)
      have hop : M.opOf ρa x ps d = M.opOf ρb x ps d :=
        M.opOf_congr fun l G => M.den_agree d fun z hz => lookup_append_congr l fun _ => by
          simp only [List.lookup]
          split <;> first | rfl | exact hd z hz
      refine scopeOf_timeless T D (ρa := (x, _) :: ρa) (ρb := (x, _) :: ρb) (fun z hz => ?_)
        (fun q hq => hm q (.tail _ hq)) y hy
      simp only [List.lookup]
      split
      · rw [M.den_agree d hd, hop]
      · exact h z hz

/-- A set expression `s` of the module (a set's name, or one written in
place), mentioning no temporal definition `T`, of ref's value `vs` of it in
the module without them, where ref finds that of the fragment: `s` means
the set of `vs`. -/
theorem den_set_of_ev (h : M.Axioms) (hι : M.Fresh ι) {θ : Kinds} {Γ : List (_root_.String × Val)}
    {D : List (_root_.String × List _root_.String × Expr)} {vars S Rs T : List _root_.String}
    {n : _root_.Nat} {s : Expr} {vs : List Val}
    (h_ok : modOk? θ Γ (timeless T D) vars S Rs = true)
    (cs : SetE θ (opsOf (timeless T D) S) Rs s)
    (h_later : laterUses? (timeless T D) = true)
    (h_closed : (timeless T D).all (fun q => T.all fun y => !mentions? y q.2.2) = true)
    (h_s : (T.all fun y => !mentions? y s) = true)
    (h_ev : (tie Oracle.exec (modWorld Γ (timeless T D) vars) n).ev (.mk [] none true) [] s = .ok (.set vs))
    (m : Moment U) :
    M.den (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D) s m = M.ofVal ι (.set vs) := by
  have mo := modOk?_sound h_ok
  have hr := EnvRep.nil (w := modWorld Γ (timeless T D) vars) (mo.defsRep (N := n + θ.shift (modWorld Γ (timeless T D) vars)) (mo.wf (M := M) h hι))
    (mo.modClean (mo.wf (M := M) h hι) h)
  -- a primed state of nothing stands for every moment
  have hs : StRep M ι (.mk [] none true) m := by
    refine ⟨fun _ => rfl, fun x v hv => ?_, fun hp => ?_⟩
    · cases hv
    · cases hp
  have r := ev_set_sound h hι (Δ := (modWorld Γ (timeless T D) vars).defs) (w := modWorld Γ (timeless T D) vars) rfl
    mo.hv (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) hs hr (Nat.le_refl _) cs h_ev
  have e : M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) (timeless T D)) s m =
      M.ofVal ι (.set vs) := by
    rcases r with r | ⟨⟨L, hL⟩, -⟩
    · exact r.2.2
    · cases hL
  rw [← e, scopeRec_flat (laterUses?_sound h_later)]
  have hm : ∀ q ∈ timeless T D, ∀ y, Mentions y q.2.2 → y ∉ T := fun q hq y hy hT => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h_closed q hq) y hT
    simp [mentions?_complete hy] at this
  refine congrFun (M.den_agree s fun x hx => ?_) m
  refine scopeOf_timeless (M := M) T D (ρa := M.constScope ι Γ ++ M.preludeScope)
    (ρb := M.constScope ι Γ ++ M.preludeScope) (fun _ _ => rfl) hm x fun hT => ?_
  have := List.all_eq_true.1 h_s x hT
  simp [mentions?_complete hx] at this

end Manyanlib.Ref.Spec.Model
