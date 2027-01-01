import Manyanlib.Ref.Spec.Verdict

/-!
# What an atom under a bounded quantifier is read as

`atomM` reads the body of a bounded `\\A` or `\\E` with the member of the set bound as the value that names it
(`Verdict.lean`): two environments that bind the same names to values a model has alike are read alike
(`atomM_congr`), and the name of a definition whose body is such a quantifier is read as that body (`atomN`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

omit M in
/-- Two environments that bind the same names read a name alike: a name bound, whatever the value. -/
theorem isNone_lookup_cons {ρ₁ ρ₂ : Env} (hl : ∀ y, (ρ₁.lookup y).isNone = (ρ₂.lookup y).isNone)
    (x : _root_.String) (d₁ d₂ : Def) :
    ∀ y, (((x, d₁) :: ρ₁).lookup y).isNone = (((x, d₂) :: ρ₂).lookup y).isNone := fun y => by
  simp only [List.lookup]
  cases y == x <;> simp [hl y]

omit M in
/-- Whether an instance's marked `ENABLED` is below a top is the same whatever values the environment binds. -/
theorem markedBelow_congr {defs : List (_root_.String × List _root_.String × Expr)} :
    ∀ (ρ : Env) (e : Expr) (ρ₂ : Env), (∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) →
      markedBelow defs ρ e = markedBelow defs ρ₂ e := by
  intro ρ e
  induction ρ, e using markedBelow.induct with
  | case1 ρ y => intro ρ₂ _; simp [markedBelow]
  | case2 ρ y => intro ρ₂ hl; simp only [markedBelow, hl y]
  | case3 ρ o args hE ih =>
    intro ρ₂ hl
    rw [markedBelow.eq_3 _ _ _ _ hE, markedBelow.eq_3 _ _ _ _ hE]
    congr 1
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, by simpa [ih a ha ρ₂ hl] using h⟩
  | case4 ρ b x s body ih =>
    intro ρ₂ hl
    rw [markedBelow.eq_4, markedBelow.eq_4]
    rw [ih ((x, .val (.bool true)) :: ρ₂) (isNone_lookup_cons hl _ _ _)]
  | case5 ρ e h1 h2 h3 h4 => intro ρ₂ _; cases e <;> simp_all [markedBelow]

theorem semIn_congr {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ₁ ρ₂ : Env} (h : M.constScope ι (vals ρ₁) = M.constScope ι (vals ρ₂)) (e : Expr) :
    semIn M ι κ defs ρ₁ e = semIn M ι κ defs ρ₂ e := by
  unfold semIn; rw [h]

theorem atomIn_congr {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {ρ₁ ρ₂ : Env} (h : M.constScope ι (vals ρ₁) = M.constScope ι (vals ρ₂)) (e : Expr) :
    atomIn M ι κ defs ρ₁ e = atomIn M ι κ defs ρ₂ e := by
  unfold atomIn
  split
  · split <;> simp only [semIn_congr h]
  · exact semIn_congr h e

/-- Two environments that bind the same names to values a model has alike are read alike. -/
theorem atomM_congr {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)} :
    ∀ (ρ : Env) (e : Expr) (ρ₂ : Env), M.constScope ι (vals ρ) = M.constScope ι (vals ρ₂) →
      (∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) → atomM M ι κ defs ρ e = atomM M ι κ defs ρ₂ e := by
  intro ρ e
  induction ρ, e using atomM.induct defs with
  | case1 ρ y => intro ρ₂ hc _; rw [atomM.eq_1, atomM.eq_1]; exact atomIn_congr hc _
  | case2 ρ y xs t hm hρ => 
    intro ρ₂ hc hl
    have h2 : ρ₂.lookup y = none := by simpa [hρ] using (hl y).symm
    rw [atomM.eq_2, atomM.eq_2]; simp only [hρ, h2, hm]
  | case3 ρ y h =>
    intro ρ₂ hc hl
    rw [atomM.eq_2, atomM.eq_2]
    rcases hρ : ρ.lookup y with _ | v
    · have h2 : ρ₂.lookup y = none := by simpa [hρ] using (hl y).symm
      rcases hn : nameMark defs defs.length y with _ | ⟨xs, t⟩
      · simp only [hρ, h2, hn]; exact atomIn_congr hc _
      · exact absurd hn (fun hn => h xs t hρ hn)
    · obtain ⟨w, hw⟩ : ∃ w, ρ₂.lookup y = some w := by
        rcases h' : ρ₂.lookup y with _ | w
        · have := hl y; simp [hρ, h'] at this
        · exact ⟨w, rfl⟩
      simp only [hρ, hw]; exact atomIn_congr hc _
  | case4 ρ o args hE hb ih =>
    intro ρ₂ hc hl
    have hb2 : markedBelow defs ρ₂ (.op o args) = true := by rw [← markedBelow_congr ρ _ ρ₂ hl]; exact hb
    rw [atomM.eq_3 _ _ _ _ _ _ _ hE, atomM.eq_3 _ _ _ _ _ _ _ hE, if_pos hb, if_pos hb2]
    funext m
    congr 1
    apply List.map_congr_left
    rintro ⟨a, ha⟩ _
    exact congrFun (ih a ha ρ₂ hc hl) m
  | case5 ρ o args hE hb =>
    intro ρ₂ hc hl
    have hb2 : ¬ markedBelow defs ρ₂ (.op o args) = true := by rw [← markedBelow_congr ρ _ ρ₂ hl]; exact hb
    rw [atomM.eq_3 _ _ _ _ _ _ _ hE, atomM.eq_3 _ _ _ _ _ _ _ hE, if_neg hb, if_neg hb2]
    exact atomIn_congr hc _
  | case6 ρ b x s body hb ih =>
    intro ρ₂ hc hl
    have hb2 : markedBelow defs ρ₂ (.bind b x s body) = true := by rw [← markedBelow_congr ρ _ ρ₂ hl]; exact hb
    rw [atomM.eq_4, atomM.eq_4, if_pos hb, if_pos hb2]
    funext m
    have hcs : ∀ u, M.constScope ι (vals ((x, .val u) :: ρ)) = M.constScope ι (vals ((x, .val u) :: ρ₂)) := fun u => by
      show M.constScope ι ((x, u) :: vals ρ) = M.constScope ι ((x, u) :: vals ρ₂)
      simp only [Model.constScope, List.map_cons] at hc ⊢
      rw [hc]
    have hB : ∀ e, M.ofProp (∃ u, e = M.ofVal ι u ∧ M.holds (atomM M ι κ defs ((x, .val u) :: ρ) body m)) =
        M.ofProp (∃ u, e = M.ofVal ι u ∧ M.holds (atomM M ι κ defs ((x, .val u) :: ρ₂) body m)) := fun e => by
      congr 1
      refine propext ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, ?_⟩, fun ⟨u, h1, h2⟩ => ⟨u, h1, ?_⟩⟩
      · rw [← congrFun (ih u ((x, .val u) :: ρ₂) (hcs u) (isNone_lookup_cons hl _ _ _)) m]; exact h2
      · rw [congrFun (ih u ((x, .val u) :: ρ₂) (hcs u) (isNone_lookup_cons hl _ _ _)) m]; exact h2
    have hBf := funext hB
    simp only [semIn_congr hc s, hBf]
  | case7 ρ b x s body hb =>
    intro ρ₂ hc hl
    have hb2 : ¬ markedBelow defs ρ₂ (.bind b x s body) = true := by rw [← markedBelow_congr ρ _ ρ₂ hl]; exact hb
    rw [atomM.eq_4, atomM.eq_4, if_neg hb, if_neg hb2]
    exact atomIn_congr hc _
  | case8 ρ e h1 h2 h3 h4 =>
    intro ρ₂ hc hl
    rw [atomM.eq_5 _ _ _ _ _ _ h1 h2 h3 h4, atomM.eq_5 _ _ _ _ _ _ h1 h2 h3 h4]
    exact atomIn_congr hc _

omit M in
/-- The body of the definition `y` of no parameters that is a bounded `\\A` or `\\E` with an instance's marked
`ENABLED` below it, where `y` is not the name of one that is `ENABLED` of one itself. -/
def quantBody (defs : List (_root_.String × List _root_.String × Expr)) (y : _root_.String) : Option Expr :=
  match nameMark defs defs.length y, defs.lookup y with
  | none, some ([], .bind b x s body) =>
    if markedBelow defs [] (.bind b x s body) then some (.bind b x s body) else none
  | _, _ => none

omit M in
theorem quantBody_spec {defs : List (_root_.String × List _root_.String × Expr)} {y : _root_.String} {d : Expr}
    (h : quantBody defs y = some d) : defs.lookup y = some ([], d) ∧ markedBelow defs [] d = true := by
  unfold quantBody at h
  split at h
  · next b x s body _ hl =>
    split at h
    · next hm => cases h; exact ⟨hl, hm⟩
    · cases h
  · cases h

/-- What an invariant means as `atomM` reads it, and so too the name of a definition (`quantBody`) as its body. -/
noncomputable def atomN (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Exp U :=
  match e with
  | .name y => match quantBody defs y with
    | some d => atomM M ι κ defs [] d
    | none => atomM M ι κ defs [] e
  | _ => atomM M ι κ defs [] e

theorem atomN_of_none {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {e : Expr} (h : ∀ y, e = .name y → quantBody defs y = none) : atomN M ι κ defs e = atomM M ι κ defs [] e := by
  unfold atomN
  split
  · rename_i y; rw [h y rfl]
  · rfl

theorem atomN_of_some {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    {y : _root_.String} {d : Expr} (h : quantBody defs y = some d) :
    atomN M ι κ defs (.name y) = atomM M ι κ defs [] d := by
  unfold atomN; simp only [h]

end Manyanlib.Ref.Spec.Model
