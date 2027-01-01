import Manyanlib.Ref.Spec.Verdict

/-!
# What an atom under a bounded quantifier is read as

`atomM` reads the body of a bounded `\\A` or `\\E` with the member of the set bound as the value that names it
(`Verdict.lean`): two environments that bind the same names to values a model has alike are read alike
(`atomK_congr`).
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
theorem markedCall_congr {defs : List (_root_.String × List _root_.String × Expr)} {ρ ρ₂ : Env}
    (hl : ∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) (o : _root_.String) (n : _root_.Nat) :
    markedCall defs ρ o n = markedCall defs ρ₂ o n := by
  simp only [markedCall, hl o]

omit M in
/-- Whether an instance's marked `ENABLED` is below a top is the same whatever values the environment binds. -/
theorem markedBelow_congr {defs : List (_root_.String × List _root_.String × Expr)} :
    ∀ (k : _root_.Nat) (ρ : Env) (e : Expr) (ρ₂ : Env), (∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) →
      markedBelow defs k ρ e = markedBelow defs k ρ₂ e := by
  intro k ρ e
  induction k, ρ, e using markedBelow.induct defs with
  | case1 k ρ y => intro ρ₂ _; simp [markedBelow]
  | case2 k ρ y _ => intro ρ₂ hl; rw [markedBelow.eq_def, markedBelow.eq_def]; simp only [hl y]
  | case3 k ρ o args hE ih =>
    intro ρ₂ hl
    have hany : (args.attach.any fun x => markedBelow defs k ρ x.val) =
        (args.attach.any fun x => markedBelow defs k ρ₂ x.val) := by
      apply Bool.eq_iff_iff.2
      simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, by simpa [ih a ha ρ₂ hl] using h⟩
    rw [markedBelow.eq_4 _ _ _ _ _ hE, markedBelow.eq_4 _ _ _ _ _ hE, markedCall_congr hl, hany]
  | case4 k ρ b x s body ih =>
    intro ρ₂ hl
    rw [markedBelow.eq_5, markedBelow.eq_5]
    rw [ih ((x, .val (.bool true)) :: ρ₂) (isNone_lookup_cons hl _ _ _)]
  | case5 k ρ e h1 h2 h3 h4 => intro ρ₂ _; cases e <;> simp_all [markedBelow]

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
theorem atomK_congr {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)} :
    ∀ (k : _root_.Nat) (ρ : Env) (e : Expr) (ρ₂ : Env), M.constScope ι (vals ρ) = M.constScope ι (vals ρ₂) →
      (∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) → atomK M ι κ defs k ρ e = atomK M ι κ defs k ρ₂ e := by
  intro k ρ e
  induction k, ρ, e using atomK.induct defs with
  | case1 k ρ y => intro ρ₂ hc _; rw [atomK.eq_1, atomK.eq_1]; exact atomIn_congr hc _
  | case2 ρ y k d hd hρ hb ih =>
    intro ρ₂ hc hl
    have h2 : ρ₂.lookup y = none := by simpa [hρ] using (hl y).symm
    rw [atomK.eq_2 _ _ _ _ _ _ _ _ hρ hd, atomK.eq_2 _ _ _ _ _ _ _ _ h2 hd, if_pos hb, if_pos hb]
  | case3 ρ y k d hd hρ hb =>
    intro ρ₂ hc hl
    have h2 : ρ₂.lookup y = none := by simpa [hρ] using (hl y).symm
    rw [atomK.eq_2 _ _ _ _ _ _ _ _ hρ hd, atomK.eq_2 _ _ _ _ _ _ _ _ h2 hd, if_neg hb, if_neg hb]
    exact atomIn_congr hc _
  | case4 k ρ y h =>
    intro ρ₂ hc hl
    have h2 : ∀ k' d, ρ₂.lookup y = none → k = k' + 1 → defs.lookup y = some ([], d) → False :=
      fun k' d h1 h2 h3 => h k' d (by have := hl y; rw [h1] at this; simpa using this) h2 h3
    rw [atomK.eq_3 _ _ _ _ _ _ _ h, atomK.eq_3 _ _ _ _ _ _ _ h2]
    exact atomIn_congr hc _
  | case5 k ρ o args hE ps xs t hmc =>
    intro ρ₂ hc hl
    have hmc2 : markedCall defs ρ₂ o args.length = some (ps, xs, t) := by rw [← markedCall_congr hl]; exact hmc
    rw [atomK.eq_4 _ _ _ _ _ _ _ _ hE, atomK.eq_4 _ _ _ _ _ _ _ _ hE, hmc, hmc2]
    unfold callAtom
    rw [hc]
  | case6 k ρ o args hE hmc hb ih =>
    intro ρ₂ hc hl
    have hb2 : markedBelow defs k ρ₂ (.op o args) = true := by rw [← markedBelow_congr k ρ _ ρ₂ hl]; exact hb
    rw [atomK_op_none hE hmc, atomK_op_none hE (by rw [← markedCall_congr hl]; exact hmc), if_pos hb, if_pos hb2]
    funext m
    congr 1
    apply List.map_congr_left
    rintro ⟨a, ha⟩ _
    exact congrFun (ih a ha ρ₂ hc hl) m
  | case7 k ρ o args hE hmc hb =>
    intro ρ₂ hc hl
    have hb2 : ¬ markedBelow defs k ρ₂ (.op o args) = true := by rw [← markedBelow_congr k ρ _ ρ₂ hl]; exact hb
    rw [atomK_op_none hE hmc, atomK_op_none hE (by rw [← markedCall_congr hl]; exact hmc), if_neg hb, if_neg hb2]
    exact atomIn_congr hc _
  | case8 k ρ b x s body hb ih =>
    intro ρ₂ hc hl
    have hb2 : markedBelow defs k ρ₂ (.bind b x s body) = true := by rw [← markedBelow_congr k ρ _ ρ₂ hl]; exact hb
    rw [atomK.eq_5, atomK.eq_5, if_pos hb, if_pos hb2]
    funext m
    have hcs : ∀ u, M.constScope ι (vals ((x, .val u) :: ρ)) = M.constScope ι (vals ((x, .val u) :: ρ₂)) := fun u => by
      show M.constScope ι ((x, u) :: vals ρ) = M.constScope ι ((x, u) :: vals ρ₂)
      simp only [Model.constScope, List.map_cons] at hc ⊢
      rw [hc]
    have hB : ∀ e, M.ofProp (∃ u, e = M.ofVal ι u ∧ M.holds (atomK M ι κ defs k ((x, .val u) :: ρ) body m)) =
        M.ofProp (∃ u, e = M.ofVal ι u ∧ M.holds (atomK M ι κ defs k ((x, .val u) :: ρ₂) body m)) := fun e => by
      congr 1
      refine propext ⟨fun ⟨u, h1, h2⟩ => ⟨u, h1, ?_⟩, fun ⟨u, h1, h2⟩ => ⟨u, h1, ?_⟩⟩
      · rw [← congrFun (ih u ((x, .val u) :: ρ₂) (hcs u) (isNone_lookup_cons hl _ _ _)) m]; exact h2
      · rw [congrFun (ih u ((x, .val u) :: ρ₂) (hcs u) (isNone_lookup_cons hl _ _ _)) m]; exact h2
    have hBf := funext hB
    simp only [semIn_congr hc s, hBf]
  | case9 k ρ b x s body hb =>
    intro ρ₂ hc hl
    have hb2 : ¬ markedBelow defs k ρ₂ (.bind b x s body) = true := by rw [← markedBelow_congr k ρ _ ρ₂ hl]; exact hb
    rw [atomK.eq_5, atomK.eq_5, if_neg hb, if_neg hb2]
    exact atomIn_congr hc _
  | case10 k ρ e h1 h2 h3 h4 =>
    intro ρ₂ hc hl
    rw [atomK.eq_6 _ _ _ _ _ _ _ h1 h2 h3 h4, atomK.eq_6 _ _ _ _ _ _ _ h1 h2 h3 h4]
    exact atomIn_congr hc _

end Manyanlib.Ref.Spec.Model
