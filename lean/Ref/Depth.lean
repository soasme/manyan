import Ref.Fragment

/-!
# Claims indexed by two depths (a check of the arithmetic)

`Fits j k`: a value valid at level `j` for what an evaluation of depth
up to `k` observes of it, and at level `j - 1` for the rest. A set is
`Atoms j`; a function kept unevaluated has its body, below `k`, as
`Fits j k` says, and below `j - 1` as `Fits (j - 1) (j - 1)` says.
`Fits N N` is the old `Fits N`.
-/
namespace Ref

section
variable {χ : (Val → Prop) → Val} {w : World}

/-- `(j', k')` is below `(j, k)`: the same level and no deeper, or a lower
level and no deeper than it. -/
def Below (j' k' j k : Nat) : Prop := (j' = j ∧ k' ≤ k) ∨ (j' < j ∧ k' ≤ j')

theorem Below.diag {a b : Nat} (h : a ≤ b) : Below a a b b := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .inr ⟨h, Nat.le_refl _⟩
  · exact .inl ⟨rfl, Nat.le_refl _⟩

variable (χ w) in
def Fcn2 (j k : Nat) (V V' : D → Val → Prop) (F : Val) (P : Val → Prop) (G : Val → D) : Prop :=
  (∀ v, P v → v.atom) ∧
  ((∃ g, F = .fcn g ∧ (∀ v u, (v, u) ∈ g → P v ∧ V (G v) u) ∧ ∀ v, P v → ∃ u, (v, u) ∈ g) ∨
   (∃ S x e ρ σ, F = .lazy (.fcn S x e ρ σ) ∧ Atoms χ w j S P ∧ (∀ l, S = .set l → l.Nodup) ∧
     (∀ i < k, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V (G a))) ∧
     ∀ i < j - 1, ∀ a, P a → Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val F) :: ρ) e) (V' (G a))))

variable (χ w) in
def Fits2 : Nat → Nat → Kind → D → Val → Prop
  | _, _, .atom, d, R => R.atom ∧ d = .atom R
  | j, _, .set, d, R => ∃ P, d = .set P ∧ Atoms χ w j R P
  | _, _, .bool, d, R => ∃ b, R = .bool b ∧ (b = true ↔ d.holds) ∧ ∃ p, d = .prop p
  | j, k, .fcn κ, d, R => ∃ P G, d = .fcn P G ∧ Fcn2 χ w j k (Fits2 j k κ) (Fits2 (j - 1) (j - 1) κ) R P G
  | j, _, .sets, d, R => ∃ Q, d = .sets Q ∧ ∃ l, R = .set l ∧ SetsOf χ w j l Q

theorem Fits2.mono : ∀ {κ j k j' k' d R}, Below j' k' j k → Fits2 χ w j k κ d R → Fits2 χ w j' k' κ d R
  | .atom, _, _, _, _, _, _, _, h => h
  | .bool, _, _, _, _, _, _, _, h => h
  | .set, _, _, _, _, _, _, hb, ⟨P, d, hR⟩ =>
    ⟨P, d, hR.mono (by rcases hb with ⟨rfl, -⟩ | ⟨h, -⟩ <;> omega)⟩
  | .sets, _, _, _, _, _, _, hb, ⟨Q, d, l, e, hl⟩ =>
    ⟨Q, d, l, e, hl.mono (by rcases hb with ⟨rfl, -⟩ | ⟨h, -⟩ <;> omega)⟩
  | .fcn κ, j, k, j', k', _, _, hb, ⟨P, G, d, ha, hF⟩ => by
    refine ⟨P, G, d, ha, ?_⟩
    rcases hF with ⟨g, e, hg, hc⟩ | ⟨S, x, b, ρ, σ, e, hS, hl, hsh, hdp⟩
    · exact .inl ⟨g, e, fun v u h => ⟨(hg v u h).1, Fits2.mono hb (hg v u h).2⟩, hc⟩
    rcases hb with ⟨rfl, hk⟩ | ⟨hj, hk⟩
    · exact .inr ⟨S, x, b, ρ, σ, e, hS, hl, fun i hi a ha' =>
        (hsh i (by omega) a ha').imp fun _ h => Fits2.mono (.inl ⟨rfl, hk⟩) h, hdp⟩
    · refine .inr ⟨S, x, b, ρ, σ, e, hS.mono (by omega), hl, fun i hi a ha' => ?_, fun i hi a ha' => ?_⟩
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits2.mono
          (by rcases Nat.lt_or_eq_of_le (show j' ≤ j - 1 by omega) with h' | h'
              · exact .inr ⟨h', hk⟩
              · exact .inl ⟨h', by omega⟩) h
      · exact (hdp i (by omega) a ha').imp fun _ h => Fits2.mono (Below.diag (by omega)) h

/-- A kind whose claims do not depend on the depth observed. -/
def Kind.plain : Kind → Prop
  | .fcn _ => False
  | _ => True

theorem Fits2.plain {κ j k k' d R} (hκ : κ.plain) (h : Fits2 χ w j k κ d R) : Fits2 χ w j k' κ d R := by
  cases κ with
  | fcn _ => exact hκ.elim
  | _ => exact h

/-- A recursive function, kept unevaluated, to values of a plain kind:
its body at `(j', k')` below `(j, k)`, with the function as claimed
there, as claimed there; then the function is as claimed at `(j, k)`. -/
theorem rec_core {κ} (hκ : κ.plain) {j k S x e ρ σ P G}
    (hP : ∀ v, P v → v.atom) (hS : Atoms χ w j S P) (hn : ∀ l, S = .set l → l.Nodup)
    (ih : ∀ j' k', (j' = j ∧ k' < k) ∨ (j' < j ∧ k' ≤ j') →
      Fits2 χ w j' k' (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) → ∀ i ≤ k', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e)
        (Fits2 χ w j' k' κ (G a))) :
    Fits2 χ w j k (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) := by
  -- Below `j`, at each level, by induction on it, then on the depth.
  have E : ∀ j', j' < j → ∀ i < j', ∀ a, P a →
      Good ((tie (.classical χ) w i).ev σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x e ρ σ))) :: ρ) e)
        (Fits2 χ w j' j' κ (G a)) := by
    intro j'
    induction j' using Nat.strongRecOn with
    | _ j' ihj =>
      intro hj i
      induction i using Nat.strongRecOn with
      | _ i ihi =>
        intro hi a ha
        have hF : Fits2 χ w j' i (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) :=
          ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS.mono (by omega), hn,
            fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => Fits2.plain hκ h,
            fun i' hi' a' ha' => ihj (j' - 1) (by omega) (by omega) i' hi' a' ha'⟩⟩
        exact (ih j' i (.inr ⟨hj, by omega⟩) hF i (Nat.le_refl _) a ha).imp fun _ h => Fits2.plain hκ h
  refine ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn, ?_, fun i hi a ha => E (j - 1) (by omega) i hi a ha⟩⟩
  -- At `j`, below `k`, by induction on the depth.
  intro i
  induction i using Nat.strongRecOn with
  | _ i ihi =>
    intro hi a ha
    have hF : Fits2 χ w j i (.fcn κ) (.fcn P G) (.lazy (.fcn S x e ρ σ)) :=
      ⟨P, G, rfl, hP, .inr ⟨S, x, e, ρ, σ, rfl, hS, hn,
        fun i' hi' a' ha' => (ihi i' hi' (by omega) a' ha').imp fun _ h => Fits2.plain hκ h,
        fun i' hi' a' ha' => E (j - 1) (by omega) i' hi' a' ha'⟩⟩
    exact (ih j i (.inl ⟨rfl, hi⟩) hF i (Nat.le_refl _) a ha).imp fun _ h => Fits2.plain hκ h

end

end Ref
