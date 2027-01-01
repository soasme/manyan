import Manyanlib.Ref.Spec.Fragment

/-!
# Definitions a claim reads, and those it does not: what is asked of a module before `EnvRep.raise_unread`

`\cdot` beside a recursive operator no claim reads (`ActCdotBad`) needs an environment moved to the search's
depth while the module's recursive operator stays at the depth it was built to. What is proved here:
`Step` and `Reaches` (which definitions a definition reads), what `DefsRep` says of one entry
(`DefsRep.entry_*`), and that two scopes `DefsRep` relates to the same definitions, at any depths, look up
alike each name whose definition reads, through definitions that read in turn, no recursive operator and no
hidden definition (`DefsRep.lookup_unread`), so an expression that mentions only such names means the same in
both (`DefsRep.den_unread`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env}

/-- `y` is read by the module's definition of `x`: a definition's body mentions it (an operator's parameters too, which
makes `Step` a little more than what is read, and so what follows a little safer). -/
def Step (Δ : Env) (x y : _root_.String) : Prop :=
  (∃ d, Δ.lookup x = some (.expr d []) ∧ Mentions y d) ∨ (∃ ps d, Δ.lookup x = some (.op ps d []) ∧ Mentions y d)

/-- `y` is read by the definition of `x`, or by a definition that one reads, and so on. -/
inductive Reaches (Δ : Env) : _root_.String → _root_.String → Prop
  | step {x y} : Step Δ x y → Reaches Δ x y
  | cons {x y z} : Step Δ x y → Reaches Δ y z → Reaches Δ x z

theorem Reaches.trans {x y z : _root_.String} (a : Reaches Δ x y) (b : Reaches Δ y z) : Reaches Δ x z := by
  induction a with
  | step s => exact .cons s b
  | cons s _ ih => exact .cons s (ih b)

/-- The cases of `DefsRep` at a name that is not reserved, with the lookup in `Δ` a hypothesis: each is closed by
a tactic that sees `Δ.lookup x` is not what the case says. -/
private theorem lookup_absurd {α : Type _} {a b : Option α} (h : a = b) (hl : a = none) (hb : b.isSome = true) : False := by
  subst h; simp [hl] at hb

theorem DefsRep.entry_none {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) {x : _root_.String} (hx : x ∉ reserved) (hl : Δ.lookup x = none) :
    Δ'.lookup x = none := by
  rw [DefsRep.eq_1] at hD
  rcases hD.2.2 x hx with ⟨-, h, -⟩ | ⟨v, u, h, -⟩ | ⟨d, h, -⟩ | ⟨ps, d, G, h, -⟩ | ⟨d, h, -⟩ | ⟨y, γ, a, b, h, -⟩ |
    ⟨d, h, -⟩ | ⟨y, s, e, h, -⟩
  · exact h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rcases h with h | ⟨ps, h⟩ <;> (rw [hl] at h; cases h)
  · rw [hl] at h; cases h

theorem DefsRep.entry_val {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) {x : _root_.String} (hx : x ∉ reserved) {v : Val}
    (hl : Δ.lookup x = some (.val v)) : Δ'.lookup x = some (.exp fun _ => M.ofVal ι v) := by
  rw [DefsRep.eq_1] at hD
  rcases hD.2.2 x hx with ⟨h, -⟩ | ⟨v', u, h, h', r, -⟩ | ⟨d, h, -⟩ | ⟨ps, d, G, h, -⟩ | ⟨d, h, -⟩ | ⟨y, γ, a, b, h, -⟩ |
    ⟨d, h, -⟩ | ⟨y, s, e, h, -⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; rw [h', r.2.2]
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rcases h with h | ⟨ps, h⟩ <;> (rw [hl] at h; cases h)
  · rw [hl] at h; cases h

/-- A definition without parameters stands for its body's meaning in the scope: unless it is hidden (`RD`). -/
theorem DefsRep.entry_expr {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) {x : _root_.String} (hx : x ∉ reserved) (hxR : x ∉ RD) {d : Expr}
    (hl : Δ.lookup x = some (.expr d [])) : Δ'.lookup x = some (.exp (M.den Δ' d)) := by
  rw [DefsRep.eq_1] at hD
  rcases hD.2.2 x hx with ⟨h, -⟩ | ⟨v', u, h, -⟩ | ⟨d', h, h', -⟩ | ⟨ps, d', G, h, -⟩ | ⟨d', h, h', -⟩ |
    ⟨y, γ, a, b, h, h', -⟩ | ⟨d', h, -, hR⟩ | ⟨y, s, e, h, h', -⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; exact h'
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h; exact h'
  · rw [hl] at h; cases h; exact h'
  · exact absurd hR hxR
  · rw [hl] at h; cases h; exact h'

/-- An operator of the module, not recursive and not hidden, stands for its body's meaning of its arguments. -/
theorem DefsRep.entry_op {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) {x : _root_.String} (hx : x ∉ reserved) (hxR : x ∉ RD)
    (hrec : θ.recs x = false) {ps : List _root_.String} {d : Expr} (hl : Δ.lookup x = some (.op ps d [])) :
    ∃ G, Δ'.lookup x = some (.op G) ∧ ∀ as, G as = M.den (M.bindParams ps as ++ Δ') d := by
  rw [DefsRep.eq_1] at hD
  rcases hD.2.2 x hx with ⟨h, -⟩ | ⟨v', u, h, -⟩ | ⟨d', h, -⟩ | ⟨ps', d', G, h, h', hG, -⟩ | ⟨d', h, -⟩ |
    ⟨y, γ, a, b, h, -⟩ | ⟨d', h, -, hR⟩ | ⟨y, s, e, h, -⟩
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
    rcases hG with hG | ⟨⟨hr, -⟩, -⟩
    · exact ⟨G, h', hG⟩
    · simp [hrec] at hr
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h
  · exact absurd hR hxR
  · rw [hl] at h; cases h

/-- Nothing in the module's scope is bound to a definition with a closure. -/
theorem DefsRep.entry_closed {N : _root_.Nat} {Δ' : Scope U} {OD RD : List _root_.String}
    (hD : DefsRep M ι θ Δ N Δ' OD RD) {x : _root_.String} (hx : x ∉ reserved) {d : Expr} {ρ₀ : Env}
    (hl : Δ.lookup x = some (.expr d ρ₀) ∨ ∃ ps, Δ.lookup x = some (.op ps d ρ₀)) : ρ₀ = [] := by
  rw [DefsRep.eq_1] at hD
  rcases hD.2.2 x hx with ⟨h, -⟩ | ⟨v', u, h, -⟩ | ⟨d', h, -⟩ | ⟨ps', d', G, h, -⟩ | ⟨d', h, -⟩ |
    ⟨y, γ, a, b, h, -⟩ | ⟨d', h, -⟩ | ⟨y, s, e, h, -⟩
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> rcases h with h | ⟨ps', h⟩ <;> (rw [h] at hl; cases hl <;> rfl)
  · rcases hl with hl | ⟨ps, hl⟩ <;> (rw [h] at hl; cases hl <;> rfl)

/-- A name the module's scopes agree on without a further look: reserved, not defined, or a constant; or one of `C`. -/
def Tame (Δ : Env) (C : _root_.String → Prop) (y : _root_.String) : Prop :=
  y ∈ reserved ∨ Δ.lookup y = none ∨ (∃ v, Δ.lookup y = some (.val v)) ∨ C y

/-- **(iii)** Two scopes `DefsRep` relates to the module's definitions, at whatever depths, look up alike each name
of `C`, where `C` is a set of names whose definitions are neither hidden (`RD`) nor recursive, and read only names that
are tame or of `C` that the rank `r` puts lower. -/
theorem DefsRep.lookup_unread {N₁ N₂ : _root_.Nat} {Δ₁ Δ₂ : Scope U} {OD RD : List _root_.String}
    (h₁ : DefsRep M ι θ Δ N₁ Δ₁ OD RD) (h₂ : DefsRep M ι θ Δ N₂ Δ₂ OD RD)
    {C : _root_.String → Prop} (r : _root_.String → _root_.Nat)
    (hC : ∀ x, C x → x ∉ reserved ∧ x ∉ RD ∧ θ.recs x = false ∧ ∀ y, Step Δ x y → Tame Δ C y ∧ (C y → r y < r x)) :
    ∀ x, Tame Δ C x → Δ₁.lookup x = Δ₂.lookup x := by
  have base : ∀ x, (x ∈ reserved ∨ Δ.lookup x = none ∨ ∃ v, Δ.lookup x = some (.val v)) →
      Δ₁.lookup x = Δ₂.lookup x := by
    intro x hx
    by_cases hr : x ∈ reserved
    · have a := h₁; have b := h₂
      rw [DefsRep.eq_1] at a b
      rw [(a.1 x hr).2, (b.1 x hr).2]
    · rcases hx with hx | hx | ⟨v, hx⟩
      · exact absurd hx hr
      · rw [h₁.entry_none hr hx, h₂.entry_none hr hx]
      · rw [h₁.entry_val hr hx, h₂.entry_val hr hx]
  have main : ∀ n x, r x = n → C x → Δ₁.lookup x = Δ₂.lookup x := by
    intro n
    induction n using _root_.Nat.strongRecOn with | _ n ih =>
    intro x hn hx
    obtain ⟨hres, hR, hrec, hstep⟩ := hC x hx
    have tame : ∀ y, Step Δ x y → Δ₁.lookup y = Δ₂.lookup y := fun y hy => by
      obtain ⟨ht, hlt⟩ := hstep y hy
      rcases ht with ht | ht | ht | ht
      · exact base y (.inl ht)
      · exact base y (.inr (.inl ht))
      · exact base y (.inr (.inr ht))
      · exact ih (r y) (by rw [← hn]; exact hlt ht) y rfl ht
    cases hL : Δ.lookup x with
    | none => exact base x (.inr (.inl hL))
    | some m =>
      cases m with
      | val v => exact base x (.inr (.inr ⟨v, hL⟩))
      | expr d ρ₀ =>
        obtain rfl := h₁.entry_closed hres (.inl hL)
        rw [h₁.entry_expr hres hR hL, h₂.entry_expr hres hR hL]
        congr 2
        exact den_agree d fun y hy => tame y (.inl ⟨d, hL, hy⟩)
      | op ps d ρ₀ =>
        obtain rfl := h₁.entry_closed hres (.inr ⟨ps, hL⟩)
        obtain ⟨G₁, e₁, g₁⟩ := h₁.entry_op hres hR hrec hL
        obtain ⟨G₂, e₂, g₂⟩ := h₂.entry_op hres hR hrec hL
        rw [e₁, e₂]
        have : G₁ = G₂ := by
          funext as
          rw [g₁, g₂]
          exact den_agree d fun y hy => lookup_append_congr _ fun _ => tame y (.inr ⟨ps, d, hL, hy⟩)
        rw [this]
  intro x hx
  rcases hx with hx | hx | hx | hx
  · exact base x (.inl hx)
  · exact base x (.inr (.inl hx))
  · exact base x (.inr (.inr hx))
  · exact main _ x rfl hx

/-- So an expression that mentions only tame names means the same in both scopes. -/
theorem DefsRep.den_unread {N₁ N₂ : _root_.Nat} {Δ₁ Δ₂ : Scope U} {OD RD : List _root_.String}
    (h₁ : DefsRep M ι θ Δ N₁ Δ₁ OD RD) (h₂ : DefsRep M ι θ Δ N₂ Δ₂ OD RD)
    {C : _root_.String → Prop} (r : _root_.String → _root_.Nat)
    (hC : ∀ x, C x → x ∉ reserved ∧ x ∉ RD ∧ θ.recs x = false ∧ ∀ y, Step Δ x y → Tame Δ C y ∧ (C y → r y < r x))
    {e : Expr} (he : ∀ y, Mentions y e → Tame Δ C y) : M.den Δ₁ e = M.den Δ₂ e :=
  den_agree e fun y hy => h₁.lookup_unread h₂ r hC y (he y hy)

end Manyanlib.Ref.Spec.Model
