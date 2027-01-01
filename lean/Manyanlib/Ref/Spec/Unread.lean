import Manyanlib.Ref.Spec.Fragment

/-!
# Definitions a claim reads, and those it does not: what is asked of a module before `EnvRep.raise_unread`

`\cdot` beside a recursive operator that no operand reads (`ActCdotBad`) needs an environment moved to the search's
depth while the module's recursive operator stays at the depth it was built to. What is proved here:
`Step` and `Reaches` (which definitions a definition reads), what `DefsRep` says of one entry
(`DefsRep.entry_*`), that two scopes `DefsRep` relates to the same definitions, at any depths, look up
alike each name whose definition reads, through definitions that read in turn, no recursive operator and no
hidden definition (`DefsRep.lookup_unread`), so an expression that mentions only such names means the same in
both (`DefsRep.den_unread`), and that an environment `EnvRep` builds where `Kinds.cdotU` holds is carried to any depth
(`EnvRep.raise_unread`), from what each of its constructors keeps there.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env}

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

/-! ## `EnvRep.raise_unread`

`\cdot` beside a recursive operator searches in a world at a depth of its own, so the environment it reads is moved to
that depth. Where `Kinds.cdotU` holds, what `EnvRep` keeps of each entry (`Kinds.Free`, `ModClean`, `θ.cdotU = false`)
is what the move asks: the module's definitions are rebuilt at the new depth (`ModClean`), the entries of names the
operands may mention (`Kinds.ag`) are values, and no entry is an operator or a recursive function. -/

theorem bindParams_map_fst (ps : List _root_.String) (as : List (Arg U)) : (M.bindParams ps as).map (·.1) = ps := by
  unfold Model.bindParams
  rw [List.map_fst_zip]
  simp; omega

private theorem lookup_cons_eq' {α : Type _} {x y : _root_.String} (m : α) (l : List (_root_.String × α)) (h : y = x) :
    ((x, m) :: l).lookup y = some m := by subst h; simp [List.lookup]

private theorem lookup_cons_ne' {α : Type _} {x y : _root_.String} (m : α) (l : List (_root_.String × α)) (h : y ≠ x) :
    ((x, m) :: l).lookup y = l.lookup y := by
  have : (y == x) = false := by simpa using h
  simp [List.lookup, this]

private theorem lookup_cons_agree {α : Type _} {x y : _root_.String} (m₁ m₂ : α) (l₁ l₂ : List (_root_.String × α))
    (h1 : y = x → m₁ = m₂) (h2 : y ≠ x → l₁.lookup y = l₂.lookup y) :
    ((x, m₁) :: l₁).lookup y = ((x, m₂) :: l₂).lookup y := by
  by_cases hyx : y = x
  · rw [lookup_cons_eq' _ _ hyx, lookup_cons_eq' _ _ hyx, h1 hyx]
  · rw [lookup_cons_ne' _ _ hyx, lookup_cons_ne' _ _ hyx]; exact h2 hyx


/-- **`EnvRep.raise_unread`.** Where `\cdot` is read beside a recursive operator (`Kinds.cdotU`), an environment is carried
to any depth `N'` with each name of `Kinds.ag` standing for the same meaning: the module's definitions are rebuilt at
`N'` (`ModClean`), each `.val` entry is kept, a `LET`-free entry of a name outside `ag` is carried by its own closure,
and an operator or a recursive function is excluded by the derivation (`θ.cdotU = false`). -/
theorem EnvRep.raise_unread (hcu : θ.cdotU = true) {w : World} {N : _root_.Nat} {O R : List _root_.String} {ρ : Env}
    {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (N' : _root_.Nat) :
    ∃ ρ'' : Scope U, EnvRep M ι θ Δ w N' O R ρ ρ'' ∧ ∀ y, θ.ag y = true → ρ''.lookup y = ρ'.lookup y := by
  induction hr with
  | nil hD hc =>
    obtain ⟨hmod, hag, -, r, hC⟩ := hc hcu
    obtain ⟨Δ₀, hD₀⟩ := hmod N'
    have hC' := fun x (hx : x ∈ θ.clean ∧ IsDef Δ x) => hC x hx.1 hx.2
    exact ⟨Δ₀, .nil hD₀ hc, fun y hy => hD₀.lookup_unread hD r hC' y (hag y hy)⟩
  | val hx hR rr _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .val hx hR rr e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @expr O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ' hx hR cd _ _ hF ih0 ih =>
    obtain ⟨ρ₀'', e0, -⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .expr hx hR cd e0 e1 hF, fun y hy => ?_⟩
    have hyx : y ≠ x := fun h => by subst h; rw [hF hcu] at hy; cases hy
    rw [lookup_cons_ne' _ _ hyx, lookup_cons_ne' _ _ hyx]; exact a1 y hy
  | @setExpr O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ' hx hR cd _ _ hF ih0 ih =>
    obtain ⟨ρ₀'', e0, -⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .setExpr hx hR cd e0 e1 hF, fun y hy => ?_⟩
    have hyx : y ≠ x := fun h => by subst h; rw [hF hcu] at hy; cases hy
    rw [lookup_cons_ne' _ _ hyx, lookup_cons_ne' _ _ hyx]; exact a1 y hy
  | @self O R L F ρ ρ' _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .self (L := L) (F := F) e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @hide O R x d ρ₀ u ρ ρ' hx hO _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .hide (u := u) hx hO e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @hideVal O R x v u ρ ρ' hx hO _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .hideVal (u := u) hx hO e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | op _ _ _ _ _ _ _ _ _ _ _ hcd _ _ => exact absurd hcu (by simp [hcd])
  | fcn _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcd _ _ => exact absurd hcu (by simp [hcd])
  | recNat _ _ _ hcd _ _ => exact absurd hcu (by simp [hcd])
  | fcnLit _ _ _ _ _ _ hcd _ _ => exact absurd hcu (by simp [hcd])

end Manyanlib.Ref.Spec.Model
