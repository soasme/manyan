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

/-! ## `EnvRep.raise_unread`

`EnvRep`, as it stands, says nothing of which definition a name's meaning was built from, so an environment holding a
recursive operator's meaning at depth `N` cannot be moved to a depth `N'` name by name. `EnvRep.Clean` keeps what
that asks, beside the derivation: where its base (`nil`) is the module's (`OD₀`, `RD₀`), and that each closure of a name
of `Ag` reads only names of `Ag` (an operator's parameters besides). It is a predicate on the derivation and not a field
of it, so that what `EnvRep` is built from elsewhere does not change. -/

/-- The derivation `hr` has the module for its base, and each of its closures of a name of `Ag` reads names of `Ag`
only: an expression's, an operator's (but for its parameters, and stands for its body as `OpMeans`' first branch has
it), a set's, a natural-number recursion's and a function literal's; a recursive function's body (which `EnvRep.fcn`
keeps) reads names of `Ag` but for its own argument, `"$self"` and itself, whether its name is in `Ag` or not. -/
inductive EnvRep.Clean (OD₀ RD₀ : List _root_.String) (Ag : _root_.String → Prop) {w : World} {N : _root_.Nat} :
    ∀ {O R : List _root_.String} {ρ : Env} {ρ' : Scope U}, EnvRep M ι θ Δ w N O R ρ ρ' → Prop
  | nil {Δ' : Scope U} (hD : DefsRep M ι θ Δ (N + θ.shift w) Δ' OD₀ RD₀) : Clean OD₀ RD₀ Ag (EnvRep.nil hD)
  | val {O R x v u ρ ρ'} (hx : x ∉ reserved) (hR : x ∉ R) (r : Rep M ι v u) (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.val hx hR r hr)
  | expr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} (hx : x ∉ reserved) (hR : x ∉ R) (cd : Core θ O₀ R₀ d)
      (h0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (Ag x → ∀ y, Mentions y d → Ag y) → Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr →
      Clean OD₀ RD₀ Ag (EnvRep.expr hx hR cd h0 hr)
  | op {O R O₀ R₀ x ps ks kf d ρ₀ ρ₀' ρ ρ'} {G : List (Arg U) → Exp U} (hx : x ∉ reserved) (hps : ps ≠ [])
      (hp : ∀ p ∈ ps, p ∉ reserved) (hpR : ∀ p ∈ ps, p ∉ R₀)
      (hks : ∀ j, kindAt θ x j = true → ks.getD j false = true ∧ kf.getD j false = true)
      (hfo : ∀ p ∈ opsIn ps ks, ∀ j, kindAt θ p j = false)
      (hsl : ∀ j p, ps[j]? = some p → setAt θ x j = true → θ.sets p = true ∧ θ.recs p = false)
      (hG : OpMeans M ι θ Δ (N + θ.shift w) ps kf d (opsIn ps ks ++ O₀) ρ₀ ρ₀' O₀ R₀ G)
      (cd : OpBody θ x (opsIn ps ks ++ O₀) R₀ d) (h0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (Ag x → (∀ y, Mentions y d → y ∈ ps ∨ Ag y) ∧ ∀ as, Fits kf as → G as = M.den (M.bindParams ps as ++ ρ₀') d) →
      Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.op hx hps hp hpR hks hfo hsl hG cd h0 hr)
  | setExpr {O R O₀ R₀ x d ρ₀ ρ₀' ρ ρ'} (hx : x ∉ reserved) (hR : x ∉ R) (cd : SetE θ O₀ R₀ d)
      (h0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (Ag x → ∀ y, Mentions y d → Ag y) → Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr →
      Clean OD₀ RD₀ Ag (EnvRep.setExpr hx hR cd h0 hr)
  | self {O R L F ρ ρ'} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.self (L := L) (F := F) hr)
  | fcn {O R : List _root_.String} {f : _root_.String} {L : Val} {F : U} {ρ₀ ρ : Env} {ρ' : Scope U} {S : Val} {x : _root_.String}
      {b : Expr} {ρc : Env} {ρc' : Scope U} {σc : St} {mc : Moment U} (hf : f ∉ reserved) (hfc : θ.fcns f = false) (hfl : θ.flat = false)
      (hL : ρ₀.lookup "$self" = some (.val L)) (hc : L.canon = L) (hN : FcnRep M ι w N L F) (hx : x ∉ reserved)
      (hxR : x ∉ R) (cb : Core θ (f :: O) (f :: R) b) (hs : StRep M ι σc mc)
      (hLe : L = .lazy (.fcn S x (.letIn f [] (.name "$self") b) ρc σc))
      (hFix : ∀ k a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r →
        Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc') (.letIn f [] (.name "$self") b) mc) →
        Rep M ι r (M.fapply F A))
      (h0 : EnvRep M ι θ Δ w N O R ρc ρc') (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (∀ y, Mentions y (.letIn f [] (.name "$self") b) → y = x ∨ y = "$self" ∨ Ag y) →
      Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.fcn hf hfc hfl hL hc hN hx hxR cb hs hLe hFix h0 hr)
  | recNat {O R O₀ R₀ f x γ a b ρ₀ ρ₀' ρ ρ'} (hn : NatRecOk θ O₀ R₀ f x γ a b) (h0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀')
      (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (Ag f → ∀ y, Mentions y (natRec f x γ a b) → Ag y) → Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr →
      Clean OD₀ RD₀ Ag (EnvRep.recNat hn h0 hr)
  | fcnLit {O R O₀ R₀ f y s e ρ₀ ρ₀' ρ ρ'} (hf : f ∉ reserved) (hfc : θ.fcns f = true) (hR : f ∉ R)
      (hl : FcnLit θ O₀ R₀ y s e) (h0 : EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀') (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      (Ag f → ∀ z, Mentions z (.bind .fcn y s e) → Ag z) → Clean OD₀ RD₀ Ag h0 → Clean OD₀ RD₀ Ag hr →
      Clean OD₀ RD₀ Ag (EnvRep.fcnLit hf hfc hR hl h0 hr)
  | hide {O R x d ρ₀ u ρ ρ'} (hx : x ∉ reserved) (hO : x ∉ O) (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.hide (d := d) (ρ₀ := ρ₀) (u := u) hx hO hr)
  | hideVal {O R x v u ρ ρ'} (hx : x ∉ reserved) (hO : x ∉ O) (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
      Clean OD₀ RD₀ Ag hr → Clean OD₀ RD₀ Ag (EnvRep.hideVal (v := v) (u := u) hx hO hr)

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

/-- **`EnvRep.raise_unread`.** An environment whose derivation is `Clean` for `Ag`, where `Ag` is among the names the
module's scopes agree on (`Tame`, `DefsRep.lookup_unread`), is carried to any depth `N'` with the same names standing for
the same meanings, those of `Ag`: the base is the module's at `N'` (`hmod`), each closure is carried in turn, an
operator is rebuilt as its body's meaning in its carried closure (`OpMeans`' first branch), and a recursive function is
carried to `N'` as `FcnRep.raise` has it. -/
theorem EnvRep.raise_unread (hM : M.Axioms) {OD₀ RD₀ : List _root_.String}
    (hmod : ∀ N', ∃ Δ₀ : Scope U, DefsRep M ι θ Δ N' Δ₀ OD₀ RD₀)
    {Ag C : _root_.String → Prop} (r : _root_.String → _root_.Nat)
    (hC : ∀ x, C x → x ∉ reserved ∧ x ∉ RD₀ ∧ θ.recs x = false ∧ ∀ y, Step Δ x y → Tame Δ C y ∧ (C y → r y < r x))
    (hAg : ∀ y, Ag y → Tame Δ C y) {w : World}
    (ihLow : ∀ j N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {N : _root_.Nat} {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hcl : EnvRep.Clean OD₀ RD₀ Ag hr) (N' : _root_.Nat) :
    ∃ ρ'' : Scope U, EnvRep M ι θ Δ w N' O R ρ ρ'' ∧ ∀ y, Ag y → ρ''.lookup y = ρ'.lookup y := by
  induction hcl with
  | nil hD =>
    obtain ⟨Δ₀, hD₀⟩ := hmod (N' + θ.shift w)
    exact ⟨Δ₀, .nil hD₀, fun y hy => hD₀.lookup_unread hD r hC y (hAg y hy)⟩
  | val hx hR rr _ _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .val hx hR rr e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | expr hx hR cd _ _ hag _ _ ih0 ih =>
    obtain ⟨ρ₀'', e0, a0⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .expr hx hR cd e0 e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun hyx => by
      subst hyx
      rw [den_agree (M := M) _ (ρ := ρ₀'') (ρ' := _) fun z hz => a0 z (hag hy z hz)]) fun _ => a1 y hy
  | setExpr hx hR cd _ _ hag _ _ ih0 ih =>
    obtain ⟨ρ₀'', e0, a0⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .setExpr hx hR cd e0 e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun hyx => by
      subst hyx
      rw [den_agree (M := M) _ (ρ := ρ₀'') (ρ' := _) fun z hz => a0 z (hag hy z hz)]) fun _ => a1 y hy
  | recNat hn _ _ hag _ _ ih0 ih =>
    obtain ⟨ρ₀'', e0, a0⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .recNat hn e0 e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun hyx => by
      subst hyx
      rw [den_agree (M := M) _ (ρ := ρ₀'') (ρ' := _) fun z hz => a0 z (hag hy z hz)]) fun _ => a1 y hy
  | fcnLit hf hfc hR hl _ _ hag _ _ ih0 ih =>
    obtain ⟨ρ₀'', e0, a0⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .fcnLit hf hfc hR hl e0 e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun hyx => by
      subst hyx
      rw [den_agree (M := M) _ (ρ := ρ₀'') (ρ' := _) fun z hz => a0 z (hag hy z hz)]) fun _ => a1 y hy
  | @self O R L F ρ ρ' _ _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .self (L := L) (F := F) e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @hide O R x d ρ₀ u ρ ρ' hx hO _ _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .hide (u := u) hx hO e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @hideVal O R x v u ρ ρ' hx hO _ _ ih =>
    obtain ⟨ρ'', e1, a1⟩ := ih
    refine ⟨_, .hideVal (u := u) hx hO e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy
  | @op O R O₀ R₀ x ps ks kf d ρ₀ ρ₀' ρ ρ' G hx hps hp hpR hks hfo hsl hG cd _ _ hag _ _ ih0 ih =>
    obtain ⟨ρ₀'', e0, a0⟩ := ih0
    obtain ⟨ρ'', e1, a1⟩ := ih
    classical
    let G' : List (Arg U) → Exp U := fun as => if Fits kf as then M.den (M.bindParams ps as ++ ρ₀'') d else G as
    have hG' : OpMeans M ι θ Δ (N' + θ.shift w) ps kf d (opsIn ps ks ++ O₀) ρ₀ ρ₀'' O₀ R₀ G' :=
      .inl fun as hf => by simp only [G']; exact if_pos hf
    refine ⟨(x, .op G') :: ρ'', .op hx hps hp hpR hks hfo hsl hG' cd e0 e1, fun y hy => ?_⟩
    by_cases hyx : y = x
    · rw [lookup_cons_eq' _ _ hyx, lookup_cons_eq' _ _ hyx]
      subst hyx
      obtain ⟨hmen, hb1⟩ := hag hy
      have : G' = G := funext fun as => by
        by_cases hf : Fits kf as
        · simp only [G']; rw [if_pos hf, hb1 as hf]
          refine den_agree d fun z hz => lookup_append_congr _ fun hn => a0 z ?_
          rcases hmen z hz with hzp | hzA
          · exact absurd (by rw [bindParams_map_fst]; exact hzp) hn
          · exact hzA
        · simp only [G']; exact if_neg hf
      rw [this]
    · rw [lookup_cons_ne' _ _ hyx, lookup_cons_ne' _ _ hyx]; exact a1 y hy
  | @fcn O R f L F ρ₀ ρ ρ' S x b ρc ρc' σc mc hf hfc hfl hL hc hN hx hxR cb hs hLe hFix _ _ hmen _ _ ihc ih =>
    obtain ⟨ρc'', e0, a0⟩ := ihc
    obtain ⟨ρ'', e1, a1⟩ := ih
    have hF'' : ∀ k a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r →
        Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc'') (.letIn f [] (.name "$self") b) mc) →
        Rep M ι r (M.fapply F A) := by
      intro k a A r ca ra ev hrr
      refine hFix k a A r ca ra ev ?_
      have : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc'') (.letIn f [] (.name "$self") b) =
          M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc') (.letIn f [] (.name "$self") b) :=
        den_agree _ fun z hz => lookup_append_congr (l := [(x, .exp fun _ => A), ("$self", .exp fun _ => F)]) (fun hn => by
          rcases hmen z hz with h1 | h1 | h1
          · exact absurd (by simp [h1]) hn
          · exact absurd (by simp [h1]) hn
          · exact a0 z h1)
      rw [← this]; exact hrr
    have hN' : FcnRep M ι w N' L F := by
      by_cases hNK : N ≤ N'
      · exact FcnRep.raise hM ihLow hx hxR hf hfc hfl cb hs hLe hF'' hNK hN e0
      · exact hN.mono (by omega)
    refine ⟨_, .fcn hf hfc hfl hL hc hN' hx hxR cb hs hLe hF'' e0 e1, fun y hy => ?_⟩
    exact lookup_cons_agree _ _ _ _ (fun _ => rfl) fun _ => a1 y hy

end Manyanlib.Ref.Spec.Model
