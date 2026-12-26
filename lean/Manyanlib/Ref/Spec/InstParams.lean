import Manyanlib.Ref.Spec.Curry
import Manyanlib.Ref.Spec.InstanceFlat

/-!
# Instances with parameters

`ref` flattens `I(p) == INSTANCE N` by defining, for each definition
`D(q)` of `N`, `I!D(#I0, .., q)`, the fresh names standing for `p`, and
writing each use of a name `x` of `N` as `I!x` applied to them first
(`instanceDefs`, `curryRen`). Over the arguments `A` of `p`, each `I!D`
applied to `A` first means what `D` does where `N`'s constants mean
their substitutions with `p` bound to `A` (`scopeOf_curry`).
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

theorem Cur.congr {r : _root_.String → Option _root_.String} {fresh : List _root_.String} {A : List (Arg U)}
    {ρ₁ ρ₂ ρ' : Scope U} (h : M.Cur r fresh A ρ₁ ρ') (e : ∀ y, ρ₁.lookup y = ρ₂.lookup y) :
    M.Cur r fresh A ρ₂ ρ' :=
  ⟨fun x hx hi hf => (e x) ▸ h.1 x hx hi hf, fun x hx => (e x) ▸ h.2.1 x hx,
    fun x x' hr => (e x') ▸ h.2.2 x x' hr⟩

theorem bindParams_nil (as : List (Arg U)) : M.bindParams [] as = [] := rfl

theorem bindParams_append : ∀ {fresh : List _root_.String} {A : List (Arg U)} (ps : List _root_.String)
    (B : List (Arg U)), A.length = fresh.length →
    M.bindParams (fresh ++ ps) (A ++ B) = M.bindParams fresh A ++ M.bindParams ps B
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | f :: fresh, a :: A, ps, B, h => by
    rw [List.cons_append, List.cons_append, bindParams_cons, bindParams_cons, bindParams_append ps B (by simpa using h)]
    rfl

/-- Two scopes bound above `F` in either order, naming apart, look up alike. -/
theorem lookup_swap {l l' F : Scope U} (h : ∀ y ∈ l.map (·.1), y ∉ l'.map (·.1)) (y : _root_.String) :
    (l ++ (l' ++ F)).lookup y = (l' ++ (l ++ F)).lookup y := by
  by_cases hl : y ∈ l.map (·.1)
  · rw [lookup_app_mem hl, lookup_app_not (h y hl), lookup_app_mem hl]
  · rw [lookup_app_not hl]
    by_cases hl' : y ∈ l'.map (·.1)
    · rw [lookup_app_mem hl', lookup_app_mem hl']
    · rw [lookup_app_not hl', lookup_app_not hl', lookup_app_not hl]

variable (M) in
/-- Each name `r` renames means, in `ρ'`, an operator where `k` gives it
arguments, one that reads none past them, else a value. -/
def KindsOk (r : _root_.String → Option _root_.String) (k : _root_.String → _root_.Nat) (ρ' : Scope U) : Prop :=
  ∀ x x', r x = some x' → match ρ'.lookup x with
    | some (.op G) => k x ≠ 0 ∧ ∀ as, G as = G (M.fitArgs (k x) as)
    | some (.exp _) => k x = 0
    | none => True

/-- One definition `x(ps) == d` of `N`, its names renamed to operators
applied to `fresh` first: applied to `A ++ B`, `A` for `fresh`, it means
what `d` does with `ps` bound to `B`, where `T A` gives `N`'s names. -/
theorem den_curry_def {r : _root_.String → Option _root_.String} {k : _root_.String → _root_.Nat}
    {fresh : List _root_.String} {F : Scope U} {T : List (Arg U) → Scope U} {ps : List _root_.String} {d : Expr}
    (hnd : fresh.Nodup)
    (h : ∀ A, A.length = fresh.length → M.Cur r fresh A (M.bindParams fresh A ++ F) (T A))
    (hK : ∀ A, A.length = fresh.length → M.KindsOk r k (T A))
    (hc : Untouched r ["@", "$self", "$any", "SelectSeq"]) (hcf : ∀ y ∈ ["@", "$self", "$any", "SelectSeq"], y ∉ fresh)
    (hps : Untouched r ps) (hpf : ∀ p ∈ ps, p ∉ fresh)
    (hU : Untouched r d.binders) (hUf : ∀ y ∈ d.binders, y ∉ fresh)
    (hI : ∀ z, Mentions z d → r z = none → (∀ y, r y ≠ some z) ∧ z ∉ fresh)
    (hBare : ∀ z, Bare z d → r z ≠ none → QFresh r fresh k z) (hApp : ∀ z, Applies z d → r z ≠ none → k z ≠ 0)
    (A : List (Arg U)) (hA : A.length = fresh.length) (B : List (Arg U)) :
    M.den (M.bindParams (fresh ++ ps) (A ++ B) ++ F) (d.rename (curryRen (fresh.map .name) r k) ps) =
      M.den (M.bindParams ps B ++ T A) d := by
  have hcur : M.Cur r fresh A (M.bindParams ps B ++ (M.bindParams fresh A ++ F)) (M.bindParams ps B ++ T A) :=
    (h A hA).push _ (by rw [bindParams_keys]; exact hps) (fun x hx h' => hpf x (by rwa [bindParams_keys] at h') hx)
  have hcur' := hcur.congr (lookup_swap (l := M.bindParams ps B) (l' := M.bindParams fresh A) (F := F) (fun y hy hy' => by
    rw [bindParams_keys] at hy hy'; exact hpf y hy hy'))
  rw [bindParams_append ps B hA, List.append_assoc]
  have hT : ∀ z, r z ≠ none → (M.bindParams ps B ++ T A).lookup z = (T A).lookup z := fun z hz =>
    lookup_app_not (by rw [bindParams_keys]; exact fun h' => hz (hps.1 z h'))
  have hsome : ∀ z, r z ≠ none → ∃ μ, (T A).lookup z = some μ := fun z hz => by
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hz
    obtain ⟨_, _, hm⟩ := (h A hA).2.2 z z' hz'
    revert hm
    cases (T A).lookup z with
    | none => intro hm; exact hm.elim
    | some μ => exact fun _ => ⟨μ, rfl⟩
  refine den_curry hnd hA.symm hc hcf d hcur' hps.1 hU hUf hI (fun z hz hr => ?_) (fun z hz hr => ?_)
  · obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hr
    have hkind := hK A hA z z' hz'
    obtain ⟨μ, hμ⟩ := hsome z hr
    rw [hT z hr, hμ]
    rw [hμ] at hkind
    refine ⟨?_, hBare z hz hr⟩
    cases μ with
    | exp v => exact hkind
    | op G => exact hkind
  · have hk := hApp z hz hr
    obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hr
    have hkind := hK A hA z z' hz'
    obtain ⟨μ, hμ⟩ := hsome z hr
    rw [hT z hr, hμ]
    rw [hμ] at hkind
    cases μ with
    | exp v => exact absurd hkind hk
    | op G => exact ⟨G, rfl⟩

theorem meaningOf_nil (ρ : Scope U) (x : _root_.String) (d : Expr) : M.meaningOf ρ x [] d = .exp (M.den ρ d) := rfl

theorem meaningOf_op {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} (hp : ps ≠ [])
    (hx : ¬ Mentions x d) : M.meaningOf ρ x ps d = .op fun as => M.den (M.bindParams ps as ++ ρ) d := by
  unfold meaningOf
  rw [M.opOf_plain (.inl hx)]
  simp only [List.isEmpty_iff, hp, if_false]

/-- Definitions of `N`, each using none after it nor itself, renamed by
`g` to operators applied to `fresh` first: over a scope `F` that relates
so to `T A` for each `A`, the scopes they make relate so too. -/
theorem scopeOf_curry (g : _root_.String → _root_.String) (fresh : List _root_.String) (k : _root_.String → _root_.Nat)
    (hnd : fresh.Nodup) (hne : fresh ≠ []) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) (r : _root_.String → Option _root_.String)
      (F : Scope U) (T : List (Arg U) → Scope U),
      (∀ A, A.length = fresh.length → M.Cur r fresh A (M.bindParams fresh A ++ F) (T A) ∧ M.KindsOk r k (T A)) →
      (l.map (·.1)).Nodup → (∀ q ∈ l, r q.1 = none) → (∀ q ∈ l, ∀ y, r y ≠ some (g q.1)) →
      (∀ q ∈ l, ∀ q' ∈ l, g q.1 = g q'.1 → q.1 = q'.1) → (∀ q ∈ l, g q.1 ∉ fresh) → Later l →
      (∀ q ∈ l, k q.1 = q.2.1.length) →
      Untouched (extAll g r l) ["@", "$self", "$any", "SelectSeq"] → (∀ y ∈ ["@", "$self", "$any", "SelectSeq"], y ∉ fresh) →
      (∀ q ∈ l, ¬ Mentions q.1 q.2.2 ∧
        ¬ Mentions (g q.1) (q.2.2.rename (curryRen (fresh.map .name) (extAll g r l) k) q.2.1) ∧
        Untouched (extAll g r l) q.2.2.binders ∧ (∀ y ∈ q.2.2.binders, y ∉ fresh) ∧
        Untouched (extAll g r l) q.2.1 ∧ (∀ p ∈ q.2.1, p ∉ fresh) ∧
        (∀ z, Mentions z q.2.2 → extAll g r l z = none → (∀ y, extAll g r l y ≠ some z) ∧ z ∉ fresh) ∧
        (∀ z, Bare z q.2.2 → extAll g r l z ≠ none → QFresh (extAll g r l) fresh k z) ∧
        (∀ z, Applies z q.2.2 → extAll g r l z ≠ none → k z ≠ 0)) →
      ∀ A, A.length = fresh.length →
        M.Cur (extAll g r l) fresh A (M.bindParams fresh A ++ M.scopeOf F (l.map fun q =>
          (g q.1, fresh ++ q.2.1, q.2.2.rename (curryRen (fresh.map .name) (extAll g r l) k) q.2.1)))
          (M.scopeOf (T A) l) ∧ M.KindsOk (extAll g r l) k (M.scopeOf (T A) l)
  | [], _, _, _, h, _, _, _, _, _, _, _, _, _, _, A, hA => h A hA
  | (x, ps, d) :: l, r, F, T, h, hn, hr, hg, hinj, hgf, hl, hk, hc, hcf, hQ, A, hA => by
    have hn' := List.nodup_cons.1 hn
    have hx : r x = none := hr _ (.head _)
    have hx' : ∀ y, r y ≠ some (g x) := hg _ (.head _)
    have hR : extAll g r ((x, ps, d) :: l) = extAll g (extR r x (g x)) l := rfl
    rw [hR] at hc hQ ⊢
    let R := extAll g (extR r x (g x)) l
    have hsubR : ∀ y z, r y = some z → R y = some z := fun y z hy =>
      extAll_mono hn'.2 (by
        have hyx : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
        simp [extR, hyx, hy]) fun q hq => by
          have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
          simp [extR, hqx, hr q (.tail _ hq)]
    obtain ⟨hrec, hrec', hU, hUf, hps, hpf, hI, hBare, hApp⟩ := hQ _ (.head _)
    have hl0 := hl [] (x, ps, d) l rfl
    -- what `d` mentions free, `R` renames as `r` does
    have hRr : ∀ z, Mentions z d → z ∉ ps → R z = r z := fun z hz hzp => by
      have hzl : z ∉ l.map (·.1) := fun hm => hl0.1 z hm ⟨hz, hzp⟩
      have hzx : z ≠ x := fun e => hrec (e ▸ hz)
      simp only [R, extAll_not hzl, extR, hzx, ite_false]
    have hren : d.rename (curryRen (fresh.map .name) R k) ps = d.rename (curryRen (fresh.map .name) r k) ps :=
      rename_congr d ps fun z hzB hz a => congrFun (renameAct_of_eq (by simp only [curryRen, hRr z hz hzB])) a
    have hsub : ∀ y z, r y = some z → R y = some z := hsubR
    have key := fun (A : List (Arg U)) (hA : A.length = fresh.length) (B : List (Arg U)) =>
      den_curry_def (k := k) (F := F) (T := T) (ps := ps) (d := d) hnd (fun A hA => (h A hA).1)
        (fun A hA => (h A hA).2) (hc.sub hsub) hcf (hps.sub hsub) hpf (hU.sub hsub) hUf
        (fun z hz hzn => by
          by_cases hzp : z ∈ ps
          · have := hps.1 z hzp
            exact ⟨fun y hy => (hI z hz this).1 y (hsub y z hy), (hI z hz this).2⟩
          · have hRz : R z = none := by rw [hRr z hz hzp]; exact hzn
            exact ⟨fun y hy => (hI z hz hRz).1 y (hsub y z hy), (hI z hz hRz).2⟩)
        (fun z hz hzr => (hBare z hz fun e => hzr (by
          cases e' : r z with
          | none => rfl
          | some z' => exact absurd ((hsub z z' e').symm.trans e) (by simp))).sub hsub)
        (fun z hz hzr => hApp z hz fun e => hzr (by
          cases e' : r z with
          | none => rfl
          | some z' => exact absurd ((hsub z z' e').symm.trans e) (by simp))) A hA B
    have hrec'' : ¬ Mentions (g x) (d.rename (curryRen (fresh.map .name) r k) ps) := hren ▸ hrec'
    have hflat : M.meaningOf F (g x) (fresh ++ ps) (d.rename (curryRen (fresh.map .name) r k) ps) =
        .op fun as => M.den (M.bindParams (fresh ++ ps) as ++ F) (d.rename (curryRen (fresh.map .name) r k) ps) :=
      meaningOf_op (by simp [hne]) hrec''
    -- the relation one definition on
    have hstep : ∀ A, A.length = fresh.length →
        M.Cur (extR r x (g x)) fresh A
          (M.bindParams fresh A ++ (g x, M.meaningOf F (g x) (fresh ++ ps) (d.rename (curryRen (fresh.map .name) r k) ps)) :: F)
          ((x, M.meaningOf (T A) x ps d) :: T A) ∧
        M.KindsOk (extR r x (g x)) k ((x, M.meaningOf (T A) x ps d) :: T A) := fun A hA => by
      obtain ⟨hcur, hkd⟩ := h A hA
      refine ⟨⟨fun z hz hi hzf => ?_, fun z hz => lookup_app_mem (by rwa [bindParams_keys]), fun z z' hz => ?_⟩, ?_⟩
      · have hzx : z ≠ x := fun e => by simp [extR, e] at hz
        have hrz : r z = none := by simpa [extR, hzx] using hz
        have hzg : z ≠ g x := fun e => hi x (by simp [extR, e])
        have hzi : ∀ y, r y ≠ some z := fun y hy => by
          have hyx : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
          exact hi y (by simp [extR, hyx, hy])
        have hk : z ∉ (M.bindParams fresh A).map (·.1) := by rwa [bindParams_keys]
        rw [lookup_app_not hk]
        have := hcur.1 z hrz hzi hzf
        rw [lookup_app_not hk] at this
        simp only [List.lookup, beq_false_of_ne hzg, beq_false_of_ne hzx]
        exact this
      · by_cases hzx : z = x
        · subst hzx
          simp only [extR, ite_true, Option.some.injEq] at hz
          subst hz
          refine ⟨fun as => M.den (M.bindParams (fresh ++ ps) as ++ F) (d.rename (curryRen (fresh.map .name) r k) ps),
            by rw [lookup_app_not (by rw [bindParams_keys]; exact hgf _ (.head _)), hflat]; simp [List.lookup], ?_⟩
          simp only [List.lookup, beq_self_eq_true]
          by_cases hp : ps = []
          · subst hp
            rw [meaningOf_nil]
            have := key A hA []
            simp only [List.append_nil, bindParams_nil, List.nil_append] at this
            dsimp only
            simp only [List.append_nil]
            exact this
          · rw [meaningOf_op hp hrec]
            exact fun as => key A hA as
        · have hrz : r z = some z' := by simpa [extR, hzx] using hz
          obtain ⟨G, hG, hm⟩ := hcur.2.2 z z' hrz
          have hz'g : z' ≠ g x := fun e => hx' z (e ▸ hrz)
          refine ⟨G, ?_, ?_⟩
          · rw [← hG]
            refine lookup_append_of ?_
            by_cases hk : z' ∈ (M.bindParams fresh A).map (·.1)
            · exact .inl hk
            · exact .inr (by simp only [List.lookup, beq_false_of_ne hz'g])
          · simp only [List.lookup, beq_false_of_ne hzx]
            exact hm
      · intro z z' hz
        by_cases hzx : z = x
        · subst hzx
          simp only [List.lookup, beq_self_eq_true]
          rw [hk _ (.head _)]
          by_cases hp : ps = []
          · subst hp; rw [meaningOf_nil]; rfl
          · rw [meaningOf_op hp hrec]
            exact ⟨by simpa using hp, fun as => by dsimp only; rw [bindParams_fit]⟩
        · have hrz : r z = some z' := by simpa [extR, hzx] using hz
          have := hkd z z' hrz
          simp only [List.lookup, beq_false_of_ne hzx]
          exact this
    have ih := scopeOf_curry g fresh k hnd hne l (extR r x (g x)) _ _ hstep hn'.2
      (fun q hq => by
        have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
        simp [extR, hqx, hr q (.tail _ hq)])
      (fun q hq y hy => by
        by_cases hyx : y = x
        · subst hyx
          simp only [extR, ite_true, Option.some.injEq] at hy
          have hqx : q.1 ≠ y := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
          exact hqx (hinj q (.tail _ hq) _ (.head _) hy.symm)
        · simp only [extR, hyx, ite_false] at hy
          exact hg q (.tail _ hq) y hy)
      (fun q hq q' hq' e => hinj q (.tail _ hq) q' (.tail _ hq') e) (fun q hq => hgf q (.tail _ hq))
      (fun pre q post e => hl ((x, ps, d) :: pre) q post (by rw [e]; rfl)) (fun q hq => hk q (.tail _ hq))
      hc hcf (fun q hq => hQ q (.tail _ hq)) A hA
    simp only [List.map_cons]
    rw [scopeOf_cons, scopeOf_cons, hren]
    exact ih

/-- Arguments beyond the parameters are not bound. -/
theorem bindParams_extra {ps : List _root_.String} {A : List (Arg U)} (B : List (Arg U)) (h : A.length = ps.length) :
    M.bindParams ps (A ++ B) = M.bindParams ps A := by
  have := bindParams_append (M := M) (fresh := ps) (A := A) [] (B := B) h
  simpa [bindParams_nil] using this

/-- Arguments padded with `default` bind as the arguments do. -/
theorem bindParams_padded (qs : List _root_.String) (bs : List (Arg U)) (j : _root_.Nat) (h : bs.length + j ≤ qs.length) :
    M.bindParams qs (bs ++ List.replicate j (Arg.exp fun _ => M.default)) = M.bindParams qs bs := by
  unfold bindParams
  congr 2
  simp only [List.length_append, List.length_replicate, List.append_assoc, List.replicate_append_replicate]
  congr 2
  omega

/-- A definition, with parameters, of a scope made by definitions, none
using itself. -/
theorem scopeOf_shape {ρ : Scope U} {l : List (_root_.String × List _root_.String × Expr)} (hnd : (l.map (·.1)).Nodup)
    {x : _root_.String} {ps : List _root_.String} {d : Expr} (hq : (x, ps, d) ∈ l) (hp : ps ≠ []) (hx : ¬ Mentions x d) :
    ∃ σ : Scope U, (M.scopeOf ρ l).lookup x = some (.op fun bs => M.den (M.bindParams ps bs ++ σ) d) := by
  obtain ⟨pre, post, hd⟩ := List.append_of_mem hq
  have hn := hnd
  rw [hd, List.map_append, List.map_cons] at hn
  have hpost : x ∉ post.map (·.1) := (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1
  exact ⟨_, by rw [scopeOf_at hd hpost, meaningOf_op hp hx]⟩

/-- The definitions an instance with parameters `p` makes of its
module's constants and variables: `imgc c(p, sp c) == sb c`. -/
theorem substs_lookup_params {ρ : Scope U} {decl : List _root_.String} {imgc : _root_.String → _root_.String}
    {sp : _root_.String → List _root_.String} {sb : _root_.String → Expr} {p : List _root_.String} (hp : p ≠ [])
    (hn : (decl.map imgc).Nodup) (him : ∀ c ∈ decl, imgc c ∉ sp c)
    (hes : ∀ c ∈ decl, ∀ z, Mentions z (sb c) → z ∉ sp c → z ∉ decl.map imgc) {c : _root_.String} (hc : c ∈ decl) :
    (M.scopeOf ρ (decl.map fun c => (imgc c, p ++ sp c, sb c))).lookup (imgc c) =
      some (.op fun as => M.den (M.bindParams (p ++ sp c) as ++ ρ) (sb c)) := by
  obtain ⟨pre, post, hd⟩ := List.append_of_mem hc
  have hm : (decl.map fun c => (imgc c, p ++ sp c, sb c)) =
      pre.map (fun c => (imgc c, p ++ sp c, sb c)) ++ (imgc c, p ++ sp c, sb c) :: post.map fun c => (imgc c, p ++ sp c, sb c) := by
    rw [hd]; simp
  have hn' : (decl.map imgc).Nodup := hn
  rw [hd] at hn'
  simp only [List.map_append, List.map_cons] at hn'
  have hpost : imgc c ∉ (post.map fun c => (imgc c, p ++ sp c, sb c)).map (·.1) := by
    simp only [List.map_map]
    exact (List.nodup_cons.1 (List.nodup_append.1 hn').2.1).1
  have himg : imgc c ∈ decl.map imgc := List.mem_map.2 ⟨c, hc, rfl⟩
  rw [scopeOf_at hm hpost, meaningOf_op (by simp [hp]) fun h => hes c hc _ h (him c hc) himg]
  congr 2
  funext as
  refine den_agree _ fun z hz => ?_
  by_cases hk : z ∈ (M.bindParams (p ++ sp c) as).map (·.1)
  · rw [lookup_app_mem hk, lookup_app_mem hk]
  rw [lookup_app_not hk, lookup_app_not hk]
  refine scopeOf_lookup fun h => ?_
  simp only [List.map_map] at h
  have : z ∈ decl.map imgc := by rw [hd]; simp only [List.map_append, List.mem_append]; exact .inl (by simpa using h)
  exact hes c hc z hz (fun h' => hk (by rw [bindParams_keys]; exact List.mem_append_right _ h')) this

/-- An instance with parameters `p`, flattened: over the scope `ρ` where
it is, a definition `imgc c(p) == es c` for each constant and variable
`c` of its module, then each definition `x(q)` of the module as
`g x(fresh, q)`, its names applied to `fresh` first: each `g x` means
`x` under the instance's parameters (`withParams`), where each `c` means
what `es c` does there and the prelude's operators their own. -/
theorem instance_step_params {ρ : Scope U} {decl : List _root_.String} {opd : _root_.String → _root_.Nat}
    {imgc g : _root_.String → _root_.String} {es : _root_.String → Expr}
    {sp : _root_.String → List _root_.String} {sb : _root_.String → Expr}
    {defs : List (_root_.String × List _root_.String × Expr)} {p fresh : List _root_.String} {k : _root_.String → _root_.Nat}
    (hp : p ≠ []) (hfl : fresh.length = p.length) (hfn : fresh.Nodup)
    (hin : (decl.map imgc).Nodup) (hnd : (defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ decl, c ∉ defs.map (·.1))
    (hg : ∀ x ∈ defs.map (·.1), ∀ x' ∈ defs.map (·.1), g x = g x' → x = x')
    (hcg : ∀ c ∈ decl, ∀ x ∈ defs.map (·.1), imgc c ≠ g x)
    (hent : ∀ A : List (Arg U), A.length = p.length → ∀ c ∈ decl,
      M.plainMeaning (M.bindParams p A ++ ρ) (sp c) (sb c) = M.substMeaning (opd c) (M.bindParams p A ++ ρ) (es c))
    (hkc : ∀ c ∈ decl, k c = (sp c).length) (hsp : ∀ c ∈ decl, ∀ x ∈ sp c, x ∉ p) (him : ∀ c ∈ decl, imgc c ∉ sp c)
    (hk : ∀ q ∈ defs, k q.1 = q.2.1.length)
    (hes : ∀ c ∈ decl, ∀ z, Mentions z (sb c) → z ∉ sp c → z ∉ decl.map imgc)
    (himf : ∀ c ∈ decl, imgc c ∉ fresh) (hgf : ∀ q ∈ defs, g q.1 ∉ fresh)
    (hl : Later defs)
    (hm : ∀ pre q post, defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (extAll g (declR decl imgc) defs) ["@", "$self", "$any", "SelectSeq"])
    (hcf : ∀ y ∈ ["@", "$self", "$any", "SelectSeq"], y ∉ fresh)
    (hQ : ∀ q ∈ defs, ¬ Mentions q.1 q.2.2 ∧
        ¬ Mentions (g q.1) (q.2.2.rename (curryRen (fresh.map .name) (extAll g (declR decl imgc) defs) k) q.2.1) ∧
        Untouched (extAll g (declR decl imgc) defs) q.2.2.binders ∧ (∀ y ∈ q.2.2.binders, y ∉ fresh) ∧
        Untouched (extAll g (declR decl imgc) defs) q.2.1 ∧ (∀ p ∈ q.2.1, p ∉ fresh) ∧
        (∀ z, Mentions z q.2.2 → extAll g (declR decl imgc) defs z = none →
          (∀ y, extAll g (declR decl imgc) defs y ≠ some z) ∧ z ∉ fresh) ∧
        (∀ z, Bare z q.2.2 → extAll g (declR decl imgc) defs z ≠ none → QFresh (extAll g (declR decl imgc) defs) fresh k z) ∧
        (∀ z, Applies z q.2.2 → extAll g (declR decl imgc) defs z ≠ none → k z ≠ 0)) :
    ∀ x ∈ defs.map (·.1), (M.scopeOf ρ ((decl.map fun c => (imgc c, p ++ sp c, sb c)) ++
        defs.map fun q => (g q.1, fresh ++ q.2.1,
          q.2.2.rename (curryRen (fresh.map .name) (extAll g (declR decl imgc) defs) k) q.2.1))).lookup (g x) =
      some (M.withParams p ρ fun ρ' => ((M.scopeOf ((decl.map fun c => (c, M.substMeaning (opd c) ρ' (es c))) ++
        M.preludeScope) defs).lookup x).getD (.exp fun _ => M.default)) := by
  intro x hx
  have hfne : fresh ≠ [] := fun h => hp (List.length_eq_zero_iff.1 (by rw [← hfl, h]; rfl))
  let F0 := M.scopeOf ρ (decl.map fun c => (imgc c, p ++ sp c, sb c))
  let σA : List (Arg U) → Scope U := fun A => decl.map fun c => (c, M.substMeaning (opd c) (M.bindParams p A ++ ρ) (es c))
  let T : List (Arg U) → Scope U := fun A => σA A ++ F0
  have hkeys : ∀ A, (σA A).map (·.1) = decl := fun _ => by
    simp only [σA, List.map_map]; exact List.map_id' _
  have hF0 : ∀ y, y ∉ decl.map imgc → F0.lookup y = ρ.lookup y := fun y hy =>
    scopeOf_lookup (by rw [List.map_map]; simpa using hy)
  have hTd : ∀ A, A.length = p.length → ∀ z ∈ decl,
      (T A).lookup z = some (M.plainMeaning (M.bindParams p A ++ ρ) (sp z) (sb z)) := fun A hA z hzd => by
    show (σA A ++ F0).lookup z = _
    rw [lookup_app_mem (by rw [hkeys]; exact hzd)]
    simp only [σA]
    rw [lookup_map_self hzd, hent A hA z hzd]
  have hbase : ∀ A, A.length = fresh.length →
      M.Cur (declR decl imgc) fresh A (M.bindParams fresh A ++ F0) (T A) ∧ M.KindsOk (declR decl imgc) k (T A) := by
    intro A hA
    have hA' : A.length = p.length := hA.trans hfl
    refine ⟨⟨fun z hz _ hzf => ?_, fun z hz => lookup_app_mem (by rwa [bindParams_keys]), fun z z' hr => ?_⟩,
      fun z z' hr => ?_⟩
    · have hzd : z ∉ decl := fun h => by simp [declR, h] at hz
      show _ = (σA A ++ F0).lookup z
      rw [lookup_app_not (by rw [bindParams_keys]; exact hzf), lookup_app_not (by rw [hkeys]; exact hzd)]
    · have hzd : z ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hr
      simp only [declR, hzd, ite_true, Option.some.injEq] at hr
      subst hr
      refine ⟨fun as => M.den (M.bindParams (p ++ sp z) as ++ ρ) (sb z), ?_, ?_⟩
      · rw [lookup_app_not (by rw [bindParams_keys]; exact himf z hzd)]
        exact substs_lookup_params hp hin him hes hzd
      · rw [hTd A hA' z hzd]
        unfold plainMeaning
        by_cases he : (sp z).isEmpty = true
        · rw [if_pos he]
          dsimp only
          rw [List.isEmpty_iff.1 he, List.append_nil]
        · rw [if_neg he]
          intro as
          dsimp only
          rw [bindParams_append _ _ hA', List.append_assoc]
          refine den_agree _ fun y _ => lookup_swap (fun x hx hx' => ?_) y
          rw [bindParams_keys] at hx hx'
          exact hsp z hzd x hx' hx
    · have hzd : z ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hr
      rw [hTd A hA' z hzd]
      unfold plainMeaning
      by_cases he : (sp z).isEmpty = true
      · rw [if_pos he]; dsimp only; rw [hkc z hzd, List.isEmpty_iff.1 he]; rfl
      · rw [if_neg he]; dsimp only; rw [hkc z hzd]
        exact ⟨by simpa [List.isEmpty_iff] using he, fun as => by rw [bindParams_fit]⟩
  have hcur := scopeOf_curry g fresh k hfn hfne defs (declR decl imgc) F0 T hbase hnd
    (fun q hq => by
      have : q.1 ∉ decl := fun h => hdisj q.1 h (List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [declR, this])
    (fun q hq y hy => by
      have hyd : y ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hy
      simp only [declR, hyd, ite_true, Option.some.injEq] at hy
      exact hcg y hyd q.1 (List.mem_map.2 ⟨q, hq, rfl⟩) hy)
    (fun q hq q' hq' e => hg _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ (List.mem_map.2 ⟨q', hq', rfl⟩) e)
    hgf hl hk hc hcf hQ
  rw [scopeOf_append]
  obtain ⟨⟨x, ps, d⟩, hq, rfl⟩ := List.mem_map.1 hx
  have hfnd : ((defs.map fun q => (g q.1, fresh ++ q.2.1,
      q.2.2.rename (curryRen (fresh.map .name) (extAll g (declR decl imgc) defs) k) q.2.1)).map (·.1)).Nodup := by
    rw [List.map_map, List.Nodup, List.pairwise_map]
    exact (List.pairwise_map.1 hnd).imp_of_mem fun {a b} ha hb hab e =>
      hab (hg _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) e)
  obtain ⟨σ, hσ⟩ := scopeOf_shape (ρ := F0) hfnd (List.mem_map_of_mem (f := fun q => (g q.1, fresh ++ q.2.1,
      q.2.2.rename (curryRen (fresh.map .name) (extAll g (declR decl imgc) defs) k) q.2.1)) hq)
    (by simp [hfne]) (hQ _ hq).2.1
  rw [hσ]
  unfold withParams
  rw [if_neg (by simpa using hp)]
  congr 2
  funext as
  let n := p.length
  let A : List (Arg U) := as.take n ++ List.replicate (n - (as.take n).length) (Arg.exp fun _ => M.default)
  have hA : A.length = fresh.length := by simp only [A, List.length_append, List.length_take, List.length_replicate, hfl, n]; omega
  have hpa : M.bindParams p (as.take n) = M.bindParams p A :=
    (bindParams_padded p _ _ (by simp only [List.length_take, n]; omega)).symm
  have hfa : M.bindParams (fresh ++ ps) as = M.bindParams (fresh ++ ps) (A ++ as.drop n) := by
    by_cases hlen : n ≤ as.length
    · have h0 : n - (as.take n).length = 0 := by simp only [List.length_take]; omega
      simp only [A, h0, List.replicate_zero, List.append_nil, List.take_append_drop]
    · have hd : as.drop n = [] := List.drop_eq_nil_of_le (by omega)
      have ht : as.take n = as := List.take_of_length_le (by omega)
      simp only [A, hd, ht, List.append_nil]
      exact (bindParams_padded _ _ _ (by simp only [List.length_append]; omega)).symm
  rw [hpa, hfa]
  obtain ⟨hC, hK⟩ := hcur A hA
  have hrx : extAll g (declR decl imgc) defs x = some (g x) := extAll_at hnd hx
  obtain ⟨F, hF, hFm⟩ := hC.2.2 x (g x) hrx
  rw [lookup_app_not (by rw [bindParams_keys]; exact hgf _ hq), hσ] at hF
  simp only [Option.some.injEq, Meaning.op.injEq] at hF
  subst hF
  have hKx := hK x (g x) hrx
  have hag : (M.scopeOf (T A) defs).lookup x = (M.scopeOf (σA A ++ M.preludeScope) defs).lookup x := by
    refine scopeOf_agree_later (fun y => y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y))
      defs (fun y hy => ?_) hm x (.inr hx)
    rcases hy with hy | ⟨hy1, hy2⟩
    · rw [lookup_app_mem (by rw [hkeys]; exact hy), lookup_app_mem (by rw [hkeys]; exact hy)]
    · by_cases hyd : y ∈ decl
      · rw [lookup_app_mem (by rw [hkeys]; exact hyd), lookup_app_mem (by rw [hkeys]; exact hyd)]
      · rw [lookup_app_not (by rw [hkeys]; exact hyd), lookup_app_not (by rw [hkeys]; exact hyd), hF0 y hy1, hy2]
  rw [hag] at hFm hKx
  show _ = match ((M.scopeOf (σA A ++ M.preludeScope) defs).lookup x).getD _ with
    | .op f => f (as.drop n) | .exp e => e
  revert hFm hKx
  cases (M.scopeOf (σA A ++ M.preludeScope) defs).lookup x with
  | none => intro h; exact h.elim
  | some μ =>
    cases μ with
    | op G => intro h _; exact h _
    | exp v =>
      intro h hk'
      have hps : ps = [] := List.length_eq_zero_iff.1 (by rw [← hk _ hq]; exact hk')
      subst hps
      simp only [List.append_nil] at h ⊢
      rw [bindParams_extra _ hA]
      exact h

/-- The names `ref` binds an instance's parameters to in its definitions. -/
def instFresh (i : Instance) : List _root_.String := (List.range i.params.length).map (s!"#{instPre i}{·}")

/-- How many arguments a name of `n` takes. -/
def instK (n : Module) (x : _root_.String) : _root_.Nat :=
  ((n.defs.find? (·.1 == x)).map (·.2.1.length)).getD ((n.arities.lookup x).getD 0)

theorem instanceDefs_params {i : Instance} {n : Module} (hp : i.params ≠ [])
    (he : (∀ q ∈ n.defs, q.2.2.enabledActs = []) ∨ (∀ v ∈ n.vars, instKept i v) ∧ passesIn n = false) :
    instanceDefs i n = ((n.vars ++ n.consts).filter (!instKept i ·)).map
        (fun v => (instInner i n v, i.params ++ (instSub i n v).1, (instSub i n v).2)) ++
      n.defs.map fun q => (instPre i ++ q.1, instFresh i ++ q.2.1,
        q.2.2.rename (curryRen ((instFresh i).map .name) (instR i n) (instK n)) q.2.1) := by
  have hpre : (instFresh i).map Expr.name ≠ [] := by simp [instFresh, hp]
  unfold instanceDefs
  dsimp only
  rw [show ∀ (P : Prop) [Decidable P] (b : List _root_.String), (¬ P → b = []) → (if P then [] else b) = [] from
    fun P _ b h => ite_eq_left_iff.2 h]
  · simp only [instEnabledAll, instEnabled_nil, List.map_map]
    congr 1
    · exact filterMap_ite fun v _ _ => rfl
    · refine List.map_congr_left fun q _ => ?_
      refine congrArg (fun f => (instPre i ++ q.1, instFresh i ++ q.2.1, Expr.rename f q.2.1 q.2.2)) (funext fun x => ?_)
      obtain ⟨m, hm⟩ : ∃ m, i.params.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa using hp)
      unfold curryRen instR instInner instFresh instK instPre
      rw [hm, List.range_succ_eq_map]
      by_cases hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = true
      · simp only [hown, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Option.map_some, List.map_cons, List.map_map]
        congr 1; funext a; cases a
        · dsimp only
          split
          · next heq => cases heq
          · next _ _ h0 _ =>
            rw [if_pos h0]; rfl
          · next k' heq =>
            have : ¬ ((Option.map (fun x => x.snd.fst.length) (List.find? (fun x_2 => x_2.fst == x) n.defs)).getD
                ((List.lookup x n.arities).getD 0) = 0) := fun h => by simp_all
            rw [if_neg this]; rfl
        · rfl
      · simp only [Bool.not_eq_true] at hown
        simp only [hown, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Option.map_none]
  · intro hP
    rcases he with he | he
    · exact absurd (by simp only [List.all_eq_true]; intro q hq; simp [he q hq]) hP
    · refine List.filter_eq_nil_iff.2 fun v hv => ?_
      have := he.1 v hv
      simp only [instKept, instPre, instEs] at this
      intro h
      rw [he.2, Bool.or_false, Bool.not_eq_true'] at h
      exact absurd (this.symm.trans h) (by decide)

end Manyanlib.Ref.Spec.Model
