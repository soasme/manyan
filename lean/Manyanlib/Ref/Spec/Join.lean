import Manyanlib.Ref.Spec.Agree
import Manyanlib.Ref.Spec.TwinMod
import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpSubst

/-!
# What ref reads of an instance's `ENABLED` is `modSem`'s

ref checks the flattening `fm` of a module as written, where an instance's
`ENABLED` is marked (`Expr.instEnabled`); the flattening `fm'` of the
module with its instantiated modules replaced by their twins (§17.8) has
no mark. Where the two agree on what a marked `ENABLED`'s twin reads,
`atomIn` over `fm` is what the definition means in the module as written
(`atomIn_eq_modSem`).

The theorem is of a definition without parameters whose body is the marked
`ENABLED` itself, and takes `FrameIn` as a hypothesis: the twin reads no
marked variable's current value.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- Whether `e` mentions none of `bad`. -/
def clean? (bad : List _root_.String) (e : Expr) : Bool :=
  (allNames e).all fun z => !mentions? z e || !bad.contains z

theorem clean?_sound {bad : List _root_.String} {e : Expr} (h : clean? bad e = true) {z : _root_.String}
    (hz : Mentions z e) : z ∉ bad := by
  have := (List.all_eq_true.1 h) z (mentions_allNames hz)
  rw [mentions?_complete hz] at this
  simpa using this

/-- The names that may mean other than the same in two lists of definitions:
`bad`'s, those defined otherwise, and those that mention one. -/
def differ : List (_root_.String × List _root_.String × Expr) → List (_root_.String × List _root_.String × Expr) →
    List _root_.String → List _root_.String
  | p :: a, q :: b, bad => differ a b (if p.2.2.same q.2.2 && clean? bad p.2.2 then bad else p.1 :: bad)
  | _, _, bad => bad

theorem scopeOf_differ : ∀ (a b : List (_root_.String × List _root_.String × Expr)) (bad : List _root_.String)
    (ρ ρ' : Scope U), a.map (fun q => (q.1, q.2.1)) = b.map (fun q => (q.1, q.2.1)) →
    (∀ z, z ∉ bad → ρ.lookup z = ρ'.lookup z) → ∀ z, z ∉ differ a b bad →
    (M.scopeOf ρ a).lookup z = (M.scopeOf ρ' b).lookup z
  | [], [], _, _, _, _, h, z, hz => h z hz
  | [], _ :: _, _, _, _, hk, _, _, _ => by cases hk
  | _ :: _, [], _, _, _, hk, _, _, _ => by cases hk
  | (x, ps, d) :: a, (y, qs, e) :: b, bad, ρ, ρ', hk, h, z, hz => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hk
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := hk
    rw [scopeOf_cons, scopeOf_cons]
    refine scopeOf_differ a b _ _ _ hk (fun w hw => ?_) z hz
    split at hw
    · next hs =>
      rw [Bool.and_eq_true] at hs
      cases Expr.eq_of_same _ hs.1
      have hm : M.meaningOf ρ x ps d = M.meaningOf ρ' x ps d :=
        meaningOf_congr fun v hv => h v (clean?_sound hs.2 hv)
      simp only [List.lookup, hm]
      split
      · rfl
      · exact h w hw
    · rw [List.mem_cons, not_or] at hw
      simp only [List.lookup, beq_false_of_ne hw.1]
      exact h w hw.2

/-- Whether two lists of definitions name the same, and `t` mentions none that
may differ. -/
def agreeOn? (a b : List (_root_.String × List _root_.String × Expr)) (t : Expr) : Bool :=
  a.map (fun q => (q.1, q.2.1)) == b.map (fun q => (q.1, q.2.1)) && clean? (differ a b []) t

theorem den_agreeOn {a b : List (_root_.String × List _root_.String × Expr)} {t : Expr} (h : agreeOn? a b t = true)
    (ha : Later a) (hb : Later b) (ρ : Scope U) :
    M.den (M.scopeRec ρ a) t = M.den (M.scopeRec ρ b) t := by
  rw [agreeOn?, Bool.and_eq_true, beq_iff_eq] at h
  rw [scopeRec_flat ha, scopeRec_flat hb]
  exact den_agree t fun z hz => scopeOf_differ a b [] ρ ρ h.1 (fun _ _ => rfl) z (clean?_sound h.2 hz)

/-- A definition without parameters means its body, where no definition
mentions one after it, nor itself. -/
theorem den_name_def {defs : List (_root_.String × List _root_.String × Expr)} {y : _root_.String} {b : Expr}
    (hd : (y, [], b) ∈ defs) (hl : Later defs) (hnd : (defs.map (·.1)).Nodup) (ρ : Scope U) :
    M.den (M.scopeOf ρ defs) (.name y) = M.den (M.scopeOf ρ defs) b := by
  obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hd
  have hy : y ∉ post.map (·.1) := by
    rw [e, List.map_append, List.map_cons] at hnd
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  obtain ⟨h1, h2⟩ := hl pre (y, [], b) post e
  have hb : M.den (M.scopeOf ρ defs) b = M.den (M.scopeOf ρ pre) b := by
    refine den_agree b fun z hz => ?_
    rw [e, scopeOf_append, scopeOf_lookup]
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun c => h2 rfl (c ▸ hz), fun c => h1 z c ⟨hz, by simp⟩⟩
  rw [hb, den, e, scopeOf_lookup_def hy]

/-- ref's reading of a definition that is an instance's marked `ENABLED` is
what the definition means in the module as written. -/
theorem atomIn_eq_modSem {mods : List Module} {k : _root_.Nat} {m fm fm' : Module} {κ : Scope U}
    {Γ : List _root_.String} {ι : _root_.String → U} {chk : Bool} (T : List _root_.String)
    (htw : twins? T mods (k + 1) m = true) (hκ : ValScope κ Γ)
    (hfl : flattenParts (mods.map (twinNamed T mods)) m [] (k + 1) chk = .ok fm')
    {y : _root_.String} {a tup t : Expr} {xs : List (_root_.String × _root_.String)}
    (hok : flatOk? (mods.map (twinNamed T mods)) k m fm' fm'.defs Γ (.name y) = true)
    (hd : (y, [], .op "ENABLED" [t]) ∈ fm'.defs) (hnd : (fm'.defs.map (·.1)).Nodup)
    (hl : laterUses? fm.defs = true) (hl' : laterUses? fm'.defs = true)
    (hag : agreeOn? fm.defs fm'.defs (.op "ENABLED" [t]) = true)
    (hm : enabledMarks (.op "$in" [a, tup, t]) = some (xs, t)) (hxs : ∀ p ∈ xs, marked? p.1 = true)
    (hF : FrameIn (fun z => marked? z = true) (M.scopeRec (κ ++ M.preludeScope) fm.defs) t)
    (hE : (M.scopeRec (κ ++ M.preludeScope) fm.defs).lookup "ENABLED" = none) (s : Moment U) :
    atomIn M ι κ fm.defs [] (.op "ENABLED" [.op "$in" [a, tup, t]]) s =
      M.modSem mods (k + 1) m κ (.name y) s := by
  have h0 : M.constScope ι (vals []) ++ M.scopeRec (κ ++ M.preludeScope) fm.defs
      = M.scopeRec (κ ++ M.preludeScope) fm.defs := by simp [vals, constScope]
  rw [atomIn_unmark hm hxs (by rw [h0]; exact hF) (by rw [h0]; exact hE), ← modSem_twin T mods (k + 1) m htw,
    modSem_flatOk hκ hfl hok]
  unfold semIn sem
  rw [h0, den_agreeOn hag (laterUses?_sound hl) (laterUses?_sound hl'), scopeRec_flat (laterUses?_sound hl')]
  rw [den_name_def hd (laterUses?_sound hl') hnd]

end Manyanlib.Ref.Spec.Model
