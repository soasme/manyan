import Manyanlib.Ref.Spec.FlatCheck
import Manyanlib.Ref.Spec.Decide

/-!
# A substitution of the configuration, as a constant

`N <- D` in a configuration has `ref` check the module with `N` defined
as `D` is (`substDefs`). Where `ref` finds `D`'s value, the same in a
state and a primed one, that is the module with the constant `N` of that
value: what TLC checks. `substConsts?` finds those values, of any
evaluator that is right of the definitions; `scopeOf_substConsts` proves
that the definitions with `N == D` among them, and those without but `N`
the value, mean alike.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U}

/-- Removing the definition `N == d` and binding `N` beneath to what it
meant, where nothing before it mentions it: every name means the same. -/
theorem scopeOf_const {ρ ρ' : Scope U} {A B : List (_root_.String × List _root_.String × Expr)} {N : _root_.String}
    {d : Expr} {μ : Meaning U} (hA : ∀ q ∈ A, ¬ Mentions N q.2.2) (hnA : N ∉ A.map (·.1))
    (hρ : ∀ y, y ≠ N → ρ'.lookup y = ρ.lookup y) (hN : ρ'.lookup N = some μ)
    (hμ : M.meaningOf (M.scopeOf ρ A) N [] d = μ) :
    ∀ y, (M.scopeOf ρ (A ++ (N, [], d) :: B)).lookup y = (M.scopeOf ρ' (A ++ B)).lookup y := by
  have hpre : ∀ y, y ≠ N → (M.scopeOf ρ A).lookup y = (M.scopeOf ρ' A).lookup y := fun y hy =>
    scopeOf_agree_later (· ≠ N) A (fun z hz => (hρ z hz).symm)
      (fun pre q post e z hz => .inl fun hzN => hA q (by rw [e]; simp) (hzN ▸ hz)) y (.inl hy)
  intro y
  rw [scopeOf_append, scopeOf_cons, hμ, scopeOf_append]
  refine scopeOf_agree_later (fun _ => True) B (fun z _ => ?_) (fun _ _ _ _ _ _ => .inl trivial) y (.inl trivial)
  simp only [List.lookup]
  by_cases hz : z = N
  · subst hz; simp only [beq_self_eq_true]; rw [scopeOf_lookup hnA, hN]
  · simp only [beq_false_of_ne hz]; exact hpre z hz

/-- Each of `Ns` that `D` defines as a constant, of which `val` finds a
value: its value, and `D` without it. -/
def substConsts? (val : Expr → Option Val) (Γ : List _root_.String) : List _root_.String →
    List (_root_.String × List _root_.String × Expr) →
    Option (List (_root_.String × Val) × List (_root_.String × List _root_.String × Expr))
  | [], D => some ([], D)
  | N :: Ns, D => match D.find? (·.1 == N) with
    | some (_, [], d) =>
      if !Γ.contains N && laterOk? D && decide (D.map (·.1)).Nodup then
        match val d with
        | some v => (substConsts? val (Γ ++ [N]) Ns (D.filter (·.1 != N))).map fun (vs, D') => ((N, v) :: vs, D')
        | none => none
      else none
    | _ => none

theorem constScope_append (ι : _root_.String → U) (Γ Γ' : List (_root_.String × Val)) :
    M.constScope ι (Γ ++ Γ') = M.constScope ι Γ ++ M.constScope ι Γ' := by
  unfold constScope; rw [List.map_append]

/-- Where `substConsts?` finds the values `vs`, `val` right of the
definitions `D₀` and constants `Γ₀`, and `D` and `Γ` mean what they do:
the definitions without the constants it finds, and the constants with
them, give each name the same meaning, and recursions solvable in `D`
are in those. -/
theorem scopeOf_substConsts {ι : _root_.String → U} {val : Expr → Option Val} {Γ₀ : List (_root_.String × Val)}
    {D₀ : List (_root_.String × List _root_.String × Expr)}
    (hval : ∀ d v, val d = some v → ∀ m, M.den (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀) d m = M.ofVal ι v) :
    ∀ (Ns : List _root_.String) (Γ : List (_root_.String × Val))
    (D : List (_root_.String × List _root_.String × Expr)) {vs D'},
    (∀ y, (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀).lookup y =
      (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) D).lookup y) →
    substConsts? val (Γ.map (·.1)) Ns D = some (vs, D') →
    (∀ y, (M.scopeOf (M.constScope ι Γ₀ ++ M.preludeScope) D₀).lookup y =
      (M.scopeOf (M.constScope ι (Γ ++ vs) ++ M.preludeScope) D').lookup y)
  | [], Γ, D, vs, D', hinv, h => by
    simp only [substConsts?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.append_nil]
    exact hinv
  | N :: Ns, Γ, D, vs, D', hinv, h => by
    unfold substConsts? at h
    split at h
    · next x d hf =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        obtain ⟨⟨hΓ, hl⟩, hnd⟩ := hc
        split at h
        · next v hv =>
          obtain ⟨⟨vs', D''⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have hxN : x = N := by simpa using List.find?_some hf
          subst hxN
          obtain ⟨A, B, hD⟩ := List.append_of_mem (List.mem_of_find?_eq_some hf)
          subst hD
          obtain ⟨hnA, hnB, -⟩ := names_split rfl hnd
          have hfilt : (A ++ (x, [], d) :: B).filter (·.1 != x) = A ++ B := by
            rw [List.filter_append, List.filter_cons]
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
            congr 1 <;> refine List.filter_eq_self.2 fun q hq => ?_ <;> simp only [bne_iff_ne, ne_eq]
            · exact fun e => hnA (List.mem_map.2 ⟨q, hq, e⟩)
            · exact fun e => hnB (List.mem_map.2 ⟨q, hq, e⟩)
          rw [hfilt] at hr
          have hΓ' : (Γ ++ [(x, v)]).map (·.1) = Γ.map (·.1) ++ [x] := by simp
          rw [← hΓ'] at hr
          have hlx := laterOk?_sound hl A (x, [], d) B rfl
          have hA : ∀ q ∈ A, ¬ Mentions x q.2.2 := fun q hq => by
            obtain ⟨A1, A2, e⟩ := List.append_of_mem hq
            exact (laterOk?_sound hl A1 q (A2 ++ (x, [], d) :: B) (by rw [e]; simp)).1 x (by simp)
          have hxΓ : x ∉ Γ.map (·.1) := not_mem_iff_contains.1 hΓ
          have hcm : (M.constScope ι Γ).map (·.1) = Γ.map (·.1) := by simp [constScope]
          have hρ : ∀ y, y ≠ x → (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup y =
              (M.constScope ι Γ ++ M.preludeScope).lookup y := fun y hy => by
            rw [constScope_append, List.append_assoc]
            by_cases hyΓ : y ∈ (M.constScope ι Γ).map (·.1)
            · rw [lookup_app_mem hyΓ, lookup_app_mem hyΓ]
            · rw [lookup_app_not hyΓ, lookup_app_not hyΓ, lookup_app_not (by simp [constScope]; exact hy)]
          have hN : (M.constScope ι (Γ ++ [(x, v)]) ++ M.preludeScope).lookup x = some (.exp fun _ => M.ofVal ι v) := by
            rw [constScope_append, List.append_assoc, lookup_app_not (by rw [hcm]; exact hxΓ)]
            simp [constScope]
          have hμ : M.meaningOf (M.scopeOf (M.constScope ι Γ ++ M.preludeScope) A) x [] d =
              .exp fun _ => M.ofVal ι v := by
            unfold meaningOf
            simp only [List.isEmpty_nil, if_true, Meaning.exp.injEq]
            funext m
            rw [← hval d v hv m]
            refine congrFun (den_agree d fun y hy => ?_) m
            have hyx : y ≠ x := fun e => hlx.2 rfl (e ▸ hy)
            have hyB : y ∉ B.map (·.1) := fun h => hlx.1 y h hy
            rw [hinv y, scopeOf_append, scopeOf_cons, scopeOf_lookup hyB]
            simp only [List.lookup, beq_false_of_ne hyx]
          have hstep := scopeOf_const (B := B) hA hnA hρ hN hμ
          have ih1 := scopeOf_substConsts hval Ns (Γ ++ [(x, v)]) (A ++ B)
            (fun y => (hinv y).trans (hstep y)) hr
          exact fun y => (ih1 y).trans (by rw [List.append_assoc]; rfl)
        · cases h
      · cases h
    · cases h

/-- What `worldVal?` finds is what `d` means at every moment, where the
world is the module's. -/
theorem worldVal?_sound (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {θ : Kinds}
    {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
{w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) {n : _root_.Nat}
    {d : Expr} {v : Val} (h : worldVal? θ (opsOf defs S) Rs w n d = some v) (m : Moment U) :
    M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) d m = M.ofVal ι v := by
  unfold worldVal? at h
  split at h
  · next hc =>
    split at h
    · next a b ea eb =>
      split at h
      · next hab =>
        cases h
        have rep : ∀ (σ : St) (m : Moment U) (v : Val), StRep M ι σ m → (tie Oracle.exec w n).ev σ [] d = .ok v →
            Rep M ι v (M.sem (M.constScope ι Γ) defs d m) := fun σ m v hs ev =>
          fragment_rep hM hι mo hw hwd hwv hE hs (core?_sound hc) ev
        have hs0 : ∀ m : Moment U, m.primed = false → StRep M ι .empty m := fun m hm => by
          unfold St.empty StRep
          exact ⟨fun h => absurd (hm.symm.trans h) Bool.false_ne_true, fun _ _ h => (by simp at h),
            fun _ _ h => (by cases h)⟩
        cases hm : m.primed
        · exact (rep _ m _ (hs0 m hm) ea).2.2
        · have hs : StRep M ι (.mk [] none true) m := by
            unfold StRep
            exact ⟨fun _ => rfl, fun _ _ h => (by simp at h), fun h => (by cases h)⟩
          have ra := rep _ { m with primed := false } _ (hs0 _ rfl) ea
          have rb := rep _ m _ hs eb
          have := (eq_sound hM hι w n ra.1 rb.1 ra.2.1 rb.2.1 hab).1 rfl
          exact rb.2.2.trans this.symm
      · cases h
    · cases h
  · cases h

end Manyanlib.Ref.Spec.Model
