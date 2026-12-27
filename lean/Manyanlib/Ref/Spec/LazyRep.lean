import Manyanlib.Ref.Spec.FcnLazy
import Manyanlib.Ref.Spec.PartRep

/-!
# A value of ref's that keeps something unevaluated, in every model

`LRep M ι w K v u`: ref's value `v` means `u` in the model, `v` written out (`Rep`), a set kept
unevaluated (`SetRep`), or a function kept unevaluated whose value at each argument in its
domain is such a value again, a set or a function too (`LazyFcnRep` has only a value written
out there). It is a relation on ref's values, not a syntactic class: `Core`, `SetE`, `FcnE` and
`EnvRep` are not touched.

The closure lemmas say what ref's `f[x]`, `DOMAIN f`, `[f EXCEPT ![k].. = e]` and `=` keep of it:
`LRep.app`, `LRep.domain`, `LRep.update`, `LRep.eq_fcn`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {w : World}

/-- `v` is a value of ref's that means `u`, as far as depth `K` goes. -/
inductive LRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) : Val → U → Prop
  /-- `v` written out. -/
  | ground {v : Val} {u : U} : Rep M ι v u → LRep M ι w K v u
  /-- A set kept unevaluated (`Nat`, `Int`, `STRING`, `SUBSET`, a filter ...). -/
  | lazySet {L : Lazy} {u : U} : (Val.lazy L).isSet = true → SetRep M ι w K (.lazy L) u → LRep M ι w K (.lazy L) u
  /-- A function kept unevaluated: its domain, and at each argument in it, a value that is one again. -/
  | lazyFcn {F : U} (hF : M.holds (M.isAFcn F)) (L : Lazy) (x : _root_.String) (e : Expr) (ρ : Env) (σ : St)
      (hx : x ∉ reserved) (hk : x ∉ exceptNames) (hS : SetRep M ι w K (.lazy L) (M.DOMAIN F))
      (hA : ∀ k ≤ K, ∀ a A r, Rep M ι a A → (tie Oracle.exec w k).app (.lazy (.fcn (.lazy L) x e ρ σ)) a = .ok r →
        LRep M ι w K r (M.fapply F A)) : LRep M ι w K (.lazy (.fcn (.lazy L) x e ρ σ)) F

/-- A function kept unevaluated whose values `LazyFcnRep` has written out. -/
theorem LRep.of_lazyFcnRep {K : _root_.Nat} {v : Val} {F : U} (r : LazyFcnRep M ι w K v F) : LRep M ι w K v F := by
  obtain ⟨hF, L, x, e, ρ, σ, rfl, hx, hk, hS, hA⟩ := r
  exact .lazyFcn hF L x e ρ σ hx hk hS fun k hk' a A r' ra ea => .ground (hA k hk' a A r' ra ea)

theorem LRep.of_fcnValRep {K : _root_.Nat} {v : Val} {F : U} (r : FcnValRep M ι w K v F) : LRep M ι w K v F :=
  r.elim .ground .of_lazyFcnRep

omit M in
/-- ref's `f[a]` of a set is not an answer. -/
theorem app_set_false {k : _root_.Nat} {v a r : Val} (hv : v.isSet = true) :
    (tie Oracle.exec w k).app v a ≠ .ok r := by
  intro e
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    change (tie Oracle.exec w j).apply v a = .ok r at e
    cases v with
    | lazy l =>
      cases l <;> simp [Val.isSet] at hv <;>
        simp [Ctx.apply, undef, throw, throwThe, MonadExceptOf.throw] at e
    | set l => simp [Ctx.apply, undef, throw, throwThe, MonadExceptOf.throw] at e
    | _ => simp [Val.isSet] at hv

/-- `LRep` of a value in canonical form. -/
theorem LRep.canon (h : M.Axioms) {K : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K v u) :
    LRep M ι w K v.canon u := by
  cases r with
  | ground r => exact .ground (rep_canon h r)
  | @lazySet L _ hs r => unfold Val.canon; exact .lazySet hs r
  | lazyFcn hF L x e ρ σ hx hk hS hA =>
    have hc : (Val.lazy (Lazy.fcn (Val.lazy L) x e ρ σ)).canon = .lazy (Lazy.fcn (Val.lazy L) x e ρ σ) := by
      unfold Val.canon; rfl
    rw [hc]; exact .lazyFcn hF L x e ρ σ hx hk hS hA

/-- `f[a]`: the argument stands for an element, the value is `F`'s there. -/
theorem LRep.app (h : M.Axioms) (hι : M.Fresh ι) {K k : _root_.Nat} {v a r : Val} {F A : U}
    (rf : LRep M ι w K v F) (hk : k ≤ K) (ra : Rep M ι a A) (e : (tie Oracle.exec w k).app v a = .ok r) :
    LRep M ι w K r (M.fapply F A) := by
  cases rf with
  | ground rf => exact .ground (FcnValRep.app h hι (.inl rf) hk ra e)
  | lazySet hs _ => exact absurd e (app_set_false hs)
  | lazyFcn hF L x b ρ σ hx hk' hS hA => exact hA k hk a A r ra e

/-- A function kept unevaluated, applied where ref answers: the argument is in its domain. -/
theorem LRep.mem_domain (h : M.Axioms) (hι : M.Fresh ι) {K k : _root_.Nat} {a r : Val} {F A : U} {L : Lazy}
    {x : _root_.String} {b : Expr} {ρ : Env} {σ : St}
    (rf : LRep M ι w K (.lazy (.fcn (.lazy L) x b ρ σ)) F) (hk : k ≤ K) (ra : Rep M ι a A)
    (e : (tie Oracle.exec w k).app (.lazy (.fcn (.lazy L) x b ρ σ)) a = .ok r) :
    M.holds (M.mem A (M.DOMAIN F)) := by
  cases rf with
  | ground rf => cases rf.1
  | lazySet hs _ => simp [Val.isSet] at hs
  | lazyFcn hF L' x' b' ρ' σ' hx hk' hS hA =>
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨em, -⟩ := app_lazy_ok e
      have := (hS.memRep h hι j (by omega) a true ra.1 ra.2.1 em).1 rfl
      rwa [← ra.2.2] at this

/-- `DOMAIN f`. -/
theorem LRep.domain (h : M.Axioms) {K n : _root_.Nat} {v d : Val} {F : U} (rf : LRep M ι w K v F)
    (e : (tie Oracle.exec w n).strict1 "DOMAIN" v = .ok d) : SetRep M ι w K d (M.DOMAIN F) := by
  cases rf with
  | ground rf => exact strict1_domain_fcnValRep h (.inl rf) e
  | @lazySet L _ hs _ =>
    rw [strict1_domain] at e
    cases L <;> simp [Val.isSet] at hs <;> simp [Ctx.domain, undef, throw, throwThe, MonadExceptOf.throw] at e
  | lazyFcn hF L x b ρ σ hx hk hS hA =>
    rw [strict1_domain] at e; cases e; exact hS

/-- `[f EXCEPT ![k1]..[kn] = e]` of a function of ref's, kept unevaluated or not, the value at
each key a function or set kept unevaluated too, as `update_lazyFcn` has it where it is written out.
`hE0` and `hE` are what the induction gives of `e`, of `@` written out or not. -/
theorem LRep.update (h : M.Axioms) (hι : M.Fresh ι) (hw : w.defs = Δ) {K n N : _root_.Nat} (hn : n ≤ K)
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {σ : St} {e : Expr}
    {E : U → U}
    (hE0 : ∀ old u, Rep M ι old u → ∀ r, part ((tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e) = .ok r →
      Rep M ι r (E u))
    (hE : ∀ old u, LRep M ι w K old u → ∀ r, part ((tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e) = .ok r →
      LRep M ι w K r (E u)) :
    ∀ (ks : List Val) (f r : Val) (u : U), (∀ k ∈ ks, Ground k ∧ M.Wf ι k) → LRep M ι w K f u →
      (tie Oracle.exec w n).update σ ρ f ks e = .ok r → LRep M ι w K r (M.update u (ks.map (M.ofVal ι)) E)
  | [], f, r, u, _, rf, ev => by
    rw [Ctx.update] at ev
    rw [List.map_nil, Manyanlib.Ref.Spec.Model.update]; exact hE f u rf r ev
  | k :: ks, f, r, u, hk, rf, ev => by
    have rf0 := rf
    cases rf with
    | ground rg => exact .ground (update_rep h hι rfl hE0 (k :: ks) f r u hk rg ev)
    | @lazySet L _ hs _ =>
      cases L <;> simp [Val.isSet] at hs <;> simp [Ctx.update, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | lazyFcn hF L x b ρ0 σ0 hx hxk hS hA =>
      have hD := defs_core hw hr
      have gk := hk k (.head _)
      have rk : Rep M ι k (M.ofVal ι k) := ⟨gk.1, gk.2, rfl⟩
      simp only [Ctx.update] at ev
      have hinf : L.infinite = true := by
        cases hL : L.infinite
        · simp [hL, unknown, throw, throwThe, MonadExceptOf.throw] at ev
        · rfl
      simp only [hinf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
      obtain ⟨t, et, ev⟩ := bind_ok ev
      have hmem := hS.memRep h hι n hn k t gk.1 gk.2 et
      rw [List.map_cons, Manyanlib.Ref.Spec.Model.update]
      cases t
      · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ev
        subst ev
        rw [except_not_mem h hF (fun hm => by simpa using hmem.2 hm)]
        exact rf0
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
        obtain ⟨r1, e1, ev⟩ := bind_ok ev
        obtain ⟨v, e2, ev⟩ := bind_ok ev
        simp only [pure, Except.pure, Except.ok.injEq] at ev
        subst ev
        have hm := hmem.1 rfl
        have rapp := LRep.app h hι rf0 hn rk e1
        have hv := LRep.update h hι hw hn hr hE0 hE ks r1 v _ (fun q hq => hk q (.tail _ hq)) rapp e2
        refine .lazyFcn ?_ L x _ _ σ0 hx hxk ?_ ?_
        · exact h.fcnIsAFcn _ _
        · rw [except, DOMAIN_Fcn h]; exact hS
        · intro k' hk' a A r' ra ea
          cases k' with
          | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
          | succ j' =>
          obtain ⟨hm', ev'⟩ := app_lazy_ok ea
          have haD : M.holds (M.mem A (M.DOMAIN u)) := by
            have := (hS.memRep h hι j' (by omega) a true ra.1 ra.2.1 hm').1 rfl
            rwa [← ra.2.2] at this
          obtain ⟨j, hj, b', eb, hbt, hbf⟩ := exceptBody_ev hx hxk hD (rep_canon h ra).1 (rep_canon h rk).1 ev'
          have rb := eq_rep h hι (rep_canon h ra) (rep_canon h rk) eb
          rw [fapply_except h haD, rb.2.2, ofVal_bool]
          cases b'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [cond_neg not_holds_false]
            obtain ⟨r'', ea2, rfl⟩ := hbf rfl
            have hf : (Val.lazy (Lazy.fcn (Val.lazy L) x b ρ0 σ0)).canon = .lazy (Lazy.fcn (Val.lazy L) x b ρ0 σ0) := by
              unfold Val.canon; rfl
            rw [hf] at ea2
            exact LRep.canon h (LRep.app h hι rf0 (by omega) (rep_canon h ra) ea2)
          · simp only [↓reduceIte]
            rw [cond_pos rfl, hbt rfl]
            exact LRep.canon h hv

end Manyanlib.Ref.Spec.Model
