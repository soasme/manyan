import Manyanlib.Ref.Spec.FcnLazy
import Manyanlib.Ref.Spec.PartRep
import Manyanlib.Ref.Spec.Decide

/-!
# A value of ref's that keeps something unevaluated, in every model

`LRep M ι w K d v u`: ref's value `v` means `u` in the model, `v` written out (`Rep`), a set kept
unevaluated (`SetRep`), or a function kept unevaluated whose value at each argument in its
domain is such a value again, a set or a function too (`LazyFcnRep` has only a value written
out there). `d` counts how deep the unevaluated part goes: at `0` the value is written out (`LRep.rep`),
a set kept unevaluated or a function kept unevaluated is `d + 1`, its values at `d`. It is a relation on ref's values, not a syntactic class: `Core`, `SetE`, `FcnE` and
`EnvRep` are not touched.

The closure lemmas say what ref's `f[x]`, `DOMAIN f`, `[f EXCEPT ![k].. = e]` and `=` keep of it:
`LRep.app`, `LRep.domain`, `LRep.update`, `LRep.eq_fcn`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {w : World}

/-- `v` is a value of ref's that means `u`, as far as depth `K` goes. -/
inductive LRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) : _root_.Nat → Val → U → Prop
  /-- `v` written out, at every depth. -/
  | ground {d : _root_.Nat} {v : Val} {u : U} : Rep M ι v u → LRep M ι w K d v u
  /-- A set kept unevaluated (`Nat`, `Int`, `STRING`, `SUBSET`, a filter ...). -/
  | lazySet {d : _root_.Nat} {L : Lazy} {u : U} : (Val.lazy L).isSet = true → SetRep M ι w K (.lazy L) u →
      LRep M ι w K (d + 1) (.lazy L) u
  /-- A function kept unevaluated: its domain, and at each argument in it, a value that is one again, a level less. -/
  | lazyFcn {d : _root_.Nat} {F : U} (hF : M.holds (M.isAFcn F)) (L : Lazy) (x : _root_.String) (e : Expr) (ρ : Env) (σ : St)
      (hx : x ∉ reserved) (hk : x ∉ exceptNames) (hS : SetRep M ι w K (.lazy L) (M.DOMAIN F))
      (hA : ∀ k ≤ K, ∀ a A r, Rep M ι a A → (tie Oracle.exec w k).app (.lazy (.fcn (.lazy L) x e ρ σ)) a = .ok r →
        LRep M ι w K d r (M.fapply F A)) : LRep M ι w K (d + 1) (.lazy (.fcn (.lazy L) x e ρ σ)) F

/-- At depth `0` a value is written out. -/
theorem LRep.rep {K : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K 0 v u) : Rep M ι v u := by
  cases r with
  | ground r => exact r

/-- A function kept unevaluated whose values `LazyFcnRep` has written out. -/
theorem LRep.of_lazyFcnRep {K d : _root_.Nat} {v : Val} {F : U} (r : LazyFcnRep M ι w K v F) : LRep M ι w K (d + 1) v F := by
  obtain ⟨hF, L, x, e, ρ, σ, rfl, hx, hk, hS, hA⟩ := r
  exact .lazyFcn hF L x e ρ σ hx hk hS fun k hk' a A r' ra ea => .ground (hA k hk' a A r' ra ea)

theorem LRep.of_fcnValRep {K d : _root_.Nat} {v : Val} {F : U} (r : FcnValRep M ι w K v F) : LRep M ι w K (d + 1) v F :=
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
theorem LRep.canon (h : M.Axioms) {K d : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K d v u) :
    LRep M ι w K d v.canon u := by
  cases r with
  | ground r => exact .ground (rep_canon h r)
  | @lazySet _ L _ hs r => unfold Val.canon; exact .lazySet hs r
  | lazyFcn hF L x e ρ σ hx hk hS hA =>
    have hc : (Val.lazy (Lazy.fcn (Val.lazy L) x e ρ σ)).canon = .lazy (Lazy.fcn (Val.lazy L) x e ρ σ) := by
      unfold Val.canon; rfl
    rw [hc]; exact .lazyFcn hF L x e ρ σ hx hk hS hA

/-- `f[a]` of a function ref has written out, whose value at each key is an `LRep` of depth `d`. -/
theorem app_keyed_lrep (h : M.Axioms) (hι : M.Fresh ι) {k K d : _root_.Nat} {g : List (Val × Val)} {F A : U} {va r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : ∀ p ∈ g, LRep M ι w K d p.2 (M.fapply F (M.ofVal ι p.1))) (ra : Rep M ι va A)
    (e : (tie Oracle.exec w k).app (Val.fcn g).canon va = .ok r) : LRep M ι w K d r (M.fapply F A) := by
  have hg : ∃ g', (Val.fcn g).canon = .fcn g' ∧ (∀ p ∈ g', Ground p.1 ∧ M.Wf ι p.1) ∧
      ∀ p ∈ g', LRep M ι w K d p.2 (M.fapply F (M.ofVal ι p.1)) := by
    refine ⟨_, by unfold Val.canon; rfl, fun p hp => ?_, fun p hp => ?_⟩ <;>
    · obtain ⟨⟨q, hq⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hp)
      have rk := rep_canon h (u := M.ofVal ι q.1) ⟨(hk q hq).1, (hk q hq).2, rfl⟩
      first | exact ⟨rk.1, rk.2.1⟩ | (simp only [← rk.2.2]; exact (hv q hq).canon h)
  obtain ⟨g', hg', hk', hv'⟩ := hg
  rw [hg'] at e
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    change (tie Oracle.exec w j).apply (.fcn g') va = .ok r at e
    unfold Ctx.apply at e
    obtain ⟨p, hp, ea, rfl⟩ := lookupIn_rep h hι (n := j) rfl ra.1 ra.2.1 g' hk' e
    rw [ra.2.2, ea]; exact hv' p hp

/-- `f[a]`: the argument stands for an element, the value is `F`'s there. -/
theorem LRep.app (h : M.Axioms) (hι : M.Fresh ι) {K k d : _root_.Nat} {v a r : Val} {F A : U}
    (rf : LRep M ι w K (d + 1) v F) (hk : k ≤ K) (ra : Rep M ι a A) (e : (tie Oracle.exec w k).app v a = .ok r) :
    LRep M ι w K d r (M.fapply F A) := by
  cases rf with
  | ground rf => exact .ground (FcnValRep.app h hι (.inl rf) hk ra e)
  | lazySet hs _ => exact absurd e (app_set_false hs)
  | lazyFcn hF L x b ρ σ hx hk' hS hA => exact hA k hk a A r ra e

/-- A function kept unevaluated, applied where ref answers: the argument is in its domain. -/
theorem LRep.mem_domain (h : M.Axioms) (hι : M.Fresh ι) {K k d : _root_.Nat} {a r : Val} {F A : U} {L : Lazy}
    {x : _root_.String} {b : Expr} {ρ : Env} {σ : St}
    (rf : LRep M ι w K d (.lazy (.fcn (.lazy L) x b ρ σ)) F) (hk : k ≤ K) (ra : Rep M ι a A)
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
theorem LRep.domain (h : M.Axioms) {K n dp : _root_.Nat} {v d : Val} {F : U} (rf : LRep M ι w K dp v F)
    (e : (tie Oracle.exec w n).strict1 "DOMAIN" v = .ok d) : SetRep M ι w K d (M.DOMAIN F) := by
  cases rf with
  | ground rf => exact strict1_domain_fcnValRep h (.inl rf) e
  | @lazySet _ L _ hs _ =>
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
    (hE : ∀ d old u, LRep M ι w K d old u → ∀ r, part ((tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e) = .ok r →
      LRep M ι w K d r (E u)) :
    ∀ (d : _root_.Nat) (ks : List Val) (f r : Val) (u : U), (∀ k ∈ ks, Ground k ∧ M.Wf ι k) → LRep M ι w K d f u →
      (tie Oracle.exec w n).update σ ρ f ks e = .ok r → LRep M ι w K d r (M.update u (ks.map (M.ofVal ι)) E)
  | d, [], f, r, u, _, rf, ev => by
    rw [Ctx.update] at ev
    rw [List.map_nil, Manyanlib.Ref.Spec.Model.update]; exact hE d f u rf r ev
  | d, k :: ks, f, r, u, hk, rf, ev => by
    have rf0 := rf
    cases rf with
    | ground rg => exact .ground (update_rep h hι rfl hE0 (k :: ks) f r u hk rg ev)
    | @lazySet _ L _ hs _ =>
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
        have hv := LRep.update h hι hw hn hr hE0 hE _ ks r1 v _ (fun q hq => hk q (.tail _ hq)) rapp e2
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

/-- A function kept unevaluated over an infinite set is not a value written out. -/
theorem LRep.ne_ground (h : M.Axioms) {K d : _root_.Nat} {F G : U} {L : Lazy} {x : _root_.String} {b : Expr} {ρ : Env}
    {σ : St} (rf : LRep M ι w K d (.lazy (.fcn (.lazy L) x b ρ σ)) F) (hL : L.infinite = true) {g : List (Val × Val)}
    (rg : Rep M ι (.fcn g) G) : ¬ M.holds (M.eq F G) := by
  intro hq
  cases rf with
  | ground rf => cases rf.1
  | lazySet hs _ => simp [Val.isSet] at hs
  | lazyFcn hF L' x' e' ρ' σ' hx hk hS hA =>
    have hi := SetRep.infinite hS hL
    rw [holds_eq.1 hq, rg.2.2, ofVal_fcn, DOMAIN_Fcn h] at hi
    exact not_infinite_enum h _ hi

/-- A function kept unevaluated against one written out, `=` where ref answers: the premise is that the
unevaluated one's domain is infinite (`Nat`, `Int`, ... : `L.infinite`) and the other's, `g`, is enumerated, so
finite; ref's answer is `FALSE` and, in every model, the two are not equal. -/
theorem LRep.eq_lazy_ground (h : M.Axioms) {K j d : _root_.Nat} {F G : U} {L : Lazy} {x : _root_.String} {b : Expr}
    {ρ : Env} {σ : St} {c : Val} {r : Bool}
    (rf : LRep M ι w K d (.lazy (.fcn (.lazy L) x b ρ σ)) F) (rg : Rep M ι c G)
    (e : (tie Oracle.exec w j).equal (.lazy (.fcn (.lazy L) x b ρ σ)) c = .ok r ∨
      (tie Oracle.exec w j).equal c (.lazy (.fcn (.lazy L) x b ρ σ)) = .ok r) :
    L.infinite = true ∧ r = false ∧ (∃ g, c = .fcn g) ∧ ¬ M.holds (M.eq F G) := by
  have hS : SetRep M ι w K (.lazy L) (M.DOMAIN F) := by
    cases rf with
    | ground rf => cases rf.1
    | lazySet hs _ => simp [Val.isSet] at hs
    | lazyFcn hF L' x' e' ρ' σ' hx hk hS hA => exact hS
  obtain ⟨hr, g, rfl, hL⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
    (.inl (groundKeys rg.1)) e
  exact ⟨hL, hr, ⟨g, rfl⟩, LRep.ne_ground h rf hL rg⟩

/-- `=` of two functions of ref's, each kept unevaluated or not: it answers only where one is written
out (and the other is not, over an infinite set: the premise `LRep.eq_lazy_ground` states of the case
of one kept unevaluated against one written out, `L.infinite` against a finite domain), and nothing of
two kept unevaluated. -/
theorem LRep.eq_fcn (h : M.Axioms) (hι : M.Fresh ι) {K k da db : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : LRep M ι w K da a F) (rb : LRep M ι w K db b G) (fa : a.isFcn = true) (fb : b.isFcn = true)
    (e : (tie Oracle.exec w k).eq a b = .ok r) : Rep M ι (.bool r) (M.eq F G) := by
  cases ra with
  | ground ra =>
    cases rb with
    | ground rb => exact eq_rep h hι ra rb e
    | @lazySet _ L' _ hs _ => cases L' <;> simp_all [Val.isFcn, Val.isSet]
    | lazyFcn hF L x b' ρ σ hx hk hS hA =>
      cases k with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
      | succ j =>
        obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h (.lazyFcn hF L x b' ρ σ hx hk hS hA) ra (.inr e)
        subst hr
        refine rep_of_holds isBool_eq ?_
        simp only [Bool.false_eq_true, iff_false]
        exact fun hq => hne (holds_eq.2 (holds_eq.1 hq).symm)
  | @lazySet _ L' _ hs _ => cases L' <;> simp_all [Val.isFcn, Val.isSet]
  | lazyFcn hF L x b' ρ σ hx hk hS hA =>
    cases rb with
    | ground rb =>
      cases k with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
      | succ j =>
        obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h (.lazyFcn hF L x b' ρ σ hx hk hS hA) rb (.inl e)
        subst hr
        refine rep_of_holds isBool_eq ?_
        simp only [Bool.false_eq_true, iff_false]
        exact hne
    | @lazySet _ L'' _ hs' _ => cases L'' <;> simp_all [Val.isFcn, Val.isSet]
    | lazyFcn hF' L' x' b'' ρ' σ' hx' hk' hS' hA' =>
      cases k with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
      | succ j =>
        obtain ⟨-, g, hg, -⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
          (.inr ⟨L', hS'.elim (fun g => nomatch g.1) (·.2.1), x', b'', ρ', σ', rfl⟩) (.inl e)
        cases hg

/-- `[x \in S |-> body]` ref keeps unevaluated over a set it does not enumerate, whatever its body
is: where `ihB` says the body's value at each argument is an `LRep` (as `fcn_lazyRep` has it of a
`Core` body, `Rep`). -/
theorem fcn_lrep (h : M.Axioms) (hι : M.Fresh ι) {K N d : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x : _root_.String} {s body : Expr}
    (hx : x ∉ reserved) (hxk : x ∉ exceptNames) (hxR : x ∉ R) (hself : ¬ Mentions "$self" body) {L : Lazy}
    (rS : SetRep M ι w K (.lazy L) (M.den ρ' s m))
    (ihB : ∀ j < K, ∀ (ρ₁ : Env) (ρ₁' : Scope U), EnvRep M ι θ Δ w N O R ρ₁ ρ₁' → ∀ r,
      (tie Oracle.exec w j).ev σ ρ₁ body = .ok r → LRep M ι w K d r (M.den ρ₁' body m)) :
    LRep M ι w K (d + 1) (.lazy (.fcn (.lazy L) x body ρ σ)) (M.den ρ' (.bind .fcn x s body) m) := by
  refine .lazyFcn ?_ L x body ρ σ hx hxk ?_ ?_
  · rw [den]; exact h.fcnIsAFcn _ _
  · rw [den, holds_eq.1 (h.DOMAIN _ _)]; exact rS
  · intro k hk a A r ra e
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨em, eb⟩ := app_lazy_ok e
      have hm := ((rS.memRep h hι) j (by omega) a true ra.1 ra.2.1 em).1 rfl
      rw [← ra.2.2] at hm
      have rb := ihB j (by omega) _ _ (.val hx hxR ra (.self (F := M.default) hr)) r eb
      have hd : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => M.default) :: ρ') body m =
          M.den ((x, .exp fun _ => A) :: ρ') body m := by
        rw [den_agree body fun y hy => ?_]
        by_cases hyx : y = x
        · subst hyx; simp [List.lookup]
        · have hys : y ≠ "$self" := by rintro rfl; exact hself hy
          have h1 : (y == x) = false := by simpa using hyx
          have h2 : (y == "$self") = false := by simpa using hys
          simp only [List.lookup, h1, h2]
      rw [hd] at rb
      rw [den, holds_eq.1 (h.fapply _ _ _ hm)]
      exact rb


/-! ## What ref's walk reads: the functions kept unevaluated of a module, and what it does of them -/

section Walk
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- `Nat` and `Int`, ref reads as sets kept unevaluated, infinite, for every depth they are asked `\in` at. -/
theorem ev_builtin (h : M.Axioms) (hι : M.Fresh ι) {θ : Kinds} {N j : _root_.Nat} {O R : List _root_.String} {σ : St}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {s : _root_.String} (hs : s = "Nat" ∨ s = "Int") {S : Val}
    (ev : (tie Oracle.exec w j).ev σ ρ (.name s) = .ok S) {m : Moment U} :
    ∃ L, S = .lazy L ∧ L.infinite = true ∧ ∀ K, SetRep M ι w K (.lazy L) (M.den ρ' (.name s) m) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ i => exact ⟨i, rfl⟩
  change Val.canon <$> (tie Oracle.exec w i).eval σ ρ (.name s) = .ok S at ev
  rcases e1 : (tie Oracle.exec w i).eval σ ρ (.name s) with _ | S₀
  · rw [e1] at ev; cases ev
  rw [e1] at ev; cases ev
  rcases hs with rfl | rfl
  · obtain ⟨l1, l2⟩ := hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w i).lookup ρ "Nat" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Nat" = false by simpa using hv "Nat" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at e1
    cases e1
    refine ⟨.nat, by unfold Val.canon; rfl, rfl, fun K => ?_⟩
    rw [den, l2]; exact setRep_lazy rfl (memRep_nat h hι) fun _ => infinite_Nat h
  · obtain ⟨l1, l2⟩ := hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w i).lookup ρ "Int" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Int" = false by simpa using hv "Int" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at e1
    cases e1
    refine ⟨.int, by unfold Val.canon; rfl, rfl, fun K => ?_⟩
    rw [den, l2]; exact setRep_lazy rfl (memRep_int h hι) fun _ => infinite_Int h

/-- `[x \in Nat |-> body]` (or `Int`), ref keeps unevaluated whatever its body is, where `ihB` says the body's
value in each scope it is read in is an `LRep` a level less. -/
theorem lit_lrep (h : M.Axioms) (hι : M.Fresh ι) {θ : Kinds} {n K N d : _root_.Nat} {O R : List _root_.String} {σ : St}
    {m : Moment U} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x s : _root_.String} {body : Expr} {v : Val}
    (hs : s = "Nat" ∨ s = "Int") (hx : x ∉ reserved) (hxk : x ∉ exceptNames) (hxR : x ∉ R) (hself : ¬ Mentions "$self" body)
    (ihB : ∀ j < K, ∀ (ρ₁ : Env) (ρ₁' : Scope U), EnvRep M ι θ Δ w N O R ρ₁ ρ₁' → ∀ r,
      (tie Oracle.exec w j).ev σ ρ₁ body = .ok r → LRep M ι w K d r (M.den ρ₁' body m))
    (ev : (tie Oracle.exec w n).ev σ ρ (.bind .fcn x (.name s) body) = .ok v) :
    LRep M ι w K (d + 1) v (M.den ρ' (.bind .fcn x (.name s) body) m) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ j => exact ⟨j, rfl⟩
  change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x (.name s) body) = .ok v at ev
  rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x (.name s) body) with _ | v₀
  · rw [e5] at ev; cases ev
  rw [e5] at ev; cases ev
  simp only [Ctx.eval] at e5
  obtain ⟨S, eS, e5⟩ := bind_ok e5
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  obtain ⟨L, rfl, -, rS⟩ := ev_builtin hw hv hE h hι hr hs es (m := m)
  rw [(rS K).force] at ef; cases ef
  cases binder_fcn_lazy e5
  refine LRep.canon h (fcn_lrep h hι (K := K) (N := N) (d := d) hr hx hxk hxR hself (rS _) ?_)
  exact fun i hi ρ₁ ρ₁' hr₁ r er => ihB i hi ρ₁ ρ₁' hr₁ r er

end Walk

/-- Whether `e` is of the fragment, or a function `[x \in Nat |-> e']` (or over `Int`) of one a level less:
the body of a function ref keeps unevaluated, at depth `d`. -/
def lazyB? (θ : Kinds) (O R : List _root_.String) : _root_.Nat → Expr → Bool
  | 0, e => core? θ O R e
  | d + 1, e => core? θ O R e ||
    match e with
    | .bind .fcn x (.name s) b => (s == "Nat" || s == "Int") && !decide (x ∈ reserved) && !decide (x ∈ exceptNames) &&
        !decide (x ∈ R) && !mentions? "$self" b && lazyB? θ O R d b
    | _ => false

section Walk
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- Where ref evaluates an expression `lazyB?` accepts, its value is one of depth `d` (`LRep`), in every model. -/
theorem lazyB_rep (h : M.Axioms) (hι : M.Fresh ι) :
    ∀ (d n K N : _root_.Nat) {O R : List _root_.String} {σ : St} {m : Moment U}, StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U},
      EnvRep M ι θ Δ w N O R ρ ρ' → ∀ {e : Expr} {v : Val}, n ≤ K → K ≤ N → lazyB? θ O R d e = true →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → LRep M ι w K d v (M.den ρ' e m)
  | 0, n, K, N, O, R, σ, m, hs, ρ, ρ', hr, e, v, hK, hN, hb, ev =>
    .ground (ev_sound h hι hw hv hE hs hr (by omega) (core?_sound hb) ev)
  | d + 1, n, K, N, O, R, σ, m, hs, ρ, ρ', hr, e, v, hK, hN, hb, ev => by
    simp only [lazyB?, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact .ground (ev_sound h hι hw hv hE hs hr (by omega) (core?_sound hb) ev)
    · cases e with
      | bind b x s body =>
        cases b <;> try simp at hb
        cases s <;> try simp at hb
        rename_i s
        obtain ⟨⟨⟨⟨⟨hs', hx⟩, hxk⟩, hxR⟩, hself⟩, hbody⟩ := hb
        refine lit_lrep hw hv hE h hι hr hs' hx hxk hxR (fun e => ?_) ?_ ev
        · exact absurd (mentions?_complete e) (by simp [hself])
        · intro j hj ρ₁ ρ₁' hr₁ r er
          exact lazyB_rep h hι d j K N hs hr₁ (by omega) hN hbody er
      | _ => simp at hb

end Walk

omit M in
/-- Where ref evaluates an expression, it evaluates it one fuel less, and takes the canonical form of what it gives. -/
theorem ev_eval {w : World} {n : _root_.Nat} {σ : St} {ρ : Env} {e : Expr} {v : Val}
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    ∃ j v₀, n = j + 1 ∧ (tie Oracle.exec w j).eval σ ρ e = .ok v₀ ∧ v = v₀.canon := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ j =>
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ e = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ e with _ | v₀
    · rw [e5] at ev; cases ev
    · have e5' := e5; rw [e5] at ev; cases ev; exact ⟨j, v₀, rfl, e5', rfl⟩

/-! ## A recursive function over `Nat` -/

section NatRec
variable {Δ' : Scope U} (h : M.Axioms)
include h
section
variable (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hι hw hv hE
section recfcn
variable {n N : _root_.Nat}
  (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
    EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
  {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
  (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) {x f : _root_.String} {b : Expr}
  (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved) (hfc : θ.fcns f = false) (hfl : θ.flat = false)
  (cb : Core θ (f :: O) (f :: R) b)
include ihLow hs hr hN hx hxR hf hfc hfl cb

omit hι hw hv hE in
/-- Where ref applies a recursive function it keeps unevaluated, it gives
the body's value of the argument, the function `F` there: for any `F`
that has, of what ref answers, its values. By induction on depth, as ref
applies the function within its body only deeper. -/
theorem recfcn_app' {S : Val} (F : U)
    (hF : ∀ k a A r, Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn S x (.letIn f [] (.name "$self") b) ρ σ)) a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m) →
      Rep M ι r (M.fapply F A)) :
    ∀ k ≤ n, ∀ a A r, Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn S x (.letIn f [] (.name "$self") b) ρ σ)) a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") b) m) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k IH =>
  intro hk a A r ra ev
  match k, IH, hk, ev with
  | 0, _, _, ev => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | j + 1, IH, hk, ev =>
    obtain ⟨-, ev⟩ := app_lazy_ok ev
    match j, IH, hk, ev with
    | 0, _, _, ev => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | i + 1, IH, hk, ev =>
      change Val.canon <$> (tie Oracle.exec w i).eval σ _ (.letIn f [] (.name "$self") b) = .ok r at ev
      rcases e1 : (tie Oracle.exec w i).eval σ ((x, .val a) :: ("$self", .val (.lazy (.fcn S x
          (.letIn f [] (.name "$self") b) ρ σ))) :: ρ) (.letIn f [] (.name "$self") b) with _ | r₀
      · rw [e1] at ev; cases ev
      rw [e1] at ev; cases ev
      simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at e1
      apply rep_canon h
      have hsx : ("$self" == x) = false := by simp; rintro rfl; exact hx (by simp [reserved])
      rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
      have hd : M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρ') (.name "$self") = fun _ => F := by
        simp [den, List.lookup, hsx]
      rw [hd]
      refine ihLow i (by omega) i (Nat.le_refl _) σ m hs _ _ b r₀ ?_ cb e1
      refine .fcn hf hfc hfl (by simp [List.lookup, hsx]) (by unfold Val.canon; rfl)
        (fun k' hk' a' A' r' _ ra' ev' => hF k' a' A' r' ra' ev' (IH k' (by omega) (by omega) a' A' r' ra' ev')) ?_
      exact .val hx hxR ra (.self (hr.mono (by omega)))

omit hw hv hE in
/-- `natRec_rep`, of a function ref keeps unevaluated at any level. -/
theorem natRec_rep' {γ : NatGuard} {a' b' : Expr} (hb : b = natIf x γ a' b') (hxf : x ≠ f) (pa : PredOnly f x 0 a')
    (pb : PredOnly f x γ.bound b') :
    (∃ G, M.den ρ' (natRec f x γ a' b') m = M.Fcn M.Nat G) ∧
    ∀ {k : _root_.Nat}, k ≤ n → ∀ {va r : Val} {A : U}, Rep M ι va A →
      (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") b) ρ σ)) va = .ok r →
      Rep M ι r (M.fapply (M.den ρ' (natRec f x γ a' b') m) A) := by
  subst hb
  have hsx : ("$self" == x) = false := by simp; rintro rfl; exact hx (by simp [reserved])
  have hfI : "IF" ∉ f :: O := by
    intro hI
    rcases List.mem_cons.1 hI with e | hI
    · exact hf (e ▸ reserved_of_core (by decide))
    · exact hr.ops _ hI (reserved_of_core (by decide))
  obtain ⟨ca', cb'⟩ := cb.natIf hfI
  let sc : U → U → Scope U := fun F u =>
    (f, .exp fun _ => F) :: (x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ'
  let G : U → U → U := fun F u =>
    M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ') (.letIn f [] (.name "$self") (natIf x γ a' b')) m
  have hG : ∀ F u, G F u = M.den (sc F u) (natIf x γ a' b') m := fun F u => by
    simp only [G, sc]; rw [den]; simp [den, List.lookup, hsx]
  have hxf' : (x == f) = false := by simp [hxf]
  have lo : ∀ F u o, o ∈ coreOps → (sc F u).lookup o = none := fun F u o ho => by
    have h1 : (o == f) = false := by simp; rintro rfl; exact hf (reserved_of_core ho)
    have h2 : (o == x) = false := by simp; rintro rfl; exact hx (reserved_of_core ho)
    have h3 : (o == "$self") = false := by simpa using core_ne_self ho
    simp only [sc, List.lookup, h1, h2, h3]; exact (hr.lookup_core ho).2
  -- the guard at `u`, and what it says of `u = numeral n`
  let gd : U → U := fun u => match γ with
    | .zero => M.eq u (M.ofInt 0)
    | .lt c => M.less u (M.ofInt (c : _root_.Int))
  have hIF : ∀ F u, M.den (sc F u) (natIf x γ a' b') m =
      M.cond (gd u) (M.den (sc F u) a' m) (M.den (sc F u) b' m) := fun F u => by
    have hx' : M.den (sc F u) (.name x) m = u := by simp [sc, den, List.lookup, hxf']
    unfold natIf
    rw [den_coreOp (by decide) (lo F u "IF" (by decide))]
    simp only [List.map_cons, List.map_nil]
    cases γ with
    | zero =>
      simp only [NatGuard.expr]
      rw [den_coreOp (by decide) (lo F u "=" (by decide))]
      simp only [List.map_cons, List.map_nil]
      rw [hx']; rfl
    | lt c =>
      simp only [NatGuard.expr]
      rw [den_coreOp (by decide) (lo F u "<" (by decide))]
      simp only [List.map_cons, List.map_nil]
      rw [hx']; rfl
  have hgd : ∀ n : _root_.Nat, M.holds (gd (M.numeral n)) ↔ n < γ.bound := fun n => by
    cases γ with
    | zero =>
      show M.holds (M.eq (M.numeral n) (M.ofInt 0)) ↔ n < 1
      rw [holds_eq]
      constructor
      · intro e; have := numeral_inj h (m := 0) e; omega
      · intro e; have : n = 0 := by omega
        subst this; rfl
    | lt c =>
      show M.holds (M.less (M.numeral n) (M.ofInt (c : _root_.Int))) ↔ n < c
      rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, holds_less_ofInt h]; omega
  have agree : ∀ (kk : _root_.Nat) (F₀ F₁ u : U), (1 ≤ kk → ∃ n : _root_.Nat, u = M.numeral n ∧ kk ≤ n ∧
      ∀ j, 1 ≤ j → j ≤ kk → M.fapply F₀ (M.numeral (n - j)) = M.fapply F₁ (M.numeral (n - j))) →
      PredAgree M kk f x (sc F₀ u) (sc F₁ u) := by
    intro kk F₀ F₁ u hk'
    refine ⟨hf, hx, fun y h1 h2 => ?_, lo _ _ _ (by decide), lo _ _ _ (by decide),
      F₀, F₁, by simp [sc, List.lookup], by simp [sc, List.lookup], fun e => ?_⟩
    · have e1 : (y == f) = false := by simp [h1]
      have e2 : (y == "$self") = false := by simp [h2]
      simp only [sc, List.lookup, e1, e2]
    · obtain ⟨n, rfl, hkn, hj⟩ := hk' e
      refine ⟨hxf, M.numeral n, by simp [sc, List.lookup, hxf'], fun j hj1 hjk => ?_⟩
      rw [show M.numeral n = M.ofInt (n : _root_.Int) from rfl, subint_ofInt h,
        show (n : _root_.Int) - j = ((n - j : _root_.Nat) : _root_.Int) by omega]
      exact hj j hj1 hjk
  have hGk : ∀ F₀ F₁ (n : _root_.Nat), (∀ j, 1 ≤ j → j ≤ γ.bound → j ≤ n →
      M.fapply F₀ (M.numeral (n - j)) = M.fapply F₁ (M.numeral (n - j))) →
      G F₀ (M.numeral n) = G F₁ (M.numeral n) := fun F₀ F₁ n hj => by
    rw [hG, hG, hIF, hIF]
    by_cases hn : n < γ.bound
    · rw [cond_pos ((hgd n).2 hn), cond_pos ((hgd n).2 hn)]
      exact congrFun (den_pred ca' pa (agree 0 F₀ F₁ _ fun e => absurd e (by omega))) m
    · have hne : ¬ M.holds (gd (M.numeral n)) := fun e => hn ((hgd n).1 e)
      rw [cond_neg hne, cond_neg hne]
      exact congrFun (den_pred cb' pb (agree γ.bound F₀ F₁ _ fun _ =>
        ⟨n, rfl, by omega, fun j hj1 hjk => hj j hj1 hjk (by omega)⟩)) m
  have fix : M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) =
      M.Fcn M.Nat (G (M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)))) := natRecK_fix h γ.bound G hGk
  have hNat : M.den ρ' (.name "Nat") m = M.Nat := by
    rw [den, (hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)).2]; rfl
  have hD : M.den ρ' (natRec f x γ a' b') m = M.Choice fun F => M.eq F (M.Fcn M.Nat (G F)) := by
    unfold natRec; rw [den]; simp only [hNat]; rfl
  refine ⟨⟨G (M.Choice fun F => M.eq F (M.Fcn M.Nat (G F))), by rw [hD]; exact fix⟩, ?_⟩
  intro k hk va r A ra ev
  rw [hD]
  generalize M.Choice (fun F => M.eq F (M.Fcn M.Nat (G F))) = F at fix
  have hF : ∀ k a A r, Rep M ι a A →
      (tie Oracle.exec w k).app (.lazy (.fcn (.lazy .nat) x (.letIn f [] (.name "$self") (natIf x γ a' b')) ρ σ)) a = .ok r →
      Rep M ι r (G F A) → Rep M ι r (M.fapply F A) := fun k a A r ra ek rb => by
    match k, ek with
    | 0, ek => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ek
    | j + 1, ek =>
      obtain ⟨em, -⟩ := app_lazy_ok ek
      have hA : M.holds (M.mem A M.Nat) := by rw [ra.2.2]; exact (memRep_nat h hι (K := j) j (Nat.le_refl _) a true ra.1 ra.2.1 em).1 rfl
      rw [fix, Fcn_apply h hA]; exact rb
  exact hF k va A r ra ev (recfcn_app' h ihLow hs hr hN hx hxR hf hfc hfl cb F hF k hk va A r ra ev)
end recfcn
end


/-- A recursive function over `Nat`, named, is a function kept unevaluated whose values are written out. -/
theorem natRec_lrep (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars)
    (hE : EnabledOk M ι θ Δ w)
    {N K n d : _root_.Nat} {O R : List _root_.String} {Δ' : Scope U} (hr : EnvRep M ι θ Δ w N O R [] Δ')
    {f y : _root_.String} {γ : NatGuard} {a b : Expr} (nr : NatRecOk θ O R f y γ a b) (hyk : y ∉ exceptNames)
    (hl : Δ.lookup f = some (.expr (natRec f y γ a b) [])) (hl' : Δ'.lookup f = some (.exp (M.den Δ' (natRec f y γ a b))))
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) (hnK : n ≤ K) (hKN : K ≤ N) {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] (.name f) = .ok v) :
    LRep M ι w K (d + 1) v (M.den Δ' (.name f) m) := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  simp only [Ctx.eval] at e5
  rw [lookup_eq, hw] at e5
  simp only [List.lookup, Option.orElse_eq_orElse, Option.orElse, hl] at e5
  obtain ⟨i, v₁, rfl, e6, rfl⟩ := ev_eval e5
  rw [natRec_eval hw hv hr e6]
  have hc : (Val.lazy (Lazy.fcn (Val.lazy Lazy.nat) y (.letIn f [] (.name "$self") (natIf y γ a b)) [] σ)).canon =
      .lazy (Lazy.fcn (Val.lazy Lazy.nat) y (.letIn f [] (.name "$self") (natIf y γ a b)) [] σ) := by
    unfold Val.canon; rfl
  rw [hc, hc]
  obtain ⟨⟨G, hG⟩, hrep⟩ := natRec_rep' h hι (n := K) (N := N)
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι (w := w) hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    hs hr hKN nr.hx nr.hxR nr.hf nr.hfc nr.flat nr.core (a' := a) (b' := b) rfl nr.hxf nr.pa nr.pb
  rw [den, hl']
  refine .lazyFcn (d := d) ?_ .nat y _ [] σ nr.hx hyk ?_ ?_
  · show M.holds (M.isAFcn (M.den Δ' (natRec f y γ a b) m)); rw [hG]; exact h.fcnIsAFcn _ _
  · show SetRep M ι w K (.lazy .nat) (M.DOMAIN (M.den Δ' (natRec f y γ a b) m))
    rw [hG, DOMAIN_Fcn h]
    exact setRep_lazy rfl (memRep_nat h hι) fun _ => infinite_Nat h
  · intro k hk a A r ra ea
    exact .ground (hrep hk ra ea)

end NatRec

/-! ## The module's definitions the walk reads: `DefsLRep` -/

/-- Each definition of `Ls` (name, depth) of the module `defs` with constants `Γ`, ref evaluates to a value that is
an `LRep` of its meaning in the module's scope (`sem`), at the depth given, at every state: a value written out,
or a function kept unevaluated whose values are (`LRep.of_fcnValRep`), as `Id == [i \in Nat |-> i]` is. -/
def DefsLRep (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (w : World) (Ls : List (_root_.String × _root_.Nat)) : Prop :=
  ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
    LRep M ι w K p.2 v (M.sem (M.constScope ι Γ) defs (.name p.1) m)

/-- Whether `d` is a recursive function `f[y \in Nat] == IF y = 0 THEN a ELSE b` (`natRecOk?`) that `ModOk` reads only
where it is applied (`f` in `O` and `R`), its argument none of `EXCEPT`'s binds. -/
def natRecL? (θ : Kinds) (O R : List _root_.String) (f : _root_.String) (d : Expr) : Bool :=
  natRecOk? θ O R f d && decide (f ∈ O) && decide (f ∈ R) && match d with
    | .bind .recfcn y _ _ => !decide (y ∈ exceptNames)
    | _ => false

theorem natRecL?_sound {θ : Kinds} {O R : List _root_.String} {f : _root_.String} {d : Expr} (h : natRecL? θ O R f d = true) :
    f ∈ O ∧ f ∈ R ∧ ∃ y γ a b, d = natRec f y γ a b ∧ NatRecOk θ O R f y γ a b ∧ y ∉ exceptNames := by
  unfold natRecL? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hO⟩, hR⟩, hy⟩ := h
  obtain ⟨y, γ, a, b, rfl, nr⟩ := natRecOk?_sound hn
  simp only [natRec, Bool.not_eq_true', decide_eq_false_iff_not] at hy
  exact ⟨hO, hR, y, γ, a, b, rfl, nr, hy⟩

/-- Whether each definition of `Ls` is one of `core?` (written out, whatever the depth), or, at a depth of at least `1`,
of `fcnE?` (a function written out or kept unevaluated, its values written out) or a recursive function over `Nat`
(`natRecL?`, a definition of `defs`). -/
def defsL? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) : Bool :=
  Ls.all fun p => core? θ O R (.name p.1) || (decide (p.2 ≠ 0) &&
    (fcnE? θ O R (.name p.1) || defs.any fun q => q.1 == p.1 && q.2.1.isEmpty && natRecL? θ O R q.1 q.2.2))

/-- What ref gives a function of the fragment in the module, at a moment its state stands for, every model gives
it, written out or kept unevaluated. -/
theorem fragment_fcn_rep {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hE : EnabledOk M ι θ w.defs w) {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {e : Expr} (cf : FcnE θ (opsOf defs S) Rs e) {n K : _root_.Nat} (hnK : n ≤ K) {v : Val}
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) : FcnValRep M ι w K v (M.sem (M.constScope ι Γ) defs e m) := by
  subst hwv
  exact fcnE_rep h hι (w := w) rfl mo.hv n (N := K)
    (fun σ m hs ρ ρ' e v hr ce ev => ev_sound h hι (w := w) rfl mo.hv hE hs hr hnK ce ev)
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι (w := w) rfl mo.hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    (fun j hj K' hK hKN sb {_ _} σ m hs ρ ρ' e v hr cs ev =>
      (ev_both h hι (w := w) rfl mo.hv hE j).2 K K' _ _ σ m hs ρ ρ' e v hr hK hKN sb cs ev)
    hnK hnK (Nat.le_refl _)
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι (w := w) rfl mo.hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    hs (EnvRep.nil ((mo.defsRep hw).congr fun x => (hwd x).symm)) cf ev

/-- The definitions `defsL?` accepts are `LRep`s, in every model. -/
theorem defsLRep_of_check {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String} {Ls : List (_root_.String × _root_.Nat)}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hE : EnabledOk M ι θ w.defs w) (hL : defsL? θ (opsOf defs S) Rs defs Ls = true) : DefsLRep M ι Γ defs w Ls := by
  intro p hp n K σ m hnK hs v ev
  have hp' := List.all_eq_true.1 hL p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp'
  rcases hp' with hc | ⟨hd, hf | hn⟩
  · exact .ground (fragment_rep h hι mo hw hwd hwv hE hs (core?_sound hc) ev)
  · obtain ⟨d, hd'⟩ : ∃ d, p.2 = d + 1 := ⟨p.2 - 1, by omega⟩
    rw [hd']
    exact LRep.of_fcnValRep (fragment_fcn_rep h hι mo hw hwd hwv hE hs (fcnE?_sound hf) hnK ev)
  · obtain ⟨d, hd'⟩ : ∃ d, p.2 = d + 1 := ⟨p.2 - 1, by omega⟩
    rw [hd']
    obtain ⟨⟨q1, q2, q3⟩, hq, hq'⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hq'
    obtain ⟨⟨hqn, rfl⟩, hnr⟩ := hq'
    subst hqn
    obtain ⟨hO, hR, y, γ, a, b, rfl, nr, hyk⟩ := natRecL?_sound hnr
    have hlk : w.defs.lookup p.1 = some (.expr (natRec p.1 y γ a b) []) := by
      rw [hwd]; exact (mo.lookup_def (M := M) hq (M.constScope ι Γ ++ M.preludeScope)).1
    have hD := (mo.defsRep hw (N := K)).congr fun x => (hwd x).symm
    have hr := EnvRep.nil (w := w) hD
    rw [DefsRep.eq_1] at hD
    have hxr : p.1 ∉ reserved := fun hx => (hD.2.1 _ hO) hx
    rcases hD.2.2 _ hxr with ⟨hl0, -⟩ | ⟨v', u, hl0, -⟩ | ⟨d', -, -, -, hxR⟩ | ⟨ps, d', G, hl0, -⟩ |
        ⟨d', -, -, -, -, hxR⟩ | ⟨y', γ', a', b', hl0, hl', -, -, -⟩ | ⟨d', hl0, hOps, -⟩ | ⟨y', s', e', hl0, -⟩
    · rw [hl0] at hlk; cases hlk
    · rw [hl0] at hlk; cases hlk
    · exact absurd hR hxR
    · rw [hl0] at hlk; cases hlk
    · exact absurd hR hxR
    · have e := hlk
      rw [hl0] at e
      simp only [Option.some.injEq, Def.expr.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := natRec_inj e
      exact natRec_lrep h hι (by rfl) (hwv ▸ mo.hv) hE hr nr hyk hlk hl' hs hnK (Nat.le_refl _) ev
    · obtain ⟨ps, -, h2⟩ := hOps hO
      rw [h2] at hlk; cases hlk
    · rw [hl0] at hlk; cases hlk

/-! ## `lazyE`: what the walk reads of an expression -/

/-- A literal, or `{}`. -/
def litE : Expr → Bool
  | .bool _ | .int _ | .str _ => true
  | .op o args => o == "{}" && args.isEmpty
  | _ => false

theorem litE_core {θ : Kinds} {O R : List _root_.String} {e : Expr} (h : litE e = true) : Core θ O R e := by
  cases e <;> simp [litE] at h
  · exact .bool _
  · exact .int _
  · exact .str _
  · obtain ⟨rfl, rfl⟩ := h; exact .op (by decide) (by simp)

theorem litE_core? {θ : Kinds} {O R : List _root_.String} {e : Expr} (h : litE e = true) : core? θ O R e = true := by
  cases e with
  | op o args => simp only [litE, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h; obtain ⟨rfl, rfl⟩ := h; simp [core?, coreOps]
  | bool _ => simp [core?]
  | int _ => simp [core?]
  | str _ => simp [core?]
  | _ => simp [litE] at h

/-- A literal means the same under `@`. -/
theorem den_litE {e : Expr} (hl : litE e = true) {old : U} {ρ : Scope U} {m : Moment U} :
    M.den (("@", .exp fun _ => old) :: ρ) e m = M.den ρ e m := by
  cases e with
  | op o args =>
    simp only [litE, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hl
    obtain ⟨rfl, rfl⟩ := hl
    simp [den, List.lookup, Model.denArgs, Model.denList]
  | bool _ => simp [den]
  | int _ => simp [den]
  | str _ => simp [den]
  | _ => simp [litE] at hl

omit M in
/-- A literal is what ref gives it, with `@` bound or not. -/
theorem litE_ev {w : World} {e : Expr} (hl : litE e = true) {n : _root_.Nat} {σ : St} {old : Val} {ρ : Env} {r : Val}
    (ev : (tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e = .ok r) : (tie Oracle.exec w n).ev σ ρ e = .ok r := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ j =>
    cases e with
    | op o args =>
      simp only [litE, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hlk : (tie Oracle.exec w j).lookup (("@", .val old) :: ρ) "{}" = (tie Oracle.exec w j).lookup ρ "{}" := by
        simp [lookup_eq, List.lookup]
      simpa [tie, Ctx.ev, Ctx.eval, Ctx.op, Ctx.op.strictOp, hlk] using ev
    | bool _ => simpa [tie, Ctx.ev, Ctx.eval] using ev
    | int _ => simpa [tie, Ctx.ev, Ctx.eval] using ev
    | str _ => simpa [tie, Ctx.ev, Ctx.eval] using ev
    | _ => simp [litE] at hl

/-- A name bound to an expression means it. -/
theorem den_name_exp {ρ : Scope U} {x : _root_.String} {e : Exp U} (hl : ρ.lookup x = some (.exp e)) :
    M.den ρ (.name x) = e := by simp [den, hl]

/-- A name means the same where two scopes bind it alike. -/
theorem den_name_eq {ρ ρ' : Scope U} {x : _root_.String} (hl : ρ.lookup x = ρ'.lookup x) :
    M.den ρ (.name x) = M.den ρ' (.name x) := by simp only [den, hl]

omit M in
/-- A name is read as its binding, wherever two environments bind it alike. -/
theorem ev_name_congr {w : World} {n : _root_.Nat} {σ : St} {ρ₁ ρ₂ : Env} {x : _root_.String}
    (h : ρ₁.lookup x = ρ₂.lookup x) : (tie Oracle.exec w n).ev σ ρ₁ (.name x) = (tie Oracle.exec w n).ev σ ρ₂ (.name x) := by
  cases n with
  | zero => rfl
  | succ i => rw [ev_succ, ev_succ]; simp only [Ctx.eval, lookup_eq, h]

/-- The new value of an `EXCEPT` the walk reads: a literal, or a name other than `@`, which `@` bound does not hide. -/
def valE : Expr → Bool
  | .name x => x != "@"
  | e => litE e

/-- A new value means the same under `@`. -/
theorem den_valE {e : Expr} (hl : valE e = true) {old : U} {ρ : Scope U} {m : Moment U} :
    M.den (("@", .exp fun _ => old) :: ρ) e m = M.den ρ e m := by
  cases e with
  | name x =>
    have hx : (x == "@") = false := by simpa [valE] using hl
    have hk : (("@", Meaning.exp fun _ => old) :: ρ).lookup x = ρ.lookup x := by simp [List.lookup, hx]
    rw [den_name_eq hk]
  | _ => exact den_litE (by simpa [valE] using hl)

omit M in
/-- A new value is what ref gives it, with `@` bound or not. -/
theorem valE_ev {w : World} {e : Expr} (hl : valE e = true) {n : _root_.Nat} {σ : St} {old : Val} {ρ : Env} {r : Val}
    (ev : (tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e = .ok r) : (tie Oracle.exec w n).ev σ ρ e = .ok r := by
  cases e with
  | name x =>
    have hx : (x == "@") = false := by simpa [valE] using hl
    have hk : (("@", Def.val old) :: ρ).lookup x = ρ.lookup x := by simp [List.lookup, hx]
    rwa [← ev_name_congr hk]
  | _ => exact litE_ev (by simpa [valE] using hl) ev

/-- A function literal `[x \in S |-> e]`, or a tuple or a record, which ref writes out with such a function in it. -/
def fcnLit : Expr → Bool
  | .bind .fcn .. => true
  | .op "<<>>" _ => true
  | .record _ => true
  | _ => false

/-- `<<e1, ..., en>>[a]` of elements `lazyB?` reads at depth `d` and an argument of the fragment: ref writes the tuple
out, its elements functions kept unevaluated or not, and `f[a]` is one of them. -/
def tupleAt? (θ : Kinds) (O R : List _root_.String) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .op "<<>>" es => es.all (lazyB? θ O R d) && core? θ O R a
  | _ => false

/-- `[a1 |-> e1, ..., an |-> en].a` of elements `lazyB?` reads at depth `d` and an argument of the fragment: as `tupleAt?`,
with a record. -/
def recordAt? (θ : Kinds) (O R : List _root_.String) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .record fs => fs.all (fun fe => lazyB? θ O R d fe.2) && core? θ O R a
  | _ => false

/-- `[x \in S |-> e][a]` of an `S` and an argument of the fragment and an `e` that `lazyB?` reads at depth `d`, where `x` is bound
to a value (so `e` is read where `x` is of the fragment): ref writes the function out over the set `S`, each value a function kept unevaluated or not, and `f[a]` is one of them. -/
def fcnAt? (θ : Kinds) (O R : List _root_.String) (d : _root_.Nat) (f a : Expr) : Bool :=
  match f with
  | .bind .fcn x s b => core? θ O R s && !decide (x ∈ reserved) && !decide (x ∈ R) && lazyB? θ O R d b && core? θ O R a
  | _ => false

/-- A set written out with an element. -/
def hasElem? : Val → Bool
  | .set (_ :: _) => true
  | _ => false

/-- The set literal `{}`. -/
def emptyE : Expr → Bool
  | .op "{}" [] => true
  | _ => false

/-- The set literal `{}`, as `emptyE` reads it. -/
theorem emptyE_eq {e : Expr} (h : emptyE e = true) : e = .op "{}" [] := by
  unfold emptyE at h; split at h <;> simp_all

/-- A set literal of at least one element. -/
def enumE? : Expr → Bool
  | .op "{}" es => !es.isEmpty
  | _ => false

/-- A set literal of at least one element, whatever the elements are, or `UNION` of a set literal of such sets and `{}`, with
one such set at least: ref writes its value out with an element, and every model has a member of what it means
(`hasE_rep`). -/
def hasE? : Expr → Bool
  | .op "UNION" [.op "{}" ss] => ss.any enumE? && ss.all fun s => enumE? s || emptyE s
  | e => enumE? e

/-- An operator the walk reads at a call: its name, how it reads each argument (`0`: an expression of the fragment, `k + 1`:
an expression read at depth `k`), and the depth of its value. -/
abbrev OpL := _root_.String × List _root_.Nat × _root_.Nat

/-- An argument that is not of the fragment, passed on as it is written: no `LAMBDA`, and a name only of `Ls`. -/
def lazyArg? (Ls : List (_root_.String × _root_.Nat)) : Expr → Bool
  | .lambda .. => false
  | .name g => Ls.any (·.1 == g)
  | _ => true

/-- Whether `e` is an expression the walk reads, at depth `d`: of the fragment or a function `[x \in Nat |-> e']`
(`lazyB?`); a definition of `Ls` of the depth; `f[a]` of a function at depth `d + 1` and an argument of the
fragment, or of a tuple or a record of elements `lazyB?` reads at depth `d` (`tupleAt?`, `recordAt?`), or of a function literal over a set of the fragment whose body `lazyB?` reads at depth `d` (`fcnAt?`); `[f EXCEPT ![k1]..[kn] = c, ...]` of a function at depth `d`, keys of the fragment and `c` of the fragment, a literal or a name but `@`;
`LET x == b IN body` of a `b` `lazyB?` reads at depth `1` or `2` and a `body` it reads where `x` is of that depth, no name of the fragment
(`x` is in `R` there);
`=` and `#` of two expressions it reads written out, or of a function literal, a tuple or a record and itself (ref answers `e = e`,
whatever `e` is), or of an expression `hasE?` accepts and `{}`; `a \in b` and `a \notin b` of an `a` of the fragment and a `b` read at depth `1`, and `DOMAIN f` of a function at
depth `1` or `2`, at a depth of at least `1`; a call of an operator of `Os`, of its value's depth `d`, each argument of the fragment where the
operator reads it as `0`, else an expression read at the depth one less. -/
def lazyE? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL)
    (d : _root_.Nat) (e : Expr) : Bool :=
  lazyB? θ O R d e ||
  match e with
  | .name x => Ls.any fun p => p.1 == x && p.2 == d
  | .except f us => lazyE? θ O R Ls Os d f &&
      us.all fun q => !q.1.isEmpty && q.1.all (core? θ O R ·) && core? θ O R q.2 && valE q.2
  | .letIn x ps b body => ps.isEmpty && !decide (x ∈ reserved) && !O.contains x && !Ls.any (·.1 == x) && !Os.any (·.1 == x) &&
      ((lazyB? θ O R 1 b && lazyE? θ O (x :: R) ((x, 1) :: Ls) Os d body) ||
       (lazyB? θ O R 2 b && lazyE? θ O (x :: R) ((x, 2) :: Ls) Os d body))
  | .op o args =>
    (Os.any fun q => q.1 == o && q.2.2 == d && q.2.1.length == args.length &&
      (args.zip q.2.1).attach.all fun x =>
        (x.1.2 == 0 && core? θ O R x.1.1 && !opArgLike O x.1.1) ||
        (x.1.2 != 0 && lazyArg? Ls x.1.1 && lazyE? θ O R Ls Os (x.1.2 - 1) x.1.1)) ||
    match args with
    | [a, b] => if o == "app" then (lazyE? θ O R Ls Os (d + 1) a && lazyE? θ O R Ls Os 0 b) || tupleAt? θ O R d a b || recordAt? θ O R d a b || fcnAt? θ O R d a b
      else if o == "/\\" || o == "\\/" || o == "=>" then lazyE? θ O R Ls Os 0 a && lazyE? θ O R Ls Os 0 b
      else if o == "\\in" || o == "\\notin" then core? θ O R a && lazyE? θ O R Ls Os 1 b
      else (o == "=" || o == "#") && ((a.same b && fcnLit a) || (lazyE? θ O R Ls Os 0 a && lazyE? θ O R Ls Os 0 b) ||
        (hasE? a && emptyE b) || (emptyE a && hasE? b))
    | [f] => o == "DOMAIN" && d != 0 && (lazyE? θ O R Ls Os 1 f || lazyE? θ O R Ls Os 2 f)
    | _ => false
  | _ => false
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have h1 : sizeOf x.val.1 < sizeOf args := List.sizeOf_lt_of_mem (List.of_mem_zip x.2).1; omega)

/-! ## A set with an element, whatever its elements are -/

/-- Putting a set in canonical form keeps its element. -/
theorem hasElem_canon {v : Val} (h : hasElem? v = true) : hasElem? v.canon = true := by
  match v, h with
  | .set (a :: l), _ =>
    rw [Val.canon]
    obtain ⟨b, hb, -⟩ := sortBy_complete (k := Val.code) (l := ((a :: l).attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
      (List.mem_map.2 ⟨⟨a, List.mem_cons_self⟩, List.mem_attach _ _, rfl⟩)
    generalize sortBy Val.code _ = r at hb
    cases r with
    | nil => cases hb
    | cons _ _ => rfl

/-- A set written out, with an element or without. -/
def isSet? : Val → Bool
  | .set _ => true
  | _ => false

/-- Putting a set in canonical form keeps it a set. -/
theorem isSet_canon {v : Val} (h : isSet? v = true) : isSet? v.canon = true := by
  match v, h with | .set _, _ => rw [Val.canon]; rfl

/-- No set with an element has the code of `{}`. -/
theorem code_ne_empty {a : Val} (h : hasElem? a = true) : a.code ≠ (Val.set []).code := by
  intro hc
  have hg0 : (Val.set []).ground = true := by simp [Val.ground]
  by_cases hg : a.ground = true
  · have := code_inj hg hg0 hc
    subst this; simp [hasElem?] at h
  · have hg' : a.ground = false := by simpa using hg
    simp [Val.code, hg', hg0, Val.enc] at hc

/-- `{vs}` of a nonempty list: a set written out with an element, each element one of `vs`, and each of `vs` one of them
or found equal to one by `=`. -/
theorem mkSet_ne {c : Ctx} {vs : List Val} {r : Val} (hne : vs ≠ []) (e : c.mkSet vs = .ok r) :
    ∃ out, r = .set out ∧ out ≠ [] ∧ (∀ m ∈ out, m ∈ vs) ∧ ∀ v ∈ vs, v ∈ out ∨ ∃ u ∈ out, c.eq v u = .ok true := by
  unfold Ctx.mkSet at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ed : c.distinct vs with _ | out
  · rw [ed] at e; cases e
  rw [ed] at e; cases e
  rw [distinct_eq] at ed
  obtain ⟨h1, -, h3⟩ := distinct_cover c vs [] out ed
  refine ⟨out, rfl, ?_, fun m hm => (h1 m hm).resolve_left (by simp), h3⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rcases h3 v hv with h | ⟨u, hu, -⟩
  · exact List.ne_nil_of_mem h
  · exact List.ne_nil_of_mem hu

/-- A set written out with an element, in canonical form: with an element, each one an element's canonical form. -/
theorem canon_set_ne {out : List Val} (hne : out ≠ []) :
    ∃ out', Val.canon (.set out) = .set out' ∧ out' ≠ [] ∧ ∀ m' ∈ out', ∃ m ∈ out, m' = m.canon := by
  rw [Val.canon]
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b, hb, -⟩ := sortBy_complete (k := Val.code) (l := (out.attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
    (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩)
  refine ⟨_, rfl, List.ne_nil_of_mem hb, fun m' hm' => ?_⟩
  obtain ⟨⟨m, hm⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hm')
  exact ⟨m, hm, rfl⟩

/-- A set in canonical form holds, for each element of the set, one of its code. -/
theorem canon_set_cover {out : List Val} {a : Val} (ha : a ∈ out) :
    ∃ out', Val.canon (.set out) = .set out' ∧ ∃ b ∈ out', b.code = a.canon.code := by
  rw [Val.canon]
  obtain ⟨b, hb, e⟩ := sortBy_complete (k := Val.code) (l := (out.attach.map fun ⟨a, _⟩ => a.canon)) (a := a.canon)
    (List.mem_map.2 ⟨⟨a, ha⟩, List.mem_attach _ _, rfl⟩)
  exact ⟨_, rfl, b, hb, e⟩

/-- `force` leaves a set written out alone. -/
theorem force_set {c : Ctx} {l : List Val} : c.force (.set l) = pure (.set l) := rfl

/-- ref's value of `{}`. -/
theorem ev_empty {n : _root_.Nat} {σ : St} {ρ : Env} {v : Val}
    (hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" []) = .ok v) : v = .set [] := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  simp only [Ctx.eval] at e5
  have hl : (tie Oracle.exec w j).lookup ρ "{}" = none := by
    rw [lookup_eq]; exact hc "{}" (by decide)
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := []) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
  rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
  · exact absurd h' (by decide)
  have e4' : (tie Oracle.exec w j).mkSet vs' = .ok v₀ := e4
  obtain ⟨hl1, -⟩ := mapM_getElem e2
  obtain ⟨hl2, -⟩ := mapM_getElem e3
  have : vs' = [] := List.length_eq_zero_iff.1 (by rw [hl2, hl1]; rfl)
  subst this
  have : v₀ = .set [] := by
    unfold Ctx.mkSet at e4'
    split at e4'
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e4'
    · simp only [Ctx.distinct, List.foldlM, pure, Except.pure, Functor.map, Except.map] at e4'
      cases e4'; rfl
  subst this; simp [Val.canon, sortBy, sortBy.nub]

/-- ref's `=` of a set with an element and `{}`, either way round, answers `FALSE`. -/
theorem eq_set_empty {k : _root_.Nat} (hk : 2 ≤ k) {x : Val} {l : List Val} :
    (tie Oracle.exec w k).eq (.set (x :: l)) (.set []) = .ok false ∧
    (tie Oracle.exec w k).eq (.set []) (.set (x :: l)) = .ok false := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · show (tie Oracle.exec w (i + 1)).equal (.set (x :: l)) (.set []) = .ok false
    rfl
  · show (tie Oracle.exec w (i + 1)).equal (.set []) (.set (x :: l)) = .ok false
    rfl

/-- ref's value of `{e1, ..., en}` of at least one element, whatever the elements are: a set written out with an element,
each of its elements the canonical form of one of the elements' values, a set where each value is, and one with an element where
one value is, if `=` can tell it from `{}` (`2 ≤ j`). -/
theorem ev_enum {n : _root_.Nat} {σ : St} {ρ : Env} {es : List Expr} {v : Val}
    (hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none)
    (hne : es ≠ []) (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" es) = .ok v) :
    ∃ j out, n = j + 1 ∧ 1 ≤ j ∧ v = .set out ∧ out ≠ [] ∧ (∀ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x) ∧
      ((∀ s ∈ es, ∀ x, (tie Oracle.exec w j).ev σ ρ s = .ok x → isSet? x = true) → (∀ m ∈ out, isSet? m = true) ∧
        (2 ≤ j → (∃ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x ∧ hasElem? x = true) → ∃ m ∈ out, hasElem? m = true)) := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  simp only [Ctx.eval] at e5
  have hl : (tie Oracle.exec w j).lookup ρ "{}" = none := by
    rw [lookup_eq]; exact hc "{}" (by decide)
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := es) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
  rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
  · exact absurd h' (by decide)
  have e4' : (tie Oracle.exec w j).mkSet vs' = .ok v₀ := e4
  obtain ⟨hl1, hv1⟩ := mapM_getElem e2
  obtain ⟨hl2, -⟩ := mapM_getElem e3
  have hvs' : vs' ≠ [] := fun h0 => hne (List.length_eq_zero_iff.1 (by rw [← hl1, ← hl2, h0]; rfl))
  obtain ⟨out, rfl, hne', hsub, hcov⟩ := mkSet_ne hvs' e4'
  obtain ⟨out', hc, hne'', hmem⟩ := canon_set_ne hne'
  have hev : ∀ s ∈ es, ∃ x, (tie Oracle.exec w j).ev σ ρ s = .ok x := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    exact ⟨_, operand_ok_iff.1 (hv1 i hi)⟩
  have hj : 1 ≤ j := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨x, ex⟩ := hev s hs
    cases j with
    | zero => exact absurd ex ev_zero
    | succ _ => omega
  refine ⟨j, out', rfl, hj, hc, hne'', hev, fun hall => ?_⟩
  have hvsel : ∀ x ∈ vs, isSet? x = true := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    exact hall _ (List.getElem_mem (hl1 ▸ hi)) _ (operand_ok_iff.1 (hv1 i (hl1 ▸ hi)))
  have hf : vs' = vs := by
    have := mapM_forced (tie Oracle.exec w j) (vs := vs) fun x hx => by
      have := hvsel x hx
      match x, this with | .set _, _ => exact force_set
    rw [this] at e3; cases e3; rfl
  subst hf
  refine ⟨fun m' hm' => ?_, fun hj2 ⟨s, hs, x, ex, hx⟩ => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := hmem m' hm'
    exact isSet_canon (hvsel m (hsub m hm))
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
    have hxv : x ∈ vs' := by
      have := operand_ok_iff.1 (hv1 i (hl1 ▸ hi))
      rw [this] at ex; cases ex
      exact List.getElem_mem _
    obtain ⟨u, hu, hue⟩ : ∃ u ∈ out, hasElem? u = true := by
      rcases hcov x hxv with h | ⟨u, hu, hxu⟩
      · exact ⟨x, h, hx⟩
      · refine ⟨u, hu, ?_⟩
        match u, hvsel u (hsub u hu) with
        | .set (_ :: _), _ => rfl
        | .set [], _ =>
          match x, hx with
          | .set (_ :: _), _ => rw [(eq_set_empty hj2).1] at hxu; cases hxu
    obtain ⟨out'', hc'', b, hb, hcode⟩ := canon_set_cover hu
    rw [hc] at hc''; cases hc''
    refine ⟨b, hb, ?_⟩
    obtain ⟨m, hm, rfl⟩ := hmem b hb
    have hne := code_ne_empty (hasElem_canon hue)
    have hset := isSet_canon (hvsel m (hsub m hm))
    match hb' : m.canon, hset with
    | .set [], _ => exact absurd (by rw [hb'] at hcode; exact hcode.symm) hne
    | .set (_ :: _), _ => rfl

/-- Values that are each a set written out, one of them with an element, are each `.set l` of an `l`, as `UNION` takes them
apart (`strict1_union`), and the `l` together hold an element. -/
theorem mapM_sets : ∀ {out : List Val}, (∀ m ∈ out, isSet? m = true) →
    ∃ ls : List (List Val), out.mapM (fun m => match m with | .set l => some l | _ => none) = some ls ∧
      ((∃ m ∈ out, hasElem? m = true) → ls.flatten ≠ [])
  | [], _ => ⟨[], rfl, fun ⟨_, h, _⟩ => nomatch h⟩
  | m :: out, hs => by
    obtain ⟨ls, e, hne⟩ := mapM_sets (out := out) fun x hx => hs x (.tail _ hx)
    match m, hs m (.head _) with
    | .set l, _ =>
      refine ⟨l :: ls, by simp [List.mapM_cons, e], ?_⟩
      rintro ⟨m', hm', hm'e⟩
      rcases List.mem_cons.1 hm' with rfl | hm'
      · match l, hm'e with
        | _ :: _, _ => simp
      · rw [List.flatten_cons]
        exact fun h0 => hne ⟨m', hm', hm'e⟩ (List.append_eq_nil_iff.1 h0).2

/-- The two shapes `hasE?` accepts. -/
theorem hasE_cases {e : Expr} (hb : hasE? e = true) :
    (∃ es, e = .op "{}" es ∧ es ≠ []) ∨
      ∃ ss, e = .op "UNION" [.op "{}" ss] ∧ (∃ s ∈ ss, enumE? s = true) ∧ ∀ s ∈ ss, enumE? s = true ∨ emptyE s = true := by
  unfold hasE? at hb
  split at hb
  · rename_i ss
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true] at hb
    exact .inr ⟨ss, rfl, hb.1, hb.2⟩
  · unfold enumE? at hb
    split at hb
    · rename_i es _
      refine .inl ⟨es, rfl, ?_⟩
      rintro rfl
      simp at hb
    · simp at hb

/-- A set literal of at least one element, whatever the elements are. -/
theorem enumE_cases {e : Expr} (hb : enumE? e = true) : ∃ es, e = .op "{}" es ∧ es ≠ [] := by
  unfold enumE? at hb
  split at hb
  · rename_i es
    refine ⟨es, rfl, ?_⟩
    rintro rfl
    simp at hb
  · simp at hb

/-- Where ref evaluates a set literal of at least one element, its value is a set written out with an element, and every
model has a member of what the literal means. -/
theorem enum_rep (h : M.Axioms) (hw : w.defs = Δ) {es : List Expr} (hne : es ≠ [])
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ev : (tie Oracle.exec w n).ev σ ρ (.op "{}" es) = .ok v) :
    2 ≤ n ∧ hasElem? v = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' (.op "{}" es) m)) := by
  have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
    rw [hw]; exact (hr.lookup_core ho).1
  obtain ⟨j, out, rfl, hj, rfl, hout, -, -⟩ := ev_enum hc hne ev
  refine ⟨by omega, ?_, ?_⟩
  · match out, hout with | _ :: _, _ => rfl
  · have ⟨l1, l2⟩ := hr.lookup_core (show "{}" ∈ coreOps by decide)
    rw [den_coreOp (show "{}" ∈ coreOps by decide) l2]
    cases es with
    | nil => exact absurd rfl hne
    | cons e₁ es =>
      exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (f := fun a => M.den ρ' a m) (List.mem_cons_self))⟩

/-- Where ref evaluates an expression `hasE?` accepts, its value is a set written out with an element, and every model
has a member of what the expression means. -/
theorem hasE_rep (h : M.Axioms) (hw : w.defs = Δ) {e : Expr} (hb : hasE? e = true)
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    2 ≤ n ∧ hasElem? v = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' e m)) := by
  rcases hasE_cases hb with ⟨es, rfl, hne⟩ | ⟨ss, rfl, hany, hall⟩
  · exact enum_rep h hw hne hr ev
  · have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
      rw [hw]; exact (hr.lookup_core ho).1
    obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
    simp only [Ctx.eval] at e5
    have ⟨l1, l2⟩ := hr.lookup_core (show "UNION" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w j).lookup ρ "UNION" = none := by rw [lookup_eq, hw]; exact l1
    rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.op "{}" ss]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at e5
    obtain ⟨vs, e2, e3⟩ := strictOp_ok e5
    rcases e3 with ⟨h', -⟩ | ⟨vs', e3, e4⟩
    · exact absurd h' (by decide)
    obtain ⟨vin, ein, rfl⟩ := mapM_one e2
    obtain ⟨i, out, rfl, hi, rfl, hout, hev, hmem⟩ := ev_enum hc (let ⟨s, hs, _⟩ := hany; List.ne_nil_of_mem hs) (operand_ok_iff.1 ein)
    have hIH : ∀ s ∈ ss, ∀ x, (tie Oracle.exec w i).ev σ ρ s = .ok x →
        isSet? x = true ∧ (enumE? s = true → hasElem? x = true ∧ ∃ u, M.holds (M.mem u (M.den ρ' s m))) := fun s hs x ex => by
      rcases hall s hs with he | he
      · obtain ⟨es', rfl, hne'⟩ := enumE_cases he
        obtain ⟨-, h1, h2⟩ := enum_rep h hw hne' hr ex
        exact ⟨by match x, h1 with | .set _, _ => rfl, fun _ => ⟨h1, h2⟩⟩
      · obtain rfl := emptyE_eq he
        obtain rfl := ev_empty hc ex
        exact ⟨rfl, fun h' => by simp [enumE?] at h'⟩
    obtain ⟨s, hs, hse⟩ := hany
    obtain ⟨x, ex⟩ := hev s hs
    obtain ⟨es', rfl, hne'⟩ := enumE_cases hse
    obtain ⟨hi2, hx, z, hz⟩ := enum_rep h hw hne' hr ex
    obtain ⟨hset, hsome⟩ := hmem fun s hs x ex => (hIH s hs x ex).1
    have hsome' := hsome hi2 ⟨.op "{}" es', hs, x, ex, hx⟩
    obtain ⟨vf, ef, rfl⟩ := mapM_one e3
    have ef' : (tie Oracle.exec w (i + 1)).force (.set out) = .ok (.set out) := force_set
    rw [ef'] at ef; cases ef
    have e4' : (tie Oracle.exec w (i + 1)).strict1 "UNION" (.set out) = .ok v₀ := by rw [← e4]; unfold Ctx.strict; rfl
    rw [strict1_union] at e4'
    simp only [asSet, pure, Except.pure, bind, Except.bind] at e4'
    split at e4'
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e4'
    obtain ⟨ls, hls, hfl0⟩ := mapM_sets hset
    split at e4'
    · rename_i ls' hm
      have hls' : ls' = ls := Option.some.inj (hm.symm.trans hls)
      subst hls'
      have hfl : ls'.flatten ≠ [] := hfl0 hsome'
      obtain ⟨out2, rfl, hne2, -⟩ := mkSet_ne hfl e4'
      obtain ⟨out', hc', hne', -⟩ := canon_set_ne hne2
      rw [hc']
      refine ⟨by omega, by match out', hne' with | _ :: _, _ => rfl, ?_⟩
      rw [den_coreOp (show "UNION" ∈ coreOps by decide) l2]
      have ⟨l3, l4⟩ := hr.lookup_core (show "{}" ∈ coreOps by decide)
      refine ⟨z, ?_⟩
      show M.holds (M.mem z (M.UNION (M.den ρ' (.op "{}" ss) m)))
      rw [den_coreOp (show "{}" ∈ coreOps by decide) l4, holds_mem_UNION h]
      exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (f := fun a => M.den ρ' a m) hs), hz⟩
    · rename_i hm
      exact absurd (hm.symm.trans hls) (by simp)

/-- A value of ref's an `LRep` stands for is not enumerated by `force`. -/
theorem LRep.force {K d : _root_.Nat} {v : Val} {F : U} (rf : LRep M ι w K d v F) (c : Ctx) : c.force v = pure v := by
  cases rf with
  | ground rf => exact force_ground c rf.1
  | lazySet hs r => exact r.force c
  | lazyFcn => simp [Ctx.force]

/-- A value standing for a set is an `LRep` one level up. -/
theorem LRep.of_setRep {K d : _root_.Nat} {v : Val} {S : U} (r : SetRep M ι w K v S) : LRep M ι w K (d + 1) v S := by
  rcases r with r | ⟨⟨L, rfl⟩, hs, hm, hi⟩
  · exact .ground r
  · exact .lazySet (d := d) hs (.inr ⟨⟨L, rfl⟩, hs, hm, hi⟩)

omit M in
/-- ref's `a \in f` of a function kept unevaluated is not an answer. -/
theorem mem_lazyFcn_false {k : _root_.Nat} {a : Val} {r : Bool} {L : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} :
    (tie Oracle.exec w k).mem a (.lazy (.fcn (.lazy L) x e ρ σ)) ≠ .ok r := by
  intro e'
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e'
  | succ j =>
    change (tie Oracle.exec w j).member a (.lazy (.fcn (.lazy L) x e ρ σ)) = .ok r at e'
    simp [Ctx.member, Oracle.exec, undef, throw, throwThe, MonadExceptOf.throw] at e'

/-- A value of ref's an `LRep` stands for is as `\in` asks of it. -/
theorem LRep.memRep (h : M.Axioms) (hι : M.Fresh ι) {K d : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K d v u) :
    MemRep M ι w K v u := by
  cases r with
  | ground r => exact memRep_of_rep h hι r
  | lazySet hs r => exact r.memRep h hι
  | lazyFcn hF L x e ρ σ hx hk hS hA => exact fun n _ a r _ _ e' => absurd e' mem_lazyFcn_false

/-- An argument `a` of a call, which the operator called reads as `k`, in the caller's environment: `0`, of the fragment and
no operator; else no `LAMBDA`, a name bound to an expression (a definition of `Ls`), and where ref evaluates it, at any
state, an `LRep` of depth `k - 1`. -/
def ArgLRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (K N : _root_.Nat)
    (O R : List _root_.String) (ρ : Env) (ρ' : Scope U) (a : Expr) (k : _root_.Nat) : Prop :=
  (k = 0 → Core θ O R a ∧ opArgLike O a = false) ∧
  (k ≠ 0 → (∀ g, a = .name g → ∃ d' ρ₀ e, (ρ.lookup g <|> Δ.lookup g) = some (.expr d' ρ₀) ∧ ρ'.lookup g = some (.exp e)) ∧
    (∀ ps b, a ≠ .lambda ps b) ∧
    ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ a = .ok v → LRep M ι w K (k - 1) v (M.den ρ' a m))

/-- Each operator of `Os`, called where its arguments are as `ArgLRep` has them, in an environment where no local binding
hides it and `Δ₀` is the module's scope, has a value that is an `LRep` of the depth `Os` gives, whatever the caller. -/
def OpsLRep (M : Model U) (ι : _root_.String → U) (θ : Kinds) (Δ : Env) (w : World) (N : _root_.Nat) (Δ₀ : Scope U)
    (Os : List OpL) : Prop :=
  ∀ q ∈ Os, ∀ (K n : _root_.Nat) (σ : St) (m : Moment U) (O R : List _root_.String) (ρ : Env) (ρ' : Scope U) (args : List Expr),
    EnvRep M ι θ Δ w N O R ρ ρ' → ρ.lookup q.1 = none → ρ'.lookup q.1 = Δ₀.lookup q.1 →
    args.length = q.2.1.length → (∀ p ∈ args.zip q.2.1, ArgLRep M ι θ Δ w K N O R ρ ρ' p.1 p.2) →
    n ≤ K → K ≤ N → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.op q.1 args) = .ok v →
    LRep M ι w K q.2.2 v (M.den ρ' (.op q.1 args) m)

/-- What the walk keeps of an environment `ρ` (`ρ'`): no local binding hides an operator of `Os`, which `ρ'` reads as
the module's scope `Δ₀` does, and each definition of `Ls` is an expression there. -/
def CallInv (M : Model U) (Δ : Env) (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL) (ρ : Env) (ρ' : Scope U)
    (Δ₀ : Scope U) : Prop :=
  (∀ q ∈ Os, ρ.lookup q.1 = none ∧ ρ'.lookup q.1 = Δ₀.lookup q.1) ∧
  (∀ p ∈ Ls, ∃ d' ρ₀ e, (ρ.lookup p.1 <|> Δ.lookup p.1) = some (.expr d' ρ₀) ∧ ρ'.lookup p.1 = some (.exp e))

/-- The parameters of an operator that are not of the fragment (a depth `k` of `1` or more), each with the depth `k - 1` it is read at. -/
def lazyPs : List _root_.String → List _root_.Nat → List (_root_.String × _root_.Nat)
  | p :: ps, k :: ds => if k = 0 then lazyPs ps ds else (p, k - 1) :: lazyPs ps ds
  | _, _ => []

/-- Whether `q`, an operator of the module `defs`, reads as `q` says, given the operators `Os` its body
may call: its body is one `lazyE?` reads at the depth of its value, where each parameter that is not of the fragment is a
definition of the depth it is read at, and of `R`, as `LET` binds one. -/
def opL? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (Os : List OpL) (q : OpL) : Bool :=
  match defs.lookup q.1 with
  | some (ps, body) => !ps.isEmpty && ps.length == q.2.1.length && decide ps.Nodup &&
      lazyE? θ O ((lazyPs ps q.2.1).map (·.1) ++ R) (lazyPs ps q.2.1 ++ Ls) Os q.2.2 body
  | none => false

/-- Whether each operator of `Os` is as `opL?` has it, given those after it, and is not recursive. -/
def opsL? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) : List OpL → Bool
  | [] => true
  | q :: rest => opL? θ O R defs Ls rest q && !θ.recs q.1 && opsL? θ O R defs Ls rest

/-- Every list of `n` codes of `0` (an argument of the fragment) or `k + 1` (an argument read at depth `k`, of `0`, `1` or `2`). -/
def depthsFor : _root_.Nat → List (List _root_.Nat)
  | 0 => [[]]
  | n + 1 => (depthsFor n).flatMap fun t => [0, 1, 2, 3].map (· :: t)

/-- The names an expression needs of the module: those it mentions, and those the definitions of such names mention in
turn, a definition mentioning only those before it. -/
def neededBy (defs : List (_root_.String × List _root_.String × Expr)) (a : Expr) : List _root_.String :=
  defs.reverse.foldl (fun ns q => if ns.contains q.1 then namesIn q.2.2 ++ ns else ns) (namesIn a)

/-- The readings of the operator `q` of up to three parameters that `opL?` accepts, after those of `Os`, if the expression
needs it and it is not recursive. -/
def addOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (needed : List _root_.String) (Os : List OpL)
    (q : _root_.String × List _root_.String × Expr) : List OpL :=
  if q.2.1.length ≤ 3 && needed.contains q.1 && !θ.recs q.1 then
    ((depthsFor q.2.1.length).flatMap fun ds => [0, 1, 2].map fun rd => (q.1, ds, rd)).foldl
      (fun acc c => if opL? θ O R defs Ls acc c then c :: acc else acc) Os
  else Os

/-- The operators of the module that `a` needs, each as its body reads them: in the order of the definitions, each
reading `opL?` accepts of those before it. -/
def lazyOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (a : Expr) : List OpL :=
  defs.foldl (addOps θ O R defs Ls (neededBy defs a)) []

theorem opsL?_lazyOps (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) (a : Expr) : opsL? θ O R defs Ls (lazyOps θ O R defs Ls a) = true := by
  have step : ∀ (cs : List OpL), (∀ c ∈ cs, (!θ.recs c.1) = true) → ∀ (acc : List OpL), opsL? θ O R defs Ls acc = true →
      opsL? θ O R defs Ls (cs.foldl (fun acc c => if opL? θ O R defs Ls acc c then c :: acc else acc) acc) = true := by
    intro cs
    induction cs with
    | nil => exact fun _ acc h => h
    | cons c cs ih =>
      intro hr acc h
      rw [List.foldl_cons]
      apply ih fun c' hc' => hr c' (.tail _ hc')
      split
      · rename_i hc; simp only [opsL?, hc, hr c (.head _), h, Bool.and_self]
      · exact h
  have outer : ∀ (qs : List (_root_.String × List _root_.String × Expr)) (acc : List OpL), opsL? θ O R defs Ls acc = true →
      opsL? θ O R defs Ls (qs.foldl (addOps θ O R defs Ls (neededBy defs a)) acc) = true := by
    intro qs
    induction qs with
    | nil => exact fun acc h => h
    | cons q qs ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      unfold addOps
      split
      · rename_i hq
        simp only [Bool.and_eq_true] at hq
        refine step _ (fun c hc => ?_) _ h
        obtain ⟨ds, -, hc'⟩ := List.mem_flatMap.1 hc
        obtain ⟨rd, -, rfl⟩ := List.mem_map.1 hc'
        exact hq.2
      · exact h
  exact outer defs [] rfl

/-- An argument that is no operator, read at a depth of at least `1`: ref passes it as an expression, `den` as that
expression's meaning. -/
theorem arg_lazy {O' w n} (hw : w.defs = Δ) {ρ : Env} {ρ' : Scope U} {a : Expr}
    (hn : ∀ g, a = .name g → ∃ d' ρ₀ e, (ρ.lookup g <|> Δ.lookup g) = some (.expr d' ρ₀) ∧ ρ'.lookup g = some (.exp e))
    (hl : ∀ ps b, a ≠ .lambda ps b) :
    (tie O' w n).arg ρ a = .expr a ρ ∧ ∀ args, M.denArgs ρ' (a :: args) = .exp (M.den ρ' a) :: M.denArgs ρ' args := by
  cases a with
  | name g =>
    obtain ⟨d', ρ₀, e, h1, h2⟩ := hn g rfl
    exact ⟨arg_name_expr hw h1 (by intros; nofun), fun args => denArgs_cons_name_exp h2 args⟩
  | lambda ps b => exact absurd rfl (hl ps b)
  | _ => exact ⟨by simp [Ctx.arg], fun args => by simp [denArgs]⟩

theorem lazyPs_mem : ∀ {ps : List _root_.String} {ds : List _root_.Nat} {t : _root_.String × _root_.Nat},
    t ∈ lazyPs ps ds → t.1 ∈ ps
  | p :: ps, k :: ds, t, h => by
    unfold lazyPs at h
    split at h
    · exact .tail _ (lazyPs_mem h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact .head _
      · exact .tail _ (lazyPs_mem h)
  | [], _, _, h => by simp [lazyPs] at h
  | _ :: _, [], _, h => by simp [lazyPs] at h

/-- A call's parameters bound to its arguments as ref binds them and `den` does, in the module's scope `Δ₀` (`hb`): an
argument read at depth `0` is an expression of the fragment, one read at a greater depth is a definition `EnvRep` knows
nothing of (`hide`), and an `LRep` where ref evaluates it. -/
theorem callEnv (hw : w.defs = Δ) {K N n : _root_.Nat} {Om Rm : List _root_.String} {Δ₀ : Scope U}
    (hb : EnvRep M ι θ Δ w N Om Rm [] Δ₀) {O R : List _root_.String} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ (ps : List _root_.String) (ds : List _root_.Nat) (args : List Expr), ps.Nodup → ps.length = ds.length →
      args.length = ds.length → (∀ p ∈ ps, p ∉ reserved ∧ p ∉ Om ∧ p ∉ Rm) →
      (∀ p ∈ args.zip ds, ArgLRep M ι θ Δ w K N O R ρ ρ' p.1 p.2) →
      EnvRep M ι θ Δ w N Om ((lazyPs ps ds).map (·.1) ++ Rm) (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ [])
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀) ∧
      (∀ x, x ∉ ps → (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ []).lookup x = none ∧
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀).lookup x = Δ₀.lookup x) ∧
      (∀ p ∈ lazyPs ps ds, ∃ a, (ps.zip (args.map ((tie Oracle.exec w n).arg ρ)) ++ []).lookup p.1 = some (.expr a ρ) ∧
        (M.bindParams ps (M.denArgs ρ' args) ++ Δ₀).lookup p.1 = some (.exp (M.den ρ' a)) ∧
        ArgLRep M ι θ Δ w K N O R ρ ρ' a (p.2 + 1)) := by
  intro ps
  induction ps with
  | nil =>
    intro ds args _ hl1 hl2 _ _
    obtain rfl : ds = [] := List.length_eq_zero_iff.1 hl1.symm
    obtain rfl : args = [] := List.length_eq_zero_iff.1 hl2
    exact ⟨by simpa [lazyPs, bindParams, denArgs] using hb, fun x _ => by simp [bindParams, denArgs], by simp [lazyPs]⟩
  | cons p ps ih =>
    intro ds args hnd hl1 hl2 hp ha
    obtain ⟨d, ds, rfl⟩ : ∃ d ds', ds = d :: ds' := by
      cases ds with
      | nil => simp at hl1
      | cons d ds => exact ⟨d, ds, rfl⟩
    obtain ⟨a, args, rfl⟩ : ∃ a args', args = a :: args' := by
      cases args with
      | nil => simp at hl2
      | cons a args => exact ⟨a, args, rfl⟩
    obtain ⟨hpn, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hrt, hlk, hlz⟩ := ih ds args hnd' (by simpa using hl1) (by simpa using hl2)
      (fun q hq => hp q (.tail _ hq)) (fun t ht => ha t (.tail _ ht))
    have hA := ha (a, d) (List.mem_cons_self ..)
    obtain ⟨hp0, hpO, hpR⟩ := hp p (.head _)
    have lazy_mem : ∀ t ∈ lazyPs ps ds, t.1 ∈ ps := fun t ht => lazyPs_mem ht
    have hpR' : p ∉ (lazyPs ps ds).map (·.1) ++ Rm := fun hm => by
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm; exact hpn (lazy_mem t ht)
      · exact hpR hm
    simp only [List.map_cons, List.zip_cons_cons, List.cons_append]
    by_cases hd : d = 0
    · subst hd
      obtain ⟨hc, hl⟩ := hA.1 rfl
      rw [arg_expr' (O' := Oracle.exec) (n := n) hw hr (fun _ _ _ => hc) hl, denArgs_cons' hr (fun _ _ _ => hc) hl args,
        bindParams_cons_exp]
      have hz : lazyPs (p :: ps) (0 :: ds) = lazyPs ps ds := by simp [lazyPs]
      rw [hz]
      refine ⟨.expr hp0 hpR' hc hr hrt, fun x hx => ?_, fun t ht => ?_⟩
      · have hne : (x == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (List.mem_cons_self ..)
        have := hlk x (fun h => hx (.tail _ h))
        simpa [List.lookup, hne] using this
      · obtain ⟨a', h1, h2, h3⟩ := hlz t ht
        have hne : (t.1 == p) = false := by rw [beq_eq_false_iff_ne]; intro h; exact hpn (h ▸ lazy_mem t ht)
        exact ⟨a', by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2, h3⟩
    · obtain ⟨hnm, hlam, -⟩ := hA.2 hd
      obtain ⟨e1, e2⟩ := arg_lazy (O' := Oracle.exec) (n := n) hw hnm hlam
      rw [e1, e2 args, bindParams_cons_exp]
      have hz : lazyPs (p :: ps) (d :: ds) = (p, d - 1) :: lazyPs ps ds := by simp [lazyPs, hd]
      rw [hz]
      refine ⟨?_, fun x hx => ?_, fun t ht => ?_⟩
      · exact .hide (x := p) (d := a) (ρ₀ := ρ) (u := M.den ρ' a) hp0 hpO hrt
      · have hne : (x == p) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; exact hx (List.mem_cons_self ..)
        have := hlk x (fun h => hx (.tail _ h))
        simpa [List.lookup, hne] using this
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨a, by simp [List.lookup], by simp [List.lookup], by rw [show d - 1 + 1 = d by omega]; exact hA⟩
        · obtain ⟨a', h1, h2, h3⟩ := hlz t ht
          have hne : (t.1 == p) = false := by rw [beq_eq_false_iff_ne]; intro h; exact hpn (h ▸ lazy_mem t ht)
          exact ⟨a', by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2, h3⟩

section Walk
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- `<<e1, ..., en>>[a]` of what `tupleAt?` reads: ref's value is the element at `a`, an `LRep` of depth `d`. -/
theorem lazyE_tuple_rep (h : M.Axioms) (hι : M.Fresh ι) {d n K N : _root_.Nat} {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : tupleAt? θ O R d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨bs, rfl⟩ : ∃ bs, f = .op "<<>>" bs := by
    unfold tupleAt? at ht; split at ht <;> simp_all
  simp only [tupleAt?, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨cbs, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.op "<<>>" bs, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.op "<<>>" bs) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.op "<<>>" bs) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  have hlt : (tie Oracle.exec w j').lookup ρ "<<>>" = none := by rw [lookup_eq, hw, t1]
  simp only [Ctx.eval] at e5'
  rcases op_shape (tie Oracle.exec w j') (σ := σ) (args := bs) hlt (by decide) with
    e1' | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1'] at e5'
  have rb : ∀ b ∈ bs, ∀ vb, (tie Oracle.exec w j').ev σ ρ b = .ok vb → LRep M ι w K d vb (M.den ρ' b m) :=
    fun b hb vb eb => lazyB_rep hw hv hE h hι d j' K N hs hr (by omega) hKN (cbs b hb) eb
  obtain ⟨vs', e6, e7⟩ := strictOp_vals (by decide) e5' fun b hb vb eb => (rb b hb vb eb).force _
  have er : v₁ = Manyanlib.Ref.tuple vs' := by
    unfold Ctx.strict at e7; simp only [pure, Except.pure] at e7; exact (Except.ok.inj e7).symm
  subst er
  obtain ⟨hlen, hget⟩ := mapM_getElem e6
  unfold Manyanlib.Ref.tuple at e4
  refine app_keyed_lrep h hι (fun p hp => ?_) (fun p hp => ?_) ra e4
  · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    rw [← e]; exact ⟨(rep_int (M := M) (ι := ι) _).1, (rep_int (M := M) (ι := ι) _).2.1⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < vs'.length := by simpa using hi
    have hib : i < bs.length := hlen ▸ hi'
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ofVal_int]
    rw [den_coreOp (show "<<>>" ∈ coreOps by decide) t2]
    show LRep M ι w K d vs'[i] (M.fapply (M.tuple (bs.map fun b => M.den ρ' b m)) (M.ofInt ((i + 1 : _root_.Nat) : _root_.Int)))
    rw [tuple_eq h, show (((i + 1 : _root_.Nat) : _root_.Int)) = (i : _root_.Int) + 1 by omega, seqOf_apply h (by simpa using hib)]
    simp only [List.getElem_map]
    exact rb bs[i] (List.getElem_mem hib) vs'[i] (hget i hib)

/-- `[a1 |-> e1, ..., an |-> en][a]` of what `recordAt?` reads: ref's value is the field at `a`, an `LRep` of depth `d`. -/
theorem lazyE_record_rep (h : M.Axioms) (hι : M.Fresh ι) {d n K N : _root_.Nat} {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : recordAt? θ O R d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨fs, rfl⟩ : ∃ fs, f = .record fs := by
    unfold recordAt? at ht; split at ht <;> simp_all
  simp only [recordAt?, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨cfs, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.record fs, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.record fs) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.record fs) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  simp only [Ctx.eval] at e5'
  obtain ⟨g, eg, e6⟩ := bind_ok e5'
  obtain ⟨vs', evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
    (f := fun fe => part ((tie Oracle.exec w j').ev σ ρ fe.2)) eg
  obtain ⟨hlen, hget⟩ := mapM_getElem evs
  have hk : ∀ p ∈ (fs.map fun fe => Val.str fe.1).zip vs', Ground p.1 ∧ M.Wf ι p.1 := fun p hp => by
    obtain ⟨f, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
    rw [← e]; exact ⟨.str _, by rw [Wf] <;> simp⟩
  have nd := mkFcn_nodup h hι rfl hk e6
  obtain rfl := mkFcn_fcn e6
  have hkeys : (((fs.map fun fe => Val.str fe.1).zip vs').map fun p => M.ofVal ι p.1) = fs.map fun fe => M.str fe.1 := by
    rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp [hlen])]
    simp
  rw [hkeys] at nd
  refine app_keyed_lrep h hι hk (fun p hp => ?_) ra e4
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hi' : i < fs.length := by simpa [hlen] using hi
  simp only [List.getElem_zip, List.getElem_map, ofVal_str]
  simp only [den]
  rw [record_fapply h nd hi']
  exact lazyB_rep hw hv hE h hι d j' K N hs hr (by omega) hKN (cfs _ (List.getElem_mem hi')) (soft_ok (hget i hi'))

/-- `[x \in S |-> e][a]` of what `fcnAt?` reads: ref's value is the function's at `a`, an `LRep` of depth `d`. -/
theorem lazyE_fcnat_rep (h : M.Axioms) (hι : M.Fresh ι) {d n K N : _root_.Nat} {O R : List _root_.String}
    {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {f a : Expr} {v : Val} (hnK : n ≤ K) (hKN : K ≤ N) (ht : fcnAt? θ O R d f a = true)
    (ev : (tie Oracle.exec w n).ev σ ρ (.op "app" [f, a]) = .ok v) : LRep M ι w K d v (M.den ρ' (.op "app" [f, a]) m) := by
  obtain ⟨x, s, b, rfl⟩ : ∃ x s b, f = .bind .fcn x s b := by
    unfold fcnAt? at ht; split at ht <;> simp_all
  simp only [fcnAt?, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
  obtain ⟨⟨⟨⟨cs, hx⟩, hxR⟩, hb⟩, ca⟩ := ht
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine LRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [.bind .fcn x s b, a]) hl (by decide) with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · exact absurd h' (by decide)
  · rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  obtain ⟨vs, e2, e3⟩ := strictOp_app e5
  obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
  have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
  have ra := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ca) ea
  simp only [List.map_cons, List.map_nil]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
    | succ j' => exact ⟨j', rfl⟩
  change Val.canon <$> (tie Oracle.exec w j').eval σ ρ (.bind .fcn x s b) = .ok vf at ef
  rcases e5' : (tie Oracle.exec w j').eval σ ρ (.bind .fcn x s b) with _ | v₁
  · rw [e5'] at ef; cases ef
  rw [e5'] at ef; cases ef
  simp only [Ctx.eval] at e5'
  obtain ⟨S, eS, e6⟩ := bind_ok e5'
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have rS := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound cs) es
  rw [force_ground _ rS.1] at ef; cases ef
  obtain ⟨gS, wS, eS'⟩ := rS
  cases gS with
  | @set l gl =>
    have hl' : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
    unfold Ctx.binder at e6
    simp only at e6
    obtain ⟨g, eg, e7⟩ := bind_ok e6
    obtain ⟨hk, hv'⟩ := mapM_pair eg
    obtain rfl := mkFcn_fcn e7
    have hkg : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
    refine app_keyed_lrep h hι (fun p hp => hl' _ (hkg p hp)) (fun p hp => ?_) ra e4
    simp only [den]
    rw [Fcn_apply h (by rw [eS', ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem (hkg p hp))]
    exact lazyB_rep hw hv hE h hι d j' K N hs (.val hx hxR ⟨(hl' _ (hkg p hp)).1, (hl' _ (hkg p hp)).2, rfl⟩ hr) (by omega) hKN hb
      (soft_ok (hv' p hp))
  | _ =>
    simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e6

/-- Where ref evaluates an expression `lazyE?` accepts, at depth `n`, its value is an `LRep` of depth `d`, standing
for the expression's meaning, in every model; the definitions it names (`Ls`) are as `hD` has them. -/
theorem lazyE_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {Os : List OpL} :
    ∀ (e : Expr) (d n K N : _root_.Nat) {O R : List _root_.String} {σ : St} {m : Moment U}, StRep M ι σ m →
      ∀ {ρ : Env} {ρ' : Scope U}, EnvRep M ι θ Δ w N O R ρ ρ' →
      (∀ p ∈ Ls, ∀ n σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ ρ (.name p.1) = .ok v →
        LRep M ι w K p.2 v (M.den ρ' (.name p.1) m)) →
      (Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ Δ w N Δ₀ Os ∧ CallInv M Δ Ls Os ρ ρ' Δ₀) →
      ∀ {v : Val}, n ≤ K → K ≤ N → lazyE? θ O R Ls Os d e = true → (tie Oracle.exec w n).ev σ ρ e = .ok v →
      LRep M ι w K d v (M.den ρ' e m)
  | e, d, n, K, N, O, R, σ, m, hs, ρ, ρ', hr, hD, hI, v, hnK, hKN, hl, ev => by
    rw [lazyE?.eq_def] at hl
    simp only [Bool.or_eq_true] at hl
    rcases hl with hb | hl
    · exact lazyB_rep hw hv hE h hι d n K N hs hr hnK hKN hb ev
    · revert hl ev
      cases he : e with
      | name x =>
        intro ev hl
        obtain ⟨p, hp, hx⟩ := List.any_eq_true.1 hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact hD p hp n σ m hnK hs v ev
      | except f us =>
        intro ev hl
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hl
        obtain ⟨hf, hus⟩ := hl
        obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
        refine LRep.canon h ?_
        clear ev
        have ihj : ∀ e' v', core? θ O R e' = true → (tie Oracle.exec w j).ev σ ρ e' = .ok v' →
            Rep M ι v' (M.den ρ' e' m) := fun e' v' ce ev' => ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ce) ev'
        simp only [Ctx.eval] at e5
        obtain ⟨F, eF, ev'⟩ := bind_ok e5
        clear e5
        obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
        have rF := lazyE_rep h hι f d j K N hs hr hD hI (by omega) hKN hf eF₀
        rw [rF.force] at ef; cases ef
        simp only [den, denUpdates_eq]
        clear eF eF₀ he
        generalize M.den ρ' f m = u at rF
        induction us generalizing F u with
        | nil => cases ev'; exact rF
        | cons q us ihu =>
          rw [List.foldlM_cons] at ev'
          obtain ⟨F', e1, ev'⟩ := bind_ok ev'
          obtain ⟨ks, eks, e1⟩ := bind_ok e1
          have hq := hus q (.head _)
          obtain ⟨⟨⟨hne, hk⟩, hcq⟩, hval⟩ := hq
          have ⟨gk, hk'⟩ := mapM_rep (g := fun k => M.den ρ' k m) (f := (tie Oracle.exec w j).ev σ ρ)
            (fun k hk0 v' e' => ihj k v' (hk k hk0) e') eks
          rcases ks with _ | ⟨k1, ks1⟩
          · exact absurd (List.map_eq_nil_iff.1 hk') hne
          have hE : ∀ (old : Val) (r : Val), part ((tie Oracle.exec w j).ev σ (("@", .val old) :: ρ) q.2) = .ok r →
              Rep M ι r (M.den ρ' q.2 m) := fun old r e' => ihj q.2 r hcq (valE_ev hval (soft_ok e'))
          have rF' := LRep.update h hι hw (K := K) (n := j) (by omega) hr
            (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2 m)
            (fun old _ _ r e' => by rw [den_valE hval]; exact hE old r e')
            (fun _ old _ _ r e' => .ground (by rw [den_valE hval]; exact hE old r e')) d (k1 :: ks1) F F' u gk rF e1
          rw [List.map_cons, List.foldl_cons, List.map_map]
          rw [← hk'] at rF'
          exact ihu (fun q' hq' => hus q' (.tail _ hq')) F' ev' _ rF'
      | op o args =>
        intro ev hl
        simp only [Bool.or_eq_true] at hl
        rcases hl with hcall | hl
        · -- a call of an operator of `Os`
          obtain ⟨q, hmem, hq⟩ := List.any_eq_true.1 hcall
          simp only [Bool.and_eq_true, beq_iff_eq] at hq
          obtain ⟨⟨⟨hqo, hrd⟩, hlen⟩, harg⟩ := hq
          rcases hI0 : hI with hnil | ⟨Δ₀, hOs, hρ, hLe⟩
          · rw [hnil] at hmem; cases hmem
          obtain ⟨hn1, hn2⟩ := hρ _ hmem
          obtain ⟨q1, ds, rd⟩ := q
          simp only at hqo hrd hlen
          subst hqo hrd
          refine hOs _ hmem K n σ m O R ρ ρ' args hr hn1 hn2 hlen.symm ?_ hnK hKN hs v ev
          intro p hp
          have hp' := List.all_eq_true.1 harg ⟨p, hp⟩ (List.mem_attach _ _)
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq] at hp'
          rcases hp' with ⟨⟨h0, hco⟩, hlo⟩ | ⟨⟨hk, hla⟩, hle⟩
          · exact ⟨fun _ => ⟨core?_sound hco, hlo⟩, fun hk => absurd h0 hk⟩
          · refine ⟨fun h0' => absurd h0' hk, fun _ => ⟨?_, ?_, ?_⟩⟩
            · intro g hg
              rw [hg] at hla
              simp only [lazyArg?, List.any_eq_true, beq_iff_eq] at hla
              obtain ⟨q, hq, rfl⟩ := hla
              exact hLe q hq
            · intro ps b hb
              rw [hb] at hla
              simp [lazyArg?] at hla
            · intro n' σ' m' hn' hs' v' ev'
              have hsz : sizeOf p.1 < sizeOf args := List.sizeOf_lt_of_mem (List.of_mem_zip hp).1
              exact lazyE_rep h hι p.1 (p.2 - 1) n' K N hs' hr hD hI (by omega) hKN hle ev'
        rcases args with _ | ⟨f, _ | ⟨a, _ | ⟨c, rest⟩⟩⟩ <;> try simp at hl
        · -- `DOMAIN f` of a function at depth `1` or `2`
          obtain ⟨⟨rfl, hd0⟩, hf⟩ := hl
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          refine LRep.canon h (LRep.of_setRep ?_)
          have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
          have hl : (tie Oracle.exec w j).lookup ρ "DOMAIN" = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          have hop : (tie Oracle.exec w j).op σ ρ "DOMAIN" [f] = Ctx.op.strictOp (tie Oracle.exec w j) σ ρ "DOMAIN" [f] := by
            unfold Ctx.op; rw [hl]; rfl
          rw [hop] at e5
          have rf : ∀ vf, (tie Oracle.exec w j).ev σ ρ f = .ok vf → ∃ k, LRep M ι w K k vf (M.den ρ' f m) := fun vf ef => by
            rcases hf with hf | hf
            · exact ⟨1, lazyE_rep h hι f 1 j K N hs hr hD hI (by omega) hKN hf ef⟩
            · exact ⟨2, lazyE_rep h hι f 2 j K N hs hr hD hI (by omega) hKN hf ef⟩
          obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => by
            simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨k, rk⟩ := rf vb eb
            exact rk.force _
          obtain ⟨vf, ef, rfl⟩ := mapM_one e2
          have e4 : (tie Oracle.exec w j).strict1 "DOMAIN" vf = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
          obtain ⟨k, rk⟩ := rf vf ef
          have hdm : M.den ρ' (.op "DOMAIN" [f]) m = M.DOMAIN (M.den ρ' f m) := by
            rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]; rfl
          rw [hdm]
          exact LRep.domain h rk e4
        by_cases hin : o = "\\in" ∨ o = "\\notin"
        · -- `f \in a` and `f \notin a` of a set kept unevaluated, or written out
          have hl' : core? θ O R f = true ∧ lazyE? θ O R Ls Os 1 a = true := by
            rcases hin with rfl | rfl <;> simpa using hl
          obtain ⟨ha, hb⟩ := hl'
          have hoc : o ∈ coreOps := by rcases hin with rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h (.ground ?_)
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl2 : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [f, a]) hl2 hoc with
            e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
          rotate_left
          · rcases hin with rfl | rfl <;> exact absurd h' (by decide)
          · rcases hin with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
          · rcases hin with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
          rw [e1] at e5
          have rS : ∀ vS, (tie Oracle.exec w j).ev σ ρ a = .ok vS → LRep M ι w K 1 vS (M.den ρ' a m) := fun vS eS =>
            lazyE_rep h hι a 1 j K N hs hr hD hI (by omega) hKN hb eS
          obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases hin with rfl | rfl <;> decide) e5 fun b hb' vb eb => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
            rcases hb' with rfl | rfl
            · exact force_ground _ (ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) eb).1
            · exact (rS vb eb).force _
          obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
          obtain ⟨ga, wa, ea'⟩ := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) ea
          have mS := (rS vS eS).memRep h hι
          rcases hin with rfl | rfl
          · rw [strict_in] at e3
            obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
            refine rep_of_holds (isBool_mem h) ?_
            show M.holds (M.mem _ _) ↔ _
            rw [ea']; exact (mS j (by omega) va b ga wa eb).symm
          · rw [strict_notin] at e3
            rcases eb : (tie Oracle.exec w j).mem va vS with _ | b
            · rw [eb] at e3; cases e3
            rw [eb] at e3; cases e3
            refine rep_of_holds isBool_not ?_
            show M.holds (M.not (M.mem _ _)) ↔ _
            rw [holds_not, ea', ← mS j (by omega) va b ga wa eb]; cases b <;> simp
        by_cases ho : o = "app"
        · subst ho
          simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hl
          by_cases ht : tupleAt? θ O R d f a = true
          · exact lazyE_tuple_rep hw hv hE h hι hs hr hnK hKN ht ev
          by_cases hc : recordAt? θ O R d f a = true
          · exact lazyE_record_rep hw hv hE h hι hs hr hnK hKN hc ev
          by_cases hfa : fcnAt? θ O R d f a = true
          · exact lazyE_fcnat_rep hw hv hE h hι hs hr hnK hKN hfa ev
          obtain ⟨hf, ha⟩ := ((hl.resolve_right hfa).resolve_right hc).resolve_right ht
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h ?_
          have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
          have hl : (tie Oracle.exec w j).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
          rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [f, a]) hl (by decide) with
            e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
          rotate_left
          · exact absurd h' (by decide)
          · rcases h' with h' | h' <;> exact absurd h' (by decide)
          · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
          rw [e1] at e5
          obtain ⟨vs, e2, e3⟩ := strictOp_app e5
          obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
          have e4 : (tie Oracle.exec w j).app vf va = .ok v₀ := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
          have ra := (lazyE_rep h hι a 0 j K N hs hr hD hI (by omega) hKN ha ea).rep
          have rf := lazyE_rep h hι f (d + 1) j K N hs hr hD hI (by omega) hKN hf ef
          simp only [List.map_cons, List.map_nil]
          exact LRep.app h hι rf (by omega) ra e4
        by_cases hco : o = "/\\" ∨ o = "\\/" ∨ o = "=>"
        · rw [if_neg ho, if_pos (by rcases hco with rfl | rfl | rfl <;> simp)] at hl
          obtain ⟨ha, hb⟩ := hl
          have hoc : o ∈ coreOps := by rcases hco with rfl | rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h (.ground ?_)
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          have e1 : (tie Oracle.exec w j).op σ ρ o [f, a] =
              .bool <$> connective o ((tie Oracle.exec w j).ev σ ρ f >>= asBool) ((tie Oracle.exec w j).ev σ ρ a >>= asBool) := by
            unfold Ctx.op; rw [hl]; rcases hco with rfl | rfl | rfl <;> rfl
          rw [e1] at e5
          obtain ⟨r, ec, rfl⟩ := bool_map_ok e5
          have side : ∀ d, sizeOf d < sizeOf f + sizeOf a + 3 → lazyE? θ O R Ls Os 0 d = true → ∀ b', ((tie Oracle.exec w j).ev σ ρ d >>= asBool) = .ok b' →
              M.den ρ' d m = if b' then M.TRUE else M.FALSE := fun d hsz hd b' eb => by
            rcases ed : (tie Oracle.exec w j).ev σ ρ d with _ | vd
            · rw [ed] at eb; cases eb
            rw [ed] at eb; simp only [bind, Except.bind] at eb
            cases asBool_ok eb
            rw [((lazyE_rep h hι d 0 j K N hs hr hD hI (by omega) hKN hd ed).rep).2.2, ofVal_bool]
          exact rep_ofBool (connective_rep (by simpa using hco) (side f (by omega) ha) (side a (by omega) hb) ec)
        · rw [if_neg ho, if_neg (by simpa [or_assoc] using hco), if_neg (by simpa using hin)] at hl
          obtain ⟨ho2, hab⟩ := hl
          have hoc : o ∈ coreOps := by rcases ho2 with rfl | rfl <;> simp [coreOps]
          obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
          refine LRep.canon h ?_
          have ⟨l1, l2⟩ := hr.lookup_core hoc
          have hl : (tie Oracle.exec w j).lookup ρ o = none := by rw [lookup_eq, hw, l1]
          simp only [Ctx.eval] at e5
          rw [den_coreOp hoc l2]
          simp only [List.map_cons, List.map_nil]
          rw [op_eq _ hl ho2] at e5
          refine .ground ?_
          split at e5
          · rename_i hs'
            cases Expr.eq_of_same f hs'
            cases e5
            rcases ho2 with rfl | rfl
            · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
            · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
          rename_i hns
          have hab' : (lazyE? θ O R Ls Os 0 f = true ∧ lazyE? θ O R Ls Os 0 a = true) ∨
              ((hasE? f = true ∧ emptyE a = true) ∨ (emptyE f = true ∧ hasE? a = true)) := by
            rcases hab with ((hh | hh) | hh) | hh
            · exact absurd hh.1 hns
            · exact .inl hh
            · exact .inr (.inl hh)
            · exact .inr (.inr hh)
          replace e5 := predicate_ok e5
          rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ ρ f)) (operand o ((tie Oracle.exec w j).ev σ ρ a))
            (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
          · rw [e2] at e5
            rcases ea : operand o ((tie Oracle.exec w j).ev σ ρ f) with _ | va
            · rw [ea] at e5; cases e5
            rcases eb : operand o ((tie Oracle.exec w j).ev σ ρ a) with _ | vb
            · rw [ea, eb] at e5; cases e5
            rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
            rcases hab' with ⟨ha, hb⟩ | hse
            · have ra := (lazyE_rep h hι f 0 j K N hs hr hD hI (by omega) hKN ha (operand_ok_iff.1 ea)).rep
              have rb := (lazyE_rep h hι a 0 j K N hs hr hD hI (by omega) hKN hb (operand_ok_iff.1 eb)).rep
              rw [mapM_force (tie Oracle.exec w j) (by simp; exact ⟨ra.1, rb.1⟩)] at e5
              have := strict_rep h hι rfl hoc (by simp; exact ⟨⟨ra.1, ra.2.1⟩, rb.1, rb.2.1⟩) e5
              simp only [List.map] at this ⊢; rw [ra.2.2, rb.2.2]; exact this
            · -- a set with an element against `{}`: ref finds them apart, and every model does
              have hc : ∀ o ∈ coreOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
                rw [hw]; exact (hr.lookup_core ho).1
              have l3 := (hr.lookup_core (show "{}" ∈ coreOps by decide)).2
              have key : 2 ≤ j ∧ ((∃ x l, va = .set (x :: l) ∧ vb = .set []) ∨ ∃ x l, va = .set [] ∧ vb = .set (x :: l)) ∧
                  ¬ M.holds (M.eq (M.den ρ' f m) (M.den ρ' a m)) := by
                rcases hse with ⟨hf, he⟩ | ⟨he, hf⟩
                · obtain rfl := emptyE_eq he
                  obtain ⟨h2, hx, u, hu⟩ := hasE_rep h hw hf hr (operand_ok_iff.1 ea)
                  obtain rfl := ev_empty hc (operand_ok_iff.1 eb)
                  refine ⟨h2, .inl ?_, fun hq => ?_⟩
                  · match va, hx with | .set (x :: l), _ => exact ⟨x, l, rfl, rfl⟩
                  · rw [den_coreOp (show "{}" ∈ coreOps by decide) l3] at hq
                    rw [holds_eq.1 hq] at hu
                    exact absurd ((holds_mem_enum h).1 hu) (by simp)
                · obtain rfl := emptyE_eq he
                  obtain ⟨h2, hx, u, hu⟩ := hasE_rep h hw hf hr (operand_ok_iff.1 eb)
                  obtain rfl := ev_empty hc (operand_ok_iff.1 ea)
                  refine ⟨h2, .inr ?_, fun hq => ?_⟩
                  · match vb, hx with | .set (x :: l), _ => exact ⟨x, l, rfl, rfl⟩
                  · rw [den_coreOp (show "{}" ∈ coreOps by decide) l3] at hq
                    rw [← holds_eq.1 hq] at hu
                    exact absurd ((holds_mem_enum h).1 hu) (by simp)
              obtain ⟨hj2, hv, hne⟩ := key
              have heq : (tie Oracle.exec w j).eq va vb = .ok false := by
                rcases hv with ⟨x, l, rfl, rfl⟩ | ⟨x, l, rfl, rfl⟩
                · exact (eq_set_empty hj2).1
                · exact (eq_set_empty hj2).2
              have hf : ∀ v ∈ [va, vb], (tie Oracle.exec w j).force v = pure v := fun v hv' => by
                rcases hv with ⟨x, l, rfl, rfl⟩ | ⟨x, l, rfl, rfl⟩ <;>
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv' <;> rcases hv' with rfl | rfl <;> exact force_set
              rw [mapM_forced _ hf] at e5
              simp only [pure, Except.pure, bind, Except.bind] at e5
              rcases ho2 with rfl | rfl
              · rw [strict_eq, heq] at e5; cases e5
                show Rep M ι (.bool false) (M.eq _ _)
                exact rep_of_holds isBool_eq (by simp only [Bool.false_eq_true, iff_false]; exact hne)
              · rw [strict_ne, heq] at e5; cases e5
                show Rep M ι (.bool true) (M.not (M.eq _ _))
                exact rep_of_holds isBool_not (by rw [holds_not]; exact ⟨fun _ => rfl, fun _ => hne⟩)
          · rw [e2] at e5; cases e5
      | letIn x ps b body =>
        intro ev hl
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, List.contains_eq_any_beq,
          List.any_eq_true, beq_iff_eq, Bool.not_eq_true] at hl
        obtain ⟨⟨⟨⟨⟨hps, hxr⟩, hxO⟩, hxL⟩, hxOs⟩, hk⟩ := hl
        obtain rfl : ps = [] := List.isEmpty_iff.1 hps
        obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
        refine LRep.canon h ?_
        simp only [Ctx.eval, List.isEmpty_nil, ite_true] at e5
        rw [show M.den ρ' (.letIn x [] b body) = M.den ((x, .exp (M.den ρ' b)) :: ρ') body by rw [den]; simp only [List.isEmpty_nil, ite_true]]
        have hxO' : x ∉ O := fun hx => by simpa using List.any_eq_false.1 hxO x hx
        have hr₂ := EnvRep.hide (x := x) (d := b) (ρ₀ := ρ) (u := M.den ρ' b) (by simpa using hxr) hxO' hr
        have hI₂ : ∀ k, Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ Δ w N Δ₀ Os ∧
            CallInv M Δ ((x, k) :: Ls) Os ((x, .expr b ρ) :: ρ) ((x, .exp (M.den ρ' b)) :: ρ') Δ₀ := fun k => by
          rcases hI with h0 | ⟨Δ₀, hOs, hq, hl⟩
          · exact .inl h0
          refine .inr ⟨Δ₀, hOs, fun q hq' => ?_, fun p hp => ?_⟩
          · have hne : (q.1 == x) = false := by simpa using List.any_eq_false.1 hxOs q hq'
            simpa [List.lookup, hne] using hq q hq'
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨b, ρ, M.den ρ' b, by simp [List.lookup], by simp [List.lookup]⟩
            · have hne : (p.1 == x) = false := by simpa using List.any_eq_false.1 hxL p hp
              obtain ⟨d', ρ₀, e, h1, h2⟩ := hl p hp
              exact ⟨d', ρ₀, e, by simpa [List.lookup, hne] using h1, by simpa [List.lookup, hne] using h2⟩
        have key : ∀ k, lazyB? θ O R k b = true → lazyE? θ O (x :: R) ((x, k) :: Ls) Os d body = true →
            LRep M ι w K d v₀ (M.den ((x, .exp (M.den ρ' b)) :: ρ') body m) := fun k hb hbody => by
          refine lazyE_rep h hι body d j K N hs hr₂ (fun p hp n' σ' m' hn' hs' v' ev' => ?_) (hI₂ k) (by omega) hKN hbody e5
          rcases List.mem_cons.1 hp with rfl | hp
          · cases n' with
            | zero => exact absurd ev' ev_zero
            | succ i =>
              rw [ev_succ] at ev'
              simp only [Ctx.eval, lookup_eq, List.lookup, beq_self_eq_true, Option.some_or] at ev'
              obtain ⟨v₁, e₁, e₂⟩ := bind_ok ev'
              cases e₂
              rw [show M.den ((x, .exp (M.den ρ' b)) :: ρ') (.name x) m' = M.den ρ' b m' by simp [den, List.lookup]]
              exact (lazyB_rep hw hv hE h hι k i K N hs' hr (by omega) hKN hb e₁).canon h
          · have hb : (p.1 == x) = false := by simpa using List.any_eq_false.1 hxL p hp
            cases n' with
            | zero => exact absurd ev' ev_zero
            | succ i =>
              rw [ev_succ] at ev'
              simp only [Ctx.eval, lookup_eq, List.lookup, hb, Option.none_or] at ev'
              have := hD p hp (i + 1) σ' m' hn' hs' v' (by rw [ev_succ]; simpa only [Ctx.eval, lookup_eq] using ev')
              simpa only [den, List.lookup, hb] using this
        rcases hk with ⟨hb, hbody⟩ | ⟨hb, hbody⟩
        · exact key 1 hb hbody
        · exact key 2 hb hbody
      | _ => intro ev hl; simp at hl
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try rw [‹e = _›]
  all_goals try simp only [Expr.op.sizeOf_spec, Expr.except.sizeOf_spec, Expr.letIn.sizeOf_spec, List.cons.sizeOf_spec,
    List.nil.sizeOf_spec]
  all_goals try (have h2 := congrArg sizeOf ‹Expr.op _ _ = Expr.op _ _›
                 simp only [Expr.op.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] at h2)
  all_goals omega

omit hw hv hE in
/-- A value written out, of depth `d`, is what `Rep` has it. -/
theorem LRep.of_ground {K d : _root_.Nat} {v : Val} {u : U} (r : LRep M ι w K d v u) (g : Ground v) : Rep M ι v u := by
  cases r with
  | ground r => exact r
  | lazySet => cases g
  | lazyFcn => cases g

/-- The soundness of `lazyE?`: where it accepts an expression and ref's value of it is written out, the expression
means that value in every model. -/
theorem lazyE_sound (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)} {e : Expr}
    {d n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    {v : Val} (hn : n ≤ N) (hl : lazyE? θ O R Ls [] d e = true) (ev : (tie Oracle.exec w n).ev σ [] e = .ok v)
    (g : Ground v) : M.den ρ' e m = M.ofVal ι v :=
  ((lazyE_rep hw hv hE h hι e d n n N hs hr (fun p hp n' σ m => hD p hp n' n σ m) (.inl rfl) (Nat.le_refl _) hn hl ev).of_ground g).2.2

end Walk

/-- Each operator `opsL?` accepts is one of the module. -/
theorem opsL?_defs {θ : Kinds} {O R : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {Ls : List (_root_.String × _root_.Nat)} :
    ∀ {Os : List OpL}, opsL? θ O R defs Ls Os = true → ∀ q ∈ Os, q.1 ∈ defs.map (·.1)
  | [], _, q, hq => by cases hq
  | q₀ :: rest, h, q, hq => by
    simp only [opsL?, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [opL?] at h
      rcases hl : defs.lookup q.1 with _ | e
      · rw [hl] at h; cases h.1.1
      · exact List.mem_map.2 ⟨(q.1, e), mem_of_lookup hl, rfl⟩
    · exact opsL?_defs h.2 q hq

/-- The operators `opsL?` accepts are `OpsLRep`: each reads its body in the module's scope, by induction on the operators it
may call. -/
theorem opsLRep_of_check {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    {Ls : List (_root_.String × _root_.Nat)} (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs)
    (hΓw : ∀ p ∈ Γ, M.Wf ι p.2) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hE : EnabledOk M ι θ w.defs w) {N : _root_.Nat}
    (hLd : ∀ p ∈ Ls, p.1 ∈ defs.map (·.1)) (hD : DefsLRep M ι Γ defs w Ls)
    (hLe : ∀ p ∈ Ls, ∃ d' ρ₀ e, (([] : Env).lookup p.1 <|> w.defs.lookup p.1) = some (.expr d' ρ₀) ∧
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs).lookup p.1 = some (.exp e)) :
    ∀ Os : List OpL, opsL? θ (opsOf defs S) Rs defs Ls Os = true →
      OpsLRep M ι θ w.defs w N (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) Os := by
  intro Os
  induction Os with
  | nil => exact fun _ q hq => by cases hq
  | cons q rest ih =>
    intro hL
    have hLs := hL
    simp only [opsL?, Bool.and_eq_true, Bool.not_eq_true'] at hL
    obtain ⟨⟨hq, hrec⟩, hrest⟩ := hL
    have ih' := ih hrest
    intro q' hq'
    refine (List.mem_cons.1 hq').elim (fun e => ?_) (fun hq'' => ih' q' hq'')
    subst e
    intro K n σ m O R ρ ρ' args hr h1 h2 hlen hargs hnK hKN hs v ev
    obtain ⟨q1, ds, rd⟩ := q'
    simp only at h1 h2 hlen hargs ev ⊢
    simp only [opL?] at hq
    rcases hlk : defs.lookup q1 with _ | ⟨ps, body⟩
    · rw [hlk] at hq; cases hq
    rw [hlk] at hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, List.isEmpty_eq_false_iff, ne_eq] at hq
    obtain ⟨⟨⟨hps, hpl⟩, hnd⟩, hbody⟩ := hq
    have hmem : (q1, ps, body) ∈ defs := mem_of_lookup hlk
    obtain ⟨hlkΔ, G, hlkΔ₀, hG⟩ := mo.lookup_op (M := M) hmem hps hrec (M.constScope ι Γ ++ M.preludeScope)
    have hlkw : w.defs.lookup q1 = some (.op ps body []) := by rw [hwd, hlkΔ]
    have hΔ := (mo.defsRep (M := M) (ι := ι) hΓw (N := N)).congr fun x => (hwd x).symm
    have hb := EnvRep.nil (w := w) hΔ
    have hops : ∀ x ∈ opsOf defs S, x ∈ defs.map (·.1) := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact List.mem_map_of_mem (List.mem_filter.1 hq).1
    have hpar : ∀ p ∈ ps, p ∉ reserved ∧ p ∉ opsOf defs S ∧ p ∉ Rs := fun p hp =>
      ⟨((mo.hr _ hmem).2 p hp).1, fun ho => mo.hpa _ hmem p hp (hops p ho), ((mo.hr _ hmem).2 p hp).2⟩
    have hnp : ∀ x ∈ defs.map (·.1), x ∉ ps := fun x hx hxp => mo.hpa _ hmem x hxp hx
    obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
    refine LRep.canon h ?_
    obtain ⟨hrb, hlkb, hlzb⟩ := callEnv (K := K) (n := j) (w := w) (M := M) (ι := ι) (θ := θ) rfl hb hr ps ds args hnd
      (by simpa using hpl) hlen hpar hargs
    simp only [Ctx.eval] at e5
    have hlkc : (tie Oracle.exec w j).lookup ρ q1 = some (.op ps body []) := by
      rw [lookup_eq, h1]; simpa using hlkw
    unfold Ctx.op at e5
    rw [hlkc] at e5
    simp only [show (ps.length != args.length) = false by simp [hpl, hlen], Bool.false_eq_true, ↓reduceIte] at e5
    have hden : M.den ρ' (.op q1 args) = M.den (M.bindParams ps (M.denArgs ρ' args) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) body := by
      rw [den, h2, hlkΔ₀]; exact hG _
    rw [hden]
    refine lazyE_rep (w := w) rfl (by rw [hwv]; exact mo.hv) hE h hι body rd j K N hs hrb ?_ ?_ (by omega) hKN hbody e5
    · intro p hp n' σ' m' hn' hs' v' ev'
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, hl1, hl2, hA⟩ := hlzb p hp
        cases n' with
        | zero => exact absurd ev' ev_zero
        | succ i =>
          rw [ev_succ] at ev'
          simp only [Ctx.eval, lookup_eq, hl1, Option.some_or] at ev'
          obtain ⟨v₁, e₁, e₂⟩ := bind_ok ev'
          cases e₂
          rw [den_name_exp hl2]
          have := (hA.2 (Nat.succ_ne_zero _)).2.2 i σ' m' (by omega) hs' v₁ e₁
          rw [Nat.add_sub_cancel] at this
          exact this.canon h
      · obtain ⟨hn1, hn2⟩ := hlkb p.1 (hnp _ (hLd p hp))
        rw [ev_name_congr (ρ₂ := []) (by rw [hn1]; rfl)] at ev'
        rw [den_name_eq (ρ' := M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) hn2]
        exact hD p hp n' K σ' m' hn' hs' v' ev'
    · by_cases hr0 : rest = []
      · exact .inl hr0
      refine .inr ⟨_, ih', fun q'' hq'' => hlkb q''.1 (hnp _ (opsL?_defs hrest q'' hq'')), fun p hp => ?_⟩
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, hl1, hl2, -⟩ := hlzb p hp
        exact ⟨a, ρ, _, by rw [hl1]; rfl, hl2⟩
      · obtain ⟨hn1, hn2⟩ := hlkb p.1 (hnp _ (hLd p hp))
        obtain ⟨d', ρ₀, e, h1', h2'⟩ := hLe p hp
        exact ⟨d', ρ₀, e, by rw [hn1]; simpa using h1', by rw [hn2]; exact h2'⟩

/-! ## The headline: an assumption `lazyE?` reads -/

/-- The definitions `x == [i \in S |-> e]` (of `fcnE?`) and the recursive functions over `Nat` (`natRecL?`), the walk
reads, at depth `1`. -/
def lazyDefs (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  (defs.filter fun q => q.2.1.isEmpty && (fcnE? θ O R (.name q.1) || natRecL? θ O R q.1 q.2.2)).map fun q => (q.1, 1)

theorem defsL?_lazyDefs (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    defsL? θ O R defs (lazyDefs θ O R defs) = true := by
  simp only [defsL?, lazyDefs, List.all_eq_true, List.mem_map, List.mem_filter, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  rintro p ⟨q, ⟨hq, hp1, hp2⟩, rfl⟩
  refine .inr ⟨by omega, ?_⟩
  rcases hp2 with hp2 | hp2
  · exact .inl hp2
  · exact .inr (List.any_eq_true.2 ⟨q, hq, by simp [hp1, hp2]⟩)

/-- The definitions `lazyDefs` has are the module's, each an expression there, in ref's scope and the module's. -/
theorem lazyDefs_facts {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs O R : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (ι : _root_.String → U) :
    (∀ p ∈ lazyDefs θ O R defs, p.1 ∈ defs.map (·.1)) ∧
    ∀ p ∈ lazyDefs θ O R defs, ∃ d' ρ₀ e, (([] : Env).lookup p.1 <|> w.defs.lookup p.1) = some (.expr d' ρ₀) ∧
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs).lookup p.1 = some (.exp e) := by
  have key : ∀ p ∈ lazyDefs θ O R defs, ∃ d, (p.1, [], d) ∈ defs := by
    intro p hp
    simp only [lazyDefs, List.mem_map, List.mem_filter, Bool.and_eq_true] at hp
    obtain ⟨⟨y, ps, d⟩, ⟨hq, hq1, -⟩, rfl⟩ := hp
    obtain rfl : ps = [] := List.isEmpty_iff.1 hq1
    exact ⟨d, hq⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨d, hd⟩ := key p hp
    exact List.mem_map.2 ⟨_, hd, rfl⟩
  · obtain ⟨d, hd⟩ := key p hp
    obtain ⟨h1, Δ₀, h2, -⟩ := mo.lookup_def (M := M) hd (M.constScope ι Γ ++ M.preludeScope)
    exact ⟨d, [], _, by simp [hwd, h1], h2⟩

universe u in
/-- Where `ref model` finds an assumption of a module TRUE or FALSE, of such a configuration, and the checkers find
the module of the fragment and the assumption one `lazyE?` reads (functions kept unevaluated, applied, `EXCEPT`ed,
compared, as `model_assume_holds` has only of functions of the fragment), so does every model of TLAPS's axioms
where the constants are as ref has them, at the moment of no variables' values. -/
theorem model_assume_lazy {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {a : Expr} (ha : lazyE? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
        (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
          (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a) 0 a = true)
    {n : _root_.Nat} {b : Bool} (ev : ((tie Oracle.exec w n).ev .empty [] a >>= asBool) = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) ↔ b = true) := by
  intro V M hM ι hι
  have hΓw := (modOk?_sound hok).wf hM hι
  obtain ⟨hv, hwd⟩ := mkWorld_defs h3 hsub hw hord
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have mo := modOk?_sound hok
  have hD := defsLRep_of_check (Ls := lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
    (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) hM hι mo hΓw hwd hv (enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2) (defsL?_lazyDefs θ _ Rs _)
  have hr := EnvRep.nil (N := n) (w := w) ((mo.defsRep hΓw).congr fun x => (hwd x).symm)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hv]; exact mo.hv
  have hE : EnabledOk M ι θ w.defs w := enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2
  obtain ⟨hLd, hLe⟩ := lazyDefs_facts (M := M) (O := opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) (R := Rs) mo hwd ι
  have hOk := opsL?_lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
    (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a
  generalize lazyOps θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
    (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)
    (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a = Os at ha hOk
  have hI : Os = [] ∨ ∃ Δ₀, OpsLRep M ι θ w.defs w n Δ₀ Os ∧ CallInv M w.defs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Os []
      (M.scopeRec (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length) ++ M.preludeScope)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) Δ₀ := by
    by_cases h0 : Os = []
    · exact .inl h0
    exact .inr ⟨_, opsLRep_of_check hM hι mo hΓw hwd hv hE hLd hD hLe _ hOk, fun q hq => ⟨rfl, rfl⟩, hLe⟩
  exact holds_of_rep (lazyE_rep (w := w) rfl hv' hE hM hι a 0 n n n (stRep_state (vars := m.vars) fun _ h => by cases h) hr (fun p hp n' σ m => hD p hp n' n σ m) hI
    (Nat.le_refl _) (Nat.le_refl _) ha ev).rep

/-! ## The headline for an invariant `lazyE?` reads -/

/-- Whether an invariant is one `lazyE?` reads, or a name for one, as `invOk?` has it of `atomOk?`. -/
def invL? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat))
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  lazyE? θ O R Ls [] 0 e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => lazyE? θ O R Ls [] 0 d
    | _ => false
  | _ => false

universe u in
/-- Where ref finds an invariant `invL?` accepts TRUE or FALSE at a state, every model does, as `invariant_den` has it
of `InvE`. -/
theorem invariant_den_lazy {M : Model U} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {e : Expr}
    (hinv : invL? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) defs e = true)
    {b : Bool} (ev : Ref.holds md.c s none [] e = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ b = true := by
  unfold Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have hD := defsLRep_of_check (w := w) hM hι mo hΓw hwd hwv hE (defsL?_lazyDefs θ (opsOf defs S) Rs defs)
  have hr := EnvRep.nil (N := n) (w := w) ((mo.defsRep hΓw).congr fun x => (hwd x).symm)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  have key : ∀ d k, k ≤ n → lazyE? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) [] 0 d = true →
      (tie Oracle.exec w k).ev (.mk s none false) [] d = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs d (M.moment ι s s) = if b then M.TRUE else M.FALSE := fun d k hk hd ev' => by
    have := (lazyE_rep (w := w) rfl hv' hE hM hι d 0 k k n (stRep_state hs) hr (fun p hp n' σ m => hD p hp n' k σ m) (.inl rfl) (Nat.le_refl _) hk hd ev').rep
    unfold Model.sem
    rw [this.2.2, ofVal_bool]
  suffices hh : M.sem (M.constScope ι Γ) defs e (M.moment ι s s) = if b then M.TRUE else M.FALSE by
    rw [hh]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
    · simp only [↓reduceIte, iff_true]; rfl
  unfold invL? at hinv
  simp only [Bool.or_eq_true] at hinv
  rcases hinv with hl | hl
  · exact key e n (Nat.le_refl _) hl ea
  · cases e with
    | name y =>
      simp only at hl
      split at hl
      · rename_i d hq
        have hmem := mem_of_lookup hq
        obtain ⟨hl0, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
        | succ m =>
          rw [tie_ev] at ea
          obtain ⟨v, ev', hv⟩ := map_ok ea
          have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr d []) := by
            rw [lookup_eq]; simp [hwd y, hl0]
          have ev'' : (tie Oracle.exec w m).ev (.mk s none false) [] d = .ok v := by
            simpa [Ctx.eval, hlk] using ev'
          cases canon_bool hv.symm
          unfold Model.sem
          rw [den, hl', den_agree _ ag]
          exact key d m (by omega) hl ev''
      · cases hl
    | _ => cases hl

universe u in
/-- `invariant_holds` of an invariant `invL?` accepts (functions kept unevaluated, applied, `EXCEPT`ed, compared), where
`invariant_den_lazy` stands for `invariant_den`. -/
theorem invariant_holds_lazy {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invL? θ (opsOf defs S) Rs (lazyDefs θ (opsOf defs S) Rs defs) defs e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b k, b k, false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_invariant_holds h hxe hx
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2) hM hι hE hΓw hkM hakM hb0 hbs k
  rw [hbk]
  exact (invariant_den_lazy mo hc hwd hwv hM hι hE hΓw hok hinv (hall s hrs).1).2 rfl

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_lazy {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invL? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefs θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order))
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => invariant_holds_lazy (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hxe
    hinv hx V M hM ι hι ((modOk?_sound hok).wf hM hι)

end Manyanlib.Ref.Spec.Model
