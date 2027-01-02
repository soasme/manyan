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
`LRep.app`, `LRep.domain`, `LRep.update`, `LRep.eq_fcn`, `LRep.eq_any`.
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

/-- `v` is a function ref has written out, a record or a tuple, whose keys are written out and whose value at each key is an
`LRep` of depth `d`, one of a function kept unevaluated among them: `F` is a function of the keys it has. -/
def KRep (M : Model U) (ι : _root_.String → U) (w : World) (K d : _root_.Nat) (v : Val) (F : U) : Prop :=
  ∃ g, v = .fcn g ∧ (∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1) ∧ M.holds (M.isAFcn F) ∧
    M.DOMAIN F = M.enum (g.map fun p => M.ofVal ι p.1) ∧ ∀ p ∈ g, LRep M ι w K d p.2 (M.fapply F (M.ofVal ι p.1))

/-- A value of ref's an expression `lazyE?` reads at depth `d` has: a value `LRep` has at a depth below `500`, and a record or a
tuple (`KRep`) at one of `1000` and more, its values at the depth less `1000`. -/
def DRep (M : Model U) (ι : _root_.String → U) (w : World) (K d : _root_.Nat) (v : Val) (u : U) : Prop :=
  (d < 500 → LRep M ι w K d v u) ∧ (1000 ≤ d → KRep M ι w K (d - 1000) v u)

/-- A value in canonical form stands for what it did. -/
theorem KRep.canon (h : M.Axioms) {K d : _root_.Nat} {v : Val} {F : U} (r : KRep M ι w K d v F) :
    KRep M ι w K d v.canon F := by
  obtain ⟨g, rfl, hk, hF, hD, hv⟩ := r
  have hmem : ∀ q ∈ sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon)), ∃ p ∈ g, q = (p.1.canon, p.2.canon) :=
    fun q hq => by
      obtain ⟨⟨p, hp⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy _ hq); exact ⟨p, hp, rfl⟩
  have hrc : ∀ p ∈ g, Rep M ι p.1.canon (M.ofVal ι p.1) := fun p hp =>
    rep_canon h (u := M.ofVal ι p.1) ⟨(hk p hp).1, (hk p hp).2, rfl⟩
  refine ⟨_, by unfold Val.canon; rfl, fun q hq => ?_, hF, ?_, fun q hq => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := hmem q hq
    exact ⟨(hrc p hp).1, (hrc p hp).2.1⟩
  · rw [hD, enum_eq_iff h]
    intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨b, hb, e⟩ := sortBy_complete (·.1.code)
        (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩ : (p.1.canon, p.2.canon) ∈ g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
      obtain ⟨p', hp', rfl⟩ := hmem b hb
      have e1 := code_inj (ground_canon _ (ground_of_Ground (hk p' hp').1)) (ground_canon _ (ground_of_Ground (hk p hp).1)) e
      refine ⟨_, hb, ?_⟩
      show M.ofVal ι p'.1.canon = M.ofVal ι p.1
      rw [e1]; exact (hrc p hp).2.2.symm
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hmem q hq
      exact ⟨p, hp, (hrc p hp).2.2⟩
  · obtain ⟨p, hp, rfl⟩ := hmem q hq
    have := (hv p hp).canon h
    show LRep M ι w K d p.2.canon (M.fapply F (M.ofVal ι p.1.canon))
    rw [← (hrc p hp).2.2]; exact this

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

/-- `f[a]` of a function ref has written out, whose values are an `LRep` of depth `d`. -/
theorem KRep.app (h : M.Axioms) (hι : M.Fresh ι) {K k d : _root_.Nat} {v a r : Val} {F A : U}
    (rf : KRep M ι w K d v F) (ra : Rep M ι a A) (e : (tie Oracle.exec w k).app v a = .ok r) :
    LRep M ι w K d r (M.fapply F A) := by
  obtain ⟨g, rfl, hk, hF, hD, hv⟩ := rf
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    change (tie Oracle.exec w j).apply (.fcn g) a = .ok r at e
    unfold Ctx.apply at e
    obtain ⟨p, hp, ea, rfl⟩ := lookupIn_rep h hι (n := j) rfl ra.1 ra.2.1 g hk e
    rw [ra.2.2, ea]; exact hv p hp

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

omit M in
/-- Under `exec`, `=` of a set kept unevaluated and a function kept unevaluated answers nothing. -/
theorem equal_lazySet_lazyFcn {k : _root_.Nat} {L L' : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} {r : Bool}
    (hs : (Val.lazy L).isSet = true) :
    (tie Oracle.exec w k).equal (.lazy L) (.lazy (.fcn (.lazy L') x e ρ σ)) ≠ .ok r ∧
    (tie Oracle.exec w k).equal (.lazy (.fcn (.lazy L') x e ρ σ)) (.lazy L) ≠ .ok r := by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hf : (Val.lazy L).isFcn = false := by cases L <;> simp_all [Val.isSet, Val.isFcn]
  have hk : ∀ b, (tie Oracle.exec w k).kinds (.lazy L) b ≠ .ok r ∧ (tie Oracle.exec w k).kinds b (.lazy L) ≠ .ok r := fun b => by
    constructor <;> intro e' <;> unfold Ctx.kinds at e' <;> rw [hO] at e' <;>
      simp [Ctx.strDiffers, Ctx.modelApart] at e' <;> split at e' <;>
      simp_all [Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw, soft] <;> split at e' <;> cases e'
  have hb : (Val.lazy (.fcn (.lazy L') x e ρ σ)).isSet = false := by simp [Val.isSet]
  have hbf : (Val.lazy (.fcn (.lazy L') x e ρ σ)).isFcn = true := by simp [Val.isFcn]
  constructor <;> intro e' <;> unfold Ctx.equal at e' <;> split at e' <;> (try simp_all) <;> exact absurd e' (hk _).1

/-- `=` of two values of ref's, each written out, a set kept unevaluated or a function kept unevaluated: where ref
answers, it answers whether the model has them equal (`LRep.eq_fcn` has it of two functions). -/
theorem LRep.eq_any (h : M.Axioms) (hι : M.Fresh ι) {K k da db : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : LRep M ι w K da a F) (rb : LRep M ι w K db b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  have deep : ∀ {a b r}, (tie Oracle.exec w 0).eq a b ≠ .ok r := fun e => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  have fg : ∀ {L : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {c : Val} {C : U},
      LRep M ι w K da (.lazy (.fcn (.lazy L) x b' ρ σ)) F → Rep M ι c C →
      ((tie Oracle.exec w k).eq (.lazy (.fcn (.lazy L) x b' ρ σ)) c = .ok r ∨
        (tie Oracle.exec w k).eq c (.lazy (.fcn (.lazy L) x b' ρ σ)) = .ok r) →
      Rep M ι (.bool r) (M.eq F C) := fun {L x b' ρ σ c C} rf rc e' => by
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h rf rc e'
      subst hr
      exact rep_of_holds isBool_eq (by simp only [Bool.false_eq_true, iff_false]; exact hne)
  have fg' : ∀ {L : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {c : Val} {C : U},
      LRep M ι w K db (.lazy (.fcn (.lazy L) x b' ρ σ)) G → Rep M ι c C →
      ((tie Oracle.exec w k).eq (.lazy (.fcn (.lazy L) x b' ρ σ)) c = .ok r ∨
        (tie Oracle.exec w k).eq c (.lazy (.fcn (.lazy L) x b' ρ σ)) = .ok r) →
      Rep M ι (.bool r) (M.eq C G) := fun {L x b' ρ σ c C} rf rc e' => by
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h rf rc e'
      subst hr
      exact rep_of_holds isBool_eq (by
        simp only [Bool.false_eq_true, iff_false]; exact fun hq => hne (holds_eq.2 (holds_eq.1 hq).symm))
  have mixed : ∀ {L : Lazy} {L' : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {v v' : Val},
      v = .lazy L → v' = .lazy (.fcn (.lazy L') x b' ρ σ) → (Val.lazy L).isSet = true →
      (tie Oracle.exec w k).eq v v' ≠ .ok r ∧ (tie Oracle.exec w k).eq v' v ≠ .ok r := fun {L L' x b' ρ σ v v'} hv hv' hs => by
    subst hv; subst hv'
    cases k with
    | zero => exact ⟨deep, deep⟩
    | succ j => exact equal_lazySet_lazyFcn (w := w) (k := j) hs
  cases ra with
  | ground ra =>
    cases rb with
    | ground rb => exact eq_rep h hι ra rb e
    | lazySet hs rs => exact eq_setRep h hι (.inl ra) rs e
    | lazyFcn hF L x b' ρ σ hx hk hS hA =>
      exact fg' (.lazyFcn hF L x b' ρ σ hx hk hS hA) ra (.inr e)
  | lazySet hs rs =>
    cases rb with
    | ground rb => exact eq_setRep h hι rs (.inl rb) e
    | lazySet hs' rs' => exact eq_setRep h hι rs rs' e
    | lazyFcn hF L x b' ρ σ hx hk hS hA => exact absurd e (mixed rfl rfl hs).1
  | lazyFcn hF L x b' ρ σ hx hk hS hA =>
    cases rb with
    | ground rb => exact fg (.lazyFcn hF L x b' ρ σ hx hk hS hA) rb (.inl e)
    | lazySet hs' rs' => exact absurd e (mixed (v := _) rfl rfl hs').2
    | lazyFcn hF' L' x' b'' ρ' σ' hx' hk' hS' hA' =>
      cases k with
      | zero => exact absurd e deep
      | succ j =>
        obtain ⟨-, g, hg, -⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
          (.inr ⟨L', hS'.elim (fun g => nomatch g.1) (·.2.1), x', b'', ρ', σ', rfl⟩) (.inl e)
        cases hg

/-- `=` or `#` of two values: what `strict` gives of them is what `eq` says. -/
theorem eqop_rep (h : M.Axioms) {k : _root_.Nat} {o : _root_.String} (ho : o = "=" ∨ o = "#") {va vb v : Val} {A B : U}
    (heq : ∀ {r : Bool}, (tie Oracle.exec w k).eq va vb = .ok r → Rep M ι (.bool r) (M.eq A B))
    (e : (tie Oracle.exec w k).strict o [va, vb] = .ok v) : Rep M ι v (M.op o [A, B]) := by
  rcases ho with rfl | rfl
  · rw [strict_eq] at e
    obtain ⟨x, ee, rfl⟩ := bool_map_ok e
    exact heq ee
  · have e' : (tie Oracle.exec w k).strict2 "#" va vb = .ok v := by rw [← e]; unfold Ctx.strict; rfl
    rw [strict2_neq] at e'
    obtain ⟨x, ee, rfl⟩ := bool_map_not_ok e'
    have := heq ee
    show Rep M ι _ (M.not _)
    exact rep_of_holds isBool_not (by rw [holds_not, holds_of_rep this]; cases x <;> simp)

/-- `=` of two functions ref has written out, a record or a tuple of values an `LRep` stands for each: it answers whether they are
one, of the keys and of the values at each. -/
theorem KRep.eq (h : M.Axioms) (hι : M.Fresh ι) {K k d d' : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : KRep M ι w K d a F) (rb : KRep M ι w K d' b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  obtain ⟨x, rfl, gx, hF, hdF, hvF⟩ := ra
  obtain ⟨y, rfl, gy, hG, hdG, hvG⟩ := rb
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
  change (tie Oracle.exec w j).equal (.fcn x) (.fcn y) = .ok r at e
  unfold Ctx.equal at e
  dsimp only at e
  have gkx := Ctx.keys_ground (fun p hp => (gx p hp).1)
  have gky := Ctx.keys_ground (fun p hp => (gy p hp).1)
  have wfk : ∀ {g : List (Val × Val)}, (∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1) → M.Wf ι (.set (g.map Prod.fst)) := fun {g} hg =>
    wf_set.2 fun a ha => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact (hg p hp).2
  have dX : M.ofVal ι (.set (x.map Prod.fst)) = M.DOMAIN F := by
    rw [hdF, ofVal_set, List.map_map]; rfl
  have dY : M.ofVal ι (.set (y.map Prod.fst)) = M.DOMAIN G := by
    rw [hdG, ofVal_set, List.map_map]; rfl
  cases hk : (tie Oracle.exec w j).eq (.set (x.map Prod.fst)) (.set (y.map Prod.fst)) with
  | error => rw [hk] at e; cases e
  | ok kb =>
    rw [hk] at e
    have kq := eq_sound h hι w j gkx gky (wfk gx) (wfk gy) hk
    cases kb
    · simp only [bind, Except.bind, Bool.not_false, ↓reduceIte] at e
      obtain rfl : false = r := Except.ok.inj e
      refine rep_of_holds isBool_eq ?_
      simp only [Bool.false_eq_true, iff_false]
      intro hq
      have := kq.2
      rw [dX, dY, holds_eq.1 hq] at this
      simpa using this rfl
    · simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      rw [dX, dY] at kq
      have hdom : M.DOMAIN F = M.DOMAIN G := kq.1 rfl
      -- at each key of `x`, `=` of the values `y` has at it says whether `F` and `G` agree there
      have step : ∀ p ∈ x, ∀ t : Bool,
          (do let v' ← part ((tie Oracle.exec w j).app (.fcn y) p.1); (tie Oracle.exec w j).eq p.2 v') = .ok t →
          M.ofVal ι p.1 ∈ y.map (fun q => M.ofVal ι q.1) ∧
          Rep M ι (.bool t) (M.eq (M.fapply F (M.ofVal ι p.1)) (M.fapply G (M.ofVal ι p.1))) := by
        intro p hp t ep
        cases hv' : part ((tie Oracle.exec w j).app (.fcn y) p.1) with
        | error => rw [hv'] at ep; cases ep
        | ok v' =>
          rw [hv'] at ep
          have ea := soft_ok hv'
          cases j with
          | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
          | succ j' =>
            change (tie Oracle.exec w j').apply (.fcn y) p.1 = .ok v' at ea
            unfold Ctx.apply at ea
            obtain ⟨q, hq, ek, rfl⟩ := lookupIn_rep h hι (n := j') rfl (gx p hp).1 (gx p hp).2 y gy ea
            have rq := LRep.eq_any h hι (k := j' + 1) (hvF p hp) (hvG q hq) ep
            rw [← ek] at rq
            exact ⟨ek ▸ List.mem_map_of_mem (f := fun q => M.ofVal ι q.1) hq, rq⟩
      cases r
      · obtain ⟨m, hm, em⟩ := allOf_false e
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        obtain ⟨-, rq⟩ := step p hp false em
        refine rep_of_holds isBool_eq ?_
        simp only [Bool.false_eq_true, iff_false]
        intro hq
        have := (holds_of_rep rq)
        rw [holds_eq.1 hq] at this
        exact absurd (this.1 (holds_eq.2 rfl) |> fun hh => hh) (by simp)
      · have hall := allOf_true e
        refine rep_of_holds isBool_eq ⟨fun _ => rfl, fun _ => ?_⟩
        apply holds_eq.2
        apply h.fcnEqual _ _ hF hG (holds_eq.2 hdom)
        rw [holds_bAll]
        intro z hz
        have hz' := hz
        rw [← hdom, hdF, holds_mem_enum h] at hz'
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz'
        obtain ⟨-, rq⟩ := step p hp true (hall _ (List.mem_map_of_mem hp))
        exact holds_eq.2 ((holds_eq.1 ((holds_of_rep rq).2 rfl)))

/-- `[f EXCEPT ![k] = e]` of a record or a tuple ref has written out, whose values are an `LRep` of depth `d`, and a value `e` that is
a `Rep` wherever it is read, whatever `@` is bound to. -/
theorem KRep.update (h : M.Axioms) (hι : M.Fresh ι) {K n d : _root_.Nat} {σ : St} {ρ : Env} {e : Expr} {E : U → U}
    (hE : ∀ (old : Val) (u : U) (r : Val), part ((tie Oracle.exec w n).ev σ (("@", .val old) :: ρ) e) = .ok r → Rep M ι r (E u))
    {k : Val} (gk : Ground k) (wk : M.Wf ι k) {v r : Val} {F : U}
    (rf : KRep M ι w K d v F) (ev : (tie Oracle.exec w n).update σ ρ v [k] e = .ok r) :
    KRep M ι w K d r (M.update F [M.ofVal ι k] E) := by
  obtain ⟨g, rfl, hkeys, hF, hD, hv⟩ := rf
  rw [Ctx.update] at ev
  change Val.fcn <$> g.mapM (updStep (tie Oracle.exec w n) σ ρ k [] e) = .ok r at ev
  obtain ⟨g', eg', ev⟩ := bind_ok (show (g.mapM (updStep (tie Oracle.exec w n) σ ρ k [] e) >>= fun g' => pure (Val.fcn g')) = .ok r
    from ev)
  cases ev
  obtain ⟨hlen, hst⟩ := mapM_getElem eg'
  have hupd : M.update F [M.ofVal ι k] E = M.except F (M.ofVal ι k) (E (M.fapply F (M.ofVal ι k))) := rfl
  have step : ∀ i (hi : i < g.length), (g'[i]'(hlen ▸ hi)).1 = g[i].1 ∧
      LRep M ι w K d (g'[i]'(hlen ▸ hi)).2 (M.fapply (M.update F [M.ofVal ι k] E) (M.ofVal ι g[i].1)) := fun i hi => by
    have hgi := hst i hi
    unfold updStep at hgi
    obtain ⟨b, eb, hgi⟩ := bind_ok hgi
    have gq := hkeys _ (List.getElem_mem hi)
    have hb := eq_sound h hι w n gk gq.1 wk gq.2 eb
    have haD : M.holds (M.mem (M.ofVal ι g[i].1) (M.DOMAIN F)) := by
      rw [hD, holds_mem_enum h]; exact List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) (List.getElem_mem hi)
    rw [hupd, fapply_except h haD]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgi
      rw [← hgi]
      refine ⟨rfl, ?_⟩
      rw [cond_neg (fun e' => absurd (hb.2 (holds_eq.1 e').symm) Bool.false_ne_true)]
      exact hv _ (List.getElem_mem hi)
    · simp only [↓reduceIte] at hgi
      obtain ⟨r', er', hgi⟩ := bind_ok hgi
      simp only [pure, Except.pure, Except.ok.injEq] at hgi
      rw [← hgi]
      have ek : M.ofVal ι k = M.ofVal ι g[i].1 := hb.1 rfl
      refine ⟨rfl, ?_⟩
      rw [cond_pos (holds_eq.2 ek.symm)]
      rw [Ctx.update] at er'
      exact .ground (hE _ (M.fapply F (M.ofVal ι k)) r' er')
  have hkg : g'.map Prod.fst = g.map Prod.fst :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by simpa using (step i (by simpa using h2)).1
  have hkg' : (g'.map fun p => M.ofVal ι p.1) = g.map fun p => M.ofVal ι p.1 := by
    rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map, hkg, List.map_map]
  refine ⟨g', rfl, fun p hp => ?_, ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < g.length := hlen ▸ hi
    rw [(step i hi').1]; exact hkeys _ (List.getElem_mem hi')
  · rw [hupd]; unfold except; exact h.fcnIsAFcn _ _
  · rw [hupd]; unfold except; rw [DOMAIN_Fcn h, hD, hkg']
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < g.length := hlen ▸ hi
    rw [(step i hi').1]
    exact (step i hi').2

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
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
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

/-- An expression ref answers `e = e` of, whatever it is, that the walk reads: a function literal `[x \in S |-> e]`, a tuple or a
record (which ref writes out with such a function in it), or a name (an operator's parameter, which may be a function kept
unevaluated). -/
def selfEq : Expr → Bool
  | .bind .fcn .. => true
  | .op "<<>>" _ => true
  | .record _ => true
  | .name _ => true
  | _ => false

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
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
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
variable (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hι hw hv hE
section recfcn
variable {n N : _root_.Nat}
  (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
    EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
  {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
  (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) {x f : _root_.String} {b : Expr}
  (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved) (hfc : θ.fcns f = false) (hfl : θ.flat = false)
  (hcdu : θ.cdotU = false) (cb : Core θ (f :: O) (f :: R) b)
include ihLow hs hr hN hx hxR hf hfc hfl hcdu cb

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
        (fun k' hk' a' A' r' _ ra' ev' => hF k' a' A' r' ra' ev' (IH k' (by omega) (by omega) a' A' r' ra' ev'))
        hx hxR cb hs rfl (fun k a A r _ ra e rb => hF k a A r ra e rb) (hr.mono (by omega)) ?_ hcdu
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
  exact hF k va A r ra ev (recfcn_app' h ihLow hs hr hN hx hxR hf hfc hfl hcdu cb F hF k hk va A r ra ev)
end recfcn
end


/-- A recursive function over `Nat`, named, is a function kept unevaluated whose values are written out. -/
theorem natRec_lrep (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars)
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
    hs hr hKN nr.hx nr.hxR nr.hf nr.hfc nr.flat nr.cdotU nr.core (a' := a) (b' := b) rfl nr.hxf nr.pa nr.pb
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
    DRep M ι w K p.2 v (M.sem (M.constScope ι Γ) defs (.name p.1) m)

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
  Ls.all fun p => decide (p.2 < 500) && (core? θ O R (.name p.1) || (decide (p.2 ≠ 0) &&
    (fcnE? θ O R (.name p.1) || defs.any fun q => q.1 == p.1 && q.2.1.isEmpty && natRecL? θ O R q.1 q.2.2)))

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
    hs ((mo.envNil hw hwd)) cf ev

/-- The definitions `defsL?` accepts are `LRep`s, in every model. -/
theorem defsLRep_of_check {θ : Kinds} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String} {Ls : List (_root_.String × _root_.Nat)}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hE : EnabledOk M ι θ w.defs w) (hL : defsL? θ (opsOf defs S) Rs defs Ls = true) : DefsLRep M ι Γ defs w Ls := by
  intro p hp n K σ m hnK hs v ev
  have hp' := List.all_eq_true.1 hL p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp'
  obtain ⟨hlt, hp'⟩ := hp'
  refine ⟨fun _ => ?_, fun hge => absurd hlt (by omega)⟩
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
    have hD := (mo.defsRep hw (N := K + θ.shift w)).congr fun x => (hwd x).symm
    have hr := EnvRep.nil (w := w) hD fun hc => (mo.modClean hw h hc).congr fun x => (hwd x).symm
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

end Manyanlib.Ref.Spec.Model
