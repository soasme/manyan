import Manyanlib.Ref.Spec.Fragment

/-!
# Functions ref keeps unevaluated, in every model

`[x \in S |-> e]` over a set ref keeps unevaluated (`Nat`, `SUBSET T`, a definition's
set) is a value `.lazy (.fcn S x e ρ σ)`. `Correct.lean` reads it only where it is written
(`map_app_rep`, `Core.appMap`) or under `DOMAIN` (`SetE.domMap`). Here it stands for the
function as `den` means it in every model (`LazyFcnRep`, as `SetRep` for a set), wherever
it goes:

* `fcn_eval_rep` (`fcn_lazyRep`): what ref gives `[x \in S |-> e]`, `S` a set expression and
  `e` in `Core`, stands for it, `FcnValRep`: the function written out (`Rep`) or kept
  unevaluated; for a `SetE` constructor to call where it is a subexpression.
* `FcnValRep.app`, `LazyFcnRep.app`: applied, the argument is in the domain, and the value is
  the function's.
* `strict1_domain_fcnValRep`: `DOMAIN` is the set, kept unevaluated or not.
* `update_lazyFcn`: `[f EXCEPT ![k]... = e]` is a function kept unevaluated too, as `den` has it.
* `eq_fcnValRep`, `strict2_eq_fcnValRep`, `strict2_neq_fcnValRep`: `=` and `#` answer only
  that a function kept unevaluated over an infinite set is not a function written out; of two
  kept unevaluated, nothing (`equal_lazyFcn`).

The body's bound name `x` is not one of ref's `EXCEPT` binds (`exceptNames`): ref's `EXCEPT`
would read `$k` as its key, which no TLA⁺ name is.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {w : World}

/-- `v` is a function ref keeps unevaluated, standing for `F` at depths to `K`: `F` is
a function, its domain what `v`'s is (`SetRep`, a set kept unevaluated too), and where
ref applies `v` to a value written its way, it gives `F`'s value there. The bound name
is not one ref's `EXCEPT` binds. -/
def LazyFcnRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (F : U) : Prop :=
  M.holds (M.isAFcn F) ∧ ∃ L x e ρ σ, v = .lazy (.fcn (.lazy L) x e ρ σ) ∧ x ∉ reserved ∧ x ∉ exceptNames ∧
    SetRep M ι w K (.lazy L) (M.DOMAIN F) ∧
    ∀ k ≤ K, ∀ a A r, Rep M ι a A → (tie Oracle.exec w k).app v a = .ok r → Rep M ι r (M.fapply F A)

/-- A function value of ref's: nothing kept unevaluated, or kept so. -/
def FcnValRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (F : U) : Prop :=
  Rep M ι v F ∨ LazyFcnRep M ι w K v F

theorem LazyFcnRep.mono {K K' : _root_.Nat} {v : Val} {F : U} (r : LazyFcnRep M ι w K v F) (hK : K' ≤ K) :
    LazyFcnRep M ι w K' v F := by
  obtain ⟨hf, L, x, e, ρ, σ, rfl, hx, hk, hS, hA⟩ := r
  refine ⟨hf, L, x, e, ρ, σ, rfl, hx, hk, ?_, fun k hk' => hA k (by omega)⟩
  rcases hS with ⟨g, -⟩ | ⟨hl, hs, hm, hi⟩
  · cases g
  · exact .inr ⟨hl, hs, fun n hn => hm n (by omega), hi⟩

/-- `[x \in S |-> e]` ref keeps unevaluated over `S`, of `e` in `Core` and not
mentioning `$self`, stands for the function in every model. -/
theorem fcn_lazyRep (h : M.Axioms) (hι : M.Fresh ι) {K N : _root_.Nat} (hKN : K ≤ N)
    (sb : SoundBelow M ι θ Δ w K) {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x : _root_.String} {s body : Expr}
    (hx : x ∉ reserved) (hxk : x ∉ exceptNames) (hxR : x ∉ R) (cb : Core θ O R body)
    (hself : ¬ Mentions "$self" body) {L : Lazy} (rS : SetRep M ι w K (.lazy L) (M.den ρ' s m)) :
    LazyFcnRep M ι w K (.lazy (.fcn (.lazy L) x body ρ σ)) (M.den ρ' (.bind .fcn x s body) m) := by
  refine ⟨?_, L, x, body, ρ, σ, rfl, hx, hxk, ?_, ?_⟩
  · rw [den]; exact h.fcnIsAFcn _ _
  · rw [den, holds_eq.1 (h.DOMAIN _ _)]; exact rS
  · intro k hk a A r ra e
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      exact map_app_rep h hs hr (fun σ m hs ρ ρ' e v hr ce ev => sb j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev)
        hx hxR cb hself (fun n hn => rS.memRep h hι n (by omega)) ra e


/-- Where ref evaluates `[x \in S |-> e]`, `S` a set expression and `e` in `Core`, to a value, it
stands for the function in every model: the function written out, or kept unevaluated.
`ihS` and `sb` are what the induction gives of `S` and `e` below depth `n`. -/
theorem fcn_eval_rep (h : M.Axioms) (hι : M.Fresh ι) {n K N : _root_.Nat} (hn : n ≤ K) (hKN : K ≤ N)
    (sb : SoundBelow M ι θ Δ w K)
    (ihS : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      ∀ j < n, (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x : _root_.String} {s body : Expr} {v : Val}
    (hx : x ∉ reserved) (hxk : x ∉ exceptNames) (hxR : x ∉ R) (cs : SetE θ O R s) (cb : Core θ O R body)
    (hself : ¬ Mentions "$self" body)
    (ev : (tie Oracle.exec w n).ev σ ρ (.bind .fcn x s body) = .ok v) :
    FcnValRep M ι w K v (M.den ρ' (.bind .fcn x s body) m) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ j => exact ⟨j, rfl⟩
  change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok v at ev
  rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
  · rw [e5] at ev; cases ev
  rw [e5] at ev; cases ev
  simp only [Ctx.eval] at e5
  obtain ⟨S, eS, e5⟩ := bind_ok e5
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have rS := ihS σ m hs ρ ρ' s S₀ hr cs j (by omega) es
  rw [rS.force] at ef; cases ef
  rcases id rS with rS' | rS'
  · exact .inl (rep_canon h (binder_rep h hι (b := .fcn)
      (fun σ m hs ρ ρ' e v hr ce ev => sb j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev) hs hr nofun nofun hx hxR
      cs.not_any cb rS' e5))
  · obtain ⟨⟨L, rfl⟩, -⟩ := id rS'
    cases binder_fcn_lazy e5
    exact .inr (by
      have := fcn_lazyRep h hι hKN sb hs hr hx hxk hxR cb hself rS
      unfold Val.canon; exact this)


/-! ## Applied, under `DOMAIN` -/

/-- A function ref keeps unevaluated, applied where it gives a value: the argument is in the
function's domain, and the value is the function's. -/
theorem LazyFcnRep.app (h : M.Axioms) (hι : M.Fresh ι) {K k : _root_.Nat} {v a r : Val} {F A : U}
    (rf : LazyFcnRep M ι w K v F) (hk : k ≤ K) (ra : Rep M ι a A) (e : (tie Oracle.exec w k).app v a = .ok r) :
    Rep M ι r (M.fapply F A) ∧ M.holds (M.mem A (M.DOMAIN F)) := by
  obtain ⟨-, L, x, b, ρ, σ, rfl, -, -, hS, hA⟩ := rf
  refine ⟨hA k hk a A r ra e, ?_⟩
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    obtain ⟨em, -⟩ := app_lazy_ok e
    have := (hS.memRep h hι j (by omega) a true ra.1 ra.2.1 em).1 rfl
    rwa [← ra.2.2] at this

/-- `DOMAIN` of a function ref keeps unevaluated is its set, kept so. -/
theorem LazyFcnRep.domain {K : _root_.Nat} {v d : Val} {F : U} (rf : LazyFcnRep M ι w K v F)
    (e : Ctx.domain v = .ok d) : SetRep M ι w K d (M.DOMAIN F) := by
  obtain ⟨-, L, x, b, ρ, σ, rfl, -, -, hS, -⟩ := rf
  cases e; exact hS

/-- A function of ref's, applied: where ref gives a value, `F`'s there. -/
theorem FcnValRep.app (h : M.Axioms) (hι : M.Fresh ι) {K k : _root_.Nat} {v a r : Val} {F A : U}
    (rf : FcnValRep M ι w K v F) (hk : k ≤ K) (ra : Rep M ι a A) (e : (tie Oracle.exec w k).app v a = .ok r) :
    Rep M ι r (M.fapply F A) := by
  rcases rf with rf | rf
  · rw [rf.2.2, ra.2.2]
    exact app_rep h hι (n := k) ⟨rf.1, rf.2.1, rfl⟩ ⟨ra.1, ra.2.1, rfl⟩ e
  · exact (rf.app h hι hk ra e).1


/-- A function of ref's, in canonical form. -/
theorem FcnValRep.canon (h : M.Axioms) {K : _root_.Nat} {v : Val} {F : U} (rf : FcnValRep M ι w K v F) :
    FcnValRep M ι w K v.canon F := by
  rcases rf with rf | ⟨hF, L, x, e, ρ, σ, rfl, rest⟩
  · exact .inl (rep_canon h rf)
  · have hc : (Val.lazy (Lazy.fcn (Val.lazy L) x e ρ σ)).canon = .lazy (Lazy.fcn (Val.lazy L) x e ρ σ) := by
      unfold Val.canon; rfl
    rw [hc]; exact .inr ⟨hF, L, x, e, ρ, σ, rfl, rest⟩

/-- A function of ref's is not enumerated by `force`: it is a value written out, or kept unevaluated over a
set that is not. -/
theorem FcnValRep.force {K : _root_.Nat} {v : Val} {F : U} (rf : FcnValRep M ι w K v F) (c : Ctx) :
    c.force v = pure v := by
  rcases rf with rf | ⟨-, L, x, e, ρ, σ, rfl, -⟩
  · exact force_ground c rf.1
  · simp [Ctx.force]

/-! ## `=` -/

/-- A value written out, or a function whose keys are: its values may be kept unevaluated. -/
def KeysGround : Val → Prop
  | .fcn g => ∀ p ∈ g, Ground p.1
  | v => Ground v

theorem groundKeys {b : Val} (g : Ground b) : KeysGround b := by
  cases g with
  | fcn gk => exact gk
  | bool _ => exact .bool _
  | int _ => exact .int _
  | str _ => exact .str _
  | model _ => exact .model _
  | set ga => exact .set ga

omit M in
/-- Under `exec`, `=` of a function kept unevaluated and another value answers only where the
other is a function written out (its values may be kept unevaluated), and the domain kept unevaluated
infinite: `FALSE`. -/
theorem equal_lazyFcn {k : _root_.Nat} {L : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} {b : Val} {r : Bool}
    (hs : (Val.lazy L).isSet = true)
    (hb : KeysGround b ∨ ∃ L', (Val.lazy L').isSet = true ∧ ∃ x e ρ σ, b = .lazy (.fcn (.lazy L') x e ρ σ))
    (ev : (tie Oracle.exec w k).equal (.lazy (.fcn (.lazy L) x e ρ σ)) b = .ok r ∨
      (tie Oracle.exec w k).equal b (.lazy (.fcn (.lazy L) x e ρ σ)) = .ok r) :
    r = false ∧ ∃ g, b = .fcn g ∧ L.infinite = true := by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hk : ∀ b, (tie Oracle.exec w k).kinds (.lazy (.fcn (.lazy L) x e ρ σ)) b ≠ .ok r ∧
      (tie Oracle.exec w k).kinds b (.lazy (.fcn (.lazy L) x e ρ σ)) ≠ .ok r := fun b => by
    constructor <;> intro e' <;> unfold Ctx.kinds at e' <;> rw [hO] at e' <;>
      simp [Ctx.strDiffers, Ctx.modelApart] at e' <;> split at e' <;>
      simp_all [Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw, soft] <;> split at e' <;> cases e'
  have deep : ∀ {a b r}, (tie Oracle.exec w 0).eq a b ≠ .ok r := fun e => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  -- the domains compared: a set written out is the only one `=` finds apart from a set kept unevaluated
  have dom : ∀ {D : Val} (gD : Ground D),
      ((tie Oracle.exec w k).eq (.lazy L) D = .ok false ∨ (tie Oracle.exec w k).eq D (.lazy L) = .ok false) →
      (∃ l, D = .set l) ∧ L.infinite = true := fun {D} gD e => by
    cases k with
    | zero => rcases e with e | e <;> exact absurd e deep
    | succ j => exact equal_lazy_false (w := w) (k := j) hs e.symm
  have notTrue : ∀ {D : Val}, Ground D →
      (tie Oracle.exec w k).eq (.lazy L) D ≠ .ok true ∧ (tie Oracle.exec w k).eq D (.lazy L) ≠ .ok true := fun {D} gD => by
    cases k with
    | zero => exact ⟨deep, deep⟩
    | succ j => exact ⟨(equal_ground_lazy (w := w) (k := j) gD hs).2, (equal_ground_lazy (w := w) (k := j) gD hs).1⟩
  rcases hb with gb | ⟨L', hs', x', e', ρ', σ', rfl⟩
  · cases b <;> rcases ev with ev | ev <;> unfold Ctx.equal at ev <;> simp [Val.isFcn, Val.isSet] at ev
    all_goals first | exact absurd ev (hk _).1 | exact absurd ev (hk _).2 | exact absurd gb (fun g => by cases g) | skip
    case fcn.inl g =>
      have gk : ∀ p ∈ g, Ground p.1 := gb
      simp only [Ctx.domain, pure, Except.pure, bind, Except.bind] at ev
      have gD : Ground (.set (g.map Prod.fst)) := .set fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact gk p hp
      rcases e1 : (tie Oracle.exec w k).eq (.lazy L) (.set (g.map Prod.fst)) with _ | t
      · rw [e1] at ev; cases ev
      rw [e1] at ev
      cases t
      · simp only [↓reduceIte, Except.ok.injEq] at ev
        exact ⟨ev.symm, g, rfl, (dom gD (.inl e1)).2⟩
      · exact absurd e1 (notTrue gD).1
    case fcn.inr g =>
      have gk : ∀ p ∈ g, Ground p.1 := gb
      simp only [Ctx.domain, pure, Except.pure, bind, Except.bind] at ev
      have gD : Ground (.set (g.map Prod.fst)) := .set fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact gk p hp
      rcases e1 : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) (.lazy L) with _ | t
      · rw [e1] at ev; cases ev
      rw [e1] at ev
      cases t
      · simp only [↓reduceIte, Except.ok.injEq] at ev
        exact ⟨ev.symm, g, rfl, (dom gD (.inr e1)).2⟩
      · exact absurd e1 (notTrue gD).2
  · have ll : ∀ {t : Bool}, ¬ ((tie Oracle.exec w k).eq (.lazy L) (.lazy L') = .ok t ∨
        (tie Oracle.exec w k).eq (.lazy L') (.lazy L) = .ok t) := fun {t} e => by
      cases k with
      | zero => rcases e with e | e <;> exact deep e
      | succ j =>
        rcases e with e | e
        · exact equal_lazy_lazy (w := w) (k := j) hs hs' e
        · exact equal_lazy_lazy (w := w) (k := j) hs' hs e
    exfalso
    rcases ev with ev | ev <;> unfold Ctx.equal at ev <;>
      simp only [Val.isFcn, Bool.and_self, ↓reduceIte, Ctx.domain, pure, Except.pure, bind, Except.bind] at ev
    · rcases e1 : (tie Oracle.exec w k).eq (.lazy L) (.lazy L') with _ | t
      · rw [e1] at ev; cases ev
      · exact ll (.inl e1)
    · rcases e1 : (tie Oracle.exec w k).eq (.lazy L') (.lazy L) with _ | t
      · rw [e1] at ev; cases ev
      · exact ll (.inr e1)

/-- A function kept unevaluated is not one written out, whose domain is finite. -/
theorem LazyFcnRep.ne_fcn (h : M.Axioms) {K : _root_.Nat} {v : Val} {F : U} {L : Lazy} {x : _root_.String} {e : Expr}
    {ρ : Env} {σ : St} (hv : v = .lazy (.fcn (.lazy L) x e ρ σ)) (rf : LazyFcnRep M ι w K v F) (hL : L.infinite = true)
    {g : List (Val × Val)} (rg : Rep M ι (.fcn g) G) : ¬ M.holds (M.eq F G) := by
  intro hq
  obtain ⟨-, L', x', e', ρ', σ', hv', -, -, hS, -⟩ := rf
  cases hv.symm.trans hv'
  have hi := SetRep.infinite hS hL
  rw [holds_eq.1 hq, rg.2.2, ofVal_fcn, DOMAIN_Fcn h] at hi
  exact not_infinite_enum h _ hi

/-- Where `=` answers of functions ref has, kept unevaluated or not, it answers whether
they are one: of two kept unevaluated it answers nothing, of one and a function written out,
that the one kept unevaluated, over an infinite set, is not it. -/
theorem eq_fcnValRep (h : M.Axioms) (hι : M.Fresh ι) {K k : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : FcnValRep M ι w K a F) (rb : FcnValRep M ι w K b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  rcases ra with ra | ra <;> rcases rb with rb | rb
  · exact eq_rep h hι ra rb e
  all_goals cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j => ?_
  · obtain ⟨-, L, x, b', ρ, σ, rfl, -, -, hS, -⟩ := id rb
    obtain ⟨hr, g, rfl, hL⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1)) (.inl (groundKeys ra.1))
      (.inr e)
    subst hr
    refine rep_of_holds isBool_eq ?_
    simp only [Bool.false_eq_true, iff_false]
    exact fun hq => LazyFcnRep.ne_fcn h rfl rb hL ra (holds_eq.2 (holds_eq.1 hq).symm)
  · obtain ⟨-, L, x, b', ρ, σ, rfl, -, -, hS, -⟩ := id ra
    obtain ⟨hr, g, rfl, hL⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1)) (.inl (groundKeys rb.1))
      (.inl e)
    subst hr
    refine rep_of_holds isBool_eq ?_
    simp only [Bool.false_eq_true, iff_false]
    exact fun hq => LazyFcnRep.ne_fcn h rfl ra hL rb hq
  · obtain ⟨-, L, x, b', ρ, σ, rfl, -, -, hS, -⟩ := id ra
    obtain ⟨-, L', x', b'', ρ', σ', rfl, -, -, hS', -⟩ := id rb
    obtain ⟨-, g, hg, -⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
      (.inr ⟨L', hS'.elim (fun g => nomatch g.1) (·.2.1), x', b'', ρ', σ', rfl⟩) (.inl e)
    cases hg

/-! ## `EXCEPT` -/

/-- The body of the function ref makes of `[f EXCEPT ![k] = v]` where it keeps `f` unevaluated:
`v` at `k`, `f`'s value elsewhere, `$k`, `$v` and `$f` its environment's. -/
def exceptBody (x : _root_.String) : Expr :=
  .op "IF" [.op "=" [.name x, .name "$k"], .name "$v", .op "app" [.name "$f", .name x]]

omit M in
theorem ev_succ (n : _root_.Nat) (σ : St) (ρ : Env) (e : Expr) :
    (tie Oracle.exec w (n + 1)).ev σ ρ e = Val.canon <$> (tie Oracle.exec w n).eval σ ρ e := rfl

omit M in
/-- A name bound to a value, evaluated one level down, is its canonical form. -/
theorem ev_name (n : _root_.Nat) {σ : St} {ρ : Env} {y : _root_.String} {v : Val}
    (hl : (tie Oracle.exec w n).lookup ρ y = some (.val v)) :
    (tie Oracle.exec w (n + 1)).ev σ ρ (.name y) = .ok v.canon := by
  rw [ev_succ]; simp [Ctx.eval, hl]; rfl

omit M in
theorem ev_zero {σ : St} {ρ : Env} {e : Expr} {v : Val} : (tie Oracle.exec w 0).ev σ ρ e ≠ .ok v := fun h => by
  simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at h

omit M in
/-- ref's `EXCEPT` body, evaluated at `a`: `v` where `a = k`, `f` applied to `a` elsewhere. -/
theorem exceptBody_ev {x : _root_.String} (hx : x ∉ reserved) (hxk : x ∉ exceptNames)
    (hD : ∀ o ∈ coreOps, w.defs.lookup o = none) {σ : St} {n : _root_.Nat} {G a k v f r : Val}
    (ga : Ground a.canon) (gk : Ground k.canon)
    (ev : (tie Oracle.exec w n).ev σ ((x, .val a) :: ("$self", .val G) :: [("$k", .val k), ("$v", .val v), ("$f", .val f)])
      (exceptBody x) = .ok r) :
    ∃ j, n = j + 3 ∧ ∃ b, (tie Oracle.exec w (j + 1)).eq a.canon k.canon = .ok b ∧ (b = true → r = v.canon) ∧
      (b = false → ∃ r', (tie Oracle.exec w (j + 1)).app f.canon a.canon = .ok r' ∧ r = r'.canon) := by
  have hxs : x ≠ "$self" := by rintro rfl; exact hx (by simp [reserved])
  have hl : ∀ o ∈ coreOps, ∀ n, (tie Oracle.exec w n).lookup ((x, .val a) :: ("$self", .val G) ::
      [("$k", .val k), ("$v", .val v), ("$f", .val f)]) o = none := fun o ho n => by
    have : o ≠ x := by rintro rfl; exact hx (reserved_of_core ho)
    have h1 : o ≠ "$self" := core_ne_self ho
    have h2 : o ≠ "$k" ∧ o ≠ "$v" ∧ o ≠ "$f" := by refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert ho; decide)
    have b0 : (o == x) = false := by simpa using this
    have b1 : (o == "$self") = false := by simpa using h1
    have b2 : (o == "$k") = false := by simpa using h2.1
    have b3 : (o == "$v") = false := by simpa using h2.2.1
    have b4 : (o == "$f") = false := by simpa using h2.2.2
    rw [lookup_eq]; simp only [List.lookup, b0, b1, b2, b3, b4, hD o ho]; rfl
  cases n with
  | zero => exact absurd ev ev_zero
  | succ n1 =>
    rw [ev_succ] at ev
    rcases e1 : (tie Oracle.exec w n1).eval σ ((x, .val a) :: ("$self", .val G) :: [("$k", .val k), ("$v", .val v), ("$f", .val f)])
      (exceptBody x) with _ | r0
    · rw [e1] at ev; cases ev
    rw [e1] at ev
    cases ev
    unfold exceptBody at e1
    simp only [Ctx.eval] at e1
    have hop : ∀ m σ ρ p a b, (tie Oracle.exec w m).lookup ρ "IF" = none → (tie Oracle.exec w m).op σ ρ "IF" [p, a, b] =
        (do (tie Oracle.exec w m).ev σ ρ (if ← guard ((tie Oracle.exec w m).ev σ ρ p) then a else b)) := fun m σ ρ p a b hl => by
      unfold Ctx.op; rw [hl]; rfl
    rw [hop _ _ _ _ _ _ (hl "IF" (by decide) n1)] at e1
    obtain ⟨t, et, e2⟩ := bind_ok e1
    cases n1 with
    | zero => exact absurd (soft_ok et) (by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind])
    | succ n2 =>
    obtain ⟨vp, ep, hb⟩ := bind_ok (soft_ok (show soft _ _ = _ from et))
    cases asBool_ok hb
    rw [ev_succ] at ep
    rcases e3 : (tie Oracle.exec w n2).eval σ ((x, .val a) :: ("$self", .val G) ::
      [("$k", .val k), ("$v", .val v), ("$f", .val f)]) (.op "=" [.name x, .name "$k"]) with _ | r1
    · rw [e3] at ep; cases ep
    rw [e3] at ep
    have hr1 : r1 = .bool t := by
      cases r1 <;> simp [Val.canon, Functor.map, Except.map] at ep <;> simp [ep]
    subst hr1
    simp only [Ctx.eval] at e3
    rw [op_eq _ (hl "=" (by decide) n2) (.inl rfl)] at e3
    have hsame : (Expr.name x).same (.name "$k") = false := by
      simp only [Expr.same, beq_eq_false_iff_ne, ne_eq]
      rintro rfl; exact hxk (by simp [exceptNames])
    rw [hsame] at e3
    simp only [Bool.false_eq_true, ↓reduceIte] at e3
    replace e3 := predicate_ok e3
    cases n2 with
    | zero =>
      rcases bothOpen_eq (operand "=" ((tie Oracle.exec w 0).ev σ _ (.name x)))
        (operand "=" ((tie Oracle.exec w 0).ev σ _ (.name "$k")))
        (fun x y => do (tie Oracle.exec w 0).strict "=" (← [x, y].mapM (tie Oracle.exec w 0).force)) with e2' | ⟨why, e2'⟩
      · rw [e2'] at e3
        rcases ea : operand "=" ((tie Oracle.exec w 0).ev σ _ (.name x)) with _ | va
        · rw [ea] at e3; cases e3
        · exact absurd (operand_ok_iff.1 ea) ev_zero
      · rw [e2'] at e3; cases e3
    | succ j =>
    have hne : x ≠ "$k" ∧ x ≠ "$v" ∧ x ≠ "$f" := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hxk (by simp [exceptNames]))
    have lx : ∀ m, (tie Oracle.exec w m).lookup ((x, .val a) :: ("$self", .val G) ::
        [("$k", .val k), ("$v", .val v), ("$f", .val f)]) x = some (.val a) := fun m => by
      rw [lookup_eq]; simp [List.lookup]
    have lk : ∀ m, (tie Oracle.exec w m).lookup ((x, .val a) :: ("$self", .val G) ::
        [("$k", .val k), ("$v", .val v), ("$f", .val f)]) "$k" = some (.val k) := fun m => by
      have : ("$k" == x) = false := beq_false_of_ne (Ne.symm hne.1)
      rw [lookup_eq]; simp [List.lookup, this]
    have lv : ∀ m, (tie Oracle.exec w m).lookup ((x, .val a) :: ("$self", .val G) ::
        [("$k", .val k), ("$v", .val v), ("$f", .val f)]) "$v" = some (.val v) := fun m => by
      have : ("$v" == x) = false := beq_false_of_ne (Ne.symm hne.2.1)
      rw [lookup_eq]; simp [List.lookup, this]
    have lf : ∀ m, (tie Oracle.exec w m).lookup ((x, .val a) :: ("$self", .val G) ::
        [("$k", .val k), ("$v", .val v), ("$f", .val f)]) "$f" = some (.val f) := fun m => by
      have : ("$f" == x) = false := beq_false_of_ne (Ne.symm hne.2.2)
      rw [lookup_eq]; simp [List.lookup, this]
    rcases bothOpen_eq (operand "=" ((tie Oracle.exec w (j + 1)).ev σ _ (.name x)))
      (operand "=" ((tie Oracle.exec w (j + 1)).ev σ _ (.name "$k")))
      (fun x y => do (tie Oracle.exec w (j + 1)).strict "=" (← [x, y].mapM (tie Oracle.exec w (j + 1)).force)) with e2' | ⟨why, e2'⟩
    · rw [e2', ev_name j (lx _), ev_name j (lk _)] at e3
      simp only [operand_ok, bind, Except.bind] at e3
      rw [mapM_force _ (by simp; exact ⟨ga, gk⟩)] at e3
      change (tie Oracle.exec w (j + 1)).strict2 "=" a.canon k.canon = _ at e3
      simp only [Ctx.strict2] at e3
      obtain ⟨b, eb, e3⟩ := bind_ok (show ((tie Oracle.exec w (j + 1)).eq a.canon k.canon >>= fun b => pure (Val.bool b)) = _ from e3)
      simp only [pure, Except.pure, Except.ok.injEq, Val.bool.injEq] at e3
      subst e3
      refine ⟨j, rfl, b, eb, ?_, ?_⟩
      · rintro rfl
        simp only [↓reduceIte] at e2
        rw [ev_name (j + 1) (lv _)] at e2
        rw [← Except.ok.inj e2]; exact canon_idem _ (canon_canon _)
      · rintro rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at e2
        rw [ev_succ] at e2
        rcases e4 : (tie Oracle.exec w (j + 1)).eval σ ((x, .val a) :: ("$self", .val G) ::
          [("$k", .val k), ("$v", .val v), ("$f", .val f)]) (.op "app" [.name "$f", .name x]) with _ | r2
        · rw [e4] at e2; cases e2
        rw [e4] at e2; cases e2
        simp only [Ctx.eval] at e4
        have hap : (tie Oracle.exec w (j + 1)).op σ ((x, .val a) :: ("$self", .val G) ::
            [("$k", .val k), ("$v", .val v), ("$f", .val f)]) "app" [.name "$f", .name x] =
            Ctx.op.strictOp (tie Oracle.exec w (j + 1)) σ ((x, .val a) :: ("$self", .val G) ::
              [("$k", .val k), ("$v", .val v), ("$f", .val f)]) "app" [.name "$f", .name x] := by
          unfold Ctx.op; rw [hl "app" (by decide) (j + 1)]; rfl
        rw [hap] at e4
        obtain ⟨vs, e5, e6⟩ := strictOp_app e4
        obtain ⟨vf, vx, e7, e8, rfl⟩ := mapM_two e5
        rw [ev_name j (lf _)] at e7
        rw [ev_name j (lx _)] at e8
        cases e7; cases e8
        exact ⟨r2, e6, canon_idem _ (canon_canon _)⟩
    · rw [e2'] at e3; cases e3

/-- `[f EXCEPT ![k] = e]` where `k` is not in `f`'s domain is `f`. -/
theorem except_not_mem (h : M.Axioms) {F K V : U} (hF : M.holds (M.isAFcn F)) (hk : ¬ M.holds (M.mem K (M.DOMAIN F))) :
    M.except F K V = F := by
  unfold isAFcn at hF
  refine Eq.trans ?_ (holds_eq.1 hF).symm
  apply Fcn_congr h
  intro x hx
  exact cond_neg (fun e => hk (by rw [← holds_eq.1 e]; exact hx)) _ _

/-- `f[a]` of `[f EXCEPT ![k] = v]`, `a` in `f`'s domain. -/
theorem fapply_except (h : M.Axioms) {F K V A : U} (hA : M.holds (M.mem A (M.DOMAIN F))) :
    M.fapply (M.except F K V) A = M.cond (M.eq A K) V (M.fapply F A) := by
  unfold except
  rw [Fcn_apply h hA]

/-- ref's own names are not the module's: `EXCEPT`'s body is read as ref's. -/
theorem defs_core {N : _root_.Nat} {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ)
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') : ∀ o ∈ coreOps, w.defs.lookup o = none := fun o ho => by
  have := (hr.lookup_core ho).1
  rw [hw]
  cases hρ : ρ.lookup o with
  | some d => rw [hρ] at this; cases this
  | none => rw [hρ] at this; exact this

/-- `[f EXCEPT ![k]... = e]` of a function ref keeps unevaluated: ref keeps the result so too, a
function of the body `IF x = k THEN v ELSE f[x]` over the same set (`exceptBody`), or `f` where `k`
is not in its domain. `hE` is what the induction gives of `e`, as `update_rep`'s. -/
theorem update_lazyFcn (h : M.Axioms) (hι : M.Fresh ι) (hw : w.defs = Δ) {K n N : _root_.Nat} (hn : n ≤ K)
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {c : Ctx}
    (hc : c = tie Oracle.exec w n) {σ : St} {e : Expr} {E : U → U}
    (hE : ∀ old u, Rep M ι old u → ∀ r, part (c.ev σ (("@", .val old) :: ρ) e) = .ok r → Rep M ι r (E u))
    {k : Val} {ks : List Val} (hk : ∀ q ∈ k :: ks, Ground q ∧ M.Wf ι q) {f r : Val} {F : U}
    (rf : LazyFcnRep M ι w K f F) (ev : c.update σ ρ f (k :: ks) e = .ok r) :
    FcnValRep M ι w K r (M.update F ((k :: ks).map (M.ofVal ι)) E) := by
  obtain ⟨hF, L, x, b, ρ0, σ0, rfl, hx, hxk, hS, hA⟩ := id rf
  have hD := defs_core hw hr
  have gk := hk k (.head _)
  have rk : Rep M ι k (M.ofVal ι k) := ⟨gk.1, gk.2, rfl⟩
  simp only [Ctx.update] at ev
  subst hc
  have hinf : L.infinite = true := by
    cases hL : L.infinite
    · simp [hL, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    · rfl
  simp only [hinf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
  obtain ⟨t, et, ev⟩ := bind_ok ev
  have hmem := hS.memRep h hι n hn k t gk.1 gk.2 et
  rw [List.map_cons, update]
  cases t
  · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ev
    subst ev
    rw [except_not_mem h hF (fun hm => by simpa using hmem.2 hm)]
    exact .inr rf
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
    obtain ⟨r1, e1, ev⟩ := bind_ok ev
    obtain ⟨v, e2, ev⟩ := bind_ok ev
    simp only [pure, Except.pure, Except.ok.injEq] at ev
    subst ev
    have hm := hmem.1 rfl
    have rapp := (LazyFcnRep.app h hι rf hn rk e1).1
    have hv := update_rep h hι rfl hE ks r1 v _ (fun q hq => hk q (.tail _ hq)) rapp e2
    refine .inr ⟨?_, L, x, _, _, σ0, rfl, hx, hxk, ?_, ?_⟩
    · exact h.fcnIsAFcn _ _
    · rw [except, DOMAIN_Fcn h]; exact hS
    · intro k' hk' a A r' ra ea
      cases k' with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
      | succ j' =>
      obtain ⟨hm', ev'⟩ := app_lazy_ok ea
      have haD : M.holds (M.mem A (M.DOMAIN F)) := by
        have := (hS.memRep h hι j' (by omega) a true ra.1 ra.2.1 hm').1 rfl
        rwa [← ra.2.2] at this
      obtain ⟨j, hj, b, eb, hbt, hbf⟩ := exceptBody_ev hx hxk hD (rep_canon h ra).1 (rep_canon h rk).1 ev'
      have rb := eq_rep h hι (rep_canon h ra) (rep_canon h rk) eb
      rw [fapply_except h haD, rb.2.2, ofVal_bool]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [cond_neg not_holds_false]
        obtain ⟨r'', ea2, rfl⟩ := hbf rfl
        have hf : (Val.lazy (Lazy.fcn (Val.lazy L) x b ρ0 σ0)).canon = .lazy (Lazy.fcn (Val.lazy L) x b ρ0 σ0) := by
          unfold Val.canon; rfl
        rw [hf] at ea2
        exact rep_canon h (hA (j + 1) (by omega) a.canon A r'' (rep_canon h ra) ea2)
      · simp only [↓reduceIte]
        rw [cond_pos rfl, hbt rfl]
        exact rep_canon h hv

/-- `[f EXCEPT ![k]... = e]` of a function of ref's, kept unevaluated or not. -/
theorem update_fcnValRep (h : M.Axioms) (hι : M.Fresh ι) (hw : w.defs = Δ) {K n N : _root_.Nat} (hn : n ≤ K)
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {c : Ctx}
    (hc : c = tie Oracle.exec w n) {σ : St} {e : Expr} {E : U → U}
    (hE : ∀ old u, Rep M ι old u → ∀ r, part (c.ev σ (("@", .val old) :: ρ) e) = .ok r → Rep M ι r (E u))
    {k : Val} {ks : List Val} (hk : ∀ q ∈ k :: ks, Ground q ∧ M.Wf ι q) {f r : Val} {F : U}
    (rf : FcnValRep M ι w K f F) (ev : c.update σ ρ f (k :: ks) e = .ok r) :
    FcnValRep M ι w K r (M.update F ((k :: ks).map (M.ofVal ι)) E) := by
  rcases rf with rf | rf
  · exact .inl (update_rep h hι hc hE (k :: ks) f r F hk rf ev)
  · exact update_lazyFcn h hι hw hn hr hc hE hk rf ev

/-! ## As `Correct.lean`'s induction meets them: `strict` of `DOMAIN`, `=` and `#` -/

/-- `DOMAIN f` of a function of ref's, kept unevaluated or not. -/
theorem strict1_domain_fcnValRep (h : M.Axioms) {K n : _root_.Nat} {v d : Val} {F : U}
    (rf : FcnValRep M ι w K v F) (e : (tie Oracle.exec w n).strict1 "DOMAIN" v = .ok d) :
    SetRep M ι w K d (M.DOMAIN F) := by
  rcases rf with rf | rf
  · obtain ⟨gf, wf, rfl⟩ := rf
    exact .inl (domain_rep h (c := tie Oracle.exec w n) ⟨gf, wf, rfl⟩ e)
  · rw [strict1_domain] at e
    exact rf.domain e

/-- `f = g` of functions of ref's. -/
theorem strict2_eq_fcnValRep (h : M.Axioms) (hι : M.Fresh ι) {K n : _root_.Nat} {a b r : Val} {F G : U}
    (ra : FcnValRep M ι w K a F) (rb : FcnValRep M ι w K b G) (e : (tie Oracle.exec w n).strict2 "=" a b = .ok r) :
    Rep M ι r (M.op "=" [F, G]) := by
  rw [strict2_eq] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_ok e
  exact eq_fcnValRep h hι ra rb ee

/-- `f # g` of functions of ref's. -/
theorem strict2_neq_fcnValRep (h : M.Axioms) (hι : M.Fresh ι) {K n : _root_.Nat} {a b r : Val} {F G : U}
    (ra : FcnValRep M ι w K a F) (rb : FcnValRep M ι w K b G) (e : (tie Oracle.exec w n).strict2 "#" a b = .ok r) :
    Rep M ι r (M.op "#" [F, G]) := by
  rw [strict2_neq] at e
  obtain ⟨x, ee, rfl⟩ := bool_map_not_ok e
  have := eq_fcnValRep h hι ra rb ee
  show Rep M ι _ (M.not _)
  exact rep_of_holds isBool_not (by rw [holds_not, holds_of_rep this]; cases x <;> simp)

end Manyanlib.Ref.Spec.Model
