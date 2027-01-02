import Manyanlib.Ref.Spec.FcnLazy
import Manyanlib.Ref.Spec.PartRep
import Manyanlib.Ref.Spec.PartLazy
import Manyanlib.Ref.Spec.PartUpdate
import Manyanlib.Ref.Spec.PartMem
import Manyanlib.Ref.Spec.Unbound


/-!
# Ref's evaluator, in every model

Where ref's evaluator gives a value of an expression of a fragment
(`Core`), every model of TLAPS's axioms gives the expression, as `den`
means it, that value (`ev_sound`), its state standing for the moment
(`StRep`) and the module's definitions for their meanings (`DefsRep`).
The fragment: literals, `BOOLEAN`, state variables, primed or not, and
`UNCHANGED e`; names bound to values or to definitions, the module's or
`LET x == d`; operators, the module's or `LET F(x, ...) == d`, applied to
expressions; `IF`, `~`, `/\`, `\/`, `=>`, `<=>`, `=`, `#`, `\in` and `\notin`
(of `Nat`, `Int`, `SUBSET`, `Seq`, `[A -> B]`, `\X` and record sets too),
`\subseteq` (of those on either side: where ref answers, it enumerated the
left, `subseteq_setRep`), `\subset`, `\supseteq`, `\supset`,
`\cup`, `\cap`, `\`, `UNION`, `{...}`, `<<...>>`, `a..b`, `DOMAIN`, `f[a]`,
`+`, `-`, `*`, `\div`, `%`, `<`, `<=`, `>`, `>=`, unary `-`; `Len`, `Head`,
`Tail`, `\o`, `Append`, `SubSeq`, `Cardinality`, `^`, `IsFiniteSet` (`Cardinality`,
`IsFiniteSet` and `PrintT` of those sets too: of one not enumerated, ref answers only
that one it finds infinite is not finite, `preSet_rep`, `not_isFinite`); over a set, `\A`, `\E`, `CHOOSE`,
`{x \in S : P}`, `{e : x \in S}` and `[x \in S |-> e]`, of a set kept
unevaluated too where it is applied or under `DOMAIN` (`map_app_rep`, its
body not mentioning `$self`, which ref binds to it as it applies it), and where a definition
`f == [x \in S |-> e]` names it: applied, under `DOMAIN`, `EXCEPT`ed and compared (`fcnE_rep`); recursive
functions `f[x \in S] == e` over a set ref enumerates (`recfcn_rep`: ref's
function is the one `CHOOSE` picks, the only one satisfying the
definition, as ref finds `e`'s values with `f` applied only deeper), `S`
a value or a set expression such as `SUBSET T` (`recfcnSet`: where ref
answers, it enumerated `S`);
`LET f[x \in Nat] == IF x = 0 THEN a ELSE b IN e`, `f` applied in `a`
nowhere and in `b` only at `x - 1` (`natRec_rep`); `SelectSeq(s, LAMBDA x : P)` of a sequence (`selectOf_seq`); `STRING` as a set; records
`[h1 |-> e1, ...]`; `[f EXCEPT ![k]... = e, ...]`, `@` in `e`; a tuple or a record of set expressions, compared (`partE_rep`: a
member kept unevaluated where its set is, `PartRep`); and `CASE`,
with `OTHER` or not. `sem_sound` states it at a step between two states.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {Δ' : Scope U} (h : M.Axioms)
include h

section
variable {w : World} (hι : M.Fresh ι) (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars)
include hι hw hv
variable (hE : EnabledOk M ι θ Δ w)

omit h hι hv in
/-- The set operators', of what ref gives their arguments. -/
theorem eval_setOp {n N O R σ ρ ρ' o args v} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ho : o ∈ setOps)
    (ev : (tie Oracle.exec w n).eval σ ρ (.op o args) = .ok v)
    (hf : ∀ a ∈ args, ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → (tie Oracle.exec w n).force va = pure va) :
    ρ'.lookup o = none ∧ ∃ vs, args.mapM ((tie Oracle.exec w n).ev σ ρ) = .ok vs ∧
      (tie Oracle.exec w n).strict o vs = .ok v := by
  have ⟨l1, l2⟩ := hr.lookup_op (setOp_reserved o ho).1 (setOp_reserved o ho).2 (setOp_ne_self ho)
  have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at ev
  rw [op_set _ hl ho] at ev
  have hne : o ≠ "app" := by
    simp only [setOps, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨l2, strictOp_vals hne ev hf⟩


omit h hι hw hv in
theorem foldFcn_eq (c : Ctx) : ∀ (g out out' : List (Val × Val)), g.foldlM (fcnStep c) out = .ok out' →
    out' = out ++ g
  | [], out, out', e => by cases e; simp
  | (k, v) :: g, out, out', e => by
    rw [List.foldlM_cons] at e
    obtain ⟨out₁, e1, e⟩ := bind_ok e
    unfold fcnStep at e1
    obtain ⟨b, -, e1⟩ := bind_ok e1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at e1
      cases e1
      simpa using foldFcn_eq c g _ _ e
    · simp [undef, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at e1

omit h hι hw hv in
/-- A function ref makes is of the pairs it is given. -/
theorem mkFcn_fcn {c : Ctx} {g : List (Val × Val)} {r : Val} (e : c.mkFcn g = .ok r) : r = .fcn g := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', e⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  cases e
  simpa using foldFcn_eq c g [] g' eg'

omit hw hv in
/-- A function ref makes from a graph of keys it knows has keys no two equal in any model. -/
theorem mkFcn_nodup {n : _root_.Nat} {c : Ctx} (hc : c = tie Oracle.exec w n) {g : List (Val × Val)} {r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1) (e : c.mkFcn g = .ok r) : (g.map fun p => M.ofVal ι p.1).Nodup := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', -⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  obtain ⟨e', nd⟩ := fcn_fold h hι hc g [] g' (fun p hp => hk p (by simpa using hp)) (by simp) eg'
  simp only [List.nil_append] at e'; subst e'; exact nd

omit hw hv in
/-- A function ref makes from a graph, its values standing for sets: `PartRep`. -/
theorem mkFcn_part {n K : _root_.Nat} {c : Ctx} (hc : c = tie Oracle.exec w n) {F : U → U} {g : List (Val × Val)} {r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : (g.map fun p => M.ofVal ι p.1).Nodup → ∀ p ∈ g, SetRep M ι w K p.2 (F (M.ofVal ι p.1)))
    (e : c.mkFcn g = .ok r) : PartRep M ι w K r (M.Fcn (M.enum (g.map fun p => M.ofVal ι p.1)) F) := by
  obtain rfl := mkFcn_fcn e
  have nd := mkFcn_nodup h hι hc hk e
  refine ⟨g, rfl, wf_fcn.2 ⟨fun p hp => ⟨(hk p hp).2, setRep_wf (hv nd p hp)⟩, nd⟩, fun p hp => (hk p hp).1,
    h.fcnIsAFcn _ _, DOMAIN_Fcn h _ _, fun p hp => ?_⟩
  rw [Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp))]
  exact hv nd p hp

omit hι hw hv in
/-- A record's function, at the name of a field, gives the field's set. -/
theorem record_fapply {ρ' : Scope U} {m : Moment U} {fs : List (_root_.String × Expr)}
    (nd : (fs.map fun fe => M.str fe.1).Nodup) {i : _root_.Nat} (hi : i < fs.length) :
    M.fapply (M.Fcn (M.enum (fs.map fun fe => M.str fe.1)) fun y =>
      M.Case (M.tuple ((fs.map fun fe => M.str fe.1).map (M.eq y))) (M.tuple ((M.denFields ρ' fs).map (· m))))
      (M.str fs[i].1) = M.den ρ' fs[i].2 m := by
  rw [Fcn_apply h ((holds_mem_enum h).2 (List.mem_map.2 ⟨fs[i], List.getElem_mem hi, rfl⟩))]
  refine Case_eq h (by simp [denFields_eq]) ⟨i, by simp [hi], by simp only [List.getElem_map]; exact holds_eq.2 rfl⟩
    (fun j hj hp => ?_)
  simp only [List.getElem_map] at hp hj
  have := nd.eq_of_getElem_eq (i := i) (j := j) (by simp [hi]) (by simpa using hj)
    (by simp only [List.getElem_map]; exact holds_eq.1 hp)
  subst this
  simp only [denFields_eq, List.getElem_map]

/-- A function of the fragment, where ref gives a value of it at depth `n`, stands for the function in every
model, written out or kept unevaluated: a definition `f == [x \in S |-> e]` is evaluated again where it is
named (`FcnLit`); `EXCEPT`, as `Core.except`'s, updates it as `update_fcnValRep` has it. -/
theorem fcnE_rep {N : _root_.Nat} (n : _root_.Nat)
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (hN : n ≤ N) {K : _root_.Nat} (hnK : n ≤ K) (hKN : K ≤ N) (sb : SoundBelow M ι θ Δ w K)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cf : FcnE θ O R e)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : FcnValRep M ι w K v (M.den ρ' e m) := by
  cases cf with
  | core c => exact .inl (ih σ m hs ρ ρ' e v hr c ev)
  | @name _ _ f hO hR hc =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    rcases hr.fcn_def hO hR hc with ⟨ps, d, ρ₀, hps, h1⟩ | ⟨O₀, R₀, y, s, e₀, ρ₀, ρ₀', h1, h2, hl, r0⟩
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at e5
    · simp only [Ctx.eval] at e5
      rw [lookup_eq, hw, h1] at e5
      have rf := fcn_eval_rep h hι (n := j) (K := K) (by omega) hKN sb
        (fun σ m hs ρ ρ' e v hr se i hi ev => ihSLow i (by omega) K (by omega) hKN sb σ m hs ρ ρ' e v hr se ev)
        hs r0 hl.hx hl.hxk hl.hxR hl.cs hl.cb hl.hself e5
      rw [den, h2]
      exact rf.canon h
  | @lit _ _ y s body hx hxk hxR cs cb hself =>
    exact fcn_eval_rep h hι (n := n) hnK hKN sb
      (fun σ m hs ρ ρ' e v hr se i hi ev => ihSLow i hi K (by omega) hKN sb σ m hs ρ ρ' e v hr se ev)
      hs hr hx hxk hxR cs cb hself ev
  | @except _ _ f us hat cf' hne ck cv =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.except f us) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.except f us) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
    generalize hc : tie Oracle.exec w j = c at ihj e5
    simp only [Ctx.eval] at e5
    obtain ⟨F, eF, ev'⟩ := bind_ok e5
    clear e5
    obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
    have rF := fcnE_rep j (fun σ m hs ρ ρ' e v hr ce ev => ihj σ m hs ρ ρ' e v hr ce (hc ▸ ev))
      (fun i hi => ihLow i (by omega)) (fun i hi => ihSLow i (by omega)) (by omega) (K := K) (by omega) hKN sb hs hr
      cf' (hc ▸ eF₀)
    rw [rF.force c] at ef; cases ef
    simp only [den, denUpdates_eq]
    clear eF eF₀
    generalize M.den ρ' f m = u at rF
    induction us generalizing F u with
    | nil => cases ev'; exact rF.canon h
    | cons q us ihu =>
      rw [List.foldlM_cons] at ev'
      obtain ⟨F', e1, ev'⟩ := bind_ok ev'
      obtain ⟨ks, eks, e1⟩ := bind_ok e1
      have ⟨gk, hk⟩ := mapM_rep (g := fun k => M.den ρ' k m) (f := c.ev σ ρ)
        (fun k hk v' e' => ihj σ m hs ρ ρ' k v' hr (ck q (.head _) k hk) e') eks
      rcases ks with _ | ⟨k1, ks1⟩
      · exact absurd (List.map_eq_nil_iff.1 hk) (hne q (.head _))
      have rF' := update_fcnValRep h hι hw (by omega) hr hc.symm
        (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2 m)
        (fun old u' r' r e' => ihj σ m hs _ _ q.2 r (.val (by decide) hat r' hr) (cv q (.head _)) (soft_ok e'))
        gk rF e1
      rw [List.map_cons, List.foldl_cons, List.map_map]
      rw [← hk] at rF'
      exact ihu (fun q' hq' => hne q' (.tail _ hq')) (fun q' hq' => ck q' (.tail _ hq')) (fun q' hq' => cv q' (.tail _ hq')) F' ev' _ rF'
termination_by n

omit hw hv in
/-- `[x \in S |-> e]` over a set `S` written out, `e` a set expression: ref writes the function out, a
member kept unevaluated where its set is. -/
theorem part_fcn_rep {j K N : _root_.Nat}
    (ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {x : _root_.String} {s body : Expr} {S₀ v₀ : Val} (hx : x ∉ reserved) (hxR : x ∉ R) (cb : SetE θ O R body)
    (gS : Ground S₀) (wS : M.Wf ι S₀) (eS' : M.den ρ' s m = M.ofVal ι S₀)
    (e5 : (tie Oracle.exec w j).binder σ ρ .fcn x S₀ body = .ok v₀) :
    PartRep M ι w K v₀ (M.den ρ' (.bind .fcn x s body) m) := by
  simp only [den]
  cases gS with
  | @set l gl =>
    have hl : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
    unfold Ctx.binder at e5
    simp only at e5
    rw [eS', ofVal_set]
    obtain ⟨g, eg, e⟩ := bind_ok e5
    obtain ⟨hk, hv'⟩ := mapM_pair eg
    have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
    have := mkFcn_part h hι (K := K) rfl (F := fun u => M.den ((x, .exp fun _ => u) :: ρ') body m)
      (fun p hp => hl _ (hkl p hp))
      (fun _ p hp => ihj σ m hs _ _ body p.2
        (.val hx hxR ⟨(hl _ (hkl p hp)).1, (hl _ (hkl p hp)).2, rfl⟩ hr) cb (soft_ok (hv' p hp))) e
    rwa [show g.map (fun p => M.ofVal ι p.1) = l.map (M.ofVal ι) by rw [← hk, List.map_map]; rfl] at this
  | _ =>
    simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e5

/-- A tuple or a record of set expressions, where ref gives a value of it at depth `n`, stands for the
function in every model: written out, a member kept unevaluated where its set is (`PartRep`). -/
theorem partE_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {K : _root_.Nat} (hnK : n ≤ K) (hKN : K ≤ N) (sb : SoundBelow M ι θ Δ w K)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartE θ O R e)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : PartRep M ι w K v (M.den ρ' e m) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ j => exact ⟨j, rfl⟩
  have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
    fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) K (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
  cases cp with
  | @tuple _ _ bs cbs =>
    have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    have hlt : (tie Oracle.exec w j).lookup ρ "<<>>" = none := by rw [lookup_eq, hw, t1]
    simp only [Ctx.eval] at e5
    rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := bs) hlt (by decide) with
      e1' | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1'] at e5
    obtain ⟨vs', e6, e7⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => (ihj σ m hs ρ ρ' b vb hr (cbs b hb) eb).force _
    have er : v₀ = Manyanlib.Ref.tuple vs' := by
      unfold Ctx.strict at e7; simp only [pure, Except.pure] at e7; exact (Except.ok.inj e7).symm
    subst er
    obtain ⟨hlen, hget⟩ := mapM_getElem e6
    rw [den_coreOp (show "<<>>" ∈ coreOps by decide) t2]
    show PartRep M ι w K _ (M.tuple (bs.map fun b => M.den ρ' b m))
    refine (PartRep.tuple h (Us := bs.map fun b => M.den ρ' b m) (by simp [hlen]) fun i hi => ?_).canon h
    have hib : i < bs.length := hlen ▸ hi
    simp only [List.getElem_map]
    exact ihj σ m hs ρ ρ' bs[i] vs'[i] hr (cbs _ (List.getElem_mem hib)) (hget i hib)
  | @record _ _ fs cfs =>
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.record fs) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.record fs) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    simp only [Ctx.eval] at e5
    obtain ⟨g, eg, e6⟩ := bind_ok e5
    obtain ⟨vs', evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
      (f := fun fe => part ((tie Oracle.exec w j).ev σ ρ fe.2)) eg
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
    have rv : ∀ i (hi : i < fs.length), SetRep M ι w K (vs'[i]'(by omega)) (M.den ρ' fs[i].2 m) := fun i hi =>
      ihj σ m hs ρ ρ' fs[i].2 _ hr (cfs _ (List.getElem_mem hi)) (soft_ok (hget i hi))
    rw [hkeys] at nd
    refine PartRep.canon h ⟨_, rfl, wf_fcn.2 ⟨fun p hp => ⟨(hk p hp).2, ?_⟩, by rw [hkeys]; exact nd⟩,
      fun p hp => (hk p hp).1, ?_, ?_, fun p hp => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      have hi' : i < fs.length := by simpa [hlen] using hi
      simp only [List.getElem_zip, List.getElem_map]
      exact setRep_wf (rv i hi')
    · simp only [den]; exact h.fcnIsAFcn _ _
    · simp only [den]; rw [DOMAIN_Fcn h, hkeys]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      have hi' : i < fs.length := by simpa [hlen] using hi
      simp only [List.getElem_zip, List.getElem_map, ofVal_str]
      simp only [den]
      rw [record_fapply h nd hi']
      exact rv i hi'
  | @fcn _ _ x s body hx hxR cs cb =>
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    obtain ⟨gS, wS, eS'⟩ := ihLow j (by omega) N (by omega) σ m hs ρ ρ' s S₀ hr cs es
    rw [force_ground _ gS] at ef; cases ef
    exact PartRep.canon h (part_fcn_rep h hι ihj hs hr hx hxR cb gS wS eS' e5)
  | @except _ _ f' k c cf ck cc hpl =>
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.except f' [([k], c)]) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.except f' [([k], c)]) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    have ihC : ∀ σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
    simp only [Ctx.eval] at e5
    obtain ⟨F, eF, ev'⟩ := bind_ok e5
    obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
    have rF := partE_rep j (fun i hi => ihSLow i (by omega)) (fun i hi => ihLow i (by omega)) (by omega) hKN sb hs hr cf eF₀
    generalize hc : tie Oracle.exec w j = c' at ihC ef ev' eF₀
    rw [rF.force c'] at ef; cases ef
    simp only [den, denUpdates_eq, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [List.foldlM_cons] at ev'
    obtain ⟨F', e1, ev'⟩ := bind_ok ev'
    obtain ⟨ks, eks, e1⟩ := bind_ok e1
    cases ev'
    obtain ⟨hlen, hget⟩ := mapM_getElem eks
    obtain ⟨k1, rfl⟩ : ∃ k1, ks = [k1] := by
      rcases ks with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
      exact ⟨a, rfl⟩
    have rk := ihC σ m hs ρ ρ' k k1 hr ck (hc ▸ hget 0 (by simp))
    have hpl0 : ∀ o ∈ plainOps, (ρ.lookup o <|> w.defs.lookup o) = none := fun o ho => by
      have hc : o ∈ coreOps := by revert o; decide
      rw [hw]; exact (hr.lookup_op (reserved_of_core hc) (core_not_prelude o hc) (core_ne_self hc)).1
    have rF' := update_partRep h hι (K := K) hc.symm (E := fun _ => M.den ρ' c m) (σ := σ) (ρ := ρ) (e := c)
      (fun old _ _ r e' => ihj σ m hs ρ ρ' c r hr cc (by rw [← plain_ev hpl0 j c hpl σ (old := old)]; exact soft_ok (hc ▸ e')))
      ⟨rk.1, rk.2.1⟩ rF e1
    refine PartRep.canon h ?_
    simp only [den_plain hpl]
    rw [rk.2.2]
    exact rF'
  | @letOp _ _ x ps d body hx hps hp hpR hfo hsl cd cr cs cb hcd =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.letIn x ps d body) = .ok v at ev
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rcases e5 : (tie Oracle.exec w j).ev σ ((x, .op ps d ρ) :: ρ) body with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact PartRep.canon h (partE_rep j (fun j' hj => ihSLow j' (by omega)) (fun j' hj => ihLow j' (by omega))
      (by omega) hKN sb hs
      (.op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd) cb e5)
  | @exceptAt _ _ f' k cf ck =>
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.except f' [([k], .name "@")]) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.except f' [([k], .name "@")]) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    have ihC : ∀ σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
    simp only [Ctx.eval] at e5
    obtain ⟨F, eF, ev'⟩ := bind_ok e5
    obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
    have rF := partE_rep j (fun i hi => ihSLow i (by omega)) (fun i hi => ihLow i (by omega)) (by omega) hKN sb hs hr cf eF₀
    generalize hc : tie Oracle.exec w j = c' at ihC ef ev' eF₀
    rw [rF.force c'] at ef; cases ef
    simp only [den, denUpdates_eq, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [List.foldlM_cons] at ev'
    obtain ⟨F', e1, ev'⟩ := bind_ok ev'
    obtain ⟨ks, eks, e1⟩ := bind_ok e1
    cases ev'
    obtain ⟨hlen, hget⟩ := mapM_getElem eks
    obtain ⟨k1, rfl⟩ : ∃ k1, ks = [k1] := by
      rcases ks with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
      exact ⟨a, rfl⟩
    have rk := ihC σ m hs ρ ρ' k k1 hr ck (hc ▸ hget 0 (by simp))
    have rF' := update_partRep h hι (K := K) hc.symm (E := fun u => u) (σ := σ) (ρ := ρ) (e := .name "@")
      (fun old u ro r e' => by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := by
          cases j with
          | zero => rw [← hc] at e'; simp [tie, soft, unknown, throw, throwThe, MonadExceptOf.throw] at e'
          | succ j' => exact ⟨j', rfl⟩
        rw [← hc, ev_succ] at e'
        simp [Ctx.eval, lookup_eq, List.lookup] at e'
        cases soft_ok e'; exact ro.canon h)
      ⟨rk.1, rk.2.1⟩ rF e1
    refine PartRep.canon h ?_
    simp only [den, List.lookup, beq_self_eq_true, ↓reduceIte]
    rw [rk.2.2]
    exact rF'
termination_by n
decreasing_by all_goals omega

/-- So does a function `[x \in S |-> e]` of set expressions, where `S` is a set ref keeps unevaluated:
a function kept so (`PartValRep`). -/
theorem partL_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {K : _root_.Nat} (hnK : n ≤ K) (hKN : K ≤ N) (sb : SoundBelow M ι θ Δ w K)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartL θ O R e)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : PartValRep M ι w K v (M.den ρ' e m) := by
  cases cp with
  | part cp => exact .inl (partE_rep h hι hw hv n ihSLow ihLow hnK hKN sb hs hr cp ev)
  | @fcn _ _ x s body hx hxR cs cb =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
      | succ j => exact ⟨j, rfl⟩
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) K (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok v at ev
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ev; cases ev
    rw [e5] at ev; cases ev
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihj σ m hs ρ ρ' s S₀ hr cs es
    rw [rS.force] at ef; cases ef
    refine PartValRep.canon h ?_
    rcases id rS with ⟨gS, wS, eS'⟩ | ⟨⟨L, rfl⟩, -⟩
    · exact .inl (part_fcn_rep h hι ihj hs hr hx hxR cb gS wS eS' e5)
    · cases binder_fcn_lazy e5
      refine .inr ⟨L, x, body, ρ, σ, rfl, ?_⟩
      rw [den, holds_eq.1 (h.DOMAIN _ _)]
      exact rS

omit hι hw hv in
/-- A set of values standing for sets, in canonical form: `canon` keeps one
of the values of each code, and each value kept unevaluated. -/
theorem setsRep_canon {K : _root_.Nat} {out : List Val} {X : U} (rs : SetsRep M ι w K out X) :
    ∃ out', (Val.set out).canon = .set out' ∧ SetsRep M ι w K out' X := by
  rw [canon_set]
  refine ⟨_, rfl, fun u hu => ?_, fun Y hY => ?_⟩
  · obtain ⟨⟨v, hv⟩, -, rfl⟩ := List.mem_map.1 (mem_sortBy Val.code hu)
    obtain ⟨Y, hY, rv⟩ := rs.1 v hv
    exact ⟨Y, hY, rv.canon h⟩
  · obtain ⟨v, hv, rv⟩ := rs.2 Y hY
    have hc : v.canon ∈ out.attach.map fun ⟨a, _⟩ => a.canon := List.mem_map.2 ⟨⟨v, hv⟩, List.mem_attach _ _, rfl⟩
    by_cases hg : v.canon.ground
    · obtain ⟨b, hb, e⟩ := sortBy_complete Val.code hc
      have gb : b.ground := by
        cases hb' : b.ground
        · have := code_lt_six hg
          rw [← e] at this
          simp [Val.code, hb'] at this
        · rfl
      exact ⟨b, hb, by rw [code_inj gb hg e]; exact rv.canon h⟩
    · exact ⟨_, mem_sortBy_six Val.code hc (by simp [Val.code, hg]), rv.canon h⟩

omit hw hv in
/-- `{b : y \in s}` of set expressions: its values stand for the sets of
its members. -/
theorem map_setsRep {n K N : _root_.Nat} {O R} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (ihS : ∀ {O R} ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {y : _root_.String} {s b : Expr} (hy : y ∉ reserved) (hyR : y ∉ R) (cs : SetE θ O R s) (cb : SetE θ O R b)
    {va : Val} (ev : (tie Oracle.exec w n).eval σ ρ (.bind .map y s b) = .ok va) :
    ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.bind .map y s b) m) := by
  simp only [Ctx.eval] at ev
  obtain ⟨S, eS, ev⟩ := bind_ok ev
  obtain ⟨S₀, es, ef⟩ := bind_ok eS
  have rS := ihS ρ ρ' s S₀ hr cs es
  rw [rS.force] at ef; cases ef
  unfold Ctx.binder at ev; simp only at ev
  obtain ⟨l, el, ev'⟩ := bind_ok ev
  rcases rS with ⟨gS, wS, eS'⟩ | ⟨⟨L, rfl⟩, -⟩
  · cases gS with
    | @set l' gl =>
      simp only [asSet, pure, Except.pure, Except.ok.injEq] at el; subst l'
      obtain ⟨vs, evs, ev''⟩ := bind_ok ev'
      obtain ⟨hl, hv⟩ := mapM_getElem evs
      have hB : ∀ i (hi : i < l.length), SetRep M ι w K (vs[i]'(hl ▸ hi))
          (M.den ((y, .exp fun _ => M.ofVal ι l[i]) :: ρ') b m) := fun i hi =>
        ihS _ _ b _ (.val hy hyR ⟨gl _ (List.getElem_mem _), wf_set.1 wS _ (List.getElem_mem _), rfl⟩ hr) cb
          (soft_ok (hv i hi))
      have hden : M.den ρ' (.bind .map y s b) m =
          M.setOfAll (M.den ρ' s m) fun u => M.den ((y, .exp fun _ => u) :: ρ') b m := by
        simp only [den]
      rw [hden]
      refine mkSet_setsRep h hι (fun v hvs => ?_) (fun Y hY => ?_) ev''
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
        refine ⟨_, ?_, hB i (by omega)⟩
        rw [holds_mem_setOfAll h, eS', ofVal_set]
        exact ⟨_, (holds_mem_enum h).2 (List.mem_map_of_mem (List.getElem_mem _)), rfl⟩
      · rw [holds_mem_setOfAll h, eS', ofVal_set] at hY
        obtain ⟨u, hu, rfl⟩ := hY
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hu)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ⟨_, List.getElem_mem _, hB i hi⟩
    | _ => simp [asSet, unknown, throw, throwThe, MonadExceptOf.throw] at el
  · simp [asSet, unknown, throw, throwThe, MonadExceptOf.throw] at el

/-- `{S1, ..., Sn}` of set expressions, where ref gives a value of it at depth `n`: a set of values, each standing
for a set (`SetsRep`), a member kept unevaluated where ref keeps its set so. -/
theorem sets_lit_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {K : _root_.Nat} (hnK : n ≤ K) (hKN : K ≤ N) (sb : SoundBelow M ι θ Δ w K)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : SetsE θ O R S)
    (ev : (tie Oracle.exec w n).ev σ ρ S = .ok v) : ∃ out, v = .set out ∧ SetsRep M ι w K out (M.den ρ' S m) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ n' => exact ⟨n', rfl⟩
  change Val.canon <$> (tie Oracle.exec w n').eval σ ρ S = .ok v at ev
  rcases e1 : (tie Oracle.exec w n').eval σ ρ S with _ | v₀
  · rw [e1] at ev; cases ev
  rw [e1] at ev; cases ev
  have ihB : ∀ e v, SetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
    fun e v ce ee => ihSLow n' (by omega) K (by omega) hKN sb σ m hs ρ ρ' e v hr ce ee
  have ihB' : ∀ {O R} ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
    fun ρ ρ' e v hr ce ee => ihSLow n' (by omega) K (by omega) hKN sb σ m hs ρ ρ' e v hr ce ee
  cases cs with
  | @lit _ _ bs cbs =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "{}" ∈ setOps by decide) e1
      fun d hd vd ed => (ihB d vd (cbs d hd) ed).force _
    obtain ⟨hl, hv'⟩ := mapM_getElem e2
    rw [den_setOp (show "{}" ∈ setOps by decide) l2]
    have e3' : (tie Oracle.exec w n').mkSet vs = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
    have hmem : ∀ Y, M.holds (M.mem Y (M.op "{}" (bs.map (M.den ρ' · m)))) ↔ Y ∈ bs.map (M.den ρ' · m) :=
      fun Y => holds_mem_enum h
    obtain ⟨out, rfl, rs⟩ := mkSet_setsRep h hι (X := M.op "{}" (bs.map (M.den ρ' · m)))
      (fun v hvs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
        exact ⟨_, (hmem _).2 (List.mem_map_of_mem (List.getElem_mem (by omega))),
          ihB _ _ (cbs _ (List.getElem_mem (by omega))) (hv' i (by omega))⟩)
      (fun Y hY => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hmem Y).1 hY)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact ⟨_, List.getElem_mem (by omega), ihB _ _ (cbs _ (List.getElem_mem _)) (hv' i hi)⟩) e3'
    exact setsRep_canon h rs
  | @map _ _ y s b hy hyR cs' cb =>
    obtain ⟨out, rfl, rs⟩ := map_setsRep h hι hr ihB' hy hyR cs' cb e1
    exact setsRep_canon h rs

/-- A set of tuples, records and functions of set expressions, where ref gives a value of it at depth `n`, is
enumerated, and its members stand for the members of the set of functions (`PartsRep`). -/
theorem partSet_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    {K : _root_.Nat} (hnK : n ≤ K) (hKN : K ≤ N) (sb : SoundBelow M ι θ Δ w K)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartSetE θ O R S)
    (ev : (tie Oracle.exec w n).ev σ ρ S = .ok v) : ∃ out, v = .set out ∧ PartsRep M ι w K out (M.den ρ' S m) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ n' => exact ⟨n', rfl⟩
  change Val.canon <$> (tie Oracle.exec w n').eval σ ρ S = .ok v at ev
  rcases e1 : (tie Oracle.exec w n').eval σ ρ S with _ | v₀
  · rw [e1] at ev; cases ev
  rw [e1] at ev; cases ev
  have ihB : ∀ e v, PartE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → PartRep M ι w K v (M.den ρ' e m) :=
    fun e v ce ee => partE_rep h hι hw hv n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega)
      hKN sb hs hr ce ee
  cases cs with
  | @enum _ _ bs cbs =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "{}" ∈ setOps by decide) e1
      fun d hd vd ed => (ihB d vd (cbs d hd) ed).force _
    obtain ⟨hl, hv'⟩ := mapM_getElem e2
    rw [den_setOp (show "{}" ∈ setOps by decide) l2]
    have e3' : (tie Oracle.exec w n').mkSet vs = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
    have hmem : ∀ Y, M.holds (M.mem Y (M.op "{}" (bs.map (M.den ρ' · m)))) ↔ Y ∈ bs.map (M.den ρ' · m) :=
      fun Y => holds_mem_enum h
    obtain ⟨out, rfl, rs⟩ := mkSet_partsRep h hι (X := M.op "{}" (bs.map (M.den ρ' · m)))
      (fun v hvs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
        exact ⟨_, (hmem _).2 (List.mem_map_of_mem (List.getElem_mem (by omega))),
          ihB _ _ (cbs _ (List.getElem_mem (by omega))) (hv' i (by omega))⟩)
      (fun Y hY => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hmem Y).1 hY)
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        exact ⟨_, List.getElem_mem (by omega), ihB _ _ (cbs _ (List.getElem_mem _)) (hv' i hi)⟩) e3'
    exact PartsRep.canon h rs
  | @cup _ _ a b ca cb =>
    have ih : ∀ e, PartSetE θ O R e → ∀ v, (tie Oracle.exec w n').ev σ ρ e = .ok v →
        ∃ out, v = .set out ∧ PartsRep M ι w K out (M.den ρ' e m) := fun e ce v ee =>
      partSet_rep n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega)
        hKN sb hs hr ce ee
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "\\cup" ∈ setOps by decide) e1 fun d hd vd ed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨out, rfl, -⟩ := ih _ ca vd ed; rfl
      · obtain ⟨out, rfl, -⟩ := ih _ cb vd ed; rfl
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    obtain ⟨o1, rfl, r1⟩ := ih _ ca va ea
    obtain ⟨o2, rfl, r2⟩ := ih _ cb vb eb
    rw [den_setOp (show "\\cup" ∈ setOps by decide) l2]
    have e3' : (tie Oracle.exec w n').mkSet (o1 ++ o2) = .ok v₀ := by
      have e4 : (tie Oracle.exec w n').strict2 "\\cup" (.set o1) (.set o2) = .ok v₀ := by
        rw [← e3]; unfold Ctx.strict; rfl
      rw [strict2_cup] at e4; exact e4
    show ∃ out, _ = _ ∧ PartsRep M ι w K out (M.union (M.den ρ' a m) (M.den ρ' b m))
    obtain ⟨out, rfl, rs⟩ := mkSet_partsRep h hι (X := M.union (M.den ρ' a m) (M.den ρ' b m))
      (fun u hu => by
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨Y, hY, ru⟩ := r1.1 u hu
          exact ⟨Y, by rw [holds_mem_union h]; exact .inl hY, ru⟩
        · obtain ⟨Y, hY, ru⟩ := r2.1 u hu
          exact ⟨Y, by rw [holds_mem_union h]; exact .inr hY, ru⟩)
      (fun Y hY => by
        rcases (holds_mem_union h).1 hY with hY | hY
        · obtain ⟨u, hu, ru⟩ := r1.2 Y hY
          exact ⟨u, List.mem_append.2 (.inl hu), ru⟩
        · obtain ⟨u, hu, ru⟩ := r2.2 Y hY
          exact ⟨u, List.mem_append.2 (.inr hu), ru⟩) e3'
    exact PartsRep.canon h rs
  | @cap _ _ a b ca cb =>
    have ih : ∀ e, PartSetE θ O R e → ∀ v, (tie Oracle.exec w n').ev σ ρ e = .ok v →
        ∃ out, v = .set out ∧ PartsRep M ι w K out (M.den ρ' e m) := fun e ce v ee =>
      partSet_rep n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega)
        hKN sb hs hr ce ee
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "\\cap" ∈ setOps by decide) e1 fun d hd vd ed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨out, rfl, -⟩ := ih _ ca vd ed; rfl
      · obtain ⟨out, rfl, -⟩ := ih _ cb vd ed; rfl
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    obtain ⟨o1, rfl, r1⟩ := ih _ ca va ea
    obtain ⟨o2, rfl, r2⟩ := ih _ cb vb eb
    rw [den_setOp (show "\\cap" ∈ setOps by decide) l2]
    have e4 : (tie Oracle.exec w n').strict2 "\\cap" (.set o1) (.set o2) = .ok v₀ := by
      rw [← e3]; unfold Ctx.strict; rfl
    rw [strict2_cap] at e4
    obtain ⟨l, el, e5⟩ := bind_ok e4
    show ∃ out, _ = _ ∧ PartsRep M ι w K out (M.inter (M.den ρ' a m) (M.den ρ' b m))
    obtain ⟨out, rfl, rs⟩ := mkSet_filter_partsRep h hι (n := n') (Z := M.inter (M.den ρ' a m) (M.den ρ' b m)) (q := true) r1 (v₂ := .set o2) (PartMemRep.of_parts h hι (r2.mono (K := n') (by omega))) (by omega)
      (fun Y => by rw [holds_mem_inter h]; simp) (fun u _ t et => ⟨t, et, by simp⟩) el e5
    exact PartsRep.canon h rs
  | @minus _ _ a b ca cb =>
    have ih : ∀ e, PartSetE θ O R e → ∀ v, (tie Oracle.exec w n').ev σ ρ e = .ok v →
        ∃ out, v = .set out ∧ PartsRep M ι w K out (M.den ρ' e m) := fun e ce v ee =>
      partSet_rep n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega)
        hKN sb hs hr ce ee
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "\\" ∈ setOps by decide) e1 fun d hd vd ed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨out, rfl, -⟩ := ih _ ca vd ed; rfl
      · obtain ⟨out, rfl, -⟩ := ih _ cb vd ed; rfl
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    obtain ⟨o1, rfl, r1⟩ := ih _ ca va ea
    obtain ⟨o2, rfl, r2⟩ := ih _ cb vb eb
    rw [den_setOp (show "\\" ∈ setOps by decide) l2]
    have e4 : (tie Oracle.exec w n').strict2 "\\" (.set o1) (.set o2) = .ok v₀ := by
      rw [← e3]; unfold Ctx.strict; rfl
    rw [strict2_setminus] at e4
    simp only [Val.isSet, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e4
    obtain ⟨l, el, e5⟩ := bind_ok e4
    show ∃ out, _ = _ ∧ PartsRep M ι w K out (M.setminus (M.den ρ' a m) (M.den ρ' b m))
    obtain ⟨out, rfl, rs⟩ := mkSet_filter_partsRep h hι (n := n') (Z := M.setminus (M.den ρ' a m) (M.den ρ' b m)) (q := false) r1 (v₂ := .set o2) (PartMemRep.of_parts h hι (r2.mono (K := n') (by omega))) (by omega)
      (fun Y => by rw [holds_mem_setminus h]; simp) (fun u _ t et => by
        obtain ⟨t', et', rfl⟩ := bool_map_not_ok' et
        exact ⟨t', et', by cases t' <;> simp⟩) el e5
    exact PartsRep.canon h rs
termination_by n

omit hv in
/-- `Seq(B)` of a set `B` of sets, where ref gives a value of it at depth `n + 1`: what `\in` answers of a function
ref has written out, standing for a function whose values may be kept unevaluated. -/
theorem partMem_seq {n N : _root_.Nat} {O R} {σ : St} {m : Moment U} {ρ : Env} {ρ' : Scope U} {b : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hB : ∀ vb, (tie Oracle.exec w n).ev σ ρ b = .ok vb → SetRep M ι w n vb (M.den ρ' b m) ∧
      (vb.isSet = true → SetMemRep M ι w n vb (M.den ρ' b m)))
    (ev : (tie Oracle.exec w (n + 1)).ev σ ρ (.op "Seq" [b]) = .ok v) :
    (∀ c : Ctx, c.force v = pure v) ∧ PartMemRep M ι w (n + 1) v (M.den ρ' (.op "Seq" [b]) m) ∧ v.isSet = true := by
  change Val.canon <$> (tie Oracle.exec w n).eval σ ρ (.op "Seq" [b]) = .ok v at ev
  rcases e1 : (tie Oracle.exec w n).eval σ ρ (.op "Seq" [b]) with _ | v₀
  · rw [e1] at ev; cases ev
  rw [e1] at ev; cases ev
  obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "Seq" ∈ setOps by decide) e1 fun d hd vd ed => by
    simp only [List.mem_singleton] at hd; subst hd; exact (hB vd ed).1.force _
  obtain ⟨vb, eb, rfl⟩ := mapM_one e2
  rw [den_setOp (show "Seq" ∈ setOps by decide) l2]
  obtain ⟨rb, rm⟩ := hB vb eb
  rcases seq_partRep h hι rb rm e3 with ⟨out, rfl, rs⟩ | ⟨rfl, rm'⟩
  · obtain ⟨out', hc, rs'⟩ := PartsRep.canon h rs
    rw [hc]; exact ⟨fun c => rfl, PartMemRep.of_parts h hι rs', rfl⟩
  · rw [canon_lazy]; exact ⟨fun c => rfl, rm', rfl⟩

omit hv in
/-- `[A -> B]` of an enumerated `A` and a set `B` of sets, where ref gives a value of it at depth `n + 1`: what
`\in` answers of a function ref has written out, standing for a function whose values may be kept unevaluated. -/
theorem partMem_fun {n N : _root_.Nat} {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U}
    {a b : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (ihA : ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → SetRep M ι w n va (M.den ρ' a m))
    (hB : ∀ vb, (tie Oracle.exec w n).ev σ ρ b = .ok vb → SetRep M ι w n vb (M.den ρ' b m) ∧
      (vb.isSet = true → SetMemRep M ι w n vb (M.den ρ' b m)))
    (ev : (tie Oracle.exec w (n + 1)).ev σ ρ (.op "->" [a, b]) = .ok v) :
    (∀ c : Ctx, c.force v = pure v) ∧ PartMemRep M ι w (n + 1) v (M.den ρ' (.op "->" [a, b]) m) ∧ v.isSet = true := by
  change Val.canon <$> (tie Oracle.exec w n).eval σ ρ (.op "->" [a, b]) = .ok v at ev
  rcases e1 : (tie Oracle.exec w n).eval σ ρ (.op "->" [a, b]) with _ | v₀
  · rw [e1] at ev; cases ev
  rw [e1] at ev; cases ev
  obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "->" ∈ setOps by decide) e1 fun d hd vd ed => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact (ihA vd ed).force _
    · exact (hB vd ed).1.force _
  obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
  rw [den_setOp (show "->" ∈ setOps by decide) l2]
  obtain ⟨rb, rm⟩ := hB vb eb
  rcases funSet_partRep h hι (ihA va ea) rb rm e3 with ⟨out, rfl, rs⟩ | ⟨rfl, rm'⟩
  · obtain ⟨out', hc, rs'⟩ := PartsRep.canon h rs
    rw [hc]; exact ⟨fun c => rfl, PartMemRep.of_parts h hι rs', rfl⟩
  · rw [canon_lazy]; exact ⟨fun c => rfl, rm', rfl⟩

/-- `[A -> B]` or `Seq(B)` of a set `B` of sets, where ref gives a value of it at depth `n`: a set, and `\in` of a
function ref has written out answers as every model has it. -/
theorem partFun_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (hnN : n ≤ N) (sb : SoundBelow M ι θ Δ w n)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartFunE θ O R S)
    (ev : (tie Oracle.exec w n).ev σ ρ S = .ok v) :
    (∀ c : Ctx, c.force v = pure v) ∧ PartMemRep M ι w n v (M.den ρ' S m) ∧ v.isSet = true := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ n' => exact ⟨n', rfl⟩
  have ihC : ∀ e v, Core θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
    fun e v ce ee => ihLow n' (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ee
  have ihB : ∀ e v, SetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w n' v (M.den ρ' e m) :=
    fun e v ce ee => ihSLow n' (by omega) n' (Nat.le_refl _) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' e v hr ce ee
  have succ_of : ∀ {e v}, (tie Oracle.exec w n').ev σ ρ e = .ok v → ∃ j, n' = j + 1 := fun {e v} ee => by
    cases n' with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ee
    | succ j => exact ⟨j, rfl⟩
  cases cs with
  | @funCore _ _ a b ca cb =>
    exact partMem_fun h hι hw hs hr (fun va ea => ihB a va ca ea) (fun vb eb =>
      ⟨.inl (ihC b vb cb eb), fun hs => SetMemRep.of_repSet h hι (ihC b vb cb eb) hs⟩) ev
  | @funSubset _ _ a t ca ct =>
    exact partMem_fun h hι hw hs hr (fun va ea => ihB a va ca ea) (fun vb eb =>
      ⟨ihB _ vb (.subset ct) eb, fun _ => by
        obtain ⟨j, hj⟩ := succ_of eb
        subst hj
        change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.op "SUBSET" [t]) = .ok vb at eb
        rcases e1 : (tie Oracle.exec w j).eval σ ρ (.op "SUBSET" [t]) with _ | v₀
        · rw [e1] at eb; cases eb
        rw [e1] at eb; cases eb
        have ihT : ∀ vt, (tie Oracle.exec w j).ev σ ρ t = .ok vt → SetRep M ι w j vt (M.den ρ' t m) := fun vt et =>
          ihSLow j (by omega) j (Nat.le_refl _) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' t vt hr ct et
        obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "SUBSET" ∈ setOps by decide) e1 fun d hd vd ed => by
          simp only [List.mem_singleton] at hd; subst hd; exact (ihT vd ed).force _
        obtain ⟨vt, et, rfl⟩ := mapM_one e2
        rw [den_setOp (show "SUBSET" ∈ setOps by decide) l2]
        exact subset_setMemRep h hι (ihT vt et) e3⟩) ev
  | @seqCore _ _ b cb =>
    exact partMem_seq h hι hw hr (fun vb eb =>
      ⟨.inl (ihC b vb cb eb), fun hs => SetMemRep.of_repSet h hι (ihC b vb cb eb) hs⟩) ev
  | @seqSubset _ _ t ct =>
    exact partMem_seq h hι hw hr (fun vb eb =>
      ⟨ihB _ vb (.subset ct) eb, fun _ => by
        obtain ⟨j, hj⟩ := succ_of eb
        subst hj
        change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.op "SUBSET" [t]) = .ok vb at eb
        rcases e1 : (tie Oracle.exec w j).eval σ ρ (.op "SUBSET" [t]) with _ | v₀
        · rw [e1] at eb; cases eb
        rw [e1] at eb; cases eb
        have ihT : ∀ vt, (tie Oracle.exec w j).ev σ ρ t = .ok vt → SetRep M ι w j vt (M.den ρ' t m) := fun vt et =>
          ihSLow j (by omega) j (Nat.le_refl _) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' t vt hr ct et
        obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "SUBSET" ∈ setOps by decide) e1 fun d hd vd ed => by
          simp only [List.mem_singleton] at hd; subst hd; exact (ihT vd ed).force _
        obtain ⟨vt, et, rfl⟩ := mapM_one e2
        rw [den_setOp (show "SUBSET" ∈ setOps by decide) l2]
        exact subset_setMemRep h hι (ihT vt et) e3⟩) ev

/-- A set of tuples, records and functions of set expressions, or `[A -> B]` of a set `B` of sets, where ref gives
a value of it at depth `n`: `\in` of a function ref has written out answers as every model has it. -/
theorem partMem_rep {N : _root_.Nat} (n : _root_.Nat)
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (hnN : n ≤ N) (sb : SoundBelow M ι θ Δ w n)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : PartMemE θ O R S)
    (ev : (tie Oracle.exec w n).ev σ ρ S = .ok v) :
    (∀ c : Ctx, c.force v = pure v) ∧ PartMemRep M ι w n v (M.den ρ' S m) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ n' => exact ⟨n', rfl⟩
  have ihA : ∀ e v, PartSetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v →
      ∃ out, v = .set out ∧ PartsRep M ι w (n' + 1) out (M.den ρ' e m) := fun e v ce ee =>
    partSet_rep h hι hw hv n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega) hnN sb hs hr ce ee
  have ihF : ∀ e v, PartFunE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v →
      (∀ c : Ctx, c.force v = pure v) ∧ PartMemRep M ι w n' v (M.den ρ' e m) ∧ v.isSet = true := fun e v ce ee =>
    partFun_rep h hι hw hv n' (fun j hj => ihSLow j (by omega)) (fun j hj => ihLow j (by omega)) (by omega)
      (sb.mono (by omega)) hs hr ce ee
  cases cs with
  | sets cs =>
    obtain ⟨out, rfl, rs⟩ := partSet_rep h hι hw hv (n' + 1) ihSLow ihLow (Nat.le_refl _) hnN sb hs hr cs ev
    exact ⟨fun c => rfl, PartMemRep.of_parts h hι rs⟩
  | «fun» cs =>
    obtain ⟨hf, rm, -⟩ := partFun_rep h hι hw hv (n' + 1) ihSLow ihLow hnN sb hs hr cs ev
    exact ⟨hf, rm⟩
  | @capFun _ _ a b ca cb =>
    change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.op "\\cap" [a, b]) = .ok v at ev
    rcases e1 : (tie Oracle.exec w n').eval σ ρ (.op "\\cap" [a, b]) with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "\\cap" ∈ setOps by decide) e1 fun d hd vd ed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨out, rfl, -⟩ := ihA _ _ ca ed; rfl
      · exact (ihF _ _ cb ed).1 _
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    obtain ⟨o1, rfl, r1⟩ := ihA _ _ ca ea
    obtain ⟨-, r2, -⟩ := ihF _ _ cb eb
    rw [den_setOp (show "\\cap" ∈ setOps by decide) l2]
    have e4 : (tie Oracle.exec w n').strict2 "\\cap" (.set o1) vb = .ok v₀ := by
      rw [← e3]; unfold Ctx.strict; rfl
    rw [strict2_cap] at e4
    obtain ⟨l, el, e5⟩ := bind_ok e4
    show _ ∧ PartMemRep M ι w (n' + 1) _ (M.inter (M.den ρ' a m) (M.den ρ' b m))
    obtain ⟨out, rfl, rs⟩ := mkSet_filter_partsRep h hι (n := n') (K := n' + 1) (Z := M.inter (M.den ρ' a m) (M.den ρ' b m)) (q := true)
      r1 r2 (by omega) (fun Y => by rw [holds_mem_inter h]; simp) (fun u _ t et => ⟨t, et, by simp⟩) el e5
    obtain ⟨out', hc, rs'⟩ := PartsRep.canon h rs
    rw [hc]; exact ⟨fun c => rfl, PartMemRep.of_parts h hι rs'⟩
  | @minusFun _ _ a b ca cb =>
    change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.op "\\" [a, b]) = .ok v at ev
    rcases e1 : (tie Oracle.exec w n').eval σ ρ (.op "\\" [a, b]) with _ | v₀
    · rw [e1] at ev; cases ev
    rw [e1] at ev; cases ev
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "\\" ∈ setOps by decide) e1 fun d hd vd ed => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · obtain ⟨out, rfl, -⟩ := ihA _ _ ca ed; rfl
      · exact (ihF _ _ cb ed).1 _
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    obtain ⟨o1, rfl, r1⟩ := ihA _ _ ca ea
    obtain ⟨-, r2, hset⟩ := ihF _ _ cb eb
    rw [den_setOp (show "\\" ∈ setOps by decide) l2]
    have e4 : (tie Oracle.exec w n').strict2 "\\" (.set o1) vb = .ok v₀ := by
      rw [← e3]; unfold Ctx.strict; rfl
    rw [strict2_setminus] at e4
    simp only [hset, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e4
    obtain ⟨l, el, e5⟩ := bind_ok e4
    show _ ∧ PartMemRep M ι w (n' + 1) _ (M.setminus (M.den ρ' a m) (M.den ρ' b m))
    obtain ⟨out, rfl, rs⟩ := mkSet_filter_partsRep h hι (n := n') (K := n' + 1) (Z := M.setminus (M.den ρ' a m) (M.den ρ' b m)) (q := false)
      r1 r2 (by omega) (fun Y => by rw [holds_mem_setminus h]; simp) (fun u _ t et => by
        obtain ⟨t', et', rfl⟩ := bool_map_not_ok' et
        exact ⟨t', et', by cases t' <;> simp⟩) el e5
    obtain ⟨out', hc, rs'⟩ := PartsRep.canon h rs
    rw [hc]; exact ⟨fun c => rfl, PartMemRep.of_parts h hι rs'⟩

include hE in
theorem eval_rep {n N : _root_.Nat}
    (ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w n v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (hN : n < N)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ce : Core θ O R e)
    (ev : (tie Oracle.exec w n).eval σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) := by
  cases ce with
  | bool b => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_bool b
  | int k => unfold Ctx.eval at ev; cases ev; rw [den]; exact rep_int k
  | str s' => unfold Ctx.eval at ev; cases ev; rw [den]; exact ⟨.str _, by rw [Wf] <;> simp, by simp⟩
  | @name _ _ x hxr hx hxO hxR =>
    simp only [Ctx.eval] at ev
    rw [lookup_eq, hw] at ev
    rcases hr.lookup hxr with ⟨h1, h2, -⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨_, _, _, _, -, -, -, hx'⟩ | ⟨_, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, _, -, -, -, -, -, hx', -⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx', -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx9⟩
    rotate_left 4
    · exact absurd hx' hxO
    · exact absurd hx' hxO
    · exact absurd hx' hxO
    · exact absurd hJ hxR
    · exact absurd hx9 hxR
    · rw [h1] at ev
      simp only [tie_w] at ev
      split at ev
      · rename_i hvx
        have hb : x ≠ "BOOLEAN" := fun e => hv _ (by simp) (e ▸ List.contains_iff_mem.1 hvx)
        have hf : M.free x m = m.cur x := by
          unfold free; split <;> simp_all
        rw [den, h2]; simp only; rw [hf]
        obtain ⟨cur, nxt, p⟩ := σ
        obtain ⟨-, hcur, -⟩ := hs
        apply hcur x v
        cases p <;> simp only [Ctx.var, St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev ⊢
        · split at ev <;> simp_all [unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        · split at ev
          · split at ev <;> simp_all [unknown, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
          · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      · obtain ⟨rfl, rfl⟩ := constant_ok hx ev
        rw [den, h2]; exact rep_BOOLEAN h
    · rw [h1] at ev; cases ev
      rw [den, h2]; exact r
    · rw [h1] at ev
      rw [den, h2]; exact ih σ m hs ρ₀ ρ₀' d v r0 cd ev
    · exact absurd hx' hxO
  | op ho hargs =>
    rename_i o args
    have ⟨l1, l2⟩ := hr.lookup_core ho
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    rcases op_shape c (σ := σ) (args := args) hl ho with e1 | ⟨p, a, b, rfl, rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩ | ⟨a, b, ho', rfl, e1⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      have ⟨hg, hm⟩ := mapM_rep (g := fun a => M.den ρ' a m)
        (fun a ha v ea => ih σ m hs ρ ρ' a v hr (hargs a ha) (operand_ok_iff.1 ea)) e2
      have e4 : c.strict o vs = .ok v := by
        rcases e3 with ⟨-, e3⟩ | ⟨vs', e3, e4⟩
        · exact e3
        · rw [mapM_force c fun v hv => (hg v hv).1] at e3; cases e3; exact e4
      rw [hm]; exact strict_rep h hι hc.symm ho hg e4
    · -- IF evaluates the branch it takes
      rw [e1] at ev
      rcases eg : guard (c.ev σ ρ p) with _ | bp
      · rw [eg] at ev; cases ev
      rw [eg] at ev; simp only [bind, Except.bind] at ev
      unfold guard at eg; replace eg := soft_ok eg
      rcases ep : c.ev σ ρ p with _ | vp
      · rw [ep] at eg; cases eg
      rw [ep] at eg; simp only [bind, Except.bind] at eg
      cases asBool_ok eg
      have rp := ih σ m hs ρ ρ' p _ hr (hargs p (by simp)) ep
      show Rep M ι v (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
      rw [rp.2.2, ofVal_bool]
      cases bp
      · simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
        rw [cond_neg not_holds_false]; exact ih σ m hs ρ ρ' b v hr (hargs b (by simp)) ev
      · simp only [↓reduceIte] at ev ⊢
        rw [cond_pos rfl]; exact ih σ m hs ρ ρ' a v hr (hargs a (by simp)) ev
    · -- `=` and `#`
      rw [e1] at ev
      split at ev
      · rename_i hs
        cases Expr.eq_of_same a hs
        cases ev
        rcases ho' with rfl | rfl
        · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
        · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
      replace ev := predicate_ok ev
      rcases bothOpen_eq (operand o (c.ev σ ρ a)) (operand o (c.ev σ ρ b))
        (fun x y => do c.strict o (← [x, y].mapM c.force)) with e2 | ⟨why, e2⟩
      · rw [e2] at ev
        rcases ea : operand o (c.ev σ ρ a) with _ | va
        · rw [ea] at ev; cases ev
        rcases eb : operand o (c.ev σ ρ b) with _ | vb
        · rw [ea, eb] at ev; cases ev
        rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
        have ra := ih σ m hs ρ ρ' a va hr (hargs a (by simp)) (operand_ok_iff.1 ea)
        have rb := ih σ m hs ρ ρ' b vb hr (hargs b (by simp)) (operand_ok_iff.1 eb)
        rw [mapM_force c (by simp; exact ⟨ra.1, rb.1⟩)] at ev
        have := strict_rep h hι hc.symm ho (by simp; exact ⟨⟨ra.1, ra.2.1⟩, rb.1, rb.2.1⟩) ev
        simp only [List.map] at this ⊢; rw [ra.2.2, rb.2.2]; exact this
      · rw [e2] at ev; cases ev
    · -- `/\`, `\/`, `=>`: a side that decides one decides it
      rw [e1] at ev
      obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
      have side : ∀ d ∈ [a, b], ∀ b', (c.ev σ ρ d >>= asBool) = .ok b' →
          M.den ρ' d m = if b' then M.TRUE else M.FALSE := fun d hd b' eb => by
        rcases ed : c.ev σ ρ d with _ | vd
        · rw [ed] at eb; cases eb
        rw [ed] at eb; simp only [bind, Except.bind] at eb
        cases asBool_ok eb
        rw [(ih σ m hs ρ ρ' d _ hr (hargs d hd) ed).2.2, ofVal_bool]
      simp only [List.map]
      exact rep_ofBool (connective_rep ho' (side a (by simp)) (side b (by simp)) ec)
  | bind hr1 hr2 hx hxR cs cb =>
    rename_i b x s body
    have hany : s ≠ .name "$any" := by rintro rfl; have := cs.not_any; simp at this
    simp only [Ctx.eval, Ctx.unbind_of_ne _ ρ b x body hany] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    rw [force_ground _ rS.1] at ef; cases ef
    exact binder_rep h hι ih hs hr hr1 hr2 hx hxR cs.not_any cb rS ev
  | select hx hxR cs cb =>
    rename_i x s body
    simp only [Ctx.eval, Ctx.unbind] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    rw [force_ground _ rS.1] at ef; cases ef
    unfold Ctx.binder at ev; simp only at ev
    obtain ⟨l, el, ev⟩ := bind_ok ev
    obtain ⟨gS, wS, eS⟩ := rS
    obtain ⟨hl, hL, hf⟩ := seqArg_rep h gS wS el
    have hB : ∀ u, Ground u → M.Wf ι u → ∀ r, (tie Oracle.exec w n).ev σ ((x, .val u) :: ρ) body = .ok r →
        Rep M ι r (M.den ((x, .exp fun _ => M.ofVal ι u) :: ρ') body m) := fun u gu wu r er =>
      ih σ m hs _ _ body r (.val hx hxR ⟨gu, wu, rfl⟩ hr) cb er
    obtain ⟨F, hF, hFs⟩ := preludeScope_select (M := M)
    obtain ⟨-, l2⟩ := hr.lookup_prelude (o := "SelectSeq") (by simp [reserved, prelude]) (by decide)
    rw [den]; simp only [l2, hF]
    rw [show F _ m = M.selectOf (M.den ρ' s m) fun u => M.den ((x, .exp fun _ => u) :: ρ') body m from
      hFs (M.den ρ' s) (fun m u => M.den ((x, .exp fun _ => u) :: ρ') body m) m, eS, selectOf_seq h hL hf]
    exact select_rep h hB hl ev
  | quant hb hx hxR cs cb =>
    rename_i b x s body
    have hany : s ≠ .name "$any" := by rintro rfl; have := cs.not_any; simp at this
    simp only [Ctx.eval, Ctx.unbind_of_ne _ ρ b x body hany] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' s S₀ hr cs es
    rw [rS.force] at ef; cases ef
    have hr1 : b ≠ .recfcn := by rcases hb with rfl | rfl | rfl | rfl <;> nofun
    have hr2 : b ≠ .select := by rcases hb with rfl | rfl | rfl | rfl <;> nofun
    rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
    · exact binder_rep h hι ih hs hr hr1 hr2 hx hxR cs.not_any cb rS ev
    · rcases hb with rfl | rfl | rfl | rfl <;> cases L <;>
        simp [Ctx.binder, Ctx.all, Ctx.any, Val.isSet, asSet, boolean, unknown, undef, throw, throwThe,
          MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind, tie_O, Oracle.exec] at ev
  | unbound hb hx hxR hu cS cS' cP cb =>
    rename_i b x body S P el
    have hS : SetE θ O R (if el then S else .op "{}" [S]) := by
      cases el
      · exact .core (.op (by simp [coreOps]) (by simpa using cS' rfl))
      · exact cS rfl
    have ce' : Core θ O R (.bind b x (if el then S else .op "{}" [S]) P) :=
      .quant (by rcases hb with rfl | rfl | rfl <;> simp) hx hxR hS cP
    have hSne : (if el then S else .op "{}" [S]) ≠ .name "$any" := fun e => by
      have := hS.not_any; rw [e] at this; simp at this
    have hxn : x ∉ ["/\\", "=>", "=", "\\in", "{}"] := fun hm => hx (reserved_of_core (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [coreOps]))
    have lk : ∀ o ∈ ["/\\", "=>", "=", "\\in", "{}"], ρ'.lookup o = none := fun o ho =>
      (hr.lookup_core (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [coreOps])).2
    have hany := hr.anyFree hw hv n
    rw [den_unbind h hu hSne lk hxn]
    rcases hb with rfl | rfl | rfl <;>
      · simp only [Ctx.eval, Ctx.unbind, hany, ↓reduceIte, unbind?, hu, Option.map_some] at ev
        exact ih σ m hs ρ ρ' _ v hr ce' ev
  | unread hb hx hxR hu cb =>
    -- the evaluator reads the set of an unbounded quantifier it takes as it is: `$any`, which has no value
    rename_i b x body
    have hun : (tie Oracle.exec w n).unbind ρ b x (.name "$any") body = none := by
      rcases hb with rfl | rfl <;> simp [Ctx.unbind, unbind?, hu]
    simp only [Ctx.eval, hun] at ev
    obtain ⟨S, eS, -⟩ := bind_ok ev
    obtain ⟨S₀, es, -⟩ := bind_ok eS
    exact absurd es (hr.any_not_ok hw hv n σ S₀)
  | fcnX hx hxR cs cb =>
    rename_i x Ss body
    have cS : SetE θ O R (.op "\\X" Ss) := .product fun s hs => .core (cs s hs)
    simp only [Ctx.eval, Ctx.unbind] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' _ S₀ hr cS es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
    · exact binder_rep h hι ih hs hr (by nofun) (by nofun) hx hxR cS.not_any cb rS ev
    · -- Of factors of the fragment, enumerated, a product is kept unevaluated only past `limit`.
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at es
        | succ k => exact ⟨k, rfl⟩
      change Val.canon <$> (tie Oracle.exec w k).eval σ ρ (.op "\\X" Ss) = .ok (.lazy L) at es
      rcases e0 : (tie Oracle.exec w k).eval σ ρ (.op "\\X" Ss) with _ | v₀
      · rw [e0] at es; cases es
      rw [e0] at es
      have hv₀ : v₀ = .lazy L := by
        cases v₀ <;> simp only [Functor.map, Except.map, Except.ok.injEq] at es <;> unfold Val.canon at es <;>
          first | exact es.symm ▸ rfl | cases es | (cases es; rfl)
      subst hv₀
      have rk : ∀ a ∈ Ss, ∀ va, (tie Oracle.exec w k).ev σ ρ a = .ok va → Rep M ι va (M.den ρ' a m) :=
        fun a ha va ea => ihLow k (by omega) N (by omega) σ m hs ρ ρ' a va hr (cs a ha) ea
      obtain ⟨-, vs, e2, e3⟩ := eval_setOp (n := k) hw hr (by decide) e0
        fun a ha va ea => force_ground _ (rk a ha va ea).1
      rw [strict_product] at e3
      cases product_lazy e3
      obtain ⟨hl, hv'⟩ := mapM_getElem e2
      have hg : vs.all Val.ground = true := List.all_eq_true.2 fun u hu => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        exact ground_of_Ground (rk _ (List.getElem_mem (hl ▸ hi)) _ (hv' i (hl ▸ hi))).1
      simp [Ctx.binder, hg, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | letIn hx hxR cd cb hcd =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.expr hx hxR cd hr hr (.of_off hcd)) cb ev
  | letSet hx hxR cd cb hcd =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.setExpr hx hxR cd hr hr (.of_off hcd)) cb ev
  | enabled hfl ce => exact hE.1 hfl hs hr ce ev
  | cdot hen ca cb => exact hE.2 hs (hen.elim .inl fun h => .inr (.inl h)) hr ca cb ev
  | cdotU hcu ha hb ca cb => exact hE.2 hs (.inr (.inr ⟨hcu, ha, hb⟩)) hr ca cb ev
  | letFcn hx hfc hxR hy hyk hyR cs cd hself cb hcd =>
    rename_i x y s' e' body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.fcnLit hx hfc hxR ⟨hy, hyk, hyR, cs, cd, hself⟩ hr hr hcd) cb ev
  | letRecNat hf hfc hx hxR hxf cI pa pb cb hfl hcd =>
    rename_i f x a b body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ih σ m hs _ _ body v (.recNat ⟨hf, hfc, hfl, hcd, hx, hxR, hxf, cI, pa, pb⟩ hr hr hcd) cb ev
  | record cf =>
    rename_i fs
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨g, eg, e⟩ := bind_ok ev
    obtain ⟨vs, evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
      (f := fun fe => part (c.ev σ ρ fe.2)) eg
    have ⟨gv, hm⟩ := mapM_rep (g := fun (fe : _root_.String × Expr) => M.den ρ' fe.2 m)
      (f := fun fe => part (c.ev σ ρ fe.2)) (fun fe hfe v' e' => ih σ m hs ρ ρ' fe.2 v' hr (cf fe hfe) (soft_ok e')) evs
    have hlen : vs.length = fs.length := by
      have := congrArg List.length hm; simp only [List.length_map] at this; omega
    have hval : ∀ i (hi : i < fs.length), M.den ρ' fs[i].2 m = M.ofVal ι (vs[i]'(hlen ▸ hi)) := fun i hi => by
      have := congrArg (·[i]?) hm; simpa [hi, hlen] using this
    let ks := fs.map fun fe => M.str fe.1
    have hkeys : ((fs.map fun fe => Val.str fe.1).zip vs).map (fun p => M.ofVal ι p.1) = ks := by
      rw [show (fun p : Val × Val => M.ofVal ι p.1) = M.ofVal ι ∘ Prod.fst from rfl, ← List.map_map,
        List.map_fst_zip (by simp [hlen])]
      simp [ks]
    have := mkFcn_rep h hι hc.symm
      (F := fun y => M.Case (M.tuple (ks.map (M.eq y))) (M.tuple ((M.denFields ρ' fs).map (· m))))
      (fun p hp => by
        obtain ⟨f, -, ef⟩ := List.mem_map.1 (List.of_mem_zip hp).1
        rw [← ef]; exact ⟨.str _, by rw [Wf] <;> simp⟩)
      (fun nd p hp => by
        rw [hkeys] at nd
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        have hi' : i < fs.length := by simpa [hlen] using hi
        simp only [List.getElem_zip, List.getElem_map, ofVal_str]
        refine ⟨(gv _ (List.getElem_mem _)).1, (gv _ (List.getElem_mem _)).2, ?_⟩
        rw [Case_eq h (u := M.den ρ' fs[i].2 m) (by simp [ks, denFields_eq]) ⟨i, by simp [ks, hi'], by
            simp only [List.getElem_map, ks]; exact holds_eq.2 rfl⟩ (fun j hj hp => ?_), hval i hi']
        simp only [List.getElem_map, ks] at hp hj
        have := nd.eq_of_getElem_eq (i := i) (j := j) (by simp [ks, hi']) (by simpa [ks] using hj)
          (by simp only [List.getElem_map, ks]; exact holds_eq.1 hp)
        subst this
        simp only [denFields_eq, List.getElem_map])
      e
    rw [hkeys] at this
    simp only [den]; exact this
  | case cp ce co =>
    rename_i arms other
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨gs, egs, ev⟩ := bind_ok ev
    obtain ⟨hlen, hgs⟩ := mapM_getElem egs
    have hg : ∀ i (hi : i < arms.length), M.holds (M.den ρ' arms[i].1 m) ↔ gs[i]'(hlen ▸ hi) = true :=
      fun i hi => by
        obtain ⟨r, er, eb⟩ := bind_ok (soft_ok (hgs i hi))
        cases asBool_ok eb
        exact holds_of_rep (ih σ m hs ρ ρ' _ _ hr (cp _ (List.getElem_mem hi)) er)
    have htk : ∀ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) ↔
        ∃ i, ∃ hi : i < arms.length, M.holds (M.den ρ' arms[i].1 m) ∧ arms[i].2 = e := fun e => by
      simp only [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
        have hi' : i < arms.length := by simp at hi; omega
        simp only [List.getElem_zip] at hb ⊢
        exact ⟨i, hi', (hg i hi').2 hb, rfl⟩
      · rintro ⟨i, hi, hp, rfl⟩
        exact ⟨(arms[i], gs[i]'(hlen ▸ hi)), ⟨List.mem_iff_getElem.2 ⟨i, by simp [hi, hlen], by simp⟩,
          (hg i hi).1 hp⟩, rfl⟩
    have fin : ∀ v' (r : Rep M ι v' (M.ofVal ι v')),
        (∃ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2)) →
        (∀ e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), M.den ρ' e m = M.ofVal ι v') →
        Rep M ι v' (M.den ρ' (.case arms other) m) := fun v' r ⟨e, he⟩ hu => by
      obtain ⟨i, hi, hp, -⟩ := (htk e).1 he
      have hl : ((M.denArms ρ' arms).map (·.1 m)).length = ((M.denArms ρ' arms).map (·.2 m)).length := by simp
      have ht : ∃ i, ∃ hi : i < ((M.denArms ρ' arms).map (·.1 m)).length,
          M.holds ((M.denArms ρ' arms).map (·.1 m))[i] := ⟨i, by simp [denArms_eq, hi], by simpa [denArms_eq]⟩
      have hu' : ∀ j (hj : j < ((M.denArms ρ' arms).map (·.1 m)).length),
          M.holds ((M.denArms ρ' arms).map (·.1 m))[j] → ((M.denArms ρ' arms).map (·.2 m))[j]'(hl ▸ hj) =
            M.ofVal ι v' := fun j hj hq => by
        simp only [denArms_eq, List.getElem_map, List.length_map] at hq hj ⊢
        exact hu _ ((htk _).2 ⟨j, hj, hq, rfl⟩)
      refine ⟨r.1, r.2.1, ?_⟩
      cases other with
      | none => simp only [den]; exact Case_eq h hl ht hu'
      | some o => simp only [den]; exact CaseOther_eq h hl ht hu'
    split at ev
    · rename_i o heq _
      have hn : ∀ i (hi : i < arms.length), ¬ M.holds (M.den ρ' arms[i].1 m) := fun i hi hp => by
        have := (htk _).2 ⟨i, hi, hp, rfl⟩; rw [heq] at this; cases this
      have r := ih σ m hs ρ ρ' o v hr (co o rfl) ev
      refine ⟨r.1, r.2.1, ?_⟩
      simp only [den]
      rw [CaseOther_none h (by simp) (fun i hi hp => hn i (by simpa [denArms_eq] using hi)
        (by simpa [denArms_eq] using hp))]
      exact r.2.2
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · rename_i e heq _
      have he : e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) := by rw [heq]; exact .head _
      obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he
      have r := ih σ m hs ρ ρ' _ v hr (ce _ (List.getElem_mem hi)) ev
      exact fin v ⟨r.1, r.2.1, rfl⟩ ⟨_, he⟩ fun e' he' => by
        rw [heq] at he'; cases List.mem_singleton.1 he'; exact r.2.2
    · rename_i e es _ heq _
      obtain ⟨v₀, e0, ev⟩ := bind_ok ev
      obtain ⟨vs, evs, ev⟩ := bind_ok ev
      obtain ⟨b, eb, ev⟩ := bind_ok ev
      cases b
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at ev
      subst ev
      have hm : ∀ e' ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), Core θ O R e' := fun e' he' => by
        obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he'
        exact ce _ (List.getElem_mem hi)
      have r := ih σ m hs ρ ρ' e v₀ hr (hm e (by rw [heq]; exact .head _)) e0
      refine fin v₀ ⟨r.1, r.2.1, rfl⟩ ⟨e, by rw [heq]; exact .head _⟩ fun e' he' => ?_
      rw [heq] at he' hm
      rcases List.mem_cons.1 he' with rfl | he'
      · exact r.2.2
      obtain ⟨hl, hv⟩ := mapM_getElem evs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he'
      have rk := ih σ m hs ρ ρ' _ _ hr (hm _ (.tail _ (List.getElem_mem hk))) (hv k hk)
      have := allOf_true eb _ (List.mem_map_of_mem (f := c.eq v₀) (List.getElem_mem (hl ▸ hk)))
      subst hc
      rw [rk.2.2, ← (eq_sound h hι w n r.1 rk.1 r.2.1 rk.2.1 this).1 rfl]
  | except hat cf ck ce =>
    rename_i f us
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    obtain ⟨F, eF, ev'⟩ := bind_ok ev
    clear ev
    obtain ⟨F₀, eF₀, ef⟩ := bind_ok eF
    have rF := ih σ m hs ρ ρ' f F₀ hr cf eF₀
    rw [force_ground c rF.1] at ef; cases ef
    simp only [den, denUpdates_eq]
    clear eF eF₀
    generalize M.den ρ' f m = u at rF
    induction us generalizing F u with
    | nil => cases ev'; exact rF
    | cons q us ihu =>
      rw [List.foldlM_cons] at ev'
      obtain ⟨F', e1, ev'⟩ := bind_ok ev'
      obtain ⟨ks, eks, e1⟩ := bind_ok e1
      have ⟨gk, hk⟩ := mapM_rep (g := fun k => M.den ρ' k m) (f := c.ev σ ρ)
        (fun k hk v' e' => ih σ m hs ρ ρ' k v' hr (ck q (.head _) k hk) e') eks
      have rF' := update_rep h hι hc.symm (E := fun old => M.den (("@", .exp fun _ => old) :: ρ') q.2 m)
        (fun old u' r' r e' => ih σ m hs _ _ q.2 r (.val (by decide) hat r' hr) (ce q (.head _)) (soft_ok e'))
        ks F F' u gk rF e1
      rw [List.map_cons, List.foldl_cons, List.map_map]
      rw [← hk] at rF'
      exact ihu (fun q' hq' => ck q' (.tail _ hq')) (fun q' hq' => ce q' (.tail _ hq')) F' ev' _ rF'
  | @letOp _ _ x ps d body hx hps hp hpR hfo hsl cd cr cs cb hcd =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih σ m hs _ _ body v (.op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd) cb ev
  | @call _ _ o args ho hargs hsets hnames hlam1 hlam2 hka hoR hos hna =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
      ⟨_, _, y₀, γ₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, y₁, s₁, e₁, ρ₁, _, h1, -⟩
    rotate_left 4
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (natRec o y₀ γ₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd hJ hoR
    · have hl : c.lookup ρ o = some (.expr (.bind .fcn y₁ s₁ e₁) ρ₁) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd ho hn
    · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp only at ev
      split at ev
      · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      rename_i hlen
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw ⟨hargs, hsets, hnames⟩ ⟨hlam1, hlam2⟩ hka hna h2 hb
        (by simpa using hlen)
      subst hc
      rcases e with e | ⟨-, -, -, i, T, H, hG, hf, hv⟩
      · rw [e]
        exact ih σ m hs _ _ d v r1 (cd.core hos) ev
      · exact staged_call ihAny hN hs (cd.core hos) ev hG hf hv
  | @prime _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "'" = none := by rw [← hc, lookup_eq, hw, l.1]
    simp only [Ctx.eval] at ev
    rw [op_prime c hl] at ev
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨hp, -, hnxt⟩ := hs
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev
      rw [den, l.2]
      show Rep M ι v (M.prime (M.den ρ' e) m)
      have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
      unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ih (.mk cur nxt true) { m with cur := m.nxt, primed := true } ⟨fun _ => rfl, fun x v' hx => ?_,
        fun h => by cases h⟩ ρ ρ' e v hr ce ev
      simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact hnxt rfl t ht x v' hx
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at ev
  | @unchanged _ _ e ce =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "UNCHANGED" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_unchanged c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    subst hc
    exact unchanged_rep h hι hw hs hr ce (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' e v' hr ce e') eb
  | @boxAct _ _ a u ca cu =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "[A]_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_boxAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.disj (M.den ρ' a m) (M.eq (M.prime (M.den ρ' u) m) (M.den ρ' u m)))
    subst hc
    refine rep_ofBool (connective_rep (o := "\\/") (.inr (.inl rfl)) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · have r := unchanged_rep h hι hw hs hr cu (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' u v' hr cu e') eb'
      rw [r.2.2, ofVal_bool]
  | @angleAct _ _ a u ca cu =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "<<A>>_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_angleAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.conj (M.den ρ' a m) (M.not (M.eq (M.prime (M.den ρ' u) m) (M.den ρ' u m))))
    subst hc
    refine rep_ofBool (connective_rep (o := "/\\") (.inl rfl) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rcases eu : (tie Oracle.exec w n).unchanged σ ρ u with _ | b0
      · rw [eu] at eb'; cases eb'
      rw [eu] at eb'; cases eb'
      have r := unchanged_rep h hι hw hs hr cu (fun σ' m' hs' v' e' => ih σ' m' hs' ρ ρ' u v' hr cu e') eu
      rw [r.2.2, ofVal_bool]
      cases b0
      · show M.cond M.FALSE M.FALSE M.TRUE = _; rw [cond_neg not_holds_false]; rfl
      · show M.cond M.TRUE M.FALSE M.TRUE = _; rw [cond_pos rfl]; rfl
  | @boxSet _ _ a x ca hx =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "[A]_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_boxAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.disj (M.den ρ' a m) (M.eq (M.prime (M.den ρ' (.name x)) m) (M.den ρ' (.name x) m)))
    subst hc
    refine rep_ofBool (connective_rep (o := "\\/") (.inr (.inl rfl)) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rw [(unchanged_builtin h hι hw hv hs hr hx eb').2.2, ofVal_bool]
  | @angleSet _ _ a x ca hx =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : c.lookup ρ "<<A>>_" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_angleAct c hl] at ev
    obtain ⟨b, eb, rfl⟩ := bool_map_ok ev
    rw [den, l2]
    show Rep M ι _ (M.conj (M.den ρ' a m) (M.not (M.eq (M.prime (M.den ρ' (.name x)) m) (M.den ρ' (.name x) m))))
    subst hc
    refine rep_ofBool (connective_rep (o := "/\\") (.inl rfl) (fun b' eb' => ?_) (fun b' eb' => ?_) eb)
    · obtain ⟨va, ea, eb'⟩ := bind_ok eb'
      rw [(ih σ m hs ρ ρ' a va hr ca ea).2.2]; exact asBool_rep b' eb'
    · rcases eu : (tie Oracle.exec w n).unchanged σ ρ (.name x) with _ | b0
      · rw [eu] at eb'; cases eb'
      rw [eu] at eb'; cases eb'
      rw [(unchanged_builtin h hι hw hv hs hr hx eu).2.2, ofVal_bool]
      cases b0
      · show M.cond M.FALSE M.FALSE M.TRUE = _; rw [cond_neg not_holds_false]; rfl
      · show M.cond M.TRUE M.FALSE M.TRUE = _; rw [cond_pos rfl]; rfl
  | @memSet _ _ o a S ho' ca cs =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape c (σ := σ) (args := [a, S]) hl ho with e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · rcases ho' with rfl | rfl <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho' with rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact force_ground c (ih σ m hs ρ ρ' b vb hr ca eb).1
      · exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    obtain ⟨ga, wa, ea'⟩ := ih σ m hs ρ ρ' a va hr ca ea
    have mS := (ihS σ m hs ρ ρ' S vS hr cs eS).memRep h hι
    subst hc
    rcases ho' with rfl | rfl
    · rw [strict_in] at e3
      obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
      refine rep_of_holds (isBool_mem h) ?_
      show M.holds (M.mem _ _) ↔ _
      rw [ea']; exact (mS n (Nat.le_refl _) va b ga wa eb).symm
    · rw [strict_notin] at e3
      rcases eb : (tie Oracle.exec w n).mem va vS with _ | b
      · rw [eb] at e3; cases e3
      rw [eb] at e3; cases e3
      refine rep_of_holds isBool_not ?_
      show M.holds (M.not (M.mem _ _)) ↔ _
      rw [holds_not, ea', ← mS n (Nat.le_refl _) va b ga wa eb]; cases b <;> simp
  | @subSet _ _ a S ca cs =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "\\subseteq" ∈ coreOps by decide)
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ "\\subseteq" = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape c (σ := σ) (args := [a, S]) hl (by decide) with e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (ihS σ m hs ρ ρ' b vb hr ca eb).force c
      · exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    have ra := ihS σ m hs ρ ρ' a va hr ca ea
    have mS := (ihS σ m hs ρ ρ' S vS hr cs eS).memRep h hι
    subst hc
    exact subseteq_setRep h (Nat.le_refl _) hι ra mS e3
  | @eqSet _ _ o a b ho' ca cb =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rw [op_eq _ hl ho'] at ev
    split at ev
    · rename_i hs
      cases Expr.eq_of_same a hs
      cases ev
      rcases ho' with rfl | rfl
      · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
      · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
    replace ev := predicate_ok ev
    rcases bothOpen_eq (operand o ((tie Oracle.exec w n).ev σ ρ a)) (operand o ((tie Oracle.exec w n).ev σ ρ b))
      (fun x y => do (tie Oracle.exec w n).strict o (← [x, y].mapM (tie Oracle.exec w n).force)) with e2 | ⟨why, e2⟩
    · rw [e2] at ev
      rcases ea : operand o ((tie Oracle.exec w n).ev σ ρ a) with _ | va
      · rw [ea] at ev; cases ev
      rcases eb : operand o ((tie Oracle.exec w n).ev σ ρ b) with _ | vb
      · rw [ea, eb] at ev; cases ev
      rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
      have ra := ihS σ m hs ρ ρ' a va hr ca (operand_ok_iff.1 ea)
      have rb := ihS σ m hs ρ ρ' b vb hr cb (operand_ok_iff.1 eb)
      rw [mapM_forced _ (by simp; exact ⟨ra.force _, rb.force _⟩)] at ev
      dsimp only at ev
      rcases ho' with rfl | rfl
      · rw [strict_eq] at ev
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        exact eq_setRep h hι ra rb er
      · rw [strict_ne] at ev
        rcases er : (tie Oracle.exec w n).eq va vb with _ | r
        · rw [er] at ev; cases ev
        rw [er] at ev; cases ev
        have re := eq_setRep h hι ra rb er
        refine rep_of_holds isBool_not ?_
        show M.holds (M.not (M.eq _ _)) ↔ _
        rw [holds_not, holds_of_rep re]; cases r <;> simp
    · rw [e2] at ev; cases ev
  | @recfcn _ _ x f s b hx hxR hf hfc cs cb hfl hcd =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ih σ m hs ρ ρ' s S₀ hr cs es
    have cS := ev_canon es
    rw [force_ground _ rS.1] at ef; cases ef
    obtain ⟨gS, wS, eS'⟩ := rS
    rw [den]; simp only
    rw [eS']
    cases gS with
    | @set l gl =>
      unfold Ctx.binder at ev
      simp only at ev
      split at ev
      · obtain ⟨L, eL, ev⟩ := bind_ok ev
        unfold Ctx.whole at eL
        split at eL
        · simp [unknown, throw, throwThe, MonadExceptOf.throw] at eL
        cases eL
        cases cS with
        | set hcl _ =>
          exact recfcn_rep h hι ihLow hs hr (by omega) hx hxR hf hfc hfl hcd cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
      · rename_i hp
        cases cS with
        | set hcl _ =>
          exact recfcn_rep h hι ihLow (hs.cur (by simpa using hp)) hr (by omega) hx hxR hf hfc hfl hcd cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
    | _ => simp [Ctx.binder, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
  | @recfcnSet _ _ x f s b hx hxR hf hfc cs hbp cb hfl hcd =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS σ m hs ρ ρ' s S₀ hr cs es
    have cS := ev_canon es
    rw [rS.force] at ef; cases ef
    rcases rS with ⟨gS, wS, eS'⟩ | ⟨⟨L, rfl⟩, -, -⟩
    · rw [den]; simp only
      rw [eS']
      cases gS with
      | @set l gl =>
        unfold Ctx.binder at ev
        simp only at ev
        split at ev
        · obtain ⟨L, eL, ev⟩ := bind_ok ev
          unfold Ctx.whole at eL
          split at eL
          · simp [unknown, throw, throwThe, MonadExceptOf.throw] at eL
          cases eL
          cases cS with
          | set hcl _ =>
            exact recfcn_rep h hι ihLow hs hr (by omega) hx hxR hf hfc hfl hcd cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
        · rename_i hp
          cases cS with
          | set hcl _ =>
            exact recfcn_rep h hι ihLow (hs.cur (by simpa using hp)) hr (by omega) hx hxR hf hfc hfl hcd cb (fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩) hcl ev
      | _ => simp [Ctx.binder, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
    · unfold Ctx.binder at ev
      simp only at ev
      cases L <;> simp [hbp, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
  | @appSelf _ _ f a hfO hfR hfc ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.name f, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    rcases hr.lookup (hr.ops f hfO) with ⟨-, -, hn⟩ | ⟨_, _, -, -, -, hR⟩ | ⟨_, _, _, _, _, -, -, -, -, hR⟩ |
      ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨L, F, ρ₀, h1, hL, hLc, h2, hF, -, -⟩ |
      ⟨O₀, R₀, y₀, γ₀, a₀, b₀, ρ₀, ρ₀', h1, h2, hn, r0, -, -⟩ | ⟨_, _, -, hJ, -⟩ |
      ⟨_, _, _, _, _, _, _, -, -, -, -, hfc', -, -⟩
    rotate_left 6
    · have hvf : vf = .lazy (.fcn (.lazy .nat) y₀ (.letIn f [] (.name "$self") (natIf y₀ γ₀ a₀ b₀)) ρ₀ σ) := by
        match n, ef with
        | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | j + 1, ef =>
          change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
          rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
          · rw [e5] at ef; cases ef
          rw [e5] at ef; cases ef
          simp only [Ctx.eval] at e5
          rw [lookup_eq, hw, h1] at e5
          match j, e5 with
          | 0, e5 => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e5
          | i + 1, e5 =>
            change Val.canon <$> (tie Oracle.exec w i).eval σ ρ₀ (natRec f y₀ γ₀ a₀ b₀) = .ok v₁ at e5
            rcases e6 : (tie Oracle.exec w i).eval σ ρ₀ (natRec f y₀ γ₀ a₀ b₀) with _ | v₂
            · rw [e6] at e5; cases e5
            rw [e6] at e5; cases e5
            rw [natRec_eval hw hv r0 e6]
            unfold Val.canon; unfold Val.canon; rfl
      subst hvf
      show Rep M ι v (M.fapply _ _)
      rw [den, h2]
      exact natRec_rep h hι ihLow hs r0 (Nat.le_of_lt hN) hn.hx hn.hxR hn.hf hn.hfc hn.flat hn.cdotU hn.core rfl hn.hxf hn.pa hn.pb
        (Nat.le_refl _) (ev_canon ea) ra e4
    · obtain ⟨ps, hps, h1⟩ := hJ hfO
      cases ps with
      | nil => exact absurd rfl hps
      | cons =>
        exfalso
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | succ n' =>
          change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.name f) = .ok vf at ef
          simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw, Functor.map,
            Except.map] at ef
    · rw [hfc] at hfc'; cases hfc'
    · exact absurd hfO hn
    · exact absurd hfR hR
    · exact absurd hfR hR
    · exfalso
      match n, ef with
      | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | j + 1, ef =>
        change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
        rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
        · rw [e5] at ef; cases ef
        cases ps with
        | nil => exact hps rfl
        | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at e5
    · exact absurd hfR hR
    · have hvf : vf = L := by
        match n, ef with
        | 0, ef => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | j + 1, ef =>
          change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.name f) = .ok vf at ef
          rcases e5 : (tie Oracle.exec w j).eval σ ρ (.name f) with _ | v₁
          · rw [e5] at ef; cases ef
          rw [e5] at ef; cases ef
          simp only [Ctx.eval] at e5
          rw [lookup_eq, hw, h1] at e5
          match j, e5 with
          | 0, e5 => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e5
          | i + 1, e5 =>
            change Val.canon <$> (tie Oracle.exec w i).eval σ ρ₀ (.name "$self") = .ok v₁ at e5
            rcases e6 : (tie Oracle.exec w i).eval σ ρ₀ (.name "$self") with _ | v₂
            · rw [e6] at e5; cases e5
            rw [e6] at e5; cases e5
            simp only [Ctx.eval] at e6
            rw [lookup_eq, hL] at e6
            cases e6
            rw [hLc, hLc]
      subst hvf
      show Rep M ι v (M.fapply _ _)
      rw [den, h2]
      exact hF n hN va _ v (ev_canon ea) ra e4
  | @appFcn _ _ f a cf ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [f, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show Rep M ι v (M.fapply _ _)
    have sbn : SoundBelow M ι θ Δ w n := fun j hj N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => ihLow j hj N' hN' σ m hs ρ ρ' e v hr ce ev
    exact (fcnE_rep h hι hw hv n ih ihLow ihSLow (by omega) (Nat.le_refl _) (by omega) sbn hs hr cf ef).app h hι (Nat.le_refl _) ra e4
  | @eqFcn _ _ o a b ho' cf cg =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rw [op_eq _ hl ho'] at ev
    split at ev
    · rename_i hs
      cases Expr.eq_of_same a hs
      cases ev
      rcases ho' with rfl | rfl
      · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
      · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
    replace ev := predicate_ok ev
    rcases bothOpen_eq (operand o ((tie Oracle.exec w n).ev σ ρ a)) (operand o ((tie Oracle.exec w n).ev σ ρ b))
      (fun x y => do (tie Oracle.exec w n).strict o (← [x, y].mapM (tie Oracle.exec w n).force)) with e2 | ⟨why, e2⟩
    · rw [e2] at ev
      rcases ea : operand o ((tie Oracle.exec w n).ev σ ρ a) with _ | va
      · rw [ea] at ev; cases ev
      rcases eb : operand o ((tie Oracle.exec w n).ev σ ρ b) with _ | vb
      · rw [ea, eb] at ev; cases ev
      rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
      have sbn : SoundBelow M ι θ Δ w n := fun j hj N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => ihLow j hj N' hN' σ m hs ρ ρ' e v hr ce ev
      have ra := fcnE_rep h hι hw hv n ih ihLow ihSLow (by omega) (Nat.le_refl _) (by omega) sbn hs hr cf (operand_ok_iff.1 ea)
      have rb := fcnE_rep h hι hw hv n ih ihLow ihSLow (by omega) (Nat.le_refl _) (by omega) sbn hs hr cg (operand_ok_iff.1 eb)
      rw [mapM_forced _ (by simp; exact ⟨ra.force _, rb.force _⟩)] at ev
      dsimp only at ev
      rcases ho' with rfl | rfl
      · rw [strict_eq] at ev
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        exact eq_fcnValRep h hι ra rb er
      · rw [strict_ne] at ev
        rcases er : (tie Oracle.exec w n).eq va vb with _ | r
        · rw [er] at ev; cases ev
        rw [er] at ev; cases ev
        have re := eq_fcnValRep h hι ra rb er
        refine rep_of_holds isBool_not ?_
        show M.holds (M.not (M.eq _ _)) ↔ _
        rw [holds_not, holds_of_rep re]; cases r <;> simp
    · rw [e2] at ev; cases ev
  | @eqPart _ _ o a b ho' cp cq =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rw [op_eq _ hl ho'] at ev
    split at ev
    · rename_i hs
      cases Expr.eq_of_same a hs
      cases ev
      rcases ho' with rfl | rfl
      · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
      · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
    replace ev := predicate_ok ev
    rcases bothOpen_eq (operand o ((tie Oracle.exec w n).ev σ ρ a)) (operand o ((tie Oracle.exec w n).ev σ ρ b))
      (fun x y => do (tie Oracle.exec w n).strict o (← [x, y].mapM (tie Oracle.exec w n).force)) with e2 | ⟨why, e2⟩
    · rw [e2] at ev
      rcases ea : operand o ((tie Oracle.exec w n).ev σ ρ a) with _ | va
      · rw [ea] at ev; cases ev
      rcases eb : operand o ((tie Oracle.exec w n).ev σ ρ b) with _ | vb
      · rw [ea, eb] at ev; cases ev
      rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
      have sbn : SoundBelow M ι θ Δ w n := fun j hj N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => ihLow j hj N' hN' σ m hs ρ ρ' e v hr ce ev
      have ra := partL_rep h hι hw hv n ihSLow ihLow (Nat.le_refl _) (by omega) sbn hs hr cp (operand_ok_iff.1 ea)
      have rb := partL_rep h hι hw hv n ihSLow ihLow (Nat.le_refl _) (by omega) sbn hs hr cq (operand_ok_iff.1 eb)
      rw [mapM_forced _ (by simp; exact ⟨ra.force _, rb.force _⟩)] at ev
      dsimp only at ev
      rcases ho' with rfl | rfl
      · rw [strict_eq] at ev
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        exact ra.eq h hι rb er
      · rw [strict_ne] at ev
        rcases er : (tie Oracle.exec w n).eq va vb with _ | r
        · rw [er] at ev; cases ev
        rw [er] at ev; cases ev
        have re := ra.eq h hι rb er
        refine rep_of_holds isBool_not ?_
        show M.holds (M.not (M.eq _ _)) ↔ _
        rw [holds_not, holds_of_rep re]; cases r <;> simp
    · rw [e2] at ev; cases ev
  | @eqSets _ _ o a b ho' ca cb =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rw [op_eq _ hl ho'] at ev
    split at ev
    · rename_i hs
      cases Expr.eq_of_same a hs
      cases ev
      rcases ho' with rfl | rfl
      · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
      · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
    replace ev := predicate_ok ev
    rcases bothOpen_eq (operand o ((tie Oracle.exec w n).ev σ ρ a)) (operand o ((tie Oracle.exec w n).ev σ ρ b))
      (fun x y => do (tie Oracle.exec w n).strict o (← [x, y].mapM (tie Oracle.exec w n).force)) with e2 | ⟨why, e2⟩
    · rw [e2] at ev
      rcases ea : operand o ((tie Oracle.exec w n).ev σ ρ a) with _ | va
      · rw [ea] at ev; cases ev
      rcases eb : operand o ((tie Oracle.exec w n).ev σ ρ b) with _ | vb
      · rw [ea, eb] at ev; cases ev
      rw [ea, eb] at ev; simp only [bind, Except.bind] at ev
      have sbn : SoundBelow M ι θ Δ w n := fun j hj N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => ihLow j hj N' hN' σ m hs ρ ρ' e v hr ce ev
      obtain ⟨o₁, rfl, r₁⟩ := sets_lit_rep h hι hw hv n ihSLow (Nat.le_refl _) (by omega) sbn hs hr ca (operand_ok_iff.1 ea)
      obtain ⟨o₂, rfl, r₂⟩ := sets_lit_rep h hι hw hv n ihSLow (Nat.le_refl _) (by omega) sbn hs hr cb (operand_ok_iff.1 eb)
      rw [mapM_forced _ (by simp; exact ⟨rfl, rfl⟩)] at ev
      dsimp only at ev
      rcases ho' with rfl | rfl
      · rw [strict_eq] at ev
        obtain ⟨r, er, rfl⟩ := bool_map_ok ev
        exact SetsRep.eq h hι r₁ r₂ er
      · rw [strict_ne] at ev
        rcases er : (tie Oracle.exec w n).eq (.set o₁) (.set o₂) with _ | r
        · rw [er] at ev; cases ev
        rw [er] at ev; cases ev
        have re := SetsRep.eq h hι r₁ r₂ er
        refine rep_of_holds isBool_not ?_
        show M.holds (M.not (M.eq _ _)) ↔ _
        rw [holds_not, holds_of_rep re]; cases r <;> simp
    · rw [e2] at ev; cases ev
  | @memPart _ _ o a S ho' cp cs =>
    have ho : o ∈ coreOps := by rcases ho' with rfl | rfl <;> simp [coreOps]
    have ⟨l1, l2⟩ := hr.lookup_core ho
    have hl : (tie Oracle.exec w n).lookup ρ o = none := by rw [lookup_eq, hw, l1]
    have sbn : SoundBelow M ι θ Δ w n := fun j hj N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => ihLow j hj N' hN' σ m hs ρ ρ' e v hr ce ev
    have rap : ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → PartRep M ι w n va (M.den ρ' a m) := fun va ea =>
      partE_rep h hι hw hv n ihSLow ihLow (Nat.le_refl _) (by omega) sbn hs hr cp ea
    -- the set of them: what `\in` answers of a function ref has written out
    have rset : ∀ vS, (tie Oracle.exec w n).ev σ ρ S = .ok vS →
        (∀ c : Ctx, c.force vS = pure vS) ∧ PartMemRep M ι w n vS (M.den ρ' S m) := fun vS ea =>
      partMem_rep h hι hw hv n ihSLow ihLow (by omega) sbn hs hr cs ea
    simp only [Ctx.eval] at ev
    rw [den_coreOp ho l2]
    simp only [List.map_cons, List.map_nil]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [a, S]) hl ho with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · rcases ho' with rfl | rfl <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases ho' with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho' with rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (rap vb eb).force _
      · exact (rset vb eb).1 _
    obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
    have ra := rap va ea
    have rs := (rset vS eS).2
    rcases ho' with rfl | rfl
    · rw [strict_in] at e3
      obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
      exact PartMemRep.rep h ra rs eb
    · rw [strict_notin] at e3
      rcases eb : (tie Oracle.exec w n).mem va vS with _ | b
      · rw [eb] at e3; cases e3
      rw [eb] at e3; cases e3
      have rm := PartMemRep.rep h ra rs eb
      refine rep_of_holds isBool_not ?_
      show M.holds (M.not (M.mem _ _)) ↔ _
      rw [holds_not, holds_of_rep rm]; cases b <;> simp
  | @appMap _ _ x s body a hx hxR cs cb hself ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.bind .fcn x s body, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show Rep M ι v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
    have sbj : SoundBelow M ι θ Δ w j := fun i hi N' hN' {O R} σ m hs ρ ρ' e v hr ce ev =>
      ihLow i (by omega) N' hN' σ m hs ρ ρ' e v hr ce ev
    have rS := ihSLow j (by omega) j (Nat.le_refl _) (by omega) sbj σ m hs ρ ρ' s S₀ hr cs es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · have rf := rep_canon h (binder_rep h hι (b := .fcn) ihj hs hr nofun nofun hx hxR cs.not_any cb rS e5)
      rw [rf.2.2, ra.2.2]
      exact app_rep h hι ⟨rf.1, rf.2.1, rfl⟩ ⟨ra.1, ra.2.1, rfl⟩ e4
    · cases binder_fcn_lazy e5
      exact map_app_rep h hs hr ihj hx hxR cb hself mS ra (by unfold Val.canon at e4; exact e4)
  | @pre _ _ o args ho hargs =>
    obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho) (pre_ne_self ho)
    generalize hc : tie Oracle.exec w n = c at ih ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : c.op σ ρ o args = Ctx.op.strictOp c σ ρ o args := by
      have ho' := ho
      simp only [preOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at ho'
      rcases ho' with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      all_goals rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨f, rest⟩⟩⟩⟩ <;> simp at h1
      all_goals unfold Ctx.op; rw [hl]; rfl
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
    have ⟨hg, hm⟩ := mapM_rep (g := fun a => M.den ρ' a m)
      (fun a ha v ea => ih σ m hs ρ ρ' a v hr (hargs a ha) (operand_ok_iff.1 ea)) e2
    have e4 : c.strict o vs = .ok v := by
      rcases e3 with ⟨rfl, -⟩ | ⟨vs', e3, e4⟩
      · simp [preOps] at ho
      · rw [mapM_force c fun v hv => (hg v hv).1] at e3; cases e3; exact e4
    have hlen : vs.length = args.length := by simpa using (congrArg List.length hm).symm
    rw [den_pre hr ho (denArgs_exp hr hargs), hm]
    exact pre_rep h hι (hlen ▸ ho) hg (hc ▸ e4)
  | @preSet _ _ o a ho cs =>
    have ho1 : (o, [a].length) ∈ preOps := by rw [List.length_singleton]; rcases ho with rfl | rfl | rfl <;> decide
    obtain ⟨l1, -⟩ := hr.lookup_prelude (pre_reserved _ ho1) (pre_ne_self ho1)
    generalize hc : tie Oracle.exec w n = c at ih ihS ev
    have hl : c.lookup ρ o = none := by rw [← hc, lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : c.op σ ρ o [a] = Ctx.op.strictOp c σ ρ o [a] := by
      rcases ho with rfl | rfl | rfl <;> (unfold Ctx.op; rw [hl]; rfl)
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho with rfl | rfl | rfl <;> decide) ev fun b hb vb eb => by
      simp only [List.mem_singleton] at hb; subst hb; exact (ihS σ m hs ρ ρ' b vb hr cs eb).force c
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    have hd := cs.denArgs hr fun g hg ps d ρ₀ h1 => by
      subst hg
      cases ps with
      | nil => rfl
      | cons =>
        subst hc
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
        | succ n' =>
          change Val.canon <$> (tie Oracle.exec w n').eval σ ρ (.name g) = .ok va at ea
          simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw, Functor.map,
            Except.map] at ea
    rw [den_pre hr ho1 hd]
    simp only [List.map_cons, List.map_nil]
    have ra := ihS σ m hs ρ ρ' a va hr cs ea
    subst hc
    exact preSet_rep h hι ho ra e3

omit hι hw hv in
/-- `{x \in S : P}` kept unevaluated, of an `S` that stands for `A` as `\in`
asks of it at depths to `K`, and a `P` of the fragment: as `\in` asks of
it at depths to `K + 1`, where the expressions ref evaluates below it
stand for their values. -/
theorem memRep_filter {K N O R} {S : Val} {A : U} {x : _root_.String} {p : Expr} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hx : x ∉ reserved)
    (hxR : x ∉ R) (cp : Core θ O R p) (rS : MemRep M ι w K S A) (sb : SoundBelow M ι θ Δ w (K + 1)) (hKN : K ≤ N) :
    MemRep M ι w (K + 1) (.lazy (.filter S x p ρ σ))
      (M.subsetOf A fun u => M.den ((x, .exp fun _ => u) :: ρ') p m) := fun n hn a r ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨t, et, e⟩ := bind_ok e
    have ht := rS k (by omega) a t ga wa et
    rw [holds_mem_subsetOf h]
    cases t
    · simp only [Bool.not_false, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at e
      subst e
      simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun hm => absurd (ht.2 hm) (by simp)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨v, ev, eb⟩ := bind_ok e
      cases asBool_ok eb
      have rv := sb k (by omega) N (by omega) σ m hs _ _ p _ (.val hx hxR ⟨ga, wa, rfl⟩ hr) cp ev
      rw [← holds_of_rep rv]
      simp only [true_iff] at ht ⊢
      exact ⟨fun hp => ⟨ht, hp⟩, And.right⟩

omit hw hv in
/-- A function ref makes, in canonical form, of keys it knows, its values standing for what `F`
gives at its keys as sets: applied where ref gives a value, it gives `F`'s value there, kept
unevaluated or not. -/
theorem app_keyed_setRep {k K : _root_.Nat} {g : List (Val × Val)} {F A : U} {va r : Val}
    (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : ∀ p ∈ g, SetRep M ι w K p.2 (M.fapply F (M.ofVal ι p.1))) (ra : Rep M ι va A)
    (e : (tie Oracle.exec w k).app (Val.fcn g).canon va = .ok r) : SetRep M ι w K r (M.fapply F A) := by
  have hg : ∃ g', (Val.fcn g).canon = .fcn g' ∧ (∀ p ∈ g', Ground p.1 ∧ M.Wf ι p.1) ∧
      ∀ p ∈ g', SetRep M ι w K p.2 (M.fapply F (M.ofVal ι p.1)) := by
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

/-- What ref finds of a `FinSet` expression, pinning the set: a value
with nothing kept unevaluated, or `SUBSET` of one. -/
def Pinned (M : Model U) (ι : _root_.String → U) (v : Val) (S : U) : Prop :=
  Rep M ι v S ∨ ∃ s, v = .lazy (.subset s) ∧ Ground s ∧ M.Wf ι s ∧ S = M.SUBSET (M.ofVal ι s)

omit h hι hw hv in
/-- A value pins one set. -/
theorem Pinned.eq {v : Val} {S S' : U} (p : Pinned M ι v S) (p' : Pinned M ι v S') : S = S' := by
  rcases p with ⟨g, -, rfl⟩ | ⟨s, rfl, -, -, rfl⟩
  · rcases p' with ⟨-, -, rfl⟩ | ⟨s', rfl, -, -, -⟩
    · rfl
    · cases g
  · rcases p' with ⟨g, -, -⟩ | ⟨s', e, -, -, rfl⟩
    · cases g
    · cases e; rfl

omit hw hv in
theorem Pinned.setRep {K : _root_.Nat} {v : Val} {S : U} (p : Pinned M ι v S) : SetRep M ι w K v S := by
  rcases p with r | ⟨s, rfl, gs, ws, rfl⟩
  · exact .inl r
  · exact setRep_lazy (by rfl) (fun j hj => memRep_subset h (memRep_of_rep h hι (K := K) ⟨gs, ws, rfl⟩) j (by omega))
      fun e => by simp [Lazy.infinite] at e

omit hι hw hv in
theorem Pinned.canon {v : Val} {S : U} (p : Pinned M ι v S) : Pinned M ι v.canon S := by
  rcases p with r | ⟨s, rfl, gs, ws, rfl⟩
  · exact .inl (rep_canon h r)
  · exact .inr ⟨s, by unfold Val.canon; rfl, gs, ws, rfl⟩

omit hι hv in
/-- A recursive operator's call ref evaluates, of a `FinSet` body, stands
for the set ref's value pins: of each operator with the values `n`
expansions fix, the body means that set, so `n + 1` expansions fix it. -/
theorem staged_pinned {n N : _root_.Nat}
    (ihP : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → FinSet θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m))
    (hN : n < N) {σ : St} {m : Moment U} (hs : StRep M ι σ m) {env : Env} {O₁ R₁ : List _root_.String} {d : Expr}
    (cd : FinSet θ O₁ R₁ d) {v : Val} (ev : (tie Oracle.exec w n).ev σ env d = .ok v)
    {i : _root_.Nat} {T : (_root_.Nat × List (Arg U) × Moment U → U) → _root_.Nat × List (Arg U) × Moment U → U} {H : _root_.Nat × List (Arg U) × Moment U → U}
    {as : List (Arg U)} {call : Exp U} (hcall : ∀ m, call m = H (i, as, m))
    (hf : ∀ b v, fixedAt T (N + θ.shift w) b = some v → H b = v)
    (hvs : ∀ j, j < N → ∀ H' : _root_.Nat × List (Arg U) × Moment U → U, (∀ b v, fixedAt T (j + θ.shift w) b = some v → H' b = v) →
      ∃ σ'', EnvRep M ι θ Δ w j O₁ R₁ env σ'' ∧ ∀ m, M.den σ'' d m = T H' (i, as, m)) :
    Pinned M ι v (call m) := by
  have each : ∀ G' : _root_.Nat × List (Arg U) × Moment U → U, (∀ a v, fixedAt T (n + θ.shift w) a = some v → G' a = v) →
      Pinned M ι v (T G' (i, as, m)) := fun G' hG' => by
    obtain ⟨σ'', r'', e''⟩ := hvs n hN G' hG'
    rw [← e'' m]; exact ihP n (Nat.le_refl _) σ m hs _ _ d v r'' cd ev
  have p₀ := each (fun a => (fixedAt T (n + θ.shift w) a).getD M.default) fun a w hw => by simp [hw]
  have hfix : fixedAt T (n + θ.shift w + 1) (i, as, m) =
      some (T (fun a => (fixedAt T (n + θ.shift w) a).getD M.default) (i, as, m)) :=
    fixedAt_of fun G' hG' => (each G' hG').eq p₀
  rw [hcall m, hf _ _ (fixedAt_le (by omega) hfix)]
  exact p₀

/-- Of a `FinSet` expression, ref's value pins the set the expression
means: by induction on depth, a recursive operator's call as
`staged_pinned` has it. -/
theorem finSet_pinned : ∀ (n : _root_.Nat), SoundBelow M ι θ Δ w (n + 1) → ∀ {N O R} {σ : St} {m : Moment U},
    StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}, EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ N →
    FinSet θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ev => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | n + 1, sb, N, O, R, σ, m, hs, ρ, ρ', e, v, hr, hN, cf, ev => by
    have ihP : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' →
        FinSet θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Pinned M ι v (M.den ρ' e m) :=
      fun N' hN' {O R} σ m hs ρ ρ' e v hr cf ev => finSet_pinned n (sb.mono (by omega)) hs hr hN' cf ev
    have core : ∀ {O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val}, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
      fun hr ce ev => sb n (by omega) N (by omega) σ m hs _ _ _ _ hr ce ev
    have ev' := ev
    change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev'
    rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
    · rw [e1] at ev'; cases ev'
    rw [e1] at ev'; cases ev'
    cases cf with
    | core ce => exact .inl (sb (n + 1) (by omega) N hN σ m hs ρ ρ' e _ hr ce ev)
    | @subset a ca =>
      refine Pinned.canon h ?_
      obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) e1 fun b hb vb eb => by
        simp only [List.mem_singleton] at hb; subst hb; exact force_ground _ (core hr ca eb).1
      obtain ⟨va, ea, rfl⟩ := mapM_one e2
      rw [den_setOp (by decide) l2]
      obtain ⟨ga, wa, hA⟩ := core hr ca ea
      show Pinned M ι v₀ (M.SUBSET (M.den ρ' a m))
      rw [hA]
      rw [strict_SUBSET] at e3
      cases ga with
      | @set l gl =>
        simp only at e3
        split at e3
        · cases e3; exact .inr ⟨_, rfl, .set gl, wa, rfl⟩
        · cases e3; exact .inl (subsets_rep h fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩)
      | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e3
    | @ite p a b cp ca cb =>
      refine Pinned.canon h ?_
      have ⟨l1, l2⟩ := hr.lookup_core (show "IF" ∈ coreOps by decide)
      have hl : (tie Oracle.exec w n).lookup ρ "IF" = none := by rw [lookup_eq, hw, l1]
      simp only [Ctx.eval] at e1
      rw [op_if (tie Oracle.exec w n) hl] at e1
      rw [den_coreOp (show "IF" ∈ coreOps by decide) l2]
      rcases eg : guard ((tie Oracle.exec w n).ev σ ρ p) with _ | bp
      · rw [eg] at e1; cases e1
      rw [eg] at e1; simp only [bind, Except.bind] at e1
      unfold guard at eg; replace eg := soft_ok eg
      rcases ep : (tie Oracle.exec w n).ev σ ρ p with _ | vp
      · rw [ep] at eg; cases eg
      rw [ep] at eg; simp only [bind, Except.bind] at eg
      cases asBool_ok eg
      have rp := core hr cp ep
      show Pinned M ι v₀ (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
      rw [rp.2.2, ofVal_bool]
      cases bp
      · simp only [Bool.false_eq_true, ↓reduceIte] at e1 ⊢
        rw [cond_neg not_holds_false]; exact ihP N (by omega) σ m hs ρ ρ' b v₀ hr cb e1
      · simp only [↓reduceIte] at e1 ⊢
        rw [cond_pos rfl]; exact ihP N (by omega) σ m hs ρ ρ' a v₀ hr ca e1
    | @call o args ho hargs hsa hlam hka hoR hso hrc hna =>
      refine Pinned.canon h ?_
      generalize hc : tie Oracle.exec w n = c at e1
      simp only [Ctx.eval] at e1
      rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
        ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
        ⟨_, _, y₀, γ₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, y₁, s₁, e₁, ρ₁, _, h1, -⟩
      rotate_left 4
      · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr (natRec o y₀ γ₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · exact absurd hJ hoR
      · have hl : c.lookup ρ o = some (.expr (.bind .fcn y₁ s₁ e₁) ρ₁) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · exact absurd ho hn
      · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
      · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
        unfold Ctx.op at e1; rw [hl] at e1
        simp only at e1
        split at e1
        · simp [undef, throw, throwThe, MonadExceptOf.throw] at e1
        rename_i hlen
        obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw (.of_core hargs) (.of_core hsa hlam) hka hna h2 hb
          (by simpa using hlen)
        subst hc
        rcases e with e | ⟨-, -, -, i, T, H, hG, hf, hv⟩
        · rw [e]; exact ihP N (by omega) σ m hs _ _ d v₀ r1 (cd.fin hso hrc) e1
        · exact staged_pinned h hw ihP (by omega) hs (cd.fin hso hrc) e1 hG hf hv

omit hw hv in
/-- `UNION` of a value standing for a set of sets, as a definition, `SUBSET S`
or `a \cup b` gives one: ref answers only where it is enumerated, and then
every model agrees. -/
theorem union_setE_rep {k : _root_.Nat} {va r : Val} {A : U}
    (ra : SetRep M ι w K va A) (e : (tie Oracle.exec w k).strict1 "UNION" va = .ok r) :
    SetRep M ι w (K + 1) r (M.UNION A) := by
  rcases ra with ⟨ga, wa, rfl⟩ | ⟨⟨L, rfl⟩, -⟩
  · exact .inl (union_rep h hι rfl ⟨ga, wa, rfl⟩ e)
  · simp [strict1_union, asSet, bind, Except.bind, unknown, throw, throwThe, MonadExceptOf.throw] at e

include hE in
/-- A set expression's value, enumerated or not, stands for the set. -/
theorem eval_set_rep {n N : _root_.Nat}
    (ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihS : ∀ K, n ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (ihLow : ∀ j < n, ∀ N', j ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N' O R ρ ρ' → Core θ O R e → (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m))
    (ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v,
      EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    (hN : n < N)
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {S : Expr} {v : Val}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : SetE θ O R S) {K : _root_.Nat} (hK : n < K) (hKN : K ≤ N)
    (sb : SoundBelow M ι θ Δ w K)
    (ev : (tie Oracle.exec w n).eval σ ρ S = .ok v) : SetRep M ι w K v (M.den ρ' S m) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have ihS' : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
    ihS K (by omega) (by omega) (sb.mono (by omega))
  have fS : ∀ a, SetE θ O R a → ∀ va, (tie Oracle.exec w n).ev σ ρ a = .ok va → (tie Oracle.exec w n).force va = pure va :=
    fun a ca va ea => (ihS' σ m hs ρ ρ' a va hr ca ea).force _
  cases cs with
  | core ce => exact .inl (eval_rep h hι hw hv hE ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow hN hs hr ce ev)
  | @name _ _ x hxr hx hxR =>
    rcases hr.lookup hxr with ⟨-, -, hxO⟩ | ⟨v', u, h1, h2, r, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
      ⟨ps, d, ρ₀, _, h1, -, ⟨_, _, _, _, _, hps, -⟩, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hR⟩ |
      ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hR⟩ | ⟨_, _, -, -, hR⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hR⟩
    rotate_left 6
    · exact absurd hR hxR
    · exact absurd hR hxR
    · exact absurd hR hxR
    · exact .inl (eval_rep h hι hw hv hE ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow hN hs hr (.name hxr hx hxO hxR) ev)
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev; cases ev
      rw [den, h2]; exact .inl r
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact .inl (ih σ m hs ρ₀ ρ₀' d v r0 cd ev)
    · cases ps with
      | nil => exact absurd rfl hps
      | cons => simp [Ctx.eval, lookup_eq, hw, h1, undef, throw, throwThe, MonadExceptOf.throw] at ev
    · simp only [Ctx.eval, lookup_eq, hw, h1] at ev
      rw [den, h2]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ₀ ρ₀' d v r0 cd ev
    · exact absurd hR.1 hxR
  | nat =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Nat" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Nat" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Nat" = false by simpa using hv "Nat" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_nat h hι) fun _ => infinite_Nat h
  | int =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "Int" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "Int" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "Int" = false by simpa using hv "Int" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_int h hι) fun _ => infinite_Int h
  | string =>
    obtain ⟨l1, l2⟩ := hr.lookup_op (show "STRING" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "STRING" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval, hl, tie_w, show w.vars.contains "STRING" = false by simpa using hv "STRING" (by simp),
      Bool.false_eq_true, ↓reduceIte, Ctx.constant] at ev
    cases ev
    rw [den, l2]; exact setRep_lazy rfl (memRep_string h) fun _ => infinite_String h
  | @subset _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact subset_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) e3
  | @seq _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact fS _ ca
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (by decide) l2]
    exact seq_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) e3
  | @funSet _ _ a b ca cb =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact fS _ ca
      · exact fS _ cb
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    rw [den_setOp (by decide) l2]
    exact funSet_setRep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) (ihS' σ m hs ρ ρ' b vb hr cb eb) e3
  | @setBin _ _ o a b ho ca cb =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (setBin_setOps ho) ev
      fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact fS _ ca
        · exact fS _ cb
    obtain ⟨va, vb, ea, eb, rfl⟩ := mapM_two e2
    rw [den_setOp (setBin_setOps ho) l2]
    have ra := ihS' σ m hs ρ ρ' a va hr ca ea
    have rb := ihS' σ m hs ρ ρ' b vb hr cb eb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact cup_setRep h hι ra rb e3
    · exact cap_setRep h hι (by omega) ra rb e3
    · exact setminus_setRep h hι (by omega) ra rb e3
  | @product _ _ args cargs =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (by decide) ev fun d hd => fS _ (cargs d hd)
    obtain ⟨hl, hv'⟩ := mapM_getElem e2
    rw [den_setOp (by decide) l2]
    exact product_setRep h hι (by simpa using hl) (fun i h1 h2 => by
      simp only [List.getElem_map]
      exact ihS' σ m hs ρ ρ' _ _ hr (cargs _ (List.getElem_mem _)) (hv' i (by omega)))
      (by rw [strict_product] at e3; exact e3)
  | @recordSet _ _ fs cfs =>
    simp only [Ctx.eval] at ev
    obtain ⟨fields, ef, ev⟩ := bind_ok ev
    obtain ⟨hl, hf⟩ := mapM_getElem ef
    have at_ : ∀ i (hi : i < fs.length), (tie Oracle.exec w n).ev σ ρ fs[i].2 = .ok (fields[i]'(hl ▸ hi)).2 ∧
        (fields[i]'(hl ▸ hi)).1 = fs[i].1 := fun i hi => by
      have e := hf i hi
      generalize fs[i] = p at e ⊢
      obtain ⟨f, d⟩ := p
      obtain ⟨u, eu, e⟩ := bind_ok e
      rw [← Except.ok.inj e]; exact ⟨eu, rfl⟩
    have hks : fields.map (fun f => M.str f.1) = fs.map (fun f => M.str f.1) :=
      List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp only [List.getElem_map, (at_ i (by simpa using h2)).2]
    have r := recordSet_setRep h hι (Ss := fs.map fun fe => M.den ρ' fe.2 m) (by simp [hl])
      (fun i h1 h2 => by
        simp only [List.getElem_map]
        exact ihS' σ m hs ρ ρ' _ _ hr (cfs _ (List.getElem_mem _)) (at_ i (by simpa using h2)).1) ev
    rw [hks] at r
    rw [den]; simp only [denFields_eq, List.map_map]
    exact r
  | @ite _ _ p a b cp ca cb =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "IF" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "IF" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [op_if (tie Oracle.exec w n) hl] at ev
    rw [den_coreOp (show "IF" ∈ coreOps by decide) l2]
    rcases eg : guard ((tie Oracle.exec w n).ev σ ρ p) with _ | bp
    · rw [eg] at ev; cases ev
    rw [eg] at ev; simp only [bind, Except.bind] at ev
    unfold guard at eg; replace eg := soft_ok eg
    rcases ep : (tie Oracle.exec w n).ev σ ρ p with _ | vp
    · rw [ep] at eg; cases eg
    rw [ep] at eg; simp only [bind, Except.bind] at eg
    cases asBool_ok eg
    have rp := ih σ m hs ρ ρ' p _ hr cp ep
    show SetRep M ι w (K + 1) v (M.cond (M.den ρ' p m) (M.den ρ' a m) (M.den ρ' b m))
    rw [rp.2.2, ofVal_bool]
    cases bp
    · simp only [Bool.false_eq_true, ↓reduceIte] at ev ⊢
      rw [cond_neg not_holds_false]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' b v hr cb ev
    · simp only [↓reduceIte] at ev ⊢
      rw [cond_pos rfl]; exact ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' a v hr ca ev
  | @case _ _ arms other cp ce co =>
    simp only [Ctx.eval] at ev
    obtain ⟨gs, egs, ev⟩ := bind_ok ev
    obtain ⟨hlen, hgs⟩ := mapM_getElem egs
    have hg : ∀ i (hi : i < arms.length), M.holds (M.den ρ' arms[i].1 m) ↔ gs[i]'(hlen ▸ hi) = true :=
      fun i hi => by
        obtain ⟨r, er, eb⟩ := bind_ok (soft_ok (hgs i hi))
        cases asBool_ok eb
        exact holds_of_rep (ih σ m hs ρ ρ' _ _ hr (cp _ (List.getElem_mem hi)) er)
    have htk : ∀ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) ↔
        ∃ i, ∃ hi : i < arms.length, M.holds (M.den ρ' arms[i].1 m) ∧ arms[i].2 = e := fun e => by
      simp only [List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨q, ⟨hq, hb⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
        have hi' : i < arms.length := by simp at hi; omega
        simp only [List.getElem_zip] at hb ⊢
        exact ⟨i, hi', (hg i hi').2 hb, rfl⟩
      · rintro ⟨i, hi, hp, rfl⟩
        exact ⟨(arms[i], gs[i]'(hlen ▸ hi)), ⟨List.mem_iff_getElem.2 ⟨i, by simp [hi, hlen], by simp⟩,
          (hg i hi).1 hp⟩, rfl⟩
    have fin : ∀ v' (X : U), SetRep M ι w (K + 1) v' X →
        (∃ e, e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2)) →
        (∀ e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), M.den ρ' e m = X) →
        SetRep M ι w (K + 1) v' (M.den ρ' (.case arms other) m) := fun v' X r ⟨e, he⟩ hu => by
      obtain ⟨i, hi, hp, -⟩ := (htk e).1 he
      have hl : ((M.denArms ρ' arms).map (·.1 m)).length = ((M.denArms ρ' arms).map (·.2 m)).length := by simp
      have ht : ∃ i, ∃ hi : i < ((M.denArms ρ' arms).map (·.1 m)).length,
          M.holds ((M.denArms ρ' arms).map (·.1 m))[i] := ⟨i, by simp [denArms_eq, hi], by simpa [denArms_eq]⟩
      have hu' : ∀ j (hj : j < ((M.denArms ρ' arms).map (·.1 m)).length),
          M.holds ((M.denArms ρ' arms).map (·.1 m))[j] → ((M.denArms ρ' arms).map (·.2 m))[j]'(hl ▸ hj) =
            X := fun j hj hq => by
        simp only [denArms_eq, List.getElem_map, List.length_map] at hq hj ⊢
        exact hu _ ((htk _).2 ⟨j, hj, hq, rfl⟩)
      cases other with
      | none => simp only [den]; rw [Case_eq h hl ht hu']; exact r
      | some o => simp only [den]; rw [CaseOther_eq h hl ht hu']; exact r
    split at ev
    · rename_i o heq _
      have hn : ∀ i (hi : i < arms.length), ¬ M.holds (M.den ρ' arms[i].1 m) := fun i hi hp => by
        have := (htk _).2 ⟨i, hi, hp, rfl⟩; rw [heq] at this; cases this
      have r := ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' o v hr (co o rfl) ev
      simp only [den]
      rw [CaseOther_none h (by simp) (fun i hi hp => hn i (by simpa [denArms_eq] using hi)
        (by simpa [denArms_eq] using hp))]
      exact r
    · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · rename_i e heq _
      have he : e ∈ ((arms.zip gs).filter (·.2)).map (·.1.2) := by rw [heq]; exact .head _
      obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he
      have r := ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' _ v hr (ce _ (List.getElem_mem hi)) ev
      exact fin v _ r ⟨_, he⟩ fun e' he' => by
        rw [heq] at he'; cases List.mem_singleton.1 he'; rfl
    · rename_i e es _ heq _
      obtain ⟨v₀, e0, ev⟩ := bind_ok ev
      obtain ⟨vs, evs, ev⟩ := bind_ok ev
      obtain ⟨b, eb, ev⟩ := bind_ok ev
      cases b
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at ev
      subst ev
      have hm : ∀ e' ∈ ((arms.zip gs).filter (·.2)).map (·.1.2), SetE θ O R e' := fun e' he' => by
        obtain ⟨i, hi, -, rfl⟩ := (htk _).1 he'
        exact ce _ (List.getElem_mem hi)
      have r := ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v₀ hr (hm e (by rw [heq]; exact .head _)) e0
      refine fin v₀ _ r ⟨e, by rw [heq]; exact .head _⟩ fun e' he' => ?_
      rw [heq] at he' hm
      rcases List.mem_cons.1 he' with rfl | he'
      · rfl
      obtain ⟨hl, hv⟩ := mapM_getElem evs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he'
      have rk := ihS (K + 1) (by omega) hKN sb σ m hs ρ ρ' _ _ hr (hm _ (.tail _ (List.getElem_mem hk))) (hv k hk)
      have := allOf_true eb _ (List.mem_map_of_mem (f := (tie Oracle.exec w n).eq v₀) (List.getElem_mem (hl ▸ hk)))
      exact (holds_eq.1 ((holds_of_rep (eq_setRep h hι r rk this)).2 rfl)).symm
  | @filter _ _ x s p hx hxR cs' cp =>
    simp only [Ctx.eval] at ev
    obtain ⟨S, eS, ev⟩ := bind_ok ev
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have rS := ihS' σ m hs ρ ρ' s S₀ hr cs' es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · exact .inl (binder_rep h hι ih hs hr nofun nofun hx hxR cs'.not_any cp rS ev)
    · unfold Ctx.binder Ctx.whole at ev
      simp only [hL, ↓reduceIte] at ev
      split at ev
      · exact absurd ev unknown_not_ok
      cases ev
      rw [den]
      exact setRep_lazy rfl (memRep_filter h hs hr hx hxR cp mS sb (by omega)) fun e => by simp [Lazy.infinite] at e

  | @unionMap _ _ y s b hy hyR cs' cb =>
    have harg : ∀ va, (tie Oracle.exec w n).ev σ ρ (.bind .map y s b) = .ok va →
        ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.bind .map y s b) m) := fun va ea => by
      obtain rfl | ⟨n', rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by cases n <;> simp
      · simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
      change Val.canon <$> (tie Oracle.exec w n').eval σ ρ _ = .ok va at ea
      rcases e1 : (tie Oracle.exec w n').eval σ ρ (.bind .map y s b) with _ | v₀
      · rw [e1] at ea; cases ea
      rw [e1] at ea; cases ea
      obtain ⟨out, rfl, rs⟩ := map_setsRep h hι hr
        (fun ρ ρ' e v hr ce ee => ihSLow n' (by omega) K (by omega) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' e v hr ce ee)
        hy hyR cs' cb e1
      exact setsRep_canon h rs
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      obtain ⟨out, rfl, -⟩ := harg va ea; rfl
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    obtain ⟨out, rfl, rs⟩ := harg va ea
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setRep h hι rs (by rw [← e3]; unfold Ctx.strict; rfl)
  | @domFcn _ _ f cf =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "DOMAIN" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    have hop : (tie Oracle.exec w n).op σ ρ "DOMAIN" [f] =
        Ctx.op.strictOp (tie Oracle.exec w n) σ ρ "DOMAIN" [f] := by
      unfold Ctx.op; rw [hl]; rfl
    rw [hop] at ev
    have hF : ∀ vf, (tie Oracle.exec w n).ev σ ρ f = .ok vf → FcnValRep M ι w (K + 1) vf (M.den ρ' f m) :=
      fun vf ef => fcnE_rep h hι hw hv n ih ihLow ihSLow (by omega) (by omega) hKN sb hs hr cf ef
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) ev fun b hb vb eb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact (hF vb eb).force _
    obtain ⟨vf, ef, rfl⟩ := mapM_one e2
    have e4 : (tie Oracle.exec w n).strict1 "DOMAIN" vf = .ok v := by rw [← e3]; unfold Ctx.strict; rfl
    rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]
    simp only [List.map_cons, List.map_nil]
    exact strict1_domain_fcnValRep h (hF vf ef) e4
  | @domMap _ _ x s body hx hxR cs' cb =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "DOMAIN" = none := by rw [lookup_eq, hw, l1]
    have harg : ∀ vf, (tie Oracle.exec w n).ev σ ρ (.bind .fcn x s body) = .ok vf →
        Rep M ι vf (M.den ρ' (.bind .fcn x s body) m) ∨
          ∃ L, vf = .lazy (.fcn (.lazy L) x body ρ σ) ∧ SetRep M ι w (K + 1) (.lazy L) (M.den ρ' s m) := fun vf ef => by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
        | succ j => exact ⟨j, rfl⟩
      change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
      rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
      · rw [e5] at ef; cases ef
      rw [e5] at ef; cases ef
      simp only [Ctx.eval] at e5
      obtain ⟨S, eS, e5⟩ := bind_ok e5
      obtain ⟨S₀, es, ef⟩ := bind_ok eS
      have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
          (tie Oracle.exec w j).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun σ m hs ρ ρ' e v hr ce ev => ihLow j (by omega) N (by omega) σ m hs ρ ρ' e v hr ce ev
      have rS := ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' s S₀ hr cs' es
      rw [rS.force] at ef; cases ef
      rcases rS with rS | rS
      · exact .inl (rep_canon h (binder_rep h hι (b := .fcn) ihj hs hr nofun nofun hx hxR cs'.not_any cb rS e5))
      · obtain ⟨⟨L, rfl⟩, -⟩ := id rS
        cases binder_fcn_lazy e5
        exact .inr ⟨_, by unfold Val.canon; rfl, .inr rS⟩
    simp only [Ctx.eval] at ev
    have hop : (tie Oracle.exec w n).op σ ρ "DOMAIN" [.bind .fcn x s body] =
        Ctx.op.strictOp (tie Oracle.exec w n) σ ρ "DOMAIN" [.bind .fcn x s body] := by
      unfold Ctx.op; rw [hl]; rfl
    rw [hop] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) ev fun b hb vb eb => by
      simp only [List.mem_singleton] at hb; subst hb
      rcases harg vb eb with r | ⟨L, rfl, -⟩
      · exact force_ground _ r.1
      · rfl
    obtain ⟨vf, ef, rfl⟩ := mapM_one e2
    have e4 : (tie Oracle.exec w n).strict1 "DOMAIN" vf = .ok v := by rw [← e3]; unfold Ctx.strict; rfl
    rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2]
    simp only [List.map_cons, List.map_nil]
    rcases harg vf ef with r | ⟨L, rfl, rS⟩
    · rw [r.2.2]; exact .inl (domain_rep h ⟨r.1, r.2.1, rfl⟩ e4)
    · have : v = .lazy L := by
        unfold Ctx.strict1 Ctx.domain at e4; cases e4; rfl
      subst this
      show SetRep M ι w (K + 1) _ (M.DOMAIN _)
      rw [den, holds_eq.1 (h.DOMAIN _ _)]
      exact rS
  | letIn hx hxR cd cb hcd =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v (.expr hx hxR cd hr hr (.of_off hcd)) cb ev
  | letSet hx hxR cd cb hcd =>
    rename_i x d body
    simp only [Ctx.eval, List.isEmpty_nil, ↓reduceIte] at ev
    rw [den]; simp only [List.isEmpty_nil, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v (.setExpr hx hxR cd hr hr (.of_off hcd)) cb ev
  | @letOp _ _ x ps d body hx hps hp hpR hfo hsl cd cr cs cb hcd =>
    have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    simp only [Ctx.eval, hne, Bool.false_eq_true, ↓reduceIte] at ev
    rw [den]; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ body v
      (.op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd) cb ev
  | @prime _ _ e ce =>
    have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "'" = none := by rw [lookup_eq, hw, l.1]
    simp only [Ctx.eval] at ev
    rw [op_prime _ hl] at ev
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨hp, -, hnxt⟩ := hs
    cases p
    · simp only [St.primed, St.cur, St.nxt, Bool.false_eq_true, ↓reduceIte] at ev
      rw [den, l.2]
      show SetRep M ι w (K + 1) v (M.prime (M.den ρ' e) m)
      have hmp : m.primed = false := by cases e : m.primed; rfl; exact absurd (hp e) (by simp)
      unfold prime; rw [hmp]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ihS (K + 1) (by omega) hKN sb (.mk cur nxt true) { m with cur := m.nxt, primed := true }
        ⟨fun _ => rfl, fun x v' hx => ?_, fun h => by cases h⟩ ρ ρ' e v hr ce ev
      simp only [↓reduceIte, Option.bind_eq_some_iff] at hx
      obtain ⟨t, ht, hx⟩ := hx
      exact hnxt rfl t ht x v' hx
    · simp [St.primed, undef, throw, throwThe, MonadExceptOf.throw] at ev
  | @unionEnum _ _ bs cbs =>
    have harg : ∀ va, (tie Oracle.exec w n).ev σ ρ (.op "{}" bs) = .ok va →
        ∃ out, va = .set out ∧ SetsRep M ι w K out (M.den ρ' (.op "{}" bs) m) := fun va ea => by
      obtain rfl | ⟨n', rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by cases n <;> simp
      · simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
      change Val.canon <$> (tie Oracle.exec w n').eval σ ρ _ = .ok va at ea
      rcases e1 : (tie Oracle.exec w n').eval σ ρ (.op "{}" bs) with _ | v₀
      · rw [e1] at ea; cases ea
      rw [e1] at ea; cases ea
      have ihB : ∀ e v, SetE θ O R e → (tie Oracle.exec w n').ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun e v ce ee => ihSLow n' (by omega) K (by omega) (by omega) (sb.mono (by omega)) σ m hs ρ ρ' e v hr ce ee
      obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "{}" ∈ setOps by decide) e1
        fun d hd vd ed => (ihB d vd (cbs d hd) ed).force _
      obtain ⟨hl, hv'⟩ := mapM_getElem e2
      rw [den_setOp (show "{}" ∈ setOps by decide) l2]
      have e3' : (tie Oracle.exec w n').mkSet vs = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
      have hmem : ∀ Y, M.holds (M.mem Y (M.op "{}" (bs.map (M.den ρ' · m)))) ↔ Y ∈ bs.map (M.den ρ' · m) :=
        fun Y => holds_mem_enum h
      obtain ⟨out, rfl, rs⟩ := mkSet_setsRep h hι (X := M.op "{}" (bs.map (M.den ρ' · m)))
        (fun v hvs => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvs
          exact ⟨_, (hmem _).2 (List.mem_map_of_mem (List.getElem_mem (by omega))),
            ihB _ _ (cbs _ (List.getElem_mem (by omega))) (hv' i (by omega))⟩)
        (fun Y hY => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 ((hmem Y).1 hY)
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
          exact ⟨_, List.getElem_mem (by omega), ihB _ _ (cbs _ (List.getElem_mem _)) (hv' i hi)⟩) e3'
      exact setsRep_canon h rs
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      obtain ⟨out, rfl, -⟩ := harg va ea; rfl
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    obtain ⟨out, rfl, rs⟩ := harg va ea
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setRep h hι rs (by rw [← e3]; unfold Ctx.strict; rfl)
  | @unionSet _ _ a ca =>
    obtain ⟨l2, vs, e2, e3⟩ := eval_setOp hw hr (show "UNION" ∈ setOps by decide) ev fun d hd va ea => by
      simp only [List.mem_singleton] at hd; subst hd
      exact (ihS' σ m hs ρ ρ' d va hr ca ea).force _
    obtain ⟨va, ea, rfl⟩ := mapM_one e2
    rw [den_setOp (show "UNION" ∈ setOps by decide) l2]
    exact union_setE_rep h hι (ihS' σ m hs ρ ρ' a va hr ca ea) (by rw [← e3]; unfold Ctx.strict; rfl)
  | @mapApp _ _ x s body a hx hxR cs' cb hself ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.bind .fcn x s body, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.bind .fcn x s body) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    simp only [Ctx.eval] at e5
    obtain ⟨S, eS, e5⟩ := bind_ok e5
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    have rS := ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' s S₀ hr cs' es
    rw [rS.force] at ef; cases ef
    rcases rS with rS | ⟨⟨L, rfl⟩, hL, mS, -⟩
    · obtain ⟨gS, wS, eS'⟩ := rS
      cases gS with
      | @set l gl =>
        have hl' : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
        have e5' := e5
        unfold Ctx.binder at e5'
        simp only at e5'
        obtain ⟨g, eg, e6⟩ := bind_ok e5'
        obtain ⟨hk, hv⟩ := mapM_pair eg
        obtain rfl := mkFcn_fcn e6
        have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
        refine app_keyed_setRep h hι (fun p hp => hl' _ (hkl p hp)) (fun p hp => ?_) ra e4
        simp only [den]
        rw [eS', ofVal_set, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (hkl p hp)))]
        exact ihj σ m hs _ _ body p.2 (.val hx hxR ⟨(hl' _ (hkl p hp)).1, (hl' _ (hkl p hp)).2, rfl⟩ hr) cb
          (soft_ok (hv p hp))
      | _ => simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e5
    · cases binder_fcn_lazy e5
      exact map_app_setRep h hs hr ihj hx hxR cb hself (fun n hn => mS n (by omega)) ra (by unfold Val.canon at e4; exact e4)
  | @recApp _ _ fs a cfs ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.record fs, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.record fs) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.record fs) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    simp only [Ctx.eval] at e5
    obtain ⟨g, eg, e6⟩ := bind_ok e5
    obtain ⟨vs', evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
      (f := fun fe => part ((tie Oracle.exec w j).ev σ ρ fe.2)) eg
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
    refine app_keyed_setRep h hι hk (fun p hp => ?_) ra e4
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hi' : i < fs.length := by simpa [hlen] using hi
    simp only [List.getElem_zip, List.getElem_map, ofVal_str]
    simp only [den]
    rw [record_fapply h nd hi']
    exact ihj σ m hs ρ ρ' fs[i].2 _ hr (cfs _ (List.getElem_mem hi')) (soft_ok (hget i hi'))
  | @tupleApp _ _ bs a cbs ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have ⟨t1, t2⟩ := hr.lookup_core (show "<<>>" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.op "<<>>" bs, a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    show SetRep M ι w (K + 1) v (M.fapply _ _)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := by
      cases n with
      | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ef
      | succ j => exact ⟨j, rfl⟩
    change Val.canon <$> (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) = .ok vf at ef
    rcases e5 : (tie Oracle.exec w j).eval σ ρ (.op "<<>>" bs) with _ | v₀
    · rw [e5] at ef; cases ef
    rw [e5] at ef; cases ef
    have hlt : (tie Oracle.exec w j).lookup ρ "<<>>" = none := by rw [lookup_eq, hw, t1]
    simp only [Ctx.eval] at e5
    rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := bs) hlt (by decide) with
      e1' | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1'] at e5
    have ihj : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
        (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w (K + 1) v (M.den ρ' e m) :=
      fun σ m hs ρ ρ' e v hr ce ev => ihSLow j (by omega) (K + 1) (by omega) hKN sb σ m hs ρ ρ' e v hr ce ev
    obtain ⟨vs', e6, e7⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => (ihj σ m hs ρ ρ' b vb hr (cbs b hb) eb).force _
    have er : v₀ = Manyanlib.Ref.tuple vs' := by
      unfold Ctx.strict at e7; simp only [pure, Except.pure] at e7; exact (Except.ok.inj e7).symm
    subst er
    obtain ⟨hlen, hget⟩ := mapM_getElem e6
    unfold Manyanlib.Ref.tuple at e4
    refine app_keyed_setRep h hι (fun p hp => ?_) (fun p hp => ?_) ra e4
    · obtain ⟨i, -, e⟩ := List.mem_map.1 (List.of_mem_zip hp).1
      rw [← e]; exact ⟨(rep_int (M := M) (ι := ι) _).1, (rep_int (M := M) (ι := ι) _).2.1⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
      have hi' : i < vs'.length := by simpa using hi
      have hib : i < bs.length := hlen ▸ hi'
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, ofVal_int]
      rw [den_coreOp (show "<<>>" ∈ coreOps by decide) t2]
      show SetRep M ι w (K + 1) vs'[i] (M.fapply (M.tuple (bs.map fun b => M.den ρ' b m)) (M.ofInt ((i + 1 : _root_.Nat) : _root_.Int)))
      rw [tuple_eq h, show (((i + 1 : _root_.Nat) : _root_.Int)) = (i : _root_.Int) + 1 by omega, seqOf_apply h (by simpa using hib)]
      simp only [List.getElem_map]
      exact ihj σ m hs ρ ρ' bs[i] vs'[i] hr (cbs _ (List.getElem_mem hib)) (hget i hib)
  | @exceptApp _ _ f k c a cf ck cc hpl ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.except f [([k], c)], a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    have rF := partE_rep h hι hw hv n ihSLow ihLow (by omega) hKN sb hs hr (.except cf ck cc hpl) ef
    obtain ⟨g, rfl⟩ : ∃ g, vf = .fcn g := by obtain ⟨g, hg, -⟩ := rF; exact ⟨g, hg⟩
    rw [ra.2.2]
    exact PartRep.app h hι rF ra.1 ra.2.1 e4
  | @exceptAtApp _ _ f k a cf ck ca =>
    have ⟨l1, l2⟩ := hr.lookup_core (show "app" ∈ coreOps by decide)
    have hl : (tie Oracle.exec w n).lookup ρ "app" = none := by rw [lookup_eq, hw, l1]
    simp only [Ctx.eval] at ev
    rw [den_coreOp (show "app" ∈ coreOps by decide) l2]
    rcases op_shape (tie Oracle.exec w n) (σ := σ) (args := [.except f [([k], .name "@")], a]) hl (by decide) with
      e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
    rotate_left
    · exact absurd h' (by decide)
    · rcases h' with h' | h' <;> exact absurd h' (by decide)
    · rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
    rw [e1] at ev
    obtain ⟨vs, e2, e3⟩ := strictOp_app ev
    obtain ⟨vf, va, ef, ea, rfl⟩ := mapM_two e2
    have e4 : (tie Oracle.exec w n).app vf va = .ok v := by rw [← e3]; unfold Ctx.strict Ctx.strict2; rfl
    have ra := ih σ m hs ρ ρ' a va hr ca ea
    simp only [List.map_cons, List.map_nil]
    have rF := partE_rep h hι hw hv n ihSLow ihLow (by omega) hKN sb hs hr (.exceptAt cf ck) ef
    obtain ⟨g, rfl⟩ : ∃ g, vf = .fcn g := by obtain ⟨g, hg, -⟩ := rF; exact ⟨g, hg⟩
    rw [ra.2.2]
    exact PartRep.app h hι rF ra.1 ra.2.1 e4
  | @call _ _ o args ho hargs hsets hnames hlam1 hlam2 hka hoR hna =>
    generalize hc : tie Oracle.exec w n = c at ih ev
    simp only [Ctx.eval] at ev
    rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨v', u, h1, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ |
      ⟨ps, d, ρ₀, G, h1, h2, hb, -⟩ | ⟨_, _, d, ρ₀, ρ₀', h1, -⟩ | ⟨_, _, ρ₀, h1, -⟩ |
      ⟨_, _, y₀, γ₀, a₀, b₀, ρ₀, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, y₁, s₁, e₁, ρ₁, _, h1, -⟩
    rotate_left 4
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (.name "$self") ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr (natRec o y₀ γ₀ a₀ b₀) ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd hJ hoR
    · have hl : c.lookup ρ o = some (.expr (.bind .fcn y₁ s₁ e₁) ρ₁) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · exact absurd ho hn
    · have hl : c.lookup ρ o = some (.val v') := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.expr d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
    · have hl : c.lookup ρ o = some (.op ps d ρ₀) := by rw [← hc, lookup_eq, hw, h1]
      unfold Ctx.op at ev; rw [hl] at ev
      simp only at ev
      split at ev
      · simp [undef, throw, throwThe, MonadExceptOf.throw] at ev
      rename_i hlen
      obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw ⟨hargs, hsets, hnames⟩ ⟨hlam1, hlam2⟩ hka hna h2 hb
        (by simpa using hlen)
      subst hc
      rcases e with e | ⟨-, -, hfin, i, T, H, hG, hf, hvs⟩
      · rw [e]
        exact ihS (K + 1) (by omega) hKN sb σ m hs _ _ d v r1 cd.setE ev
      · cases hso : θ.sets o
        · exact .inl (staged_call ihAny hN hs (cd.core hso) ev hG hf hvs)
        · have sb' : SoundBelow M ι θ Δ w (n + 1) := fun j hj => by
            rcases Nat.lt_or_ge j n with hjn | hjn
            · exact ihLow j hjn
            · obtain rfl : j = n := by omega
              exact ihAny
          exact (staged_pinned h hw (fun N' hN' {O R} σ m hs ρ ρ' e v hr cf ev => finSet_pinned h hι hw hv n sb' hs hr hN' cf ev)
            hN hs hfin ev hG hf hvs).setRep h hι
include hE in
/-- Where ref's evaluator gives a value of an expression of the fragment,
with its names bound to values, every model of TLAPS's axioms gives the
expression that value; of a set expression, the set. By induction on
depth: a recursive function's values are its body's, deeper. -/
theorem ev_both (n : _root_.Nat) :
    (∀ (N : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U), StRep M ι σ m →
      ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ N → Core θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m)) ∧
    (∀ (N K : _root_.Nat) (O R : List _root_.String) (σ : St) (m : Moment U), StRep M ι σ m →
      ∀ (ρ : Env) (ρ' : Scope U) (e : Expr) (v : Val), EnvRep M ι θ Δ w N O R ρ ρ' → n ≤ K → K ≤ N →
      SoundBelow M ι θ Δ w K → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m)) := by
  induction n using Nat.strongRecOn with
  | _ n IH =>
  match n, IH with
  | 0, _ =>
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev => by simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev⟩
  | n + 1, IH =>
    have ihLow : SoundBelow M ι θ Δ w n := fun j hj N' hj' {O R} σ m hs ρ ρ' e v hr ce ev =>
      (IH j (by omega)).1 N' O R σ m hs ρ ρ' e v hr hj' ce ev
    refine ⟨fun N O R σ m hs ρ ρ' e v hr hN ce ev => ?_, fun N K O R σ m hs ρ ρ' e v hr hK hN sb cs ev => ?_⟩
    all_goals
      have ih : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
          (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun {O R} σ m hs ρ ρ' e v hr ce ev => (IH n (by omega)).1 N O R σ m hs ρ ρ' e v hr (by omega) ce ev
      have ihAny : ∀ N', n ≤ N' → ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N' O R ρ ρ' →
          Core θ O R e → (tie Oracle.exec w n).ev σ ρ e = .ok v → Rep M ι v (M.den ρ' e m) :=
        fun N' hN' {O R} σ m hs ρ ρ' e v hr ce ev => (IH n (by omega)).1 N' O R σ m hs ρ ρ' e v hr hN' ce ev
      have ihS : ∀ K, n ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m →
          ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
          (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun K hK hKN sb {O R} σ m hs ρ ρ' e v hr cs ev =>
          (IH n (by omega)).2 N K O R σ m hs ρ ρ' e v hr hK hKN sb cs ev
      have ihSLow : ∀ j < n, ∀ K, j ≤ K → K ≤ N → SoundBelow M ι θ Δ w K → ∀ {O R} σ m, StRep M ι σ m →
          ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
          (tie Oracle.exec w j).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m) :=
        fun j hj K hK hKN sb {O R} σ m hs ρ ρ' e v hr cs ev =>
          (IH j (by omega)).2 N K O R σ m hs ρ ρ' e v hr hK hKN sb cs ev
      change Val.canon <$> (tie Oracle.exec w n).eval σ ρ e = .ok v at ev
      rcases e1 : (tie Oracle.exec w n).eval σ ρ e with _ | v₀
      · rw [e1] at ev; cases ev
      rw [e1] at ev; cases ev
    · exact rep_canon h (eval_rep h hι hw hv hE ihAny ih (ihS n (Nat.le_refl _) (by omega) ihLow) ihLow ihSLow (by omega) hs hr ce e1)
    · rcases eval_set_rep h hι hw hv hE ihAny ih ihS ihLow ihSLow (by omega) hs hr cs (by omega) hN sb e1 with
        r | ⟨⟨L, rfl⟩, hL, r, hi⟩
      · exact .inl (rep_canon h r)
      · exact .inr ⟨⟨L, by unfold Val.canon; rfl⟩, by unfold Val.canon; exact hL, by unfold Val.canon; exact r,
          by unfold Val.canon; exact hi⟩

include hE in
theorem ev_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N) (ce : Core θ O R e)
    (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : Rep M ι v (M.den ρ' e m) :=
  (ev_both h hι hw hv hE n).1 N O R σ m hs ρ ρ' e v hr hN ce ev

include hE in
/-- `UNCHANGED v` where ref answers, for `v` the subscript of `[A]_v` or
`<<A>>_v`: of the fragment, or one of `Nat`, `Int` and `STRING`. -/
theorem unchanged_sub {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m)
    {ρ : Env} {ρ' : Scope U} {v : Expr} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : n ≤ N)
    (cv : Core θ O R v ∨ ∃ x ∈ ["Nat", "Int", "STRING"], v = .name x) {b : Bool}
    (eb : (tie Oracle.exec w n).unchanged σ ρ v = .ok b) :
    M.eq (M.prime (M.den ρ' v) m) (M.den ρ' v m) = if b then M.TRUE else M.FALSE := by
  rcases cv with cv | ⟨x, hx, rfl⟩
  · rw [(unchanged_rep h hι hw hs hr cv (fun _ _ hs' _ e' => ev_sound h hι hw hv hE hs' hr hN cv e') eb).2.2, ofVal_bool]
  · rw [(unchanged_builtin h hι hw hv hs hr hx eb).2.2, ofVal_bool]

include hE in
/-- A set expression's value stands for the set, as `\in` asks of it at
depths to the one it is evaluated at. -/
theorem ev_set_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hN : n ≤ N) (cs : SetE θ O R e) (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) : SetRep M ι w n v (M.den ρ' e m) :=
  (ev_both h hι hw hv hE n).2 N n O R σ m hs ρ ρ' e v hr (Nat.le_refl _) hN
    (fun j _ N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    cs ev

include hE in
/-- A function of the fragment's value stands for the function, written out or kept unevaluated. -/
theorem ev_fcn_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hN : n ≤ N) (cf : FcnE θ O R e) (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    FcnValRep M ι w n v (M.den ρ' e m) :=
  fcnE_rep h hι hw hv n (fun σ m hs ρ ρ' e v hr ce ev => ev_sound h hι hw hv hE hs hr hN ce ev)
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    (fun j hj K hK hKN sb {_ _} σ m hs ρ ρ' e v hr cs ev =>
      (ev_both h hι hw hv hE j).2 N K _ _ σ m hs ρ ρ' e v hr hK hKN sb cs ev)
    hN (Nat.le_refl _) hN
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    hs hr cf ev

include hE in
/-- A tuple, a record or a function of set expressions' value stands for the function, written out, a
member kept unevaluated where its set is, or kept unevaluated where its set is not enumerated. -/
theorem ev_part_sound {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U}
    (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} {e : Expr} {v : Val} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    (hN : n ≤ N) (cp : PartL θ O R e) (ev : (tie Oracle.exec w n).ev σ ρ e = .ok v) :
    PartValRep M ι w n v (M.den ρ' e m) :=
  partL_rep h hι hw hv n
    (fun j hj K hK hKN sb {_ _} σ m hs ρ ρ' e v hr cs ev =>
      (ev_both h hι hw hv hE j).2 N K _ _ σ m hs ρ ρ' e v hr hK hKN sb cs ev)
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    (Nat.le_refl _) hN
    (fun j hj N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => (ev_both h hι hw hv hE j).1 N' _ _ σ m hs ρ ρ' e v hr hj' ce ev)
    hs hr cp ev

omit h hι hw hv in
theorem mem_of_lookup {α} {l : List (_root_.String × α)} {x : _root_.String} {a : α} (e : l.lookup x = some a) :
    (x, a) ∈ l := by
  induction l with
  | nil => cases e
  | cons p l ih =>
    obtain ⟨y, b⟩ := p
    by_cases hx : x = y
    · subst hx; simp [List.lookup] at e; subst e; exact .head _
    · have : (x == y) = false := by simp [hx]
      simp only [List.lookup, this] at e
      exact .tail _ (ih e)

/-- The moment of a step from `s` to `t`: each variable's value in each. -/
noncomputable def moment (M : Model U) (ι : _root_.String → U) (s t : State) : Moment U where
  cur x := ((s.lookup x).map (M.ofVal ι)).getD M.default
  nxt x := ((t.lookup x).map (M.ofVal ι)).getD M.default

omit hw in
/-- Where ref (`sem Oracle.exec`) gives a value of an expression of the
fragment at a step from `s` to `t`, or in `s` alone, states of the module's variables,
every model of TLAPS's axioms gives the expression, its definitions the
module's, that value at the step: an action ref finds TRUE holds in
every model, one it finds FALSE in none. -/
theorem sem_sound (hE : EnabledOk M ι θ w.defs w) {OD RD : List _root_.String} {n : _root_.Nat} (hD : DefsRep M ι θ w.defs (n + θ.shift w) Δ' OD RD) (hC : θ.cdotU = true → ModClean M ι θ w.defs OD RD) {s : State}
    {t : Option State} (hs : ∀ p ∈ s, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    (ht : ∀ t' ∈ t, ∀ p ∈ t', p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    {e : Expr} (ce : Core θ OD RD e) {v : Val}
    (ev : Ref.sem Oracle.exec w n (.mk s t false) [] e = .ok v) :
    Rep M ι v (M.den Δ' e (M.moment ι s (t.getD s))) := by
  have rep : ∀ (r : State), (∀ p ∈ r, p.1 ∈ w.vars ∧ Ground p.2 ∧ M.Wf ι p.2) → ∀ x v, r.lookup x = some v →
      Rep M ι v (((r.lookup x).map (M.ofVal ι)).getD M.default) := fun r hr x v e => by
    have := hr _ (mem_of_lookup e)
    rw [e]; exact ⟨this.2.1, this.2.2, rfl⟩
  exact ev_sound h hι (Δ := w.defs) rfl hv hE (n := n) (N := n) (σ := .mk s t false) (m := M.moment ι s (t.getD s))
    ⟨fun e => (by cases e), fun x v e => rep s hs x v (by simpa using e),
      fun _ t' et x v e => by subst et; exact rep t' (ht t' rfl) x v e⟩
    (.nil hD hC) (Nat.le_refl _) ce ev
end

end Manyanlib.Ref.Spec.Model
