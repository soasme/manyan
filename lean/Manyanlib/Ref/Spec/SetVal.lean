import Manyanlib.Ref.Spec.Correct

/-!
# Set operators where a value is needed, in every model

`Correct.lean` covers a set operator (`\cup`, `\cap`, `\`, `SUBSET`, `[S -> T]`,
`\X`, a record set, `{x \in S : P}`, a definition of one) only where a set is
asked for, as `SetE` has it: a value ref keeps unevaluated stands for its set
as `\in` answers of it (`SetRep`). Two limits of that:

* `UNION` of a `SetE`, not only of `{e : x \in S}` and `{S1, ..., Sn}`:
  `union_setE_rep`. Ref takes the members of a set to unite from an
  enumerated set only, so what it answers is of a value with nothing kept
  unevaluated.
* A set operator used where a value is needed, in `<<Nbrs(n)>>`
  (`tuple_setVal_rep`), a record's field (`record_setVal_rep`) or a function's
  value (`binder_fcn_setVal_rep`). Ref keeps such a value unevaluated when its set
  is, and a tuple, record or function holding one is then no value `Rep`
  stands for. Where ref's value has nothing kept unevaluated in it (`Ground`),
  every model gives it: each conclusion is `Ground r → Rep ..`, so it says
  nothing of a value that does keep a set unevaluated. A set operator passed
  as an operator is not covered: it needs `EnvRep` to bind an operator to a
  set expression, in `Correct.lean`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {w : World} {K : _root_.Nat}

/-! ## `UNION` of a set expression -/

/-- `UNION` of a value standing for a set of sets, as a definition, `SUBSET S`
or `a \cup b` gives one: ref answers only where it is enumerated, and then
every model agrees. -/
theorem union_setE_rep (h : M.Axioms) (hι : M.Fresh ι) {k : _root_.Nat} {va r : Val} {A : U}
    (ra : SetRep M ι w K va A) (e : (tie Oracle.exec w k).strict1 "UNION" va = .ok r) :
    SetRep M ι w (K + 1) r (M.UNION A) := by
  rcases ra with ⟨ga, wa, rfl⟩ | ⟨⟨L, rfl⟩, -⟩
  · exact .inl (union_rep h hι rfl ⟨ga, wa, rfl⟩ e)
  · simp [strict1_union, asSet, bind, Except.bind, unknown, throw, throwThe, MonadExceptOf.throw] at e

/-! ## A value ref keeps no set unevaluated in -/

/-- A value standing for a set that has nothing kept unevaluated is as every
model has it. -/
theorem SetRep.rep_of_ground {v : Val} {S : U} (r : SetRep M ι w K v S) (g : Ground v) : Rep M ι v S :=
  r.resolve_right fun ⟨⟨_, e⟩, _⟩ => by subst e; cases g

/-- What a tuple of ground values holds is ground. -/
theorem ground_tuple {vs : List Val} (g : Ground (Manyanlib.Ref.tuple vs)) : ∀ v ∈ vs, Ground v := fun v hv => by
  unfold Manyanlib.Ref.tuple at g
  cases g with
  | fcn _ g2 _ =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    simpa using g2 _ (List.getElem_mem (n := i) (by simpa using hi))

/-- `<<a, b, ...>>` of values standing for sets or not: where ref's tuple has
none kept unevaluated, every model gives it. -/
theorem tuple_setVal_rep (h : M.Axioms) (hι : M.Fresh ι) {k : _root_.Nat} {vs : List Val} {As : List U}
    (hl : vs.length = As.length)
    (rs : ∀ i (h1 : i < vs.length) (h2 : i < As.length), SetRep M ι w K vs[i] As[i])
    {r : Val} (e : (tie Oracle.exec w k).strict "<<>>" vs = .ok r) : Ground r → Rep M ι r (M.op "<<>>" As) := by
  have er : r = Manyanlib.Ref.tuple vs := by
    unfold Ctx.strict at e; simp only [pure, Except.pure] at e; exact (Except.ok.inj e).symm
  subst er
  intro g
  have rep : ∀ i (h1 : i < vs.length), Rep M ι vs[i] As[i] := fun i h1 =>
    (rs i h1 (hl ▸ h1)).rep_of_ground (ground_tuple g _ (List.getElem_mem _))
  have hA : As = vs.map (M.ofVal ι) :=
    List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [(rep i (by simpa [hl] using h1)).2.2]
  rw [hA]
  exact strict_rep h hι (c := tie Oracle.exec w k) rfl (by decide) (fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨(rep i hi).1, (rep i hi).2.1⟩) e

/-! ## A function, a record -/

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

/-- A function ref makes is of the pairs it is given. -/
theorem mkFcn_fcn {c : Ctx} {g : List (Val × Val)} {r : Val} (e : c.mkFcn g = .ok r) : r = .fcn g := by
  rw [mkFcn_eq] at e
  obtain ⟨g', eg', e⟩ := bind_ok (show (do let g' ← g.foldlM (fcnStep c) []; pure (Val.fcn g')) = .ok r from e)
  cases e
  simpa using foldFcn_eq c g [] g' eg'

/-- `mkFcn_rep` of values standing for sets: where the function ref makes has
none kept unevaluated, every model gives it. -/
theorem mkFcn_setVal_rep (h : M.Axioms) (hι : M.Fresh ι) {n : _root_.Nat} {c : Ctx} (hc : c = tie Oracle.exec w n)
    {F : U → U} {g : List (Val × Val)} {r : Val} (hk : ∀ p ∈ g, Ground p.1 ∧ M.Wf ι p.1)
    (hv : (g.map fun p => M.ofVal ι p.1).Nodup → ∀ p ∈ g, SetRep M ι w K p.2 (F (M.ofVal ι p.1)))
    (e : c.mkFcn g = .ok r) : Ground r → Rep M ι r (M.Fcn (M.enum (g.map fun p => M.ofVal ι p.1)) F) := fun gr => by
  obtain rfl := mkFcn_fcn e
  cases gr with
  | fcn _ g2 _ => exact mkFcn_rep h hι hc hk (fun nd p hp => (hv nd p hp).rep_of_ground (g2 p hp)) e

variable {θ : Kinds} {Δ : Env}

/-- `[x \in S |-> e]` of a set expression `e`, over an enumerated `S`: the
function's values stand for sets, and where the function ref makes has none
kept unevaluated, every model gives it (`binder_rep` for a `Core` body). -/
theorem binder_fcn_setVal_rep (h : M.Axioms) (hι : M.Fresh ι) {n N : _root_.Nat}
    (ihS : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {x : _root_.String} {s body : Expr} {S₀ v : Val} (hx : x ∉ reserved) (hxR : x ∉ R)
    (cb : SetE θ O R body) (rS : Rep M ι S₀ (M.den ρ' s m))
    (ev : (tie Oracle.exec w n).binder σ ρ .fcn x S₀ body = .ok v) :
    Ground v → Rep M ι v (M.den ρ' (.bind .fcn x s body) m) := by
  generalize hc : tie Oracle.exec w n = c at ihS ev
  obtain ⟨gS, wS, eS⟩ := rS
  simp only [den]
  cases gS with
  | @set l gl =>
    have hl : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wS u hu⟩
    unfold Ctx.binder at ev
    simp only at ev
    rw [eS, ofVal_set]
    obtain ⟨g, eg, e⟩ := bind_ok ev
    obtain ⟨hk, hv⟩ := mapM_pair eg
    have hkl : ∀ p ∈ g, p.1 ∈ l := fun p hp => hk ▸ List.mem_map_of_mem hp
    have := mkFcn_setVal_rep h hι hc.symm (K := K) (F := fun u => M.den ((x, .exp fun _ => u) :: ρ') body m)
      (fun p hp => hl _ (hkl p hp))
      (fun _ p hp => ihS σ m hs _ _ body p.2
        (.val hx hxR ⟨(hl _ (hkl p hp)).1, (hl _ (hkl p hp)).2, rfl⟩ hr) cb (soft_ok (hv p hp))) e
    rwa [show g.map (fun p => M.ofVal ι p.1) = l.map (M.ofVal ι) by rw [← hk, List.map_map]; rfl] at this
  | _ =>
    simp [Ctx.binder, Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at ev

omit θ Δ in
/-- A value `f` gives of a member of `l` is among the values it gives of all. -/
theorem mapM_mem {α β} {f : α → Ref.M β} {l : List α} {vs : List β} (e : l.mapM f = .ok vs) {a : α} (ha : a ∈ l)
    {v : β} (ev : f a = .ok v) : v ∈ vs := by
  obtain ⟨_, hf⟩ := mapM_getElem e
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have := hf i hi
  rw [ev] at this; cases this; exact List.getElem_mem _

omit θ Δ in
/-- What a function of ground values holds is ground. -/
theorem ground_zip {ks vs : List Val} (hl : ks.length = vs.length) (g : Ground (.fcn (ks.zip vs))) :
    ∀ u ∈ vs, Ground u := fun u hu => by
  cases g with
  | fcn _ g2 _ =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    have := g2 _ (List.getElem_mem (n := i) (by simp [hl, hi]))
    simpa only [List.getElem_zip] using this

/-- `[h1 |-> e1, ...]` of set expressions: where the record ref makes has none
kept unevaluated, every model gives it (the `Core.record` case, of values that
stand for sets). -/
theorem record_setVal_rep (h : M.Axioms) (hι : M.Fresh ι) {n N : _root_.Nat}
    (ihS : ∀ {O R} σ m, StRep M ι σ m → ∀ ρ ρ' e v, EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e →
      (tie Oracle.exec w n).ev σ ρ e = .ok v → SetRep M ι w K v (M.den ρ' e m))
    {O R} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {fs : List (_root_.String × Expr)} (cf : ∀ fe ∈ fs, SetE θ O R fe.2) {v : Val}
    (ev : (tie Oracle.exec w n).eval σ ρ (.record fs) = .ok v) :
    Ground v → Rep M ι v (M.den ρ' (.record fs) m) := fun gv0 => by
  generalize hc : tie Oracle.exec w n = c at ihS ev
  simp only [Ctx.eval] at ev
  obtain ⟨g, eg, e⟩ := bind_ok ev
  obtain ⟨vs, evs, rfl⟩ := mapM_keyed (k := fun (fe : _root_.String × Expr) => Val.str fe.1)
    (f := fun fe => part (c.ev σ ρ fe.2)) eg
  have hlen : vs.length = fs.length := (mapM_getElem evs).1
  have gground := ground_zip (by simp [hlen]) (mkFcn_fcn e ▸ gv0)
  have ⟨gv, hm⟩ := mapM_rep (g := fun (fe : _root_.String × Expr) => M.den ρ' fe.2 m)
    (f := fun fe => part (c.ev σ ρ fe.2)) (fun fe hfe v' e' =>
      (ihS σ m hs ρ ρ' fe.2 v' hr (cf fe hfe) (soft_ok e')).rep_of_ground
        (gground v' (mapM_mem evs hfe e'))) evs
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

end Manyanlib.Ref.Spec.Model
