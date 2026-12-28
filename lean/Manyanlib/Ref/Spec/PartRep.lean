import Manyanlib.Ref.Spec.Fragment

/-!
# A function ref has written out, standing for a function, whose values may be kept unevaluated

`Rep` wants nothing kept unevaluated in a value. `<<SUBSET Nat>>` and `[a |-> SUBSET Nat]` are
functions ref writes out (a tuple, a record), whose values are sets it keeps unevaluated: `Rep`
does not say what they stand for. `PartRep M ι w K v F` does: `v` is a function written out, its keys
with nothing kept unevaluated, and the value at each key stands for what `F` gives there
(`SetRep`: a value written out, or a set kept unevaluated). A function with nothing kept
unevaluated is one `Rep` has too (`partRep_iff_rep`), so that relation is `Rep` there; and
`=` of two of them answers only whether `F` and `G` are one (`PartRep.eq`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref Manyanlib.Ref.Ctx

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {w : World} {K : _root_.Nat}

/-- `v` is a function ref has written out, standing for `F` at depths to `K`: its keys have nothing
kept unevaluated, `F` is a function of the same domain, and at each key `F`'s value is what `v`'s
value stands for, as a set kept unevaluated or not. -/
def PartRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (F : U) : Prop :=
  ∃ g, v = .fcn g ∧ M.Wf ι v ∧ (∀ p ∈ g, Ground p.1) ∧ M.holds (M.isAFcn F) ∧
    M.DOMAIN F = M.enum (g.map fun p => M.ofVal ι p.1) ∧
    ∀ p ∈ g, SetRep M ι w K p.2 (M.fapply F (M.ofVal ι p.1))

omit w K in
theorem setRep_wf {v : Val} {S : U} {w : World} {K : _root_.Nat} (r : SetRep M ι w K v S) : M.Wf ι v := by
  rcases r with r | ⟨⟨L, rfl⟩, -⟩
  · exact r.2.1
  · rw [Wf] <;> first | trivial | nofun

variable (h : M.Axioms)
include h

/-- A value in canonical form stands for the set the value does. -/
theorem SetRep.canon {v : Val} {Y : U} (r : SetRep M ι w K v Y) : SetRep M ι w K v.canon Y := by
  rcases r with r | ⟨⟨L, rfl⟩, hL, r, hi⟩
  · exact .inl (rep_canon h r)
  · exact .inr ⟨⟨L, by unfold Val.canon; rfl⟩, by unfold Val.canon; exact hL, by unfold Val.canon; exact r,
      by unfold Val.canon; exact hi⟩

/-- A function `Rep` has is one `PartRep` has. -/
theorem PartRep.of_rep {g : List (Val × Val)} {F : U} (r : Rep M ι (.fcn g) F) : PartRep M ι w K (.fcn g) F := by
  obtain ⟨gr, wf, rfl⟩ := r
  cases gr with
  | @fcn _ gk gv gf =>
    refine ⟨g, rfl, wf, gk, ?_, ?_, fun p hp => ?_⟩
    · rw [ofVal_fcn]; exact h.fcnIsAFcn _ _
    · rw [ofVal_fcn, DOMAIN_Fcn h]
    · refine .inl ⟨gv p hp, ((wf_fcn.1 wf).1 p hp).2, ?_⟩
      rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp))]
      exact lookup_ofVal (wf_fcn.1 wf).2 hp

/-- A function with nothing kept unevaluated that `PartRep` has, `Rep` has. -/
theorem PartRep.rep {v : Val} {F : U} (r : PartRep M ι w K v F) (gv : Ground v) : Rep M ι v F := by
  obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := r
  cases gv with
  | @fcn _ gk' gv' gf' =>
    refine ⟨.fcn gk' gv' gf', wf, ?_⟩
    rw [ofVal_fcn]
    apply h.fcnEqual _ _ hF (h.fcnIsAFcn _ _)
    · rw [DOMAIN_Fcn h, hd]; exact holds_eq.2 rfl
    · rw [holds_bAll, DOMAIN_Fcn h]
      intro z hz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
      have rv : Rep M ι p.2 (M.fapply F (M.ofVal ι p.1)) := by
        rcases hv p hp with r | ⟨⟨L, hL⟩, -⟩
        · exact r
        · have := gv' p hp; rw [hL] at this; cases this
      apply holds_eq.2
      rw [Fcn_apply h hz, lookup_ofVal (wf_fcn.1 wf).2 hp]
      exact rv.2.2

/-- Where a function has nothing kept unevaluated, `PartRep` is `Rep`. -/
theorem partRep_iff_rep {g : List (Val × Val)} {F : U} (gv : Ground (.fcn g)) :
    PartRep M ι w K (.fcn g) F ↔ Rep M ι (.fcn g) F :=
  ⟨fun r => r.rep h gv, PartRep.of_rep h⟩

/-- A function in canonical form stands for the function the function does. -/
theorem PartRep.canon {v : Val} {F : U} (r : PartRep M ι w K v F) : PartRep M ι w K v.canon F := by
  obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := r
  have ih1 : ∀ p ∈ g, M.Wf ι p.1.canon ∧ M.ofVal ι p.1.canon = M.ofVal ι p.1 := fun p hp =>
    canon_sound h (gk p hp) ((wf_fcn.1 wf).1 p hp).1
  have nd := (wf_fcn.1 wf).2
  rw [canon_fcn]
  generalize hg' : sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon)) = g'
  have mem : ∀ q ∈ g', ∃ p ∈ g, q = (p.1.canon, p.2.canon) := fun q hq => by
    rw [← hg'] at hq
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.1 (mem_sortBy _ hq); exact ⟨p, hp, rfl⟩
  have gk' : ∀ p ∈ g, Ground p.1.canon := fun p hp => by
    have := ground_canon p.1 (ground_of_Ground (gk p hp))
    exact ground_of_canon _ (canon_canon _) this
  refine ⟨g', rfl, ?_, fun q hq => ?_, hF, ?_, fun q hq => ?_⟩
  · have comp : ∀ p ∈ g, (p.1.canon, p.2.canon) ∈ g' := fun p hp => by
      obtain ⟨q, hq, e⟩ := sortBy_complete (·.1.code)
        (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩ :
          (p.1.canon, p.2.canon) ∈ g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
      rw [hg'] at hq
      obtain ⟨p', hp', rfl⟩ := mem q hq
      have e1 := code_inj (ground_canon _ (ground_of_Ground (gk p' hp')))
        (ground_canon _ (ground_of_Ground (gk p hp))) e
      have : p' = p := inj_of_nodup_map nd hp' hp (by
        rw [← (ih1 p' hp').2, ← (ih1 p hp).2, e1])
      subst this; exact hq
    have nd' : (g'.map fun q => M.ofVal ι q.1).Nodup := by
      have ps := pairwise_sortBy (·.1.code) (g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
      rw [hg'] at ps
      refine List.pairwise_map.2 (ps.imp_of_mem fun {q1 q2} hq1 hq2 bef e => ?_)
      obtain ⟨p1, hp1, rfl⟩ := mem q1 hq1
      obtain ⟨p2, hp2, rfl⟩ := mem q2 hq2
      have : p1 = p2 := inj_of_nodup_map nd hp1 hp2 (by
        dsimp only at e ⊢; rw [← (ih1 p1 hp1).2, ← (ih1 p2 hp2).2, e])
      subst this
      exact List.lt_irrefl _ (lt_of_before (ground_canon _ (ground_of_Ground (gk p1 hp1))) bef)
    refine wf_fcn.2 ⟨fun q hq => ?_, nd'⟩
    obtain ⟨p, hp, rfl⟩ := mem q hq
    exact ⟨(ih1 p hp).1, (setRep_wf ((hv p hp).canon h))⟩
  · obtain ⟨p, hp, rfl⟩ := mem q hq; exact gk' p hp
  · rw [hd, enum_eq_iff h]
    intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq, e⟩ := sortBy_complete (·.1.code) (List.mem_map.2 ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩ :
        (p.1.canon, p.2.canon) ∈ g.attach.map fun ⟨p, _⟩ => (p.1.canon, p.2.canon))
      rw [hg'] at hq
      obtain ⟨p', hp', rfl⟩ := mem q hq
      have e1 := code_inj (ground_canon _ (ground_of_Ground (gk p' hp')))
        (ground_canon _ (ground_of_Ground (gk p hp))) e
      exact ⟨_, hq, by dsimp only; rw [e1, (ih1 p hp).2]⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem q hq
      exact ⟨p, hp, (ih1 p hp).2.symm⟩
  · obtain ⟨p, hp, rfl⟩ := mem q hq
    dsimp only
    rw [(ih1 p hp).2]
    exact (hv p hp).canon h

omit h in
/-- A function ref has written out is not enumerated by `force`. -/
theorem PartRep.force {v : Val} {F : U} (r : PartRep M ι w K v F) (c : Ctx) : c.force v = pure v := by
  obtain ⟨g, rfl, -⟩ := r; rfl

/-- `<<v1, ..., vn>>` of values standing for sets (each written out or kept unevaluated) stands for the
tuple of those sets. -/
theorem PartRep.tuple {vs : List Val} {Us : List U} (hl : vs.length = Us.length)
    (hv : ∀ i (hi : i < vs.length), SetRep M ι w K vs[i] (Us[i]'(hl ▸ hi))) :
    PartRep M ι w K (Ref.tuple vs) (M.tuple Us) := by
  unfold Ref.tuple
  have keys : ∀ p ∈ ((List.range vs.length).map fun i => Val.int (i + 1 : _root_.Nat)).zip vs,
      ∃ i, ∃ hi : i < vs.length, p = (Val.int (i + 1 : _root_.Nat), vs[i]) := fun p hp => mem_zip_range.1 hp
  refine ⟨_, rfl, wf_fcn.2 ⟨fun p hp => ?_, ?_⟩, fun p hp => ?_, ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := keys p hp; exact ⟨by rw [Wf] <;> simp, setRep_wf (hv i hi)⟩
  · rw [map_fst_zip' _ (by simp), List.map_map]
    refine List.Pairwise.map _ (fun i j hne e => hne ?_) List.nodup_range
    have := ofInt_inj h (by simpa using e); omega
  · obtain ⟨i, hi, rfl⟩ := keys p hp; exact .int _
  · rw [tuple_eq h]; unfold seqOf; exact h.fcnIsAFcn _ _
  · rw [tuple_eq h, seqOf, DOMAIN_Fcn h, map_fst_zip' _ (by simp), List.map_map, ← enum_seqDom h, ← hl]
    congr 2; funext i; simp
  · obtain ⟨i, hi, rfl⟩ := keys p hp
    have hi' : i < Us.length := hl ▸ hi
    simp only [ofVal_int]
    rw [tuple_eq h, show (((i + 1 : _root_.Nat) : _root_.Int)) = (i : _root_.Int) + 1 by omega,
      seqOf_apply h hi']
    exact hv i hi

/-- `=` of two functions ref has written out, kept unevaluated or not, answers whether they are
one: of the keys, and of the values at each, which `eq_setRep` has. -/
theorem PartRep.eq (hι : M.Fresh ι) {k : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : PartRep M ι w K a F) (rb : PartRep M ι w K b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  obtain ⟨x, rfl, wa, gx, hF, hdF, hvF⟩ := ra
  obtain ⟨y, rfl, wb, gy, hG, hdG, hvG⟩ := rb
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
  change (tie Oracle.exec w j).equal (.fcn x) (.fcn y) = .ok r at e
  unfold Ctx.equal at e
  dsimp only at e
  have gkx := keys_ground gx
  have gky := keys_ground gy
  have dX : M.ofVal ι (.set (x.map Prod.fst)) = M.DOMAIN F := by
    rw [hdF, ofVal_set, List.map_map]; rfl
  have dY : M.ofVal ι (.set (y.map Prod.fst)) = M.DOMAIN G := by
    rw [hdG, ofVal_set, List.map_map]; rfl
  cases hk : (tie Oracle.exec w j).eq (.set (x.map Prod.fst)) (.set (y.map Prod.fst)) with
  | error => rw [hk] at e; cases e
  | ok kb =>
    rw [hk] at e
    have kq := eq_sound h hι w j gkx gky (wf_keys wa) (wf_keys wb) hk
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
            obtain ⟨q, hq, ek, rfl⟩ := lookupIn_rep h hι (n := j') rfl (gx p hp) ((wf_fcn.1 wa).1 p hp).1 y
              (fun q hq => ⟨gy q hq, ((wf_fcn.1 wb).1 q hq).1⟩) ea
            have rq := eq_setRep h hι (k := j' + 1) (hvF p hp) (hvG q hq) ep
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

/-! ## A set of such functions, and `\in` of one -/

/-- Values, each standing for a function ref has written out, of the members of a set of functions `X`:
each value for one of them, and each of them stood for by one (`SetsRep` for `PartRep`). -/
def PartsRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (vs : List Val) (X : U) : Prop :=
  (∀ v ∈ vs, ∃ Y, M.holds (M.mem Y X) ∧ PartRep M ι w K v Y) ∧
    ∀ Y, M.holds (M.mem Y X) → ∃ v ∈ vs, PartRep M ι w K v Y

/-- `{vs}` of values standing for the members of a set of functions: the values it keeps stand for them,
`distinct` dropping a value only for one `=` finds equal, which `PartRep.eq` has equal in every model. -/
theorem mkSet_partsRep (hι : M.Fresh ι) {k : _root_.Nat} {vs : List Val} {X : U} {r : Val}
    (hv : ∀ v ∈ vs, ∃ Y, M.holds (M.mem Y X) ∧ PartRep M ι w K v Y)
    (hX : ∀ Y, M.holds (M.mem Y X) → ∃ v ∈ vs, PartRep M ι w K v Y)
    (e : (tie Oracle.exec w k).mkSet vs = .ok r) : ∃ out, r = .set out ∧ PartsRep M ι w K out X := by
  unfold Ctx.mkSet at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ed : (tie Oracle.exec w k).distinct vs with _ | out
  · rw [ed] at e; cases e
  rw [ed] at e; cases e
  rw [distinct_eq] at ed
  obtain ⟨h1, -, h3⟩ := distinct_cover _ vs [] out ed
  have h1 : ∀ u ∈ out, u ∈ vs := fun u hu => (h1 u hu).resolve_left (by simp)
  refine ⟨out, rfl, fun u hu => hv u (h1 u hu), fun Y hY => ?_⟩
  obtain ⟨v, hv', rv⟩ := hX Y hY
  rcases h3 v hv' with hv'' | ⟨u, hu, eu⟩
  · exact ⟨v, hv'', rv⟩
  · obtain ⟨Y', -, ru⟩ := hv u (h1 u hu)
    have hq := holds_eq.1 ((holds_of_rep (PartRep.eq h hι rv ru eu)).2 rfl)
    exact ⟨u, hu, hq ▸ ru⟩

omit h in
/-- A set of functions in canonical form: `canon` keeps one of the values of each code, and each value
kept unevaluated. -/
theorem PartsRep.canon (h : M.Axioms) {K : _root_.Nat} {out : List Val} {X : U} (rs : PartsRep M ι w K out X) :
    ∃ out', (Val.set out).canon = .set out' ∧ PartsRep M ι w K out' X := by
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

/-- `\in` of a function ref has written out in a set of them, where ref answers, is as every model has
it: the function is a member just when `=` finds it equal to one of the set's. -/
theorem PartsRep.mem (hι : M.Fresh ι) {n : _root_.Nat} {va : Val} {A X : U} {out : List Val} {b : Bool}
    (ra : PartRep M ι w K va A) (rs : PartsRep M ι w K out X) (e : (tie Oracle.exec w n).mem va (.set out) = .ok b) :
    Rep M ι (.bool b) (M.mem A X) := by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases b
    · refine rep_of_holds (isBool_mem h) ⟨fun hm => ?_, fun hf => by cases hf⟩
      obtain ⟨u, hu, ru⟩ := rs.2 A hm
      have ev := anyOf_false e _ (List.mem_map_of_mem (f := (tie Oracle.exec w k).eq va) hu)
      exact (holds_of_rep (PartRep.eq h hι ra ru ev)).1 (holds_eq.2 rfl)
    · refine rep_of_holds (isBool_mem h) ⟨fun _ => rfl, fun _ => ?_⟩
      obtain ⟨m, hm, em⟩ := anyOf_true e
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
      obtain ⟨Y, hY, ru⟩ := rs.1 u hu
      have hq := holds_eq.1 ((holds_of_rep (PartRep.eq h hι ra ru em)).2 rfl)
      exact hq ▸ hY

end Manyanlib.Ref.Spec.Model
