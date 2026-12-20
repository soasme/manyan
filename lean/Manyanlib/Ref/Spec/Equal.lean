import Manyanlib.Ref.Spec.Tuples
import Manyanlib.Ref.Spec.Rep
import Manyanlib.Ref.Choice

/-!
# `=` and `\in`, in every model

Where ref's `=` answers of two values with nothing kept unevaluated, or
`\in` an enumerated set, every model of TLAPS's axioms agrees
(`eq_sound`, `mem_sound`): TRUE as `Val.feq` (`Choice`, `feq_sound`),
FALSE as values of a kind told apart by their parts.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref Manyanlib.Ref.Ctx

variable {U : Type _} {M : Model U} {ι : _root_.String → U}

/-- `=` and `\in` an enumerated set, where they answer FALSE, hold in the model. -/
structure ApartSound (M : Model U) (ι : _root_.String → U) (c : Ctx) : Prop where
  eq : ∀ a b, Ground a → Ground b → M.Wf ι a → M.Wf ι b → c.eq a b = .ok false → M.ofVal ι a ≠ M.ofVal ι b
  mem : ∀ v l, Ground v → (∀ u ∈ l, Ground u) → M.Wf ι v → (∀ u ∈ l, M.Wf ι u) →
    c.mem v (.set l) = .ok false → ∀ u ∈ l, M.ofVal ι v ≠ M.ofVal ι u

theorem kinds_strDiffers {c : Ctx} (hO : ∀ why r, c.O.apart why ≠ .ok r) {a b r} (e : c.kinds a b = .ok r) :
    (Ctx.strDiffers a b || Ctx.modelApart a b) = true := by
  unfold Ctx.kinds at e; split at e
  · assumption
  · dsimp only at e
    by_cases hc : (a.isStr && b.isFcn || b.isStr && a.isFcn) = true
    · simp only [hc, ↓reduceIte] at e; exact absurd (soft_ok e) (hO _ _)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at e; exact absurd e (hO _ _)

variable (h : M.Axioms)
include h

omit h in
theorem wf_keys {g : List (Val × Val)} (w : M.Wf ι (.fcn g)) : M.Wf ι (.set (g.map Prod.fst)) := by
  rw [wf_set]; intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  exact ((wf_fcn.1 w).1 p hp).1

theorem ofVal_keys (g : List (Val × Val)) :
    M.ofVal ι (.set (g.map Prod.fst)) = M.DOMAIN (M.ofVal ι (.fcn g)) := by
  rw [ofVal_set, ofVal_fcn, DOMAIN_Fcn h, List.map_map]; rfl

omit h in
/-- Two lists of distinct elements, each in the other, are as long. -/
theorem length_eq_of_nodup {l l' : List U} (n : l.Nodup) (n' : l'.Nodup) (e : ∀ z, z ∈ l ↔ z ∈ l') :
    l.length = l'.length :=
  Nat.le_antisymm (n.length_le_of_subset fun z hz => (e z).1 hz) (n'.length_le_of_subset fun z hz => (e z).2 hz)

/-- A string and a function `strDiffers` tells apart differ: as many keys as characters, each in `1..n`. -/
theorem str_fcn_ne {s : _root_.String} {g : List (Val × Val)} (w : M.Wf ι (.fcn g))
    (hd : Ctx.strDiffers (.str s) (.fcn g) = true) : M.ofVal ι (.str s) ≠ M.ofVal ι (.fcn g) := by
  intro e
  have hdom := congrArg M.DOMAIN e
  rw [← ofVal_keys h, ofVal_set] at hdom
  simp only [ofVal, str, tuple_eq h, seqOf, DOMAIN_Fcn h, List.length_map] at hdom
  -- the keys are the numbers 1..n, n the string's length
  have hk : ∀ z, z ∈ (g.map Prod.fst).map (M.ofVal ι) ↔ ∃ i < s.toList.length, z = M.ofInt (i + 1) := fun z => by
    rw [← holds_mem_enum h, ← hdom, holds_mem_seqDom h]
  have hn := (wf_fcn.1 w).2
  unfold Ctx.strDiffers at hd
  simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, List.any_eq_true] at hd
  rcases hd with hd | ⟨⟨k, v⟩, hkv, hd⟩
  · apply hd
    have := length_eq_of_nodup (l := (g.map Prod.fst).map (M.ofVal ι))
      (l' := (List.range s.toList.length).map fun i : _root_.Nat => M.ofInt ((i : _root_.Int) + 1))
      (by rw [List.map_map]; exact hn)
      (List.Pairwise.map _ (fun i j hne e => hne (by have := ofInt_inj h e; omega)) List.nodup_range)
      (fun z => by rw [hk]; simp [List.mem_map, List.mem_range, eq_comm])
    simp only [List.length_map, List.length_range] at this
    rw [this, String.length_toList]
  · cases k with
    | int i =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
      obtain ⟨j, hj, e⟩ := (hk (M.ofVal ι (.int i))).1
        (List.mem_map_of_mem (List.mem_map_of_mem (f := Prod.fst) hkv))
      have e : M.ofInt i = M.ofInt ((j : _root_.Int) + 1) := by simpa only [ofVal] using e
      have := ofInt_inj h e
      rw [String.length_toList] at hj
      rw [← String.length_toList] at hd
      simp only [String.length_toList] at hd
      omega
    | _ => simp at hd

theorem strDiffers_ne {a b : Val} (wa : M.Wf ι a) (wb : M.Wf ι b) (hd : Ctx.strDiffers a b = true) :
    M.ofVal ι a ≠ M.ofVal ι b := by
  unfold Ctx.strDiffers at hd
  split at hd
  · exact str_fcn_ne h wb (by unfold Ctx.strDiffers; exact hd)
  · exact fun e => str_fcn_ne h wa (by unfold Ctx.strDiffers; exact hd) e.symm
  · cases hd

omit h in
/-- A model value and a value of another kind, enumerated, are apart where model values are fresh. -/
theorem modelApart_ne (hι : M.Fresh ι) {a b : Val} (wa : M.Wf ι a) (wb : M.Wf ι b) (hd : Ctx.modelApart a b = true) :
    M.ofVal ι a ≠ M.ofVal ι b := by
  have hm : ∀ m, M.ofVal ι (.model m) = ι m := fun m => by rw [ofVal]
  intro e
  rcases a with _|_|_|m|_|_|_ <;> rcases b with _|_|_|m'|_|_|_ <;> simp [Ctx.modelApart] at hd <;>
    first
      | exact nomatch hι m _ wb ((hm m).symm.trans e)
      | exact nomatch hι m' _ wa ((hm m').symm.trans e.symm)

section
variable {c : Ctx} (hc : EqSound c) (ha : ApartSound M ι c) (hO : ∀ why r, c.O.apart why ≠ .ok r)
include hc ha

omit h hc in
theorem member_false {v l} (gv : Ground v) (gl : ∀ u ∈ l, Ground u) (wv : M.Wf ι v) (wl : ∀ u ∈ l, M.Wf ι u)
    (e : c.member v (.set l) = .ok false) : ∀ u ∈ l, M.ofVal ι v ≠ M.ofVal ι u := by
  unfold Ctx.member at e
  intro u hu
  exact ha.eq v u gv (gl u hu) wv (wl u hu) (anyOf_false e _ (List.mem_map_of_mem hu))

omit h hc in
/-- Elements `=` tells apart are apart in the model. -/
theorem apart_nodup {l : List Val} (gl : ∀ a ∈ l, Ground a) (wl : ∀ a ∈ l, M.Wf ι a)
    (e : allOf ((pairs l).map fun (u, v) => (! ·) <$> c.eq u v) = .ok true) : (l.map (M.ofVal ι)).Nodup := by
  have hall := allOf_true e
  refine List.Pairwise.map _ (fun a b h => h) (pairwise_of_pairs fun p hp => ?_)
  have hm := hall _ (List.mem_map_of_mem (f := fun (u, v) => (! ·) <$> c.eq u v) hp)
  obtain ⟨g1, g2⟩ := mem_pairs hp
  obtain ⟨u, v⟩ := p
  cases e : c.eq u v with
  | error => simp [e, Functor.map, Except.map] at hm
  | ok r =>
    simp only [e, Functor.map, Except.map, Except.ok.injEq, Bool.not_eq_true'] at hm
    subst hm
    exact ha.eq u v (gl u g1) (gl v g2) (wl u g1) (wl v g2) e

include hO in
/-- What ref's `=` answers FALSE of is apart in the model. -/
theorem equal_false {a b} (ga : Ground a) (gb : Ground b) (wa : M.Wf ι a) (wb : M.Wf ι b)
    (hι : M.Fresh ι) (e : c.equal a b = .ok false) : M.ofVal ι a ≠ M.ofVal ι b := by
  cases ga <;> cases gb
  -- values of different kinds
  all_goals try (unfold Ctx.equal at e; simp [Val.isFcn, Val.isSet] at e
                 exact (Bool.or_eq_true_iff.1 (kinds_strDiffers hO e)).elim (strDiffers_ne h wa wb) (modelApart_ne hι wa wb); done)
  -- atoms
  all_goals try (unfold Ctx.equal at e; simp [pure, Except.pure] at e
                 simp only [ofVal]
                 first
                   | (intro e'; exact e (ofInt_inj h e'))
                   | (intro e'; exact e (str_inj h e'))
                   | (intro e'; exact e (hι.inj e'))
                   | (cases ‹Bool› <;> cases ‹Bool› <;> simp_all [true_ne_false, (true_ne_false (M := M)).symm])
                 done)
  · -- sets
    rename_i x hx y hy
    have wx := wf_set.1 wa
    have wy := wf_set.1 wb
    rw [Ctx.equal_set] at e
    obtain ⟨m, hm, em⟩ := allOf_false e
    intro eq
    rw [ofVal_set, ofVal_set] at eq
    have ext : ∀ z, z ∈ x.map (M.ofVal ι) ↔ z ∈ y.map (M.ofVal ι) := (enum_eq_iff h).1 eq
    rcases List.mem_cons.1 hm with rfl | hm
    · -- the sizes: elements apart, as many on each side as members
      split at em
      · cases em
      rename_i hlen
      simp only [bind, Except.bind] at em
      split at em; · cases em
      rename_i dx hdx
      cases dx
      · cases em
      simp only [ite_true] at em
      cases ey : allOf ((pairs y).map fun (u, v) => (! ·) <$> c.eq u v) with
      | error => rw [ey] at em; cases em
      | ok dy =>
        rw [ey] at em; cases dy
        · cases em
        have := length_eq_of_nodup (apart_nodup ha hx wx hdx) (apart_nodup ha hy wy ey) ext
        simp only [List.length_map] at this
        exact hlen (by simp [this])
    rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    · have hne := ha.mem u y (hx u hu) hy (wx u hu) wy em
      obtain ⟨b, hb, e'⟩ := List.mem_map.1 ((ext _).1 (List.mem_map_of_mem hu))
      exact hne b hb e'.symm
    · have hne := ha.mem u x (hy u hu) hx (wy u hu) wx em
      obtain ⟨b, hb, e'⟩ := List.mem_map.1 ((ext _).2 (List.mem_map_of_mem hu))
      exact hne b hb e'.symm
  · -- functions
    rename_i x hxk hxv hxf y hyk hyv hyf
    have wx := wf_fcn.1 wa
    have wy := wf_fcn.1 wb
    unfold Ctx.equal at e
    dsimp only at e
    cases hk : c.eq (.set (x.map Prod.fst)) (.set (y.map Prod.fst)) with
    | error => rw [hk] at e; cases e
    | ok kb =>
      rw [hk] at e
      cases kb
      · -- the domains differ
        have := ha.eq _ _ (keys_ground hxk) (keys_ground hyk) (wf_keys wa) (wf_keys wb) hk
        rw [ofVal_keys h, ofVal_keys h] at this
        exact fun eq => this (by rw [eq])
      · simp only [bind, Except.bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
        obtain ⟨m, hm, em⟩ := allOf_false e
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        cases hap : part (c.app (.fcn y) p.1) with
        | error => simp [hap] at em
        | ok v' =>
          simp only [hap] at em
          obtain ⟨q, hq, hkq, rfl⟩ := hc.app y p.1 v' (.fcn hyk hyv hyf) (hxk p hp) (soft_ok hap)
          have hne := ha.eq _ _ (hxv p hp) (hyv q hq) (wx.1 p hp).2 (wy.1 q hq).2 em
          have k := feq_sound h (wx.1 p hp).1 (wy.1 q hq).1 hkq
          intro eq; apply hne
          have e1 : M.fapply (M.ofVal ι (.fcn x)) (M.ofVal ι p.1) = M.ofVal ι p.2 := by
            rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp)),
              lookup_ofVal wx.2 hp]
          have e2 : M.fapply (M.ofVal ι (.fcn y)) (M.ofVal ι q.1) = M.ofVal ι q.2 := by
            rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hq)),
              lookup_ofVal wy.2 hq]
          rw [← e1, eq, k, e2]

end

omit h in
theorem exec_apart (why : _root_.String) (r : Bool) : Oracle.exec.apart why ≠ .ok r := by
  simp [Oracle.exec, undef, throw, throwThe, MonadExceptOf.throw]

theorem apartSound_tie (hι : M.Fresh ι) (w : World) : ∀ n, ApartSound M ι (tie Oracle.exec w n)
  | 0 => ⟨fun _ _ _ _ _ _ e => by simp [tie] at e, fun _ _ _ _ _ _ e => by simp [tie] at e⟩
  | n + 1 =>
    have hc := eqSound_tie Oracle.exec w apart_exec n
    have ha := apartSound_tie hι w n
    have hO : ∀ why r, (tie Oracle.exec w n).O.apart why ≠ .ok r := by
      cases n <;> exact exec_apart
    ⟨fun a b ga gb wa wb e => equal_false h hc ha hO ga gb wa wb hι e,
     fun v l gv gl wv wl e => member_false ha gv gl wv wl e⟩

/-- Where ref's `=` answers of values with nothing kept unevaluated, every model agrees. -/
theorem eq_sound (hι : M.Fresh ι) (w : World) (n : _root_.Nat) {a b : Val} {r : Bool}
    (ga : Ground a) (gb : Ground b) (wa : M.Wf ι a) (wb : M.Wf ι b)
    (e : (tie Oracle.exec w n).eq a b = .ok r) : (r = true ↔ M.ofVal ι a = M.ofVal ι b) := by
  cases r
  · simp only [Bool.false_eq_true, false_iff]
    exact (apartSound_tie h hι w n).eq a b ga gb wa wb e
  · simp only [true_iff]
    exact feq_sound h wa wb ((eqSound_tie Oracle.exec w apart_exec n).eq a b true ga gb e).symm

/-- Where ref's `\in` an enumerated set answers, every model agrees. -/
theorem mem_sound (hι : M.Fresh ι) (w : World) (n : _root_.Nat) {v : Val} {l : List Val} {r : Bool}
    (gv : Ground v) (gl : ∀ u ∈ l, Ground u) (wv : M.Wf ι v) (wl : ∀ u ∈ l, M.Wf ι u)
    (e : (tie Oracle.exec w n).mem v (.set l) = .ok r) :
    (r = true ↔ M.holds (M.mem (M.ofVal ι v) (M.ofVal ι (.set l)))) := by
  rw [ofVal_set, holds_mem_enum h, List.mem_map]
  cases r
  · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    exact fun u hu e' => (apartSound_tie h hι w n).mem v l gv gl wv wl e u hu e'.symm
  · simp only [true_iff]
    have := (eqSound_tie Oracle.exec w apart_exec n).mem v l true gv gl e
    obtain ⟨u, hu, hf⟩ := List.any_eq_true.1 this.symm
    exact ⟨u, hu, (feq_sound h wv (wl u hu) hf).symm⟩

theorem nodup_of_pairsApart (hι : M.Fresh ι) {w : World} {n : _root_.Nat} :
    ∀ {l : List Val}, (∀ a ∈ l, Ground a ∧ M.Wf ι a) → pairsApart (tie Oracle.exec w n) l = true →
      (l.map (M.ofVal ι)).Nodup
  | [], _, _ => .nil
  | a :: l, hl, hp => by
    simp only [pairsApart, Bool.and_eq_true, List.all_eq_true] at hp
    refine List.nodup_cons.2 ⟨fun hm => ?_, nodup_of_pairsApart hι (fun b hb => hl b (.tail _ hb)) hp.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
    have hab := hp.1 b hb
    split at hab
    · rename_i he
      have := (eq_sound h hι w n (hl a (.head _)).1 (hl b (.tail _ hb)).1
        (hl a (.head _)).2 (hl b (.tail _ hb)).2 he).2 e.symm
      cases this
    · cases hab

theorem wf_of_apart (hι : M.Fresh ι) : ∀ {v : Val}, Ground v → v.apart = true → M.Wf ι v
  | .set l, g, ha => by
    rw [Val.apart] at ha
    cases g with
    | set hg =>
      exact wf_set.2 fun a hm => wf_of_apart hι (hg a hm) (List.all_eq_true.1 ha ⟨a, hm⟩ (by simp))
  | .fcn g, gr, ha => by
    rw [Val.apart, Bool.and_eq_true] at ha
    cases gr with
    | fcn g1 g2 _ =>
      have hp : ∀ p ∈ g, M.Wf ι p.1 ∧ M.Wf ι p.2 := fun p hm => by
        have := List.all_eq_true.1 ha.1 ⟨p, hm⟩ (by simp)
        simp only [Bool.and_eq_true] at this
        exact ⟨wf_of_apart hι (g1 p hm) this.1, wf_of_apart hι (g2 p hm) this.2⟩
      refine wf_fcn.2 ⟨hp, ?_⟩
      have := nodup_of_pairsApart h hι (l := g.map Prod.fst)
        (fun a ha' => by
          obtain ⟨p, hp', rfl⟩ := List.mem_map.1 ha'
          exact ⟨g1 p hp', (hp p hp').1⟩) ha.2
      rw [List.map_map] at this
      exact this
  | .bool _, _, _ | .int _, _, _ | .str _, _, _ | .model _, _, _ | .lazy _, _, _ => by rw [Wf] <;> simp
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ l›; omega)
    | (have := List.sizeOf_lt_of_mem hm; rcases p with ⟨_, _⟩; simp at *; omega)

end Manyanlib.Ref.Spec.Model
