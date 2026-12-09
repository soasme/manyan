import Ref.Spec.Eval

/-!
# Sets ref keeps unevaluated, in every model

Ref keeps a set it does not enumerate unevaluated, as `Nat`, `SUBSET S`
or `[S -> T]`, and asks of it only `\in` (a quantifier over it, or `=`
with it, is `unknown`). Such a value stands for a set as `\in` answers
of it (`MemRep`): what ref answers of a value with nothing kept
unevaluated holds in every model of TLAPS's axioms.
-/
namespace Ref.Spec.Model
open Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U}

/-- `v` stands for the set `S` as `\in` asks of it, at every depth. -/
def MemRep (M : Model U) (ι : _root_.String → U) (w : World) (v : Val) (S : U) : Prop :=
  ∀ n a r, Ground a → M.Wf ι a → (tie Oracle.exec w n).mem a v = .ok r →
    (r = true ↔ M.holds (M.mem (M.ofVal ι a) S))

theorem force_ground (c : Ctx) {v : Val} (g : Ground v) : c.force v = pure v := by
  cases g <;> rfl

variable (h : M.Axioms) {w : World}
include h

theorem memRep_of_rep {v : Val} {S : U} (hι : ∀ x y, ι x = ι y → x = y) (r : Rep M ι v S) : MemRep M ι w v S :=
  fun _ _ _ ga wa e => (holds_of_rep (mem_rep h hι ⟨ga, wa, rfl⟩ r e)).symm

omit h in
theorem tie_mem_succ (k : _root_.Nat) : (tie Oracle.exec w (k + 1)).mem = (tie Oracle.exec w k).member := rfl

omit h in
theorem tie_mem_zero {a v : Val} {r : Bool} (e : (tie Oracle.exec w 0).mem a v = .ok r) : False := by
  simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e

omit h in
/-- What `apart` answers is never a value. -/
theorem apart_not_ok {n : _root_.Nat} {why : _root_.String} {r : Bool} :
    (tie Oracle.exec w n).O.apart why ≠ .ok r := by
  simp [tie_O, Oracle.exec, undef, throw, throwThe, MonadExceptOf.throw]

theorem memRep_nat : MemRep M ι w (.lazy .nat) M.Nat := fun n a r ga _ e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      rw [ofVal_int, ofInt_mem_Nat h]; simp
    | _ => exact absurd e apart_not_ok

theorem memRep_int : MemRep M ι w (.lazy .int) M.Int := fun n a r ga _ e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      simp only [ofVal_int, ofInt_mem_Int h]
    | _ => exact absurd e apart_not_ok

omit h in
/-- `\A x \in l : x \in S` of an enumerated set, as `\in` answers of `S`. -/
theorem all_memRep {v : Val} {S : U} (r : MemRep M ι w v S) {k : _root_.Nat} {l : List Val}
    (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : strictAll (l.map ((tie Oracle.exec w k).mem · v)) = .ok b) :
    (b = true ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S)) := by
  rw [strictAll_ok e]
  refine forall₂_congr fun u hu => ?_
  obtain ⟨t, et⟩ := strictAll_total e u hu
  rw [et, ← r k u t (gl u hu).1 (gl u hu).2 et]; simp

theorem memRep_subset {v : Val} {S : U} (r : MemRep M ι w v S) : MemRep M ι w (.lazy (.subset v)) (M.SUBSET S) :=
  fun n a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | @set l gl =>
      simp only [Val.isSet, ↓reduceIte, Ctx.subseteq, Ctx.all] at e
      rw [all_memRep r (fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩) e, ofVal_set, holds_mem_SUBSET h]
      simp only [holds_mem_enum h, List.mem_map]
      constructor
      · rintro hl x ⟨u, hu, rfl⟩; exact hl u hu
      · intro hx u hu; exact hx _ ⟨u, hu, rfl⟩
    | _ => simp only [Val.isSet, Bool.false_eq_true, ↓reduceIte] at e; exact absurd e apart_not_ok

omit h in
theorem notFcn_not_ok {n : _root_.Nat} {v : Val} (hv : v.isFcn = false) {r : Bool} :
    (tie Oracle.exec w n).notFcn v ≠ .ok r := fun e => by
  unfold Ctx.notFcn at e
  split at e
  · simp [Val.isFcn] at hv
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at e
    split at e
    · exact apart_not_ok (soft_ok e)
    · exact apart_not_ok e

theorem memRep_funSet (hι : ∀ x y, ι x = ι y → x = y) {a b : Val} {A B : U} (ra : Rep M ι a A)
    (rb : MemRep M ι w b B) : MemRep M ι w (.lazy (.funSet a b)) (M.FuncSet A B) := fun n f r gf wf e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases gf with
    | @fcn g g1 g2 g3 =>
      simp only [Val.isFcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ctx.domain, pure, Except.pure,
        bind, Except.bind] at e
      rcases et : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) a with _ | t
      · rw [et] at e; cases e
      rw [et] at e
      have hdom := eq_sound h hι w k (.set fun u hu => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact g1 p hp) ra.1 (wf_keys wf) ra.2.1 et
      rw [ofVal_keys h, ← ra.2.2] at hdom
      rw [holds_mem_FuncSet h]
      cases t
      · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at e; subst e
        simp only [Bool.false_eq_true, false_iff]
        intro hm; exact absurd hm.2.1 (by simpa using hdom)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      have hd : M.DOMAIN (M.ofVal ι (.fcn g)) = A := hdom.1 rfl
      obtain ⟨ga, wa, rfl⟩ := ra
      cases ga with
      | @set l gl =>
        simp only [Ctx.all] at e
        have wl := wf_set.1 wa
        rw [strictAll_ok e]
        have isF : M.holds (M.isAFcn (M.ofVal ι (.fcn g))) := by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _
        simp only [isF, hd, true_and, ofVal_set, holds_mem_enum h, List.mem_map]
        constructor
        · rintro hl x ⟨u, hu, rfl⟩
          obtain ⟨y, ey, em⟩ := bind_ok (hl u hu)
          have ry := app_rep h hι ⟨.fcn g1 g2 g3, wf, rfl⟩ ⟨gl u hu, wl u hu, rfl⟩ ey
          rw [ry.2.2]; exact (rb k y true ry.1 ry.2.1 em).1 rfl
        · intro hx u hu
          obtain ⟨t, et'⟩ := strictAll_total e u hu
          obtain ⟨y, ey, em⟩ := bind_ok et'
          have ry := app_rep h hι ⟨.fcn g1 g2 g3, wf, rfl⟩ ⟨gl u hu, wl u hu, rfl⟩ ey
          have := (rb k y t ry.1 ry.2.1 em).2 (by rw [← ry.2.2]; exact hx _ ⟨u, hu, rfl⟩)
          subst this; rw [ey]; exact em
      | _ => simp [Ctx.all, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | _ => simp only [Val.isFcn, Bool.not_false, ↓reduceIte] at e; exact absurd e (notFcn_not_ok rfl)

/-- Sequences.tla's `Seq(S)`: the functions on `1..n` into `S`. -/
theorem holds_mem_Seq {f S : U} : M.holds (M.mem f (M.Seq S)) ↔
    ∃ n : _root_.Nat, M.holds (M.mem f (M.FuncSet (M.intvl M.one (M.ofInt n)) S)) := by
  unfold Seq
  rw [holds_mem_UNION h]
  constructor
  · rintro ⟨B, hB, hf⟩
    obtain ⟨k, hk, rfl⟩ := (holds_mem_setOfAll h).1 hB
    obtain ⟨n, rfl⟩ := Nat_numeral h hk
    exact ⟨n, hf⟩
  · rintro ⟨n, hf⟩
    exact ⟨_, (holds_mem_setOfAll h).2 ⟨M.ofInt n, (ofInt_mem_Nat h).2 (by omega), rfl⟩, hf⟩

/-- A function `seq?` takes apart is in `Seq(S)` where its elements are in `S`. -/
theorem seq_mem_Seq {g : List (Val × Val)} {l : List Val} (wg : M.Wf ι (.fcn g)) (e : (Val.fcn g).seq? = some l)
    {S : U} : M.holds (M.mem (M.ofVal ι (.fcn g)) (M.Seq S)) ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S) := by
  have hd := seq_dom (ι := ι) h e
  rw [holds_mem_Seq h]
  constructor
  · rintro ⟨n, hf⟩ u hu
    obtain ⟨-, hd', hS⟩ := (holds_mem_FuncSet h).1 hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    rw [← seq_apply h wg e hi]
    apply hS
    rw [← hd', hd, holds_mem_seqDom h]; exact ⟨i, hi, rfl⟩
  · intro hl
    refine ⟨l.length, (holds_mem_FuncSet h).2 ⟨by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _, hd, fun x hx => ?_⟩⟩
    obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
    rw [seq_apply h wg e hi]; exact hl _ (List.getElem_mem hi)

/-- A function on numbers `seq?` does not take apart is in no `Seq(S)`:
its domain is no `1..n`. -/
theorem fcn_not_seq {g : List (Val × Val)} (wg : M.Wf ι (.fcn g)) (gk : ∀ p ∈ g, ∃ k, p.1 = .int k)
    (e : (Val.fcn g).seq? = none) {n : _root_.Nat} :
    M.DOMAIN (M.ofVal ι (.fcn g)) ≠ M.intvl M.one (M.ofInt n) := fun hd => by
  have hn := (wf_fcn.1 wg).2
  have nd : (g.map Prod.fst).Nodup := by
    rw [show (g.map fun p => M.ofVal ι p.1) = (g.map Prod.fst).map (M.ofVal ι) by simp] at hn
    exact List.Pairwise.of_map _ (fun a b hab e => hab (congrArg _ e)) hn
  rw [ofVal_fcn, DOMAIN_Fcn h, ← enum_seqDom h, enum_eq_iff h] at hd
  obtain ⟨l, hl⟩ := seq?_some nd (n := n) fun v => by
    simp only [keys, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨k, hk⟩ := gk p hp
      obtain ⟨i, hi, ei⟩ := List.mem_map.1 ((hd _).1 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp))
      rw [hk, ofVal_int] at ei
      have := ofInt_inj h ei
      exact ⟨i, List.mem_range.1 hi, by rw [hk]; congr 1⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨p, hp, ep⟩ := List.mem_map.1 ((hd _).2 (List.mem_map_of_mem (f := fun i : _root_.Nat =>
        M.ofInt ((i : _root_.Int) + 1)) (List.mem_range.2 hi)))
      obtain ⟨k, hk⟩ := gk p hp
      rw [hk, ofVal_int] at ep
      have := ofInt_inj h ep
      exact ⟨p, hp, by rw [hk]; congr 1⟩
  rw [e] at hl; cases hl

omit h in
/-- `\A x \in l : x \in S`, not strict, as `\in` answers of `S`. -/
theorem allOf_memRep {v : Val} {S : U} (r : MemRep M ι w v S) {k : _root_.Nat} {l : List Val}
    (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : allOf (l.map ((tie Oracle.exec w k).mem · v)) = .ok b) :
    (b = true ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S)) := by
  cases b
  · obtain ⟨m, hm, em⟩ := allOf_false e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    simp only [Bool.false_eq_true, false_iff]
    exact fun hl => by simpa using (r k u false (gl u hu).1 (gl u hu).2 em).2 (hl u hu)
  · simp only [true_iff]
    intro u hu
    exact (r k u true (gl u hu).1 (gl u hu).2 (allOf_true e _ (List.mem_map_of_mem hu))).1 rfl

theorem memRep_seq {v : Val} {S : U} (r : MemRep M ι w v S) : MemRep M ι w (.lazy (.seq v)) (M.Seq S) :=
  fun n a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    simp only [force_ground _ ga, pure, Except.pure, bind, Except.bind] at e
    cases ga with
    | @fcn g g1 g2 g3 =>
      rcases hs : (Val.fcn g).seq? with _ | l
      · rw [hs] at e
        unfold Ctx.notFcn at e
        dsimp only at e
        split at e
        · rename_i hall
          cases e
          simp only [Bool.false_eq_true, false_iff]
          rw [holds_mem_Seq h]
          rintro ⟨n, hf⟩
          refine fcn_not_seq h wa (fun p hp => ?_) hs ((holds_mem_FuncSet h).1 hf).2.1
          have := List.all_eq_true.1 hall p hp
          revert this; obtain ⟨k, v⟩ := p; cases k <;> simp
        · exact absurd e apart_not_ok
      · rw [hs] at e
        have gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
          have hp := seq_get hs hi
          exact ⟨g2 _ hp, ((wf_fcn.1 wa).1 _ hp).2⟩
        rw [allOf_memRep r gl e, seq_mem_Seq h wa hs]
    | _ => exact absurd e (notFcn_not_ok rfl)

/-- `S1 \X ... \X Sn`: the functions on `1..n` whose value at `i` is in `Si`. -/
theorem holds_mem_Product {f : U} {Ss : List U} : M.holds (M.mem f (M.Product (M.tuple Ss))) ↔
    M.holds (M.isAFcn f) ∧ M.DOMAIN f = M.intvl M.one (M.ofInt Ss.length) ∧
    ∀ i (hi : i < Ss.length), M.holds (M.mem (M.fapply f (M.ofInt (i + 1))) Ss[i]) := by
  unfold Product
  rw [tuple_eq h, Len_seqOf h, holds_mem_subsetOf h, holds_mem_FuncSet h, holds_bAll]
  have each : M.DOMAIN f = M.intvl M.one (M.ofInt Ss.length) →
      ((∀ i (hi : i < Ss.length), M.holds (M.mem (M.fapply f (M.ofInt (i + 1))) Ss[i])) ↔
      ∀ x, M.holds (M.mem x (M.intvl M.one (M.ofInt Ss.length))) →
        M.holds (M.mem (M.fapply f x) (M.fapply (M.seqOf Ss) x))) := fun _ => by
    constructor
    · intro hall x hx
      obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
      rw [seqOf_apply h hi]; exact hall i hi
    · intro hall i hi
      have := hall _ ((holds_mem_seqDom h).2 ⟨i, hi, rfl⟩)
      rwa [seqOf_apply h hi] at this
  constructor
  · rintro ⟨⟨hf, hd, -⟩, hall⟩
    exact ⟨hf, hd, (each hd).2 hall⟩
  · rintro ⟨hf, hd, hall⟩
    have hall' := (each hd).1 hall
    exact ⟨⟨hf, hd, fun x hx => (holds_mem_UNION h).2
      ⟨_, (holds_mem_setOfAll h).2 ⟨x, hx, rfl⟩, hall' x hx⟩⟩, hall'⟩

omit h in
/-- `allOf` of `\in` pairwise, as `\in` answers of each set. -/
theorem allOf_zip_memRep {fs : List Val} {Ss : List U} (hl : fs.length = Ss.length)
    (rs : ∀ i (h1 : i < fs.length) (h2 : i < Ss.length), MemRep M ι w fs[i] Ss[i]) {k : _root_.Nat}
    {l : List Val} (hlen : l.length = fs.length) (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : allOf ((l.zip fs).map fun p => (tie Oracle.exec w k).mem p.1 p.2) = .ok b) :
    (b = true ↔ ∀ i (h1 : i < l.length) (h2 : i < Ss.length), M.holds (M.mem (M.ofVal ι l[i]) Ss[i])) := by
  have at_ : ∀ i (h1 : i < l.length) (h2 : i < Ss.length) t,
      (tie Oracle.exec w k).mem l[i] fs[i] = .ok t → (t = true ↔ M.holds (M.mem (M.ofVal ι l[i]) Ss[i])) :=
    fun i h1 h2 t et => rs i (by omega) h2 k l[i] t (gl _ (List.getElem_mem h1)).1 (gl _ (List.getElem_mem h1)).2 et
  have mem : ∀ i (h1 : i < l.length), (tie Oracle.exec w k).mem l[i] (fs[i]'(by omega)) ∈
      (l.zip fs).map fun p => (tie Oracle.exec w k).mem p.1 p.2 := fun i h1 =>
    List.mem_map.2 ⟨(l[i], fs[i]'(by omega)), List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩, rfl⟩
  cases b
  · obtain ⟨m, hm, em⟩ := allOf_false e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip] at hi
    simp only [List.getElem_zip] at em
    simp only [Bool.false_eq_true, false_iff]
    exact fun hall => by simpa using (at_ i (by omega) (by omega) false em).2 (hall i (by omega) (by omega))
  · simp only [true_iff]
    exact fun i h1 h2 => (at_ i h1 h2 true (allOf_true e _ (mem i h1))).1 rfl

theorem memRep_product {fs : List Val} {Ss : List U} (hl : fs.length = Ss.length)
    (rs : ∀ i (h1 : i < fs.length) (h2 : i < Ss.length), MemRep M ι w fs[i] Ss[i]) :
    MemRep M ι w (.lazy (.product fs)) (M.Product (M.tuple Ss)) := fun n a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    simp only [force_ground _ ga, pure, Except.pure, bind, Except.bind] at e
    rw [holds_mem_Product h]
    cases ga with
    | @fcn g g1 g2 g3 =>
      rcases hs : (Val.fcn g).seq? with _ | l
      · rw [hs] at e
        unfold Ctx.notFcn at e
        dsimp only at e
        split at e
        · rename_i hall
          cases e
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨-, hd, -⟩
          refine fcn_not_seq h wa (fun p hp => ?_) hs hd
          have := List.all_eq_true.1 hall p hp
          revert this; obtain ⟨k, v⟩ := p; cases k <;> simp
        · exact absurd e apart_not_ok
      · rw [hs] at e
        have hd := seq_dom (ι := ι) h hs
        have isF : M.holds (M.isAFcn (M.ofVal ι (.fcn g))) := by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _
        simp only [isF, hd, true_and] at e ⊢
        split at e
        · rename_i hlen
          have hlen : l.length = fs.length := by simpa using hlen
          have gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
            have hp := seq_get hs hi
            exact ⟨g2 _ hp, ((wf_fcn.1 wa).1 _ hp).2⟩
          rw [allOf_zip_memRep hl rs hlen gl e]
          have hn : l.length = Ss.length := by omega
          simp only [hn, true_and]
          constructor
          · intro hall i hi
            rw [seq_apply h wa hs (by omega)]; exact hall i (by omega) hi
          · intro hall i h1 h2
            rw [← seq_apply h wa hs (by omega)]; exact hall i h2
        · rename_i hlen
          cases e
          simp only [Bool.false_eq_true, false_iff, not_and]
          intro he
          exact absurd (seqDom_inj h he) (by simp at hlen; omega)
    | _ => exact absurd e (notFcn_not_ok rfl)

/-- The values of a sequence. -/
theorem holds_mem_Range_seqOf {y : U} {l : List U} : M.holds (M.mem y (M.Range (M.seqOf l))) ↔ y ∈ l := by
  unfold Range Image inter
  rw [holds_mem_setOfAll h]
  simp only [holds_mem_subsetOf h, seqOf, DOMAIN_Fcn h]
  rw [← seqOf]
  constructor
  · rintro ⟨x, ⟨hx, -⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
    rw [seqOf_apply h hi]; exact List.getElem_mem hi
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hx := (holds_mem_seqDom h).2 ⟨i, hi, rfl⟩
    exact ⟨_, ⟨hx, hx⟩, (seqOf_apply h hi).symm⟩

/-- `[k1 : S1, ...]`: the functions on `{k1, ...}` whose value at `ki` is in `Si`. -/
theorem holds_mem_EnumFuncSet {f : U} {ks Ss : List U} (hl : ks.length = Ss.length) :
    M.holds (M.mem f (M.EnumFuncSet (M.tuple ks) (M.tuple Ss))) ↔
    M.holds (M.isAFcn f) ∧ M.DOMAIN f = M.enum ks ∧
    ∀ i (h1 : i < ks.length) (h2 : i < Ss.length), M.holds (M.mem (M.fapply f ks[i]) Ss[i]) := by
  unfold EnumFuncSet
  rw [tuple_eq h, tuple_eq h, holds_mem_subsetOf h, holds_mem_FuncSet h, holds_bAll]
  have hR : M.Range (M.seqOf ks) = M.enum ks :=
    ext h fun x => by rw [holds_mem_Range_seqOf h, holds_mem_enum h]
  have hD : M.DOMAIN (M.seqOf ks) = M.intvl M.one (M.ofInt ks.length) := by unfold seqOf; rw [DOMAIN_Fcn h]
  rw [hR, hD]
  have each : (∀ x, M.holds (M.mem x (M.intvl M.one (M.ofInt ks.length))) →
      M.holds (M.mem (M.fapply f (M.fapply (M.seqOf ks) x)) (M.fapply (M.seqOf Ss) x))) ↔
      ∀ i (h1 : i < ks.length) (h2 : i < Ss.length), M.holds (M.mem (M.fapply f ks[i]) Ss[i]) := by
    constructor
    · intro hall i h1 h2
      have := hall _ ((holds_mem_seqDom h).2 ⟨i, h1, rfl⟩)
      rwa [seqOf_apply h h1, seqOf_apply h h2] at this
    · intro hall x hx
      obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
      rw [seqOf_apply h hi, seqOf_apply h (by omega)]; exact hall i hi (by omega)
  rw [each]
  constructor
  · rintro ⟨⟨hf, hd, -⟩, hall⟩; exact ⟨hf, hd, hall⟩
  · rintro ⟨hf, hd, hall⟩
    refine ⟨⟨hf, hd, fun x hx => ?_⟩, hall⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((holds_mem_enum h).1 hx)
    exact (holds_mem_UNION h).2 ⟨_, (holds_mem_Range_seqOf h).2 (List.getElem_mem (n := i) (by omega)),
      hall i hi (by omega)⟩

theorem memRep_recordSet (hι : ∀ x y, ι x = ι y → x = y) {fields : List (_root_.String × Val)} {Ss : List U}
    (hl : fields.length = Ss.length)
    (rs : ∀ i (h1 : i < fields.length) (h2 : i < Ss.length), MemRep M ι w fields[i].2 Ss[i]) :
    MemRep M ι w (.lazy (.recordSet fields)) (M.EnumFuncSet (M.tuple (fields.map fun f => M.str f.1)) (M.tuple Ss)) :=
  fun n a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    simp only [force_ground _ ga, pure, Except.pure, bind, Except.bind] at e
    rw [holds_mem_EnumFuncSet h (by simpa using hl)]
    cases ga with
    | @fcn g g1 g2 g3 =>
      dsimp only at e
      have gk : Ground (.set (g.map Prod.fst)) := .set fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact g1 p hp
      have gs : Ground (.set (fields.map fun f => Val.str f.1)) := .set fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact .str _
      have ws : M.Wf ι (.set (fields.map fun f => Val.str f.1)) := wf_set.2 fun u hu => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; rw [Wf] <;> simp
      rcases et : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) (.set (fields.map fun f => Val.str f.1)) with _ | t
      · rw [et] at e; cases e
      rw [et] at e
      have hdom := eq_sound h hι w k gk gs (wf_keys wa) ws et
      rw [ofVal_keys h, ofVal_set, List.map_map] at hdom
      have hstr : ((M.ofVal ι) ∘ fun f : _root_.String × Val => Val.str f.1) = fun f => M.str f.1 := by
        funext f; simp
      rw [hstr] at hdom
      cases t
      · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at e; subst e
        simp only [Bool.false_eq_true, false_iff]
        intro hm; exact absurd hm.2.1 (by simpa using hdom)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      have isF : M.holds (M.isAFcn (M.ofVal ι (.fcn g))) := by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _
      simp only [isF, hdom.1 rfl, true_and, List.length_map, List.getElem_map]
      have at_ : ∀ i (h1 : i < fields.length) (h2 : i < Ss.length) t,
          ((tie Oracle.exec w k).app (.fcn g) (.str fields[i].1) >>= fun x =>
            (tie Oracle.exec w k).mem x fields[i].2) = .ok t →
          (t = true ↔ M.holds (M.mem (M.fapply (M.ofVal ι (.fcn g)) (M.str fields[i].1)) Ss[i])) := by
        intro i h1 h2 t et'
        obtain ⟨y, ey, em⟩ := bind_ok et'
        have ry := app_rep h hι ⟨.fcn g1 g2 g3, wa, rfl⟩ ⟨.str _, by rw [Wf] <;> simp, rfl⟩ ey
        rw [ofVal_str] at ry
        rw [ry.2.2]; exact rs i h1 h2 k y t ry.1 ry.2.1 em
      have mem : ∀ i (h1 : i < fields.length), ((tie Oracle.exec w k).app (.fcn g) (.str fields[i].1) >>= fun x =>
            (tie Oracle.exec w k).mem x fields[i].2) ∈ fields.map (fun p => do
              let x ← (tie Oracle.exec w k).app (.fcn g) (.str p.1); (tie Oracle.exec w k).mem x p.2) :=
        fun i h1 => List.mem_map.2 ⟨fields[i], List.getElem_mem h1, rfl⟩
      cases b
      · obtain ⟨m, hm, em⟩ := allOf_false e
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        simp only [Bool.false_eq_true, false_iff]
        exact fun hall => by simpa using (at_ i hi (by omega) false em).2 (hall i hi (by omega))
      · simp only [true_iff]
        exact fun i h1 h2 => (at_ i h1 h2 true (allOf_true e _ (mem i h1))).1 rfl
    | _ => simp only at e; exact absurd e (notFcn_not_ok rfl)

end Ref.Spec.Model
