import Manyanlib.Ref.Spec.Eval
import Manyanlib.Ref.Spec.Card

/-!
# Sets ref keeps unevaluated, in every model

Ref keeps a set it does not enumerate unevaluated, as `Nat`, `SUBSET S`
or `[S -> T]`, and asks of it only `\in` (a quantifier over it, or `=`
with it, is `unknown`). Such a value stands for a set as `\in` answers
of it (`MemRep`): what ref answers of a value with nothing kept
unevaluated holds in every model of TLAPS's axioms.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U}

/-- `v` stands for the set `S` as `\in` asks of it, at depths to `K`. -/
def MemRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (S : U) : Prop :=
  ∀ n, n ≤ K → ∀ a r, Ground a → M.Wf ι a → (tie Oracle.exec w n).mem a v = .ok r →
    (r = true ↔ M.holds (M.mem (M.ofVal ι a) S))

theorem force_ground (c : Ctx) {v : Val} (g : Ground v) : c.force v = pure v := by
  cases g <;> rfl

variable (h : M.Axioms) {w : World} {K : _root_.Nat}
include h

theorem memRep_of_rep {v : Val} {S : U} (hι : M.Fresh ι) (r : Rep M ι v S) : MemRep M ι w K v S :=
  fun _ _ _ _ ga wa e => (holds_of_rep (mem_rep h hι ⟨ga, wa, rfl⟩ r e)).symm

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

theorem memRep_nat (hι : M.Fresh ι) : MemRep M ι w K (.lazy .nat) M.Nat := fun n _ a r ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      rw [ofVal_int, ofInt_mem_Nat h]; simp
    | model m =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      simp only [Bool.false_eq_true, false_iff]
      intro hm
      obtain ⟨z, hz⟩ := Int_ofInt h (Nat_sub_Int h hm)
      exact nomatch hι m (.int z) (by rw [Wf] <;> first | trivial | nofun) (by have e : M.ofVal ι (.model m) = ι m := (by rw [ofVal]); rw [← e, hz, ofVal_int])
    | _ => exact absurd e apart_not_ok

theorem memRep_int (hι : M.Fresh ι) : MemRep M ι w K (.lazy .int) M.Int := fun n _ a r ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | int z =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      simp only [ofVal_int, ofInt_mem_Int h]
    | model m =>
      simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
      simp only [Bool.false_eq_true, false_iff]
      intro hm
      obtain ⟨z, hz⟩ := Int_ofInt h hm
      exact nomatch hι m (.int z) (by rw [Wf] <;> first | trivial | nofun) (by have e : M.ofVal ι (.model m) = ι m := (by rw [ofVal]); rw [← e, hz, ofVal_int])
    | _ => exact absurd e apart_not_ok

omit h in
/-- `\A x \in l : x \in S` of an enumerated set, as `\in` answers of `S`. -/
theorem all_memRep {v : Val} {S : U} (r : MemRep M ι w K v S) {k : _root_.Nat} (hk : k ≤ K) {l : List Val}
    (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : strictAll (l.map ((tie Oracle.exec w k).mem · v)) = .ok b) :
    (b = true ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S)) := by
  rw [strictAll_ok e]
  refine forall₂_congr fun u hu => ?_
  obtain ⟨t, et⟩ := strictAll_total e u hu
  rw [et, ← r k hk u t (gl u hu).1 (gl u hu).2 et]; simp

theorem memRep_subset {v : Val} {S : U} (r : MemRep M ι w K v S) : MemRep M ι w (K + 1) (.lazy (.subset v)) (M.SUBSET S) :=
  fun n hn a b ga wa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | @set l gl =>
      simp only [Val.isSet, ↓reduceIte, Ctx.subseteq, Ctx.all] at e
      rw [all_memRep r (by omega) (fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩) e, ofVal_set, holds_mem_SUBSET h]
      simp only [holds_mem_enum h, List.mem_map]
      constructor
      · rintro hl x ⟨u, hu, rfl⟩; exact hl u hu
      · intro hx u hu; exact hx _ ⟨u, hu, rfl⟩
    | _ => simp only [Val.isSet, Bool.false_eq_true, ↓reduceIte] at e; exact absurd e apart_not_ok

theorem memRep_cup {a b : Val} {A B : U} (ra : MemRep M ι w K a A) (rb : MemRep M ι w K b B) :
    MemRep M ι w (K + 1) (.lazy (.cup a b)) (M.union A B) := fun n hn z r gz wz e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rw [holds_mem_union h]
    cases r with
    | true =>
      simp only [true_iff]
      rcases anyOf_two_true e with e | e
      · exact .inl ((ra k (by omega) z true gz wz e).1 rfl)
      · exact .inr ((rb k (by omega) z true gz wz e).1 rfl)
    | false =>
      have hf := anyOf_false e
      have ea := hf _ (.head _)
      have eb := hf _ (.tail _ (.head _))
      simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨fun hz => absurd ((ra k (by omega) z false gz wz ea).2 hz) (by simp),
        fun hz => absurd ((rb k (by omega) z false gz wz eb).2 hz) (by simp)⟩

theorem memRep_diff {a b : Val} {A B : U} (ra : MemRep M ι w K a A) (rb : MemRep M ι w K b B) :
    MemRep M ι w (K + 1) (.lazy (.diff a b)) (M.setminus A B) := fun n hn z r gz wz e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨x, ex, e⟩ := bind_ok e
    obtain ⟨y, ey, e⟩ := bind_ok e
    cases e
    unfold setminus notin
    rw [holds_mem_subsetOf h, holds_not, ← ra k (by omega) z x gz wz ex, ← rb k (by omega) z y gz wz ey]
    cases x <;> cases y <;> simp

theorem memRep_cap {a b : Val} {A B : U} (ra : MemRep M ι w K a A) (rb : MemRep M ι w K b B) :
    MemRep M ι w (K + 1) (.lazy (.diff a (.lazy (.diff a b)))) (M.inter A B) := fun n hn z r gz wz e => by
  have D : MemRep M ι w K (.lazy (.diff a b)) (M.setminus A B) := by
    cases K with
    | zero => exact fun n hn _ _ _ _ e => by cases n; exact (tie_mem_zero e).elim; omega
    | succ K => exact memRep_diff h (fun n hn => ra n (by omega)) (fun n hn => rb n (by omega))
  have := memRep_diff h ra D n hn z r gz wz e
  rw [this]
  unfold setminus notin inter
  rw [holds_mem_subsetOf h, holds_mem_subsetOf h, holds_not, holds_mem_subsetOf h, holds_not]
  exact ⟨fun ⟨ha, hn⟩ => ⟨ha, Classical.byContradiction fun hb => hn ⟨ha, hb⟩⟩, fun ⟨ha, hb⟩ => ⟨ha, fun ⟨_, hb'⟩ => hb' hb⟩⟩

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

theorem memRep_funSet (hι : M.Fresh ι) {a b : Val} {A B : U} (ra : Rep M ι a A)
    (rb : MemRep M ι w K b B) : MemRep M ι w (K + 1) (.lazy (.funSet a b)) (M.FuncSet A B) := fun n hn f r gf wf e => by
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
          rw [ry.2.2]; exact (rb k (by omega) y true ry.1 ry.2.1 em).1 rfl
        · intro hx u hu
          obtain ⟨t, et'⟩ := strictAll_total e u hu
          obtain ⟨y, ey, em⟩ := bind_ok et'
          have ry := app_rep h hι ⟨.fcn g1 g2 g3, wf, rfl⟩ ⟨gl u hu, wl u hu, rfl⟩ ey
          have := (rb k (by omega) y t ry.1 ry.2.1 em).2 (by rw [← ry.2.2]; exact hx _ ⟨u, hu, rfl⟩)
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
theorem allOf_memRep {v : Val} {S : U} (r : MemRep M ι w K v S) {k : _root_.Nat} (hk : k ≤ K) {l : List Val}
    (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : allOf (l.map ((tie Oracle.exec w k).mem · v)) = .ok b) :
    (b = true ↔ ∀ u ∈ l, M.holds (M.mem (M.ofVal ι u) S)) := by
  cases b
  · obtain ⟨m, hm, em⟩ := allOf_false e
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
    simp only [Bool.false_eq_true, false_iff]
    exact fun hl => by simpa using (r k hk u false (gl u hu).1 (gl u hu).2 em).2 (hl u hu)
  · simp only [true_iff]
    intro u hu
    exact (r k hk u true (gl u hu).1 (gl u hu).2 (allOf_true e _ (List.mem_map_of_mem hu))).1 rfl

theorem memRep_seq {v : Val} {S : U} (r : MemRep M ι w K v S) : MemRep M ι w (K + 1) (.lazy (.seq v)) (M.Seq S) :=
  fun n hn a b ga wa e => by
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
        rw [allOf_memRep r (by omega) gl e, seq_mem_Seq h wa hs]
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
    (rs : ∀ i (h1 : i < fs.length) (h2 : i < Ss.length), MemRep M ι w K fs[i] Ss[i]) {k : _root_.Nat} (hk : k ≤ K)
    {l : List Val} (hlen : l.length = fs.length) (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) {b : Bool}
    (e : allOf ((l.zip fs).map fun p => (tie Oracle.exec w k).mem p.1 p.2) = .ok b) :
    (b = true ↔ ∀ i (h1 : i < l.length) (h2 : i < Ss.length), M.holds (M.mem (M.ofVal ι l[i]) Ss[i])) := by
  have at_ : ∀ i (h1 : i < l.length) (h2 : i < Ss.length) t,
      (tie Oracle.exec w k).mem l[i] fs[i] = .ok t → (t = true ↔ M.holds (M.mem (M.ofVal ι l[i]) Ss[i])) :=
    fun i h1 h2 t et => rs i (by omega) h2 k hk l[i] t (gl _ (List.getElem_mem h1)).1 (gl _ (List.getElem_mem h1)).2 et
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
    (rs : ∀ i (h1 : i < fs.length) (h2 : i < Ss.length), MemRep M ι w K fs[i] Ss[i]) :
    MemRep M ι w (K + 1) (.lazy (.product fs)) (M.Product (M.tuple Ss)) := fun n hn a b ga wa e => by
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
          rw [allOf_zip_memRep hl rs (by omega) hlen gl e]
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

theorem memRep_recordSet (hι : M.Fresh ι) {fields : List (_root_.String × Val)} {Ss : List U}
    (hl : fields.length = Ss.length)
    (rs : ∀ i (h1 : i < fields.length) (h2 : i < Ss.length), MemRep M ι w K fields[i].2 Ss[i]) :
    MemRep M ι w (K + 1) (.lazy (.recordSet fields)) (M.EnumFuncSet (M.tuple (fields.map fun f => M.str f.1)) (M.tuple Ss)) :=
  fun n hn a b ga wa e => by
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
        rw [ry.2.2]; exact rs i h1 h2 k (by omega) y t ry.1 ry.2.1 em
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

/-! ## Sets ref enumerates -/

/-- The subsets ref enumerates of the elements `l`, as `SUBSET` does. -/
def subsets (l : List Val) : List Val :=
  l.foldr (fun v acc => acc ++ acc.map (fun s => match s with | .set m => .set (v :: m) | s => s)) [.set []]

omit h in
theorem subsets_cons (v : Val) (l : List Val) :
    subsets (v :: l) = subsets l ++ (subsets l).map (fun s => match s with | .set m => .set (v :: m) | s => s) := rfl

omit h in
/-- Each is a set of some of `l`, and each sublist `filter` keeps is one. -/
theorem mem_subsets : ∀ {l : List Val} {s : Val}, s ∈ subsets l → ∃ m, s = .set m ∧ ∀ u ∈ m, u ∈ l
  | [], s, hs => by simp [subsets] at hs; exact ⟨[], hs, by simp⟩
  | v :: l, s, hs => by
    rw [subsets_cons, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s', hs', rfl⟩
    · obtain ⟨m, rfl, hm⟩ := mem_subsets hs
      exact ⟨m, rfl, fun u hu => .tail _ (hm u hu)⟩
    · obtain ⟨m, rfl, hm⟩ := mem_subsets hs'
      refine ⟨v :: m, rfl, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact .head _
      · exact .tail _ (hm u hu)

omit h in
theorem filter_mem_subsets (q : Val → Bool) : ∀ l : List Val, .set (l.filter q) ∈ subsets l
  | [] => by simp [subsets]
  | v :: l => by
    rw [subsets_cons, List.mem_append, List.filter_cons]
    by_cases hq : q v = true
    · simp only [hq, ↓reduceIte]
      exact .inr (List.mem_map.2 ⟨_, filter_mem_subsets q l, rfl⟩)
    · simp only [hq]; exact .inl (filter_mem_subsets q l)

/-- `SUBSET` of an enumerated set, enumerated: every model's. -/
theorem subsets_rep {l : List Val} (gl : ∀ u ∈ l, Ground u ∧ M.Wf ι u) :
    Rep M ι (.set (subsets l)) (M.SUBSET (M.ofVal ι (.set l))) := by
  refine ⟨.set fun s hs => ?_, wf_set.2 fun s hs => ?_, ?_⟩
  · obtain ⟨m, rfl, hm⟩ := mem_subsets hs; exact .set fun u hu => (gl u (hm u hu)).1
  · obtain ⟨m, rfl, hm⟩ := mem_subsets hs; exact wf_set.2 fun u hu => (gl u (hm u hu)).2
  refine ext h fun x => ?_
  simp only [holds_mem_SUBSET h, ofVal_set, holds_mem_enum h, List.mem_map]
  constructor
  · intro hx
    classical
    refine ⟨.set (l.filter fun v => decide (M.holds (M.mem (M.ofVal ι v) x))), filter_mem_subsets _ l, ?_⟩
    rw [ofVal_set]
    refine ext h fun y => ?_
    rw [holds_mem_enum h, List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using (List.mem_filter.1 hv).2
    · intro hy
      obtain ⟨v, hv, rfl⟩ := hx y hy
      exact ⟨v, List.mem_filter.2 ⟨hv, by simpa using hy⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩ y hy
    obtain ⟨m, rfl, hm⟩ := mem_subsets hs
    rw [ofVal_set, holds_mem_enum h, List.mem_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨u, hm u hu, rfl⟩

omit h in
/-- The tuples `tuples` enumerates: one element of each list, in order. -/
theorem mem_tuples : ∀ {ls : List (List Val)} {ts : List (List Val)}, Ctx.tuples ls = some ts →
    ∀ t, t ∈ ts ↔ ∃ hl : t.length = ls.length, ∀ i (hi : i < t.length), t[i] ∈ ls[i]
  | [], ts, e, t => by
    simp only [Ctx.tuples, Option.some.injEq] at e; subst e
    simp only [List.mem_singleton, List.length_nil]
    constructor
    · rintro rfl; exact ⟨rfl, fun i hi => by simp at hi⟩
    · rintro ⟨hl, -⟩; exact List.length_eq_zero_iff.1 hl
  | f :: fs, ts, e, t => by
    simp only [Ctx.tuples] at e
    rcases er : Ctx.tuples fs with _ | rest
    · rw [er] at e; cases e
    rw [er] at e
    simp only [Option.bind_eq_bind, Option.bind_some] at e
    split at e
    · cases e
    simp only [Option.some.injEq] at e; subst e
    have ih := mem_tuples er
    simp only [List.mem_flatMap, List.mem_map, List.length_cons]
    constructor
    · rintro ⟨v, hv, t', ht', rfl⟩
      obtain ⟨hl, hall⟩ := (ih t').1 ht'
      refine ⟨by simp [hl], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hv
      | succ i => simpa using hall i (by simpa using hi)
    · rintro ⟨hl, hall⟩
      cases t with
      | nil => simp at hl
      | cons v t' =>
        have h0 := hall 0 (by simp)
        rw [List.getElem_cons_zero, List.getElem_cons_zero] at h0
        refine ⟨v, h0, t', (ih t').2 ⟨by simpa using hl, fun i hi => ?_⟩, rfl⟩
        have hi' := hall (i + 1) (by simpa using hi)
        rwa [List.getElem_cons_succ, List.getElem_cons_succ] at hi'

/-- What `distinct` keeps, `=` told apart: distinct in every model. -/
theorem distinct_nodup (hι : M.Fresh ι) {n : _root_.Nat} : ∀ (vs acc out : List Val),
    (∀ v ∈ acc ++ vs, Ground v ∧ M.Wf ι v) → (acc.map (M.ofVal ι)).Nodup →
    vs.foldlM (fun out v => distinctStep (tie Oracle.exec w n) out v) acc = .ok out → (out.map (M.ofVal ι)).Nodup
  | [], acc, out, _, hn, e => by cases e; exact hn
  | v :: vs, acc, out, hg, hn, e => by
    rw [List.foldlM_cons] at e
    rcases es' : distinctStep (tie Oracle.exec w n) acc v with _ | acc'
    · rw [es'] at e; cases e
    rw [es'] at e; simp only [bind, Except.bind] at e
    unfold distinctStep at es'
    rcases es : settle (anyOf (acc.map ((tie Oracle.exec w n).eq v))) with _ | b
    · simp [es, bind, Except.bind] at es'
    simp only [es, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at es'
    subst es'
    have gv := hg v (by simp)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at e
      refine distinct_nodup hι vs (acc ++ [v]) out (fun u hu => hg u (by simpa [or_assoc] using hu)) ?_ e
      have hall := anyOf_false (settle_ok es)
      rw [List.map_append, List.nodup_append]
      refine ⟨hn, by simp, fun a ha b hb => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
      have gu := hg u (by simp [hu])
      have e' := hall _ (List.mem_map_of_mem hu)
      exact fun e'' => absurd ((eq_sound h hι w n gv.1 gu.1 gv.2 gu.2 e').2 e''.symm) (by simp)
    · simp only [↓reduceIte] at e
      exact distinct_nodup hι vs acc out (fun u hu => hg u (by simp at hu ⊢; rcases hu with hu | hu <;> simp [hu])) hn e

omit h in
theorem zip_mem {α β} {l : List α} {t : List β} (i : _root_.Nat) (h1 : i < l.length) (h2 : i < t.length) :
    (l[i], t[i]) ∈ l.zip t :=
  List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

omit h in
theorem zip_mem_iff {α β} {l : List α} {t : List β} {p : α × β} :
    p ∈ l.zip t ↔ ∃ i, ∃ (h1 : i < l.length) (h2 : i < t.length), p = (l[i], t[i]) := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.length_zip] at hi
    exact ⟨i, by omega, by omega, by simp⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact zip_mem i h1 h2

/-- A function on distinct keys, each to a value: ground, and a function in every model. -/
theorem zip_rep {ks t : List Val} (hl : t.length = ks.length) (gk : ∀ u ∈ ks, Ground u ∧ M.Wf ι u)
    (gt : ∀ u ∈ t, Ground u ∧ M.Wf ι u) (nd : (ks.map (M.ofVal ι)).Nodup) :
    Ground (.fcn (ks.zip t)) ∧ M.Wf ι (.fcn (ks.zip t)) := by
  have keys : (ks.zip t).map Prod.fst = ks := List.map_fst_zip (by omega)
  refine ⟨.fcn (fun p hp => (gk _ (List.of_mem_zip hp).1).1) (fun p hp => (gt _ (List.of_mem_zip hp).2).1)
    fun p hp q hq hf => ?_, wf_fcn.2 ⟨fun p hp => ⟨(gk _ (List.of_mem_zip hp).1).2, (gt _ (List.of_mem_zip hp).2).2⟩, ?_⟩⟩
  · obtain ⟨i, hi1, hi2, rfl⟩ := zip_mem_iff.1 hp
    obtain ⟨j, hj1, hj2, rfl⟩ := zip_mem_iff.1 hq
    have e := feq_sound h (gk _ (List.getElem_mem hi1)).2 (gk _ (List.getElem_mem hj1)).2 hf
    have : i = j := nd.eq_of_getElem_eq (by simpa using hi1) (by simpa using hj1) (by simpa using e)
    subst this
    exact feq_refl (gt _ (List.getElem_mem hi2)).1
  · rw [show ((ks.zip t).map fun p => M.ofVal ι p.1) = ((ks.zip t).map Prod.fst).map (M.ofVal ι) by simp, keys]
    exact nd

/-- `[A -> B]` of enumerated sets, enumerated: every model's. -/
theorem funSet_rep (hι : M.Fresh ι) {n : _root_.Nat} {ks vs ks' : List Val}
    {ts : List (List Val)} (gk : ∀ u ∈ ks, Ground u ∧ M.Wf ι u) (gv : ∀ u ∈ vs, Ground u ∧ M.Wf ι u)
    (hd : (tie Oracle.exec w n).distinct ks = .ok ks') (ht : Ctx.tuples (ks'.map fun _ => vs) = some ts) :
    Rep M ι (.set (ts.map fun t => .fcn (ks'.zip t))) (M.FuncSet (M.ofVal ι (.set ks)) (M.ofVal ι (.set vs))) := by
  rw [distinct_eq] at hd
  have ⟨c1, c2⟩ := distinct_rep h hι rfl ks [] ks' (by simpa using gk) hd
  have c1 : ∀ u ∈ ks', u ∈ ks := fun u hu => (c1 u hu).resolve_left (by simp)
  have nd := distinct_nodup h hι ks [] ks' (by simpa using gk) (by simp) hd
  have gk' : ∀ u ∈ ks', Ground u ∧ M.Wf ι u := fun u hu => gk u (c1 u hu)
  have hA : M.ofVal ι (.set ks) = M.enum (ks'.map (M.ofVal ι)) := by
    rw [ofVal_set, enum_eq_iff h]; intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; obtain ⟨u, hu, e⟩ := c2 v (by simpa using hv); exact ⟨u, hu, e.symm⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, c1 u hu, rfl⟩
  have mt := mem_tuples ht
  have tmem : ∀ t ∈ ts, t.length = ks'.length ∧ ∀ u ∈ t, u ∈ vs := fun t htt => by
    obtain ⟨hl, hall⟩ := (mt t).1 htt
    simp only [List.length_map] at hl
    refine ⟨hl, fun u hu => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    simpa using hall i hi
  have rt : ∀ t ∈ ts, Ground (.fcn (ks'.zip t)) ∧ M.Wf ι (.fcn (ks'.zip t)) := fun t htt =>
    zip_rep h (tmem t htt).1 gk' (fun u hu => gv u ((tmem t htt).2 u hu)) nd
  -- the value at each key
  have at_ : ∀ t ∈ ts, ∀ i (h1 : i < ks'.length) (h2 : i < t.length),
      M.fapply (M.ofVal ι (.fcn (ks'.zip t))) (M.ofVal ι ks'[i]) = M.ofVal ι t[i] := fun t htt i h1 h2 => by
    have hp := zip_mem (l := ks') i h1 h2
    rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp))]
    exact lookup_ofVal (wf_fcn.1 (rt t htt).2).2 hp
  have dom : ∀ t ∈ ts, M.DOMAIN (M.ofVal ι (.fcn (ks'.zip t))) = M.enum (ks'.map (M.ofVal ι)) := fun t htt => by
    rw [ofVal_fcn, DOMAIN_Fcn h, show ((ks'.zip t).map fun p => M.ofVal ι p.1) =
      ((ks'.zip t).map Prod.fst).map (M.ofVal ι) by simp, List.map_fst_zip (by have := (tmem t htt).1; omega)]
  refine ⟨.set fun v hv => ?_, wf_set.2 fun v hv => ?_, ?_⟩
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rt t htt).1
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rt t htt).2
  rw [hA]
  refine ext h fun x => ?_
  rw [holds_mem_FuncSet h, ofVal_set (ts.map _), holds_mem_enum h, List.map_map, List.mem_map]
  constructor
  · rintro ⟨hf, hdom, hval⟩
    classical
    have pick : ∀ k ∈ ks', ∃ v, v ∈ vs ∧ M.ofVal ι v = M.fapply x (M.ofVal ι k) := fun k hk => by
      have := hval _ ((holds_mem_enum h).2 (List.mem_map_of_mem hk))
      rw [ofVal_set, holds_mem_enum h, List.mem_map] at this
      exact this
    let t := ks'.attach.map fun k => Classical.choose (pick k.1 k.2)
    have hlt : t.length = ks'.length := by simp [t]
    have tspec : ∀ i (hi : i < t.length), t[i] ∈ vs ∧
        M.ofVal ι t[i] = M.fapply x (M.ofVal ι (ks'[i]'(by omega))) := fun i hi => by
      simp only [t, List.getElem_map, List.getElem_attach]
      exact Classical.choose_spec (pick _ (List.getElem_mem _))
    have htt : t ∈ ts := (mt t).2 ⟨by simp [t], fun i hi => by simpa using (tspec i hi).1⟩
    refine ⟨t, htt, ?_⟩
    simp only [Function.comp]
    rw [ofVal_fcn]
    apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) hf
    · rw [← ofVal_fcn, dom t htt, hdom]; exact holds_eq.2 rfl
    · rw [holds_bAll, ← ofVal_fcn, hdom]
      intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hz)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
      rw [at_ t htt i hi (by omega), (tspec i (by omega)).2]
      exact holds_eq.2 rfl
  · rintro ⟨t, htt, rfl⟩
    simp only [Function.comp]
    refine ⟨by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _, dom t htt, fun y hy => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ((holds_mem_enum h).1 hy)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
    rw [at_ t htt i hi (by rw [(tmem t htt).1]; exact hi), ofVal_set, holds_mem_enum h]
    exact List.mem_map_of_mem ((tmem t htt).2 _ (List.getElem_mem _))

theorem ofVal_tuple {vs : List Val} (hvs : ∀ v ∈ vs, Ground v ∧ M.Wf ι v) :
    M.ofVal ι (Ref.tuple vs) = M.seqOf (vs.map (M.ofVal ι)) := by
  rw [← (rep_tuple h hvs).2.2, tuple_eq h]

/-- `S1 \X ... \X Sn` of enumerated sets, enumerated: every model's. -/
theorem tuples_rep {ls : List (List Val)} {ts : List (List Val)} (gl : ∀ l ∈ ls, ∀ u ∈ l, Ground u ∧ M.Wf ι u)
    (ht : Ctx.tuples ls = some ts) :
    Rep M ι (.set (ts.map Ref.tuple)) (M.Product (M.tuple (ls.map fun l => M.ofVal ι (.set l)))) := by
  have mt := mem_tuples ht
  have tmem : ∀ t ∈ ts, ∀ u ∈ t, Ground u ∧ M.Wf ι u := fun t htt u hu => by
    obtain ⟨hl, hall⟩ := (mt t).1 htt
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact gl _ (List.getElem_mem (by omega)) _ (hall i hi)
  refine ⟨.set fun v hv => ?_, wf_set.2 fun v hv => ?_, ?_⟩
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rep_tuple h (tmem t htt)).1
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rep_tuple h (tmem t htt)).2.1
  refine ext h fun x => ?_
  rw [holds_mem_Product h, ofVal_set, holds_mem_enum h, List.map_map, List.mem_map]
  constructor
  · rintro ⟨hf, hdom, hval⟩
    classical
    have pick : ∀ i (hi : i < ls.length), ∃ v, v ∈ ls[i] ∧ M.ofVal ι v = M.fapply x (M.ofInt (i + 1)) :=
      fun i hi => by
      have := hval i (by simpa using hi)
      rw [List.getElem_map, ofVal_set, holds_mem_enum h, List.mem_map] at this
      exact this
    let t := (List.range ls.length).attach.map fun i =>
      Classical.choose (pick i.1 (List.mem_range.1 i.2))
    have hlt : t.length = ls.length := by simp [t]
    have tspec : ∀ i (hi : i < t.length), t[i] ∈ ls[i]'(by omega) ∧
        M.ofVal ι t[i] = M.fapply x (M.ofInt (i + 1)) := fun i hi => by
      simp only [t, List.getElem_map, List.getElem_attach, List.getElem_range]
      exact Classical.choose_spec (pick i _)
    have htt : t ∈ ts := (mt t).2 ⟨hlt, fun i hi => (tspec i hi).1⟩
    refine ⟨t, htt, ?_⟩
    simp only [Function.comp, ofVal_tuple h (tmem t htt)]
    unfold seqOf
    apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) hf
    · rw [DOMAIN_Fcn h, hdom]; simp only [List.length_map]
      exact holds_eq.2 (by rw [hlt])
    · rw [holds_bAll, hdom]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hz
      have hi' : i < t.length := by simp at hi; omega
      rw [← seqOf, seqOf_apply h (l := t.map (M.ofVal ι)) (by simpa using hi'), List.getElem_map, (tspec i hi').2]
      exact holds_eq.2 rfl
  · rintro ⟨t, htt, rfl⟩
    obtain ⟨hl, hall⟩ := (mt t).1 htt
    simp only [Function.comp, ofVal_tuple h (tmem t htt)]
    refine ⟨by unfold seqOf; exact h.fcnIsAFcn _ _, by unfold seqOf; rw [DOMAIN_Fcn h, List.length_map, List.length_map, hl],
      fun i hi => ?_⟩
    rw [seqOf_apply h (by simpa [hl] using hi), List.getElem_map, List.getElem_map, ofVal_set, holds_mem_enum h]
    exact List.mem_map_of_mem (hall i (by simpa [hl] using hi))

/-- A product with an empty factor is empty. -/
theorem product_empty {Ss : List U} (he : ∃ i, ∃ hi : i < Ss.length, Ss[i] = M.emptyset) :
    M.Product (M.tuple Ss) = M.emptyset := by
  refine ext h fun x => ?_
  rw [holds_mem_Product h]
  obtain ⟨i, hi, e⟩ := he
  simp only [iff_false_intro (not_mem_empty h x), iff_false]
  rintro ⟨-, -, hall⟩
  exact not_mem_empty h _ (e ▸ hall i hi)

/-- `[k1 : S1, ...]` of enumerated sets, enumerated: every model's. -/
theorem records_rep {names : List _root_.String} (hn : names.Nodup) {ls : List (List Val)}
    (hlen : names.length = ls.length) {ts : List (List Val)} (gl : ∀ l ∈ ls, ∀ u ∈ l, Ground u ∧ M.Wf ι u)
    (ht : Ctx.tuples ls = some ts) :
    Rep M ι (.set (ts.map fun t => .fcn ((names.map Val.str).zip t)))
      (M.EnumFuncSet (M.tuple (names.map M.str)) (M.tuple (ls.map fun l => M.ofVal ι (.set l)))) := by
  have mt := mem_tuples ht
  let ks := names.map Val.str
  have hks : ks.length = ls.length := by simp [ks, hlen]
  have gk : ∀ u ∈ ks, Ground u ∧ M.Wf ι u := fun u hu => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hu; exact ⟨.str s, by rw [Wf] <;> simp⟩
  have nd : (ks.map (M.ofVal ι)).Nodup := by
    simp only [ks, List.map_map]
    refine List.Pairwise.map _ (fun a b hab e => hab ?_) hn
    simpa using str_inj h (by simpa using e)
  have hstr : ks.map (M.ofVal ι) = names.map M.str := by simp [ks]
  have tmem : ∀ t ∈ ts, t.length = ks.length ∧ ∀ i (h1 : i < t.length) (h2 : i < ls.length), t[i] ∈ ls[i] :=
    fun t htt => by
    obtain ⟨hl, hall⟩ := (mt t).1 htt
    exact ⟨by omega, fun i h1 _ => hall i h1⟩
  have tgw : ∀ t ∈ ts, ∀ u ∈ t, Ground u ∧ M.Wf ι u := fun t htt u hu => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
    exact gl _ (List.getElem_mem (by have := (tmem t htt).1; omega)) _ ((tmem t htt).2 i hi (by
      have := (tmem t htt).1; omega))
  have rt : ∀ t ∈ ts, Ground (.fcn (ks.zip t)) ∧ M.Wf ι (.fcn (ks.zip t)) := fun t htt =>
    zip_rep h (tmem t htt).1 gk (tgw t htt) nd
  have at_ : ∀ t ∈ ts, ∀ i (h1 : i < ks.length) (h2 : i < t.length),
      M.fapply (M.ofVal ι (.fcn (ks.zip t))) (M.ofVal ι ks[i]) = M.ofVal ι t[i] := fun t htt i h1 h2 => by
    have hp := zip_mem (l := ks) i h1 h2
    rw [ofVal_fcn, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map_of_mem (f := fun p => M.ofVal ι p.1) hp))]
    exact lookup_ofVal (wf_fcn.1 (rt t htt).2).2 hp
  have dom : ∀ t ∈ ts, M.DOMAIN (M.ofVal ι (.fcn (ks.zip t))) = M.enum (names.map M.str) := fun t htt => by
    rw [ofVal_fcn, DOMAIN_Fcn h, show ((ks.zip t).map fun p => M.ofVal ι p.1) =
      ((ks.zip t).map Prod.fst).map (M.ofVal ι) by simp, List.map_fst_zip (by have := (tmem t htt).1; omega), hstr]
  refine ⟨.set fun v hv => ?_, wf_set.2 fun v hv => ?_, ?_⟩
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rt t htt).1
  · obtain ⟨t, htt, rfl⟩ := List.mem_map.1 hv; exact (rt t htt).2
  refine ext h fun x => ?_
  rw [holds_mem_EnumFuncSet h (by simpa using hlen), ofVal_set, holds_mem_enum h, List.map_map, List.mem_map]
  have hk : ∀ i (hi : i < names.length), M.str names[i] = M.ofVal ι (ks[i]'(by simpa [ks] using hi)) :=
    fun i hi => by simp [ks]
  constructor
  · rintro ⟨hf, hdom, hval⟩
    classical
    have pick : ∀ i (hi : i < ls.length), ∃ v, v ∈ ls[i] ∧ M.ofVal ι v = M.fapply x (M.str (names[i]'(by omega))) :=
      fun i hi => by
      have := hval i (by simpa using (show i < names.length by omega)) (by simpa using hi)
      rw [List.getElem_map, List.getElem_map, ofVal_set, holds_mem_enum h, List.mem_map] at this
      exact this
    let t := (List.range ls.length).attach.map fun i => Classical.choose (pick i.1 (List.mem_range.1 i.2))
    have hlt : t.length = ls.length := by simp [t]
    have tspec : ∀ i (hi : i < t.length), t[i] ∈ ls[i]'(by omega) ∧
        M.ofVal ι t[i] = M.fapply x (M.str (names[i]'(by omega))) := fun i hi => by
      simp only [t, List.getElem_map, List.getElem_attach, List.getElem_range]
      exact Classical.choose_spec (pick i _)
    have htt : t ∈ ts := (mt t).2 ⟨hlt, fun i hi => (tspec i hi).1⟩
    refine ⟨t, htt, ?_⟩
    simp only [Function.comp]
    rw [ofVal_fcn]
    apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) hf
    · rw [← ofVal_fcn, dom t htt, hdom]; exact holds_eq.2 rfl
    · rw [holds_bAll, hdom]
      intro z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((holds_mem_enum h).1 hz)
      simp only [List.length_map] at hi
      rw [← ofVal_fcn, List.getElem_map, hk i hi, at_ t htt i (by simpa [ks] using hi) (by omega),
        (tspec i (by omega)).2]
      exact holds_eq.2 (by rw [hk i hi])
  · rintro ⟨t, htt, rfl⟩
    simp only [Function.comp]
    refine ⟨by rw [ofVal_fcn]; exact h.fcnIsAFcn _ _, dom t htt, fun i h1 h2 => ?_⟩
    simp only [List.length_map] at h1 h2
    rw [List.getElem_map, List.getElem_map, hk i h1, at_ t htt i (by simpa [ks] using h1)
      (by have := (tmem t htt).1; simp [ks] at this; omega), ofVal_set, holds_mem_enum h]
    exact List.mem_map_of_mem ((tmem t htt).2 i _ h2)

/-! ## Sets, enumerated or kept unevaluated -/

/-- A set with more members than any number. -/
def Infinite (M : Model U) (S : U) : Prop :=
  ∀ n, ∃ l : List U, l.Nodup ∧ n < l.length ∧ ∀ u ∈ l, M.holds (M.mem u S)

/-- A value standing for a set: with nothing kept unevaluated, or kept
unevaluated, as `\in` answers of it, and infinite where ref says so. -/
def SetRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (S : U) : Prop :=
  Rep M ι v S ∨ ((∃ L, v = .lazy L) ∧ v.isSet ∧ MemRep M ι w K v S ∧ ∀ L, v = .lazy L → L.infinite → M.Infinite S)

omit h in
/-- A value standing for a set that has nothing kept unevaluated is as every model has it. -/
theorem SetRep.rep_of_ground {v : Val} {S : U} (r : SetRep M ι w K v S) (g : Ground v) : Rep M ι v S :=
  r.resolve_right fun ⟨⟨_, e⟩, _⟩ => by subst e; cases g

omit h in
/-- A value standing for a set that `ground` finds none kept unevaluated in is `Ground`. -/
theorem SetRep.ground_of_ground {v : Val} {S : U} (r : SetRep M ι w K v S) (g : v.ground = true) : Ground v :=
  r.elim (·.1) fun ⟨⟨L, e⟩, _⟩ => by subst e; simp [Val.ground] at g

theorem SetRep.memRep (hι : M.Fresh ι) {v : Val} {S : U} (r : SetRep M ι w K v S) : MemRep M ι w K v S :=
  r.elim (memRep_of_rep h hι) (·.2.2.1)

omit h in
theorem SetRep.force (c : Ctx) {v : Val} {S : U} (r : SetRep M ι w K v S) : c.force v = pure v := by
  rcases r with r | ⟨⟨L, rfl⟩, hs, -⟩
  · exact force_ground c r.1
  · cases L <;> first | rfl | simp [Val.isSet] at hs

omit h in
theorem setRep_lazy {L : Lazy} {S : U} (hs : (Val.lazy L).isSet) (r : MemRep M ι w K (.lazy L) S)
    (hi : L.infinite → M.Infinite S) : SetRep M ι w K (.lazy L) S :=
  .inr ⟨⟨L, rfl⟩, hs, r, fun _ e => by cases e; exact hi⟩

omit h in
theorem SetRep.infinite {L : Lazy} {S : U} (r : SetRep M ι w K (.lazy L) S) (hi : L.infinite) : M.Infinite S := by
  rcases r with ⟨g, -⟩ | ⟨-, -, -, r⟩
  · cases g
  · exact r L rfl hi

omit h in
theorem infinite_mono {A B : U} (hA : M.Infinite A) (hAB : ∀ u, M.holds (M.mem u A) → M.holds (M.mem u B)) :
    M.Infinite B := fun n => by
  obtain ⟨l, nd, hn, hl⟩ := hA n
  exact ⟨l, nd, hn, fun u hu => hAB u (hl u hu)⟩

omit h in
/-- A set with distinct members for each number is infinite. -/
theorem infinite_of_inj {S : U} (f : _root_.Nat → U) (hf : ∀ i j, f i = f j → i = j)
    (hm : ∀ i, M.holds (M.mem (f i) S)) : M.Infinite S := fun n =>
  ⟨(List.range (n + 1)).map f, List.Pairwise.map _ (fun i j hne e => hne (hf i j e)) List.nodup_range, by simp,
    fun u hu => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hu; exact hm i⟩

theorem infinite_Nat : M.Infinite M.Nat :=
  infinite_of_inj (fun i => M.ofInt i) (fun i j e => by have := ofInt_inj h e; omega)
    fun i => (ofInt_mem_Nat h).2 (by omega)

theorem infinite_Int : M.Infinite M.Int :=
  infinite_of_inj (fun i => M.ofInt i) (fun i j e => by have := ofInt_inj h e; omega) fun i => ofInt_mem_Int h i

omit h in
theorem ofVal_nil : M.ofVal ι (.set []) = M.emptyset := by simp [enum]

/-- `Seq({})` is `{<<>>}`. -/
theorem seq_empty_rep : Rep M ι (.set [Ref.tuple []]) (M.Seq (M.ofVal ι (.set []))) := by
  have rt := rep_tuple (ι := ι) h (vs := []) (by simp)
  refine ⟨.set (by simpa using rt.1), wf_set.2 (by simpa using rt.2.1), ext h fun x => ?_⟩
  rw [ofVal_nil, holds_mem_Seq h, ofVal_set [Ref.tuple []], holds_mem_enum h, List.map_singleton, List.mem_singleton,
    ofVal_tuple h (by simp)]
  simp only [List.map_nil]
  constructor
  · rintro ⟨n, hx⟩
    obtain ⟨hf, hd, hv⟩ := (holds_mem_FuncSet h).1 hx
    cases n with
    | succ n =>
      exact absurd (hv _ ((holds_mem_seqDom h).2 ⟨0, by omega, rfl⟩)) (not_mem_empty h _)
    | zero =>
      unfold seqOf
      symm
      apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) hf
      · rw [DOMAIN_Fcn h, hd]; exact holds_eq.2 rfl
      · rw [holds_bAll, hd]
        intro z hz
        obtain ⟨i, hi, -⟩ := (holds_mem_seqDom h).1 hz
        simp at hi
  · rintro rfl
    exact ⟨0, (holds_mem_FuncSet h).2 ⟨by unfold seqOf; exact h.fcnIsAFcn _ _, by unfold seqOf; rw [DOMAIN_Fcn h]; rfl,
      fun x hx => by obtain ⟨i, hi, -⟩ := (holds_mem_seqDom h).1 hx; simp at hi⟩⟩

/-- `[{} -> B]` is `{[x \in {} |-> x]}`, the one function on `{}`. -/
theorem funSet_empty_rep {B : U} : Rep M ι (.set [.fcn []]) (M.FuncSet (M.ofVal ι (.set [])) B) := by
  refine ⟨.set (by simp; exact .fcn (by simp) (by simp) (by simp)), wf_set.2 (by simp; rw [Wf]; simp), ext h fun x => ?_⟩
  rw [ofVal_nil, holds_mem_FuncSet h, ofVal_set [Val.fcn []], holds_mem_enum h, List.map_singleton,
    List.mem_singleton]
  constructor
  · rintro ⟨hf, hd, -⟩
    rw [ofVal_fcn]
    symm
    apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) hf
    · rw [DOMAIN_Fcn h, hd]; exact holds_eq.2 rfl
    · rw [holds_bAll, hd]; intro z hz; exact absurd hz (not_mem_empty h z)
  · rintro rfl
    rw [ofVal_fcn]
    exact ⟨h.fcnIsAFcn _ _, by rw [DOMAIN_Fcn h]; rfl, fun z hz => absurd hz (not_mem_empty h z)⟩

/-- `[A -> {}]` of a set not empty is empty. -/
theorem funSet_none_rep {a : Val} {ks : List Val} (ha : a ∈ ks) {B : U} (hB : B = M.emptyset) :
    Rep M ι (.set []) (M.FuncSet (M.ofVal ι (.set ks)) B) := by
  refine ⟨.set (by simp), wf_set.2 (by simp), ext h fun x => ?_⟩
  rw [holds_mem_FuncSet h, ofVal_nil]
  simp only [iff_false_intro (not_mem_empty h x), iff_false]
  rintro ⟨-, -, hv⟩
  have := hv (M.ofVal ι a) (by rw [ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem ha)
  rw [hB] at this; exact not_mem_empty h _ this

/-! ## The operators of sets, enumerated or kept unevaluated -/

omit h in
theorem strict_SUBSET (c : Ctx) (a : Val) : c.strict "SUBSET" [a] = (match a with
    | .set l => if l.length > 16 then pure (.lazy (.subset a)) else pure (.set (subsets l))
    | _ => if a.isSet then pure (.lazy (.subset a)) else unknown "SUBSET of a value whose elements TLA⁺ leaves open") := by
  unfold Ctx.strict Ctx.strict1; rfl

omit h in
theorem strict_Seq (c : Ctx) (a : Val) : c.strict "Seq" [a] = (match a with
    | .set [] => pure (.set [Ref.tuple []])
    | _ => if a.isSet then pure (.lazy (.seq a)) else unknown "Seq of a value whose elements TLA⁺ leaves open") := by
  unfold Ctx.strict Ctx.strict1; rfl

omit h in
theorem strict_funSet (c : Ctx) (a b : Val) : c.strict "->" [a, b] = c.funSet a b := by
  unfold Ctx.strict Ctx.strict2; rfl

omit h in
theorem strict_product (c : Ctx) (vs : List Val) : c.strict "\\X" vs = Ctx.product vs := by
  unfold Ctx.strict; rfl

omit h in
theorem unknown_not_ok {α} {why : _root_.String} {r : α} : (unknown why : Ref.M α) ≠ .ok r := by
  simp [unknown, throw, throwThe, MonadExceptOf.throw]

/-- A sequence of elements of `S` is in `Seq(S)`. -/
theorem seqOf_mem_Seq {l : List U} {S : U} (hl : ∀ u ∈ l, M.holds (M.mem u S)) :
    M.holds (M.mem (M.seqOf l) (M.Seq S)) :=
  (holds_mem_Seq h).2 ⟨l.length, (holds_mem_FuncSet h).2 ⟨by unfold seqOf; exact h.fcnIsAFcn _ _,
    by unfold seqOf; exact DOMAIN_Fcn h _ _, fun x hx => by
      obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
      rw [seqOf_apply h hi]; exact hl _ (List.getElem_mem hi)⟩⟩

theorem infinite_union_left {A B : U} (hA : M.Infinite A) : M.Infinite (M.union A B) :=
  infinite_mono hA fun _ hu => (holds_mem_union h).2 (.inl hu)

theorem infinite_union_right {A B : U} (hB : M.Infinite B) : M.Infinite (M.union A B) :=
  infinite_mono hB fun _ hu => (holds_mem_union h).2 (.inr hu)

/-- An infinite set less a finite one is infinite. -/
theorem infinite_setminus {A : U} (l : List U) (hA : M.Infinite A) : M.Infinite (M.setminus A (M.enum l)) := fun n => by
  classical
  obtain ⟨l', nd, hn, hl⟩ := hA (n + l.length)
  refine ⟨l'.filter (fun u => decide (u ∉ l)), nd.filter _, ?_, fun u hu => ?_⟩
  · have := nd.length_le_of_subset (l₂ := l'.filter (fun u => decide (u ∉ l)) ++ l) fun u hu => by
      by_cases hul : u ∈ l
      · exact List.mem_append_right _ hul
      · exact List.mem_append_left _ (List.mem_filter.2 ⟨hu, by simpa using hul⟩)
    simp only [List.length_append] at this
    omega
  · obtain ⟨hu, hn⟩ := List.mem_filter.1 hu
    unfold setminus notin
    rw [holds_mem_subsetOf h, holds_not, holds_mem_enum h]
    exact ⟨hl u hu, by simpa using hn⟩

/-- `Seq(S)` of a set with a member is infinite: a sequence of each length. -/
theorem infinite_Seq {A x : U} (hx : M.holds (M.mem x A)) : M.Infinite (M.Seq A) :=
  infinite_of_inj (fun i => M.seqOf (List.replicate i x))
    (fun i j e => by
      have := congrArg M.Len e
      rw [Len_seqOf h, Len_seqOf h] at this
      have := ofInt_inj h this
      simp only [List.length_replicate] at this
      omega)
    fun i => seqOf_mem_Seq h fun u hu => by rw [List.eq_of_mem_replicate hu]; exact hx

/-- A product of sets with members, one infinite, is infinite. -/
theorem infinite_Product {Ss : List U} {i : _root_.Nat} (hi : i < Ss.length) (hS : M.Infinite Ss[i])
    (hne : ∀ j (hj : j < Ss.length), ∃ x, M.holds (M.mem x Ss[j])) : M.Infinite (M.Product (M.tuple Ss)) := fun n => by
  classical
  let cs : List U := List.ofFn fun j : Fin Ss.length => Classical.choose (hne j j.2)
  have hcs : cs.length = Ss.length := by simp [cs]
  have hc : ∀ j (hj : j < cs.length), M.holds (M.mem cs[j] (Ss[j]'(by omega))) := fun j hj => by
    simp only [cs, List.getElem_ofFn]; exact Classical.choose_spec (hne j _)
  let f : U → U := fun u => M.seqOf (cs.set i u)
  have hfi : ∀ u, M.fapply (f u) (M.ofInt (i + 1)) = u := fun u => by
    simp only [f]; rw [seqOf_apply h (by simp [hcs, hi])]; simp
  obtain ⟨l, nd, hn, hl⟩ := hS n
  refine ⟨l.map f, List.Pairwise.map _ (fun u v hne e => hne (by rw [← hfi u, ← hfi v, e])) nd, by simpa using hn,
    fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  rw [tuple_eq h, ← tuple_eq h, holds_mem_Product h]
  refine ⟨by simp only [f]; unfold seqOf; exact h.fcnIsAFcn _ _,
    by simp only [f]; unfold seqOf; rw [DOMAIN_Fcn h]; simp [hcs], fun j hj => ?_⟩
  simp only [f]
  rw [seqOf_apply h (by simp [hcs, hj]), List.getElem_set]
  split
  · subst_vars; exact hl v hv
  · exact hc j (by simp [hcs, hj])

theorem infinite_cup {a b : Val} {A B : U} (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B)
    (hi : (Lazy.cup a b).infinite) : M.Infinite (M.union A B) := by
  have hA : ∀ L, a = .lazy L → L.infinite → M.Infinite (M.union A B) := fun L e hL => by
    subst e; exact infinite_union_left h (ra.infinite hL)
  have hB : ∀ L, b = .lazy L → L.infinite → M.Infinite (M.union A B) := fun L e hL => by
    subst e; exact infinite_union_right h (rb.infinite hL)
  cases a <;> cases b <;> simp only [Lazy.infinite, Bool.or_eq_true] at hi
  all_goals first
    | exact hA _ rfl hi | exact hB _ rfl hi
    | (rcases hi with hi | hi <;> first | exact hA _ rfl hi | exact hB _ rfl hi)

omit h in
/-- What `manyProduct` asks of the factors: one `Nat`, `Int` or `STRING`,
each that or enumerated with a member. -/
theorem manyProduct_parts {vs : List Val} (hm : manyProduct vs) :
    (∃ i, ∃ hi : i < vs.length, vs[i] = .lazy .nat ∨ vs[i] = .lazy .int ∨ vs[i] = .lazy .string) ∧
    ∀ i (hi : i < vs.length), (vs[i] = .lazy .nat ∨ vs[i] = .lazy .int ∨ vs[i] = .lazy .string) ∨
      ∃ y l, vs[i] = .set (y :: l) := by
  unfold manyProduct at hm
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at hm
  obtain ⟨⟨f, hf, hmf⟩, hall⟩ := hm
  refine ⟨?_, fun j hj => ?_⟩
  · obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hf
    refine ⟨i, hi, ?_⟩
    rw [e]; clear e hall hf
    cases f with
    | lazy L => cases L <;> simp at hmf ⊢
    | _ => simp at hmf
  · have := hall vs[j] (List.getElem_mem hj)
    generalize vs[j] = f at this ⊢
    clear hall hf hmf
    cases f with
    | lazy L => cases L <;> simp at this ⊢
    | set l => cases l <;> simp at this ⊢
    | _ => simp at this

theorem infinite_of_manyProduct {vs : List Val} {Ss : List U} (hl : vs.length = Ss.length)
    (rs : ∀ i (h1 : i < vs.length) (h2 : i < Ss.length), SetRep M ι w K vs[i] Ss[i])
    (hm : manyProduct vs) : M.Infinite (M.Product (M.tuple Ss)) := by
  obtain ⟨⟨i, hi, hiv⟩, hall⟩ := manyProduct_parts hm
  have inf : ∀ j (h1 : j < vs.length) (h2 : j < Ss.length),
      (vs[j] = .lazy .nat ∨ vs[j] = .lazy .int ∨ vs[j] = .lazy .string) → M.Infinite Ss[j] := fun j h1 h2 hj => by
    have r := rs j h1 h2
    rcases hj with e | e | e <;> rw [e] at r <;> exact r.infinite rfl
  refine infinite_Product h (by omega) (inf i hi (by omega) hiv) fun j hj => ?_
  rcases hall j (by omega) with hj' | ⟨y, l, e⟩
  · obtain ⟨l, -, hn, hl'⟩ := inf j (by omega) hj hj' 0
    exact ⟨l[0], hl' _ (List.getElem_mem hn)⟩
  · have r := rs j (by omega) hj
    rw [e] at r
    rcases r with ⟨-, -, e2⟩ | ⟨⟨_, e'⟩, -⟩
    · exact ⟨M.ofVal ι y, by rw [e2, ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem (List.mem_cons_self ..)⟩
    · cases e'

theorem cup_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\cup" [a, b] = .ok r) :
    SetRep M ι w (K + 1) r (M.union A B) := by
  replace e : (tie Oracle.exec w k).strict2 "\\cup" a b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  have lazy : (∀ x y, a = .set x → b = .set y → False) → SetRep M ι w (K + 1) r (M.union A B) := fun hn => by
    rw [strict2_cup] at e
    split at e
    · exact (hn _ _ rfl rfl).elim
    · split at e
      · cases e; exact setRep_lazy rfl (memRep_cup h (ra.memRep h hι) (rb.memRep h hι)) (infinite_cup h ra rb)
      · exact absurd e unknown_not_ok
  rcases ra with ra | ⟨⟨L, rfl⟩, -, -⟩
  · rcases rb with rb | ⟨⟨L', rfl⟩, -, -⟩
    · obtain ⟨-, -, rfl⟩ := id ra
      obtain ⟨-, -, rfl⟩ := id rb
      exact .inl (cup_rep h hι rfl ra rb e)
    · exact lazy fun _ _ _ hb => by cases hb
  · exact lazy fun _ _ ha _ => by cases ha

theorem cap_setRep (hι : M.Fresh ι) {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\cap" [a, b] = .ok r) :
    SetRep M ι w (K + 1) r (M.inter A B) := by
  replace e : (tie Oracle.exec w k).strict2 "\\cap" a b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  have ma := ra.memRep h hι
  have mb := rb.memRep h hι
  -- of an enumerated set `x` standing for `X`, those members of `D` too
  have filt : ∀ {x : List Val} {d : Val} {X D : U}, Rep M ι (.set x) X → MemRep M ι w K d D →
      (do (tie Oracle.exec w k).mkSet (← x.filterM ((tie Oracle.exec w k).mem · d))) = .ok r →
      Rep M ι r (M.subsetOf X fun z => M.mem z D) := fun rx md e => by
    obtain ⟨gx, wx, rfl⟩ := rx
    have hx : ∀ v ∈ _, Ground v ∧ M.Wf ι v := fun v hv => by
      cases gx with | set g => exact ⟨g v hv, wf_set.1 wx v hv⟩
    obtain ⟨l, el, e⟩ := bind_ok e
    rw [ofVal_set]
    exact filter_set_rep h hι rfl hx (fun v hv t et => (md k hk v t (hx v hv).1 (hx v hv).2 et).symm) el e
  rw [strict2_cap] at e
  split at e
  · rcases ra with ra | ⟨⟨L, hL⟩, -⟩
    · exact .inl (filt ra mb e)
    · cases hL
  · rcases rb with rb | ⟨⟨L, hL⟩, -⟩
    · have := filt rb ma e
      refine .inl ⟨this.1, this.2.1, ?_⟩
      rw [← this.2.2]
      apply ext h; intro z
      unfold inter
      rw [holds_mem_subsetOf h, holds_mem_subsetOf h, and_comm]
    · cases hL
  · split at e
    · cases e; exact setRep_lazy rfl (memRep_cap h ma mb) fun e => by cases a <;> simp [Lazy.infinite] at e
    · exact absurd e unknown_not_ok

theorem setminus_setRep (hι : M.Fresh ι) {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "\\" [a, b] = .ok r) :
    SetRep M ι w (K + 1) r (M.setminus A B) := by
  replace e : (tie Oracle.exec w k).strict2 "\\" a b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  have mb := rb.memRep h hι
  rw [strict2_setminus] at e
  split at e
  · rcases ra with ⟨gx, wx, rfl⟩ | ⟨⟨L, hL⟩, -⟩
    · have hx : ∀ v ∈ _, Ground v ∧ M.Wf ι v := fun v hv => by
        cases gx with | set g => exact ⟨g v hv, wf_set.1 wx v hv⟩
      split at e
      · exact absurd e unknown_not_ok
      obtain ⟨l, el, e⟩ := bind_ok e
      refine .inl ?_
      unfold setminus
      rw [ofVal_set]
      exact filter_set_rep h hι rfl (P := fun z => M.notin z B) hx (fun v hv t et => by
        obtain ⟨t', et', rfl⟩ := bool_map_not_ok' et
        have := mb k hk v t' (hx v hv).1 (hx v hv).2 et'
        unfold notin
        rw [holds_not, ← this]; cases t' <;> simp) el e
    · cases hL
  · split at e
    · cases e
      refine setRep_lazy rfl (memRep_diff h (ra.memRep h hι) mb) fun hi => ?_
      cases a <;> try (simp [Lazy.infinite] at hi; done)
      cases b <;> try (simp [Lazy.infinite] at hi; done)
      simp only [Lazy.infinite] at hi
      rcases rb with ⟨-, -, rfl⟩ | ⟨⟨_, e⟩, -⟩
      · rw [ofVal_set]; exact infinite_setminus h _ (ra.infinite hi)
      · cases e
    · exact absurd e unknown_not_ok

theorem subset_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a r : Val} {A : U}
    (ra : SetRep M ι w K a A) (e : (tie Oracle.exec w k).strict "SUBSET" [a] = .ok r) :
    SetRep M ι w (K + 1) r (M.SUBSET A) := by
  rw [strict_SUBSET] at e
  have lazy : a.isSet → r = .lazy (.subset a) → SetRep M ι w (K + 1) r (M.SUBSET A) := fun hs hr => by
    subst hr; exact setRep_lazy rfl (memRep_subset h (ra.memRep h hι)) fun e => by simp [Lazy.infinite] at e
  rcases ra with ra | ⟨⟨L, rfl⟩, hs, _⟩
  · obtain ⟨ga, wa, rfl⟩ := ra
    cases ga with
    | @set l gl =>
      simp only at e
      split at e
      · cases e; exact lazy rfl rfl
      · cases e; exact .inl (subsets_rep h fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩)
    | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e
  · simp only [hs, ↓reduceIte] at e; cases e; exact lazy hs rfl

theorem seq_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a r : Val} {A : U}
    (ra : SetRep M ι w K a A) (e : (tie Oracle.exec w k).strict "Seq" [a] = .ok r) :
    SetRep M ι w (K + 1) r (M.Seq A) := by
  rw [strict_Seq] at e
  split at e
  · cases e
    rcases ra with ra | ⟨⟨L, hL⟩, -, -⟩
    · rw [ra.2.2]; exact .inl (seq_empty_rep h)
    · cases hL
  · split at e
    · cases e
      refine setRep_lazy rfl (memRep_seq h (ra.memRep h hι)) fun hi => ?_
      cases a with
      | set l =>
        cases l with
        | nil => simp [Lazy.infinite] at hi
        | cons y l =>
          rcases ra with ⟨-, -, rfl⟩ | ⟨⟨_, e⟩, -⟩
          · exact infinite_Seq h (x := M.ofVal ι y)
              (by rw [ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem (List.mem_cons_self ..))
          · cases e
      | _ => simp [Lazy.infinite] at hi
    · exact absurd e unknown_not_ok

omit h in
theorem SetRep.rep_of_set {l : List Val} {S : U} (r : SetRep M ι w K (.set l) S) : Rep M ι (.set l) S :=
  r.resolve_right fun ⟨⟨_, e⟩, _⟩ => nomatch e

theorem product_setRep (hι : M.Fresh ι) {vs : List Val} {Ss : List U}
    (hl : vs.length = Ss.length) (rs : ∀ i (h1 : i < vs.length) (h2 : i < Ss.length), SetRep M ι w K vs[i] Ss[i])
    {r : Val} (e : Ctx.product vs = .ok r) : SetRep M ι w (K + 1) r (M.Product (M.tuple Ss)) := by
  unfold Ctx.product at e
  have lazy : r = .lazy (.product vs) → SetRep M ι w (K + 1) r (M.Product (M.tuple Ss)) := fun hr => by
    subst hr; exact setRep_lazy rfl (memRep_product h hl fun i h1 h2 => (rs i h1 h2).memRep h hι)
      (infinite_of_manyProduct h hl rs)
  split at e
  · exact absurd e unknown_not_ok
  split at e
  · rename_i hany
    cases e
    obtain ⟨v, hv, hv'⟩ := List.any_eq_true.1 hany
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hv0 : vs[i] = .set [] := by revert hv'; split <;> simp_all
    have r0 := rs i hi (by omega)
    rw [hv0] at r0
    have e0 := r0.rep_of_set.2.2
    rw [ofVal_nil] at e0
    refine .inl ⟨.set (by simp), wf_set.2 (by simp), ?_⟩
    rw [ofVal_nil, product_empty h ⟨i, by omega, e0⟩]
  split at e
  · rename_i ls hls
    have hlen := (option_mapM_some hls).1
    have hS : Ss = ls.map fun l => M.ofVal ι (.set l) := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      have hi := option_mapM_get hls i (by omega) (by simpa using h2)
      have r0 := rs i (by omega) h1
      have hv : vs[i] = .set ls[i] := by
        revert hi; cases vs[i] <;> simp [setList]
      rw [hv] at r0
      rw [List.getElem_map, r0.rep_of_set.2.2]
    have gl : ∀ l ∈ ls, ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun l hl' u hu => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl'
      have hi' := option_mapM_get hls i (by omega) hi
      have r0 := rs i (by omega) (by omega)
      have hv : vs[i] = .set ls[i] := by
        revert hi'; cases vs[i] <;> simp [setList]
      rw [hv] at r0
      obtain ⟨g, w', -⟩ := r0.rep_of_set
      exact ⟨by cases g with | set g => exact g u hu, wf_set.1 w' u hu⟩
    split at e
    · rename_i ts ht
      cases e; rw [hS]; exact .inl (tuples_rep h gl ht)
    · cases e; exact lazy rfl
  · cases e; exact lazy rfl

omit h in
/-- Factors each enumerated: their elements, and the sets they stand for. -/
theorem setList_reps {vs : List Val} {Ss : List U} (hl : vs.length = Ss.length)
    (rs : ∀ i (h1 : i < vs.length) (h2 : i < Ss.length), SetRep M ι w K vs[i] Ss[i])
    {ls : List (List Val)} (hls : vs.mapM setList = some ls) :
    Ss = ls.map (fun l => M.ofVal ι (.set l)) ∧ ∀ l ∈ ls, ∀ u ∈ l, Ground u ∧ M.Wf ι u := by
  have hlen := (option_mapM_some hls).1
  have at_ : ∀ i (h1 : i < ls.length), Rep M ι (.set ls[i]) (Ss[i]'(by omega)) := fun i h1 => by
    have hi := option_mapM_get hls i (by omega) h1
    have r0 := rs i (by omega) (by omega)
    have hv : vs[i] = .set ls[i] := by revert hi; cases vs[i] <;> simp [setList]
    rw [hv] at r0; exact r0.rep_of_set
  refine ⟨List.ext_getElem (by simp; omega) fun i h1 h2 => ?_, fun l hl' u hu => ?_⟩
  · rw [List.getElem_map, (at_ i (by simpa using h2)).2.2]
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl'
    obtain ⟨g, w', -⟩ := at_ i hi
    exact ⟨by cases g with | set g => exact g u hu, wf_set.1 w' u hu⟩

/-- A record set with an empty field set is empty. -/
theorem enumFuncSet_empty {ks Ss : List U} (hl : ks.length = Ss.length)
    (he : ∃ i, ∃ hi : i < Ss.length, Ss[i] = M.emptyset) :
    M.EnumFuncSet (M.tuple ks) (M.tuple Ss) = M.emptyset := by
  refine ext h fun x => ?_
  rw [holds_mem_EnumFuncSet h hl]
  obtain ⟨i, hi, e⟩ := he
  simp only [iff_false_intro (not_mem_empty h x), iff_false]
  rintro ⟨-, -, hall⟩
  exact not_mem_empty h _ (e ▸ hall i (by omega) hi)

theorem recordSet_setRep (hι : M.Fresh ι) {fields : List (_root_.String × Val)} {Ss : List U}
    (hl : fields.length = Ss.length)
    (rs : ∀ i (h1 : i < fields.length) (h2 : i < Ss.length), SetRep M ι w K fields[i].2 Ss[i])
    {r : Val} (e : Ctx.recordSet fields = .ok r) :
    SetRep M ι w (K + 1) r (M.EnumFuncSet (M.tuple (fields.map fun f => M.str f.1)) (M.tuple Ss)) := by
  unfold Ctx.recordSet at e
  split at e
  · simp [undef, throw, throwThe, MonadExceptOf.throw] at e
  rename_i hnd
  have hn : (fields.map Prod.fst).Nodup := by simpa using hnd
  obtain ⟨p, ep, e⟩ := bind_ok e
  have lazy : r = .lazy (.recordSet fields) →
      SetRep M ι w (K + 1) r (M.EnumFuncSet (M.tuple (fields.map fun f => M.str f.1)) (M.tuple Ss)) := fun hr => by
    subst hr; exact setRep_lazy rfl (memRep_recordSet h hι hl fun i h1 h2 => (rs i h1 h2).memRep h hι)
      fun e => by simp [Lazy.infinite] at e
  have vl : (fields.map Prod.snd).length = Ss.length := by simpa using hl
  have vrs : ∀ i (h1 : i < (fields.map Prod.snd).length) (h2 : i < Ss.length),
      SetRep M ι w K (fields.map Prod.snd)[i] Ss[i] := fun i h1 h2 => by
    rw [List.getElem_map]; exact rs i (by simpa using h1) h2
  have hks : (fields.map fun f => M.str f.1).length = Ss.length := by simpa using hl
  unfold Ctx.product at ep
  split at ep
  · exact absurd ep unknown_not_ok
  split at ep
  · rename_i hany
    cases ep
    cases e
    obtain ⟨v, hv, hv'⟩ := List.any_eq_true.1 hany
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hv0 : (fields.map Prod.snd)[i] = .set [] := by revert hv'; split <;> simp_all
    have r0 := vrs i hi (by omega)
    rw [hv0] at r0
    have e0 := r0.rep_of_set.2.2
    rw [ofVal_nil] at e0
    refine .inl ⟨.set (by simp), wf_set.2 (by simp), ?_⟩
    rw [List.map_nil, ofVal_nil, enumFuncSet_empty h hks ⟨i, by omega, e0⟩]
  split at ep
  · rename_i ls hls
    obtain ⟨hS, gl⟩ := setList_reps vl vrs hls
    have hlen : (fields.map Prod.fst).length = ls.length := by
      have := (option_mapM_some hls).1; simp at this ⊢; omega
    split at ep
    · rename_i ts ht
      cases ep
      cases e
      have mt := mem_tuples ht
      have target := records_rep (ι := ι) h hn hlen gl ht
      rw [← hS, show ((fields.map Prod.fst).map M.str) = (fields.map fun f => M.str f.1) by simp] at target
      refine cast (congrArg (fun l => SetRep M ι w (K + 1) (.set l) _) ?_) (Or.inl target)
      simp only [List.map_map]
      refine List.map_congr_left fun t ht' => ?_
      have tl := ((mem_tuples ht t).1 ht').1
      simp only [Function.comp, Ref.tuple]
      rw [List.map_snd_zip (by simp)]
      rfl
    · cases ep; cases e; exact lazy rfl
  · cases ep; cases e; exact lazy rfl

/-- `A \subseteq S` of an enumerated `A`, as `\in` answers of `S`. -/
theorem subseteq_memRep {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U} (ra : Rep M ι a A) (rb : MemRep M ι w K b B)
    (e : (tie Oracle.exec w k).strict "\\subseteq" [a, b] = .ok r) : Rep M ι r (M.subset A B) := by
  have e' : (tie Oracle.exec w k).strict2 "\\subseteq" a b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  rw [strict2_subseteq] at e'
  obtain ⟨t, et, rfl⟩ := bool_map_ok e'
  obtain ⟨ga, wa, rfl⟩ := ra
  show Rep M ι _ (M.bAll _ _)
  refine rep_of_holds isBool_All ?_
  cases ga with
  | @set l gl =>
    unfold Ctx.all at et
    rw [all_memRep rb hk (fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩) et, holds_bAll, ofVal_set]
    simp only [holds_mem_enum h, List.mem_map]
    constructor
    · intro hl u hu; exact hl _ ⟨u, hu, rfl⟩
    · rintro hx x ⟨u, hu, rfl⟩; exact hx u hu
  | _ => simp [Ctx.all, unknown, throw, throwThe, MonadExceptOf.throw] at et

/-- `a \subseteq b` of `a` a set kept unevaluated is `unknown`: ref enumerates no such set. -/
theorem subseteq_setRep {k : _root_.Nat} (hk : k ≤ K) {a b r : Val} {A B : U} (hι : M.Fresh ι)
    (ra : SetRep M ι w K a A) (rb : MemRep M ι w K b B)
    (e : (tie Oracle.exec w k).strict "\\subseteq" [a, b] = .ok r) : Rep M ι r (M.subset A B) := by
  rcases ra with ra | ⟨⟨L, rfl⟩, -, -⟩
  · exact subseteq_memRep h hk ra rb e
  have e' : (tie Oracle.exec w k).strict2 "\\subseteq" (.lazy L) b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  rw [strict2_subseteq] at e'
  obtain ⟨t, et, -⟩ := bool_map_ok e'
  cases L <;> simp [Ctx.all, tie, Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw] at et

/-! ## Cardinality -/

omit h in
theorem strict1_card_set (c : Ctx) (l : List Val) : c.strict1 "Cardinality" (.set l) = (do
    let m ← c.distinct l
    let _ ← m.mapM fun u => c.eq u u
    pure (.int m.length)) := by unfold Ctx.strict1; rfl

omit h in
theorem strict1_card_other (c : Ctx) (v : Val) (h1 : ∀ l, v ≠ .set l) (h2 : ∀ L, v ≠ .lazy L) :
    c.strict1 "Cardinality" v = undef "Cardinality of a value that is not a set" := by
  cases v <;> first | (unfold Ctx.strict1; rfl) | exact absurd rfl (h1 _) | exact absurd rfl (h2 _)

/-- `Cardinality(S)` of an enumerated `S`: its distinct elements' number,
as FiniteSets defines it in every model. -/
theorem card_rep (hι : M.Fresh ι) {k : _root_.Nat} {a r : Val} {A : U} (ra : Rep M ι a A)
    (e : (tie Oracle.exec w k).strict "Cardinality" [a] = .ok r) : Rep M ι r (M.cardOf A) := by
  have e' : (tie Oracle.exec w k).strict1 "Cardinality" a = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  obtain ⟨ga, wa, rfl⟩ := ra
  cases ga with
  | @set l gl =>
    rw [strict1_card_set] at e'
    obtain ⟨m, em, e'⟩ := bind_ok e'
    obtain ⟨_, -, e'⟩ := bind_ok e'
    cases e'
    have gk : ∀ u ∈ l, Ground u ∧ M.Wf ι u := fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩
    rw [distinct_eq] at em
    have ⟨c1, c2⟩ := distinct_rep h hι rfl l [] m (by simpa using gk) em
    have c1 : ∀ u ∈ m, u ∈ l := fun u hu => (c1 u hu).resolve_left (by simp)
    have nd := distinct_nodup h hι l [] m (by simpa using gk) (by simp) em
    have hA : M.ofVal ι (.set l) = M.enum (m.map (M.ofVal ι)) := by
      rw [ofVal_set, enum_eq_iff h]; intro z; simp only [List.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩; obtain ⟨u, hu, e⟩ := c2 v (by simpa using hv); exact ⟨u, hu, e.symm⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, c1 u hu, rfl⟩
    rw [hA, card_enum h nd, List.length_map]
    exact rep_int _
  | _ => rw [strict1_card_other _ _ (by nofun) (by nofun)] at e'; simp [undef, throw, throwThe, MonadExceptOf.throw] at e'

/-! ## `^` -/

omit h in
theorem strict2_pow (c : Ctx) (a b : Val) : c.strict2 "^" a b =
    (do (fun x y => (if powTooLarge x y then unknown "a power too large to compute"
            else if y > 0 || (y == 0 && x != 0) then pure (.int (ipow x y.toNat))
            else if x == 1 || x == -1 then pure (.int (ipow x y.natAbs))
            else if x == 0 then undef "0 ^ b for b <= 0, outside ^'s domain"
            else unknown "a negative power, a real number that is not an integer" : Ref.M Val))
          (← asInt a) (← asInt b)) := by unfold Ctx.strict2; rfl

/-- `a ^ b` of integers, where ref answers, as the prelude defines it. -/
theorem pow_rep {k : _root_.Nat} {a b r : Val} {A B : U} (ra : Rep M ι a A) (rb : Rep M ι b B)
    (e : (tie Oracle.exec w k).strict "^" [a, b] = .ok r) : Rep M ι r (M.powOf A B) := by
  have e' : (tie Oracle.exec w k).strict2 "^" a b = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  rw [strict2_pow] at e'
  obtain ⟨x, y, rfl, rfl, e2⟩ := ints_ok e'
  obtain ⟨-, -, rfl⟩ := ra
  obtain ⟨-, -, rfl⟩ := rb
  rw [ofVal_int, ofVal_int]
  split at e2
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e2
  split at e2
  · rename_i hc
    cases e2
    rw [ipow_eq, powOf_ofInt h (by simp at hc; omega)]; exact rep_int _
  split at e2
  · rename_i hc0 hc
    cases e2
    have hx : x = 1 ∨ x = -1 := by simpa using hc
    have hy : y < 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
        not_or, not_and] at hc0
      rcases hx with rfl | rfl <;> omega
    rw [ipow_eq, powOf_ofInt_neg h hy hx]; exact rep_int _
  split at e2 <;> simp [undef, unknown, throw, throwThe, MonadExceptOf.throw] at e2

/-! ## `STRING` -/

/-- A pair of nibbles is a character. -/
theorem char_mem_Char {a b : _root_.Nat} (ha : a < 16) (hb : b < 16) :
    M.holds (M.mem (M.char (M.numeral a) (M.numeral b)) M.Char) := by
  have nib : ∀ {k : _root_.Nat}, k < 16 → M.holds (M.mem (M.numeral k) M.Nibble) := fun hk =>
    (holds_mem_enum h).2 (List.mem_map.2 ⟨_, List.mem_range.2 hk, rfl⟩)
  unfold Char prod
  rw [holds_mem_setOfAll h]
  refine ⟨M.tuple [M.numeral a, M.numeral b], (holds_mem_Product h).2 ⟨?_, ?_, fun i hi => ?_⟩, ?_⟩
  · rw [tuple_eq h]; unfold seqOf; exact h.fcnIsAFcn _ _
  · rw [tuple_eq h]; unfold seqOf; exact DOMAIN_Fcn h _ _
  · rw [tuple_eq h, seqOf_apply h (show i < [M.numeral a, M.numeral b].length from hi)]
    match i, hi with
    | 0, _ => exact nib ha
    | 1, _ => exact nib hb
  · rw [tuple_eq h, one_eq h, show M.numeral 2 = M.ofInt (((1 : _root_.Nat) : _root_.Int) + 1) from rfl,
      show M.ofInt 1 = M.ofInt (((0 : _root_.Nat) : _root_.Int) + 1) from rfl,
      seqOf_apply h (show 0 < 2 by decide), seqOf_apply h (show 1 < 2 by decide)]
    rfl

/-- A string of bytes is in `STRING`. -/
theorem str_mem_String {t : _root_.String} (ht : ∀ ch ∈ t.toList, ch.toNat < 256) :
    M.holds (M.mem (M.str t) M.String) := by
  unfold String str
  rw [tuple_eq h]
  refine seqOf_mem_Seq h fun u hu => ?_
  obtain ⟨ch, hc, rfl⟩ := List.mem_map.1 hu
  have := ht ch hc
  exact char_mem_Char h (by omega) (Nat.mod_lt _ (by decide))

theorem ofVal_empty_seq : M.ofVal ι (.fcn []) = M.seqOf [] := by
  have := enum_seqDom (M := M) h 0
  simp only [List.range_zero, List.map_nil] at this
  rw [ofVal_fcn]; unfold seqOf seqGraph; simp [this]

theorem memRep_string : MemRep M ι w K (.lazy .string) M.String := fun n _ a r ga _ e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases ga with
    | str t =>
      simp only at e
      split at e
      · rename_i ht
        simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
        simp only [ofVal_str, true_iff]
        exact str_mem_String h fun ch hc => by simpa using List.all_eq_true.1 ht ch hc
      · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
    | @fcn g _ _ _ =>
      match g, e with
      | [], e =>
        simp only [pure, Except.pure, Except.ok.injEq] at e; subst e
        rw [ofVal_empty_seq h]; simp only [true_iff]
        exact seqOf_mem_Seq h nofun
      | _ :: _, e => simp only [Val.isFcn, ↓reduceIte] at e; exact absurd (soft_ok e) apart_not_ok
    | _ => exact absurd e apart_not_ok

theorem infinite_String : M.Infinite M.String :=
  infinite_of_inj (fun i => M.str (String.ofList (List.replicate i 'a')))
    (fun i j e => by
      have := congrArg (fun t => t.toList.length) (str_inj h e)
      simpa using this)
    fun i => str_mem_String h fun ch hc => by
      have : ch = 'a' := List.eq_of_mem_replicate (by simpa using hc)
      subst this; decide

/-! ## `IsFiniteSet` -/

/-- `IsFiniteSet(S)`, as FiniteSets defines it: some sequence of `S`'s
elements has each. -/
noncomputable def isFiniteOf (M : Model U) (S : U) : U :=
  M.bEx (M.Seq S) fun sq => M.bAll S fun s => M.bEx (M.intvl (M.ofInt 1) (M.Len sq)) fun n => M.eq (M.fapply sq n) s

/-- A set of a list's elements is finite: the list, as a sequence, has
each. -/
theorem isFinite_enum (l : List U) : M.holds (M.isFiniteOf (M.enum l)) := by
  unfold isFiniteOf
  rw [holds_bEx]
  refine ⟨M.seqOf l, seqOf_mem_Seq h fun u hu => (holds_mem_enum h).2 hu, ?_⟩
  rw [holds_bAll]
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((holds_mem_enum h).1 hs)
  rw [holds_bEx]
  refine ⟨M.ofInt (i + 1), ?_, by rw [seqOf_apply h hi]; exact holds_eq.2 rfl⟩
  rw [Len_seqOf h, ← one_eq h]; exact (holds_mem_seqDom h).2 ⟨i, hi, rfl⟩

/-- An infinite set is not finite: a sequence of length `n` has at most
`n` of its members. -/
theorem not_isFinite {S : U} (hS : M.Infinite S) : ¬ M.holds (M.isFiniteOf S) := by
  unfold isFiniteOf
  rw [holds_bEx]
  rintro ⟨sq, hsq, hall⟩
  obtain ⟨n, hf⟩ := (holds_mem_Seq h).1 hsq
  obtain ⟨-, hd, -⟩ := (holds_mem_FuncSet h).1 hf
  obtain ⟨l, nd, hn, hl⟩ := hS n
  have := nd.length_le_of_subset (l₂ := (List.range n).map fun (i : _root_.Nat) => M.fapply sq (M.ofInt ((i : _root_.Int) + 1))) fun u hu => by
    have hu := (holds_bAll.1 hall) u (hl u hu)
    obtain ⟨k, hk, he⟩ := holds_bEx.1 hu
    rw [Len_of_DOMAIN h hd, ← one_eq h, holds_mem_seqDom h] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    exact List.mem_map.2 ⟨i, List.mem_range.2 hi, holds_eq.1 he⟩
  simp only [List.length_map, List.length_range] at this
  omega

/-- `IsFiniteSet(S)` of an enumerated `S`: TRUE, in every model. -/
theorem isFinite_rep {k : _root_.Nat} {a r : Val} {A : U} (ra : Rep M ι a A)
    (e : (tie Oracle.exec w k).strict "IsFiniteSet" [a] = .ok r) : Rep M ι r (M.isFiniteOf A) := by
  have e' : (tie Oracle.exec w k).strict1 "IsFiniteSet" a = .ok r := by rw [← e]; unfold Ctx.strict; rfl
  obtain ⟨ga, wa, rfl⟩ := ra
  cases ga with
  | @set l gl =>
    have : (tie Oracle.exec w k).strict1 "IsFiniteSet" (.set l) = .ok (.bool true) := by unfold Ctx.strict1; rfl
    rw [this] at e'; cases e'
    refine rep_of_holds (by unfold isFiniteOf bEx; exact isBool_Ex) ?_
    rw [ofVal_set]; simp only [iff_true]; exact isFinite_enum h _
  | _ => unfold Ctx.strict1 at e'; simp [boolean, undef, throw, throwThe, MonadExceptOf.throw] at e'


/-! ## `UNION` of a set of sets kept unevaluated -/

omit h in
/-- Values, each standing for a set, of the members of a set of sets `X`:
each value for one of them, and each of them stood for by one. -/
def SetsRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (vs : List Val) (X : U) : Prop :=
  (∀ v ∈ vs, ∃ Y, M.holds (M.mem Y X) ∧ SetRep M ι w K v Y) ∧ ∀ Y, M.holds (M.mem Y X) → ∃ v ∈ vs, SetRep M ι w K v Y

/-- A set of values standing for sets, none kept unevaluated, is the set of their sets. -/
theorem SetsRep.rep_of_ground {out : List Val} {X : U}
    (rs : SetsRep M ι w K out X) (g : Ground (.set out)) : Rep M ι (.set out) X := by
  cases g with
  | set gu =>
  have rep : ∀ u ∈ out, ∃ Y, M.holds (M.mem Y X) ∧ Rep M ι u Y := fun u hu => by
    obtain ⟨Y, hY, r⟩ := rs.1 u hu
    exact ⟨Y, hY, r.rep_of_ground (gu u hu)⟩
  refine ⟨.set gu, wf_set.2 fun u hu => ?_, ?_⟩
  · obtain ⟨Y, -, r⟩ := rep u hu
    exact r.2.1
  · rw [ofVal_set]
    refine ext h fun z => ?_
    rw [holds_mem_enum h]
    constructor
    · intro hz
      obtain ⟨u, hu, r⟩ := rs.2 z hz
      exact List.mem_map.2 ⟨u, hu, ((r.rep_of_ground (gu u hu)).2.2).symm⟩
    · intro hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨Y, hY, r⟩ := rep u hu
      rw [← r.2.2]
      exact hY

theorem memRep_union (hι : M.Fresh ι) {vs : List Val} {X : U} (r : SetsRep M ι w K vs X) :
    MemRep M ι w (K + 1) (.lazy (.union vs)) (M.UNION X) := fun n hn z t gz wz e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rw [holds_mem_UNION h]
    cases t with
    | true =>
      simp only [true_iff]
      obtain ⟨m, hm, em⟩ := anyOf_true e
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      obtain ⟨Y, hY, rv⟩ := r.1 v hv
      exact ⟨Y, hY, ((rv.memRep h hι) k (by omega) z true gz wz em).1 rfl⟩
    | false =>
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro Y hY hz
      obtain ⟨v, hv, rv⟩ := r.2 Y hY
      have ev := anyOf_false e _ (List.mem_map_of_mem (f := (tie Oracle.exec w k).mem z) hv)
      exact absurd (((rv.memRep h hι) k (by omega) z false gz wz ev).2 hz) (by simp)

omit h in
/-- What `distinct` keeps: values of the list, each of those before it,
and of every value it drops, one `=` finds equal to it. -/
theorem distinct_cover (c : Ctx) : ∀ (vs acc out : List Val),
    vs.foldlM (fun out v => distinctStep c out v) acc = .ok out →
    (∀ u ∈ out, u ∈ acc ∨ u ∈ vs) ∧ (∀ v ∈ acc, v ∈ out) ∧ ∀ v ∈ vs, v ∈ out ∨ ∃ u ∈ out, c.eq v u = .ok true
  | [], acc, out, e => by
    cases e; exact ⟨fun u hu => .inl hu, fun v hv => hv, fun v hv => nomatch hv⟩
  | v :: vs, acc, out, e => by
    rw [List.foldlM_cons] at e
    rcases es' : distinctStep c acc v with _ | acc'
    · rw [es'] at e; cases e
    rw [es'] at e; simp only [bind, Except.bind] at e
    unfold distinctStep at es'
    rcases es : settle (anyOf (acc.map (c.eq v))) with _ | b
    · simp [es, bind, Except.bind] at es'
    simp only [es, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at es'
    subst es'
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at e
      have ih := distinct_cover c vs (acc ++ [v]) out e
      refine ⟨fun u hu => ?_, fun u hu => ih.2.1 u (by simp [hu]), fun u hu => ?_⟩
      · rcases ih.1 u hu with h1 | h1
        · simp at h1; rcases h1 with h1 | rfl
          · exact .inl h1
          · exact .inr (.head _)
        · exact .inr (.tail _ h1)
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact .inl (ih.2.1 u (by simp))
        · exact ih.2.2 u hu
    · simp only [↓reduceIte] at e
      have ih := distinct_cover c vs acc out e
      refine ⟨fun u hu => (ih.1 u hu).imp id (.tail _), ih.2.1, fun u hu => ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · obtain ⟨m, hm, em⟩ := anyOf_true (settle_ok es)
        obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hm
        exact .inr ⟨u', ih.2.1 u' hu', em⟩
      · exact ih.2.2 u hu

omit h in
/-- Under `exec`, a value with nothing kept unevaluated is never equal to a
lazy set. -/
theorem equal_ground_lazy {k : _root_.Nat} {a : Val} (ga : Ground a) {L : Lazy} (hs : (Val.lazy L).isSet) :
    (tie Oracle.exec w k).equal a (.lazy L) ≠ .ok true ∧ (tie Oracle.exec w k).equal (.lazy L) a ≠ .ok true := by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hf : (Val.lazy L).isFcn = false := by cases L <;> simp_all [Val.isSet, Val.isFcn]
  have hk : ∀ a b, (tie Oracle.exec w k).kinds a b ≠ .ok true := fun a b e =>
    nomatch (tie Oracle.exec w k).kinds_false (fun why r e' => apart_exec why r (hO ▸ e')) e
  cases ga <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> unfold Ctx.equal at e <;> split at e <;> (try simp_all) <;>
    split at e <;> (try exact hk _ _ e) <;> (try split at e) <;> (try split at e) <;>
    simp_all [Oracle.exec, pure, Except.pure]

omit h in
/-- Under `exec`, `=` leaves open two lazy sets. -/
theorem equal_lazy_lazy {k : _root_.Nat} {L L' : Lazy} {r : Bool} (hs : (Val.lazy L).isSet) (hs' : (Val.lazy L').isSet) :
    (tie Oracle.exec w k).equal (.lazy L) (.lazy L') ≠ .ok r := fun e => by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hf : (Val.lazy L).isFcn = false := by cases L <;> simp_all [Val.isSet, Val.isFcn]
  unfold Ctx.equal at e
  split at e <;> (try simp_all) <;> (try split at e) <;> (try split at e) <;> (try split at e) <;>
    simp_all [Oracle.exec, pure, Except.pure, unknown, throw, throwThe, MonadExceptOf.throw]

/-- A set written out is not infinite. -/
theorem not_infinite_enum (l : List U) : ¬ M.Infinite (M.enum l) := fun hi => by
  obtain ⟨l', nd, hn, hm⟩ := hi l.length
  have := nd.length_le_of_subset fun u hu => (holds_mem_enum h).1 (hm u hu)
  omega

omit h in
/-- Under `exec`, `=` finds a value apart from a lazy set only where it is
a set written out and the lazy set infinite. -/
theorem equal_lazy_false {k : _root_.Nat} {a : Val} {L : Lazy} (hs : (Val.lazy L).isSet)
    (e : (tie Oracle.exec w k).equal a (.lazy L) = .ok false ∨ (tie Oracle.exec w k).equal (.lazy L) a = .ok false) :
    (∃ x, a = .set x) ∧ L.infinite := by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hf : (Val.lazy L).isFcn = false := by cases L <;> simp_all [Val.isSet, Val.isFcn]
  have hk : ∀ (a : Val), (tie Oracle.exec w k).kinds a (.lazy L) ≠ .ok false ∧
      (tie Oracle.exec w k).kinds (.lazy L) a ≠ .ok false := by
    intro a
    constructor <;> intro e <;> unfold Ctx.kinds at e <;> rw [hO] at e <;> simp [Ctx.strDiffers, Ctx.modelApart] at e <;>
      split at e <;> simp_all [Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw]
  rcases e with e | e <;> unfold Ctx.equal at e <;> split at e <;> (try simp_all) <;> split at e <;> (try exact absurd e (hk _).1) <;> (try exact absurd e (hk _).2) <;> split at e <;> (try split at e) <;> simp_all [Oracle.exec, pure, Except.pure, unknown, throw, throwThe, MonadExceptOf.throw]


/-- Where `=` finds a set value equal to another, it stands for what the
other does: of values with nothing kept unevaluated, as every model has
them; of two kept unevaluated, `=` leaves them open. -/
theorem eq_true_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a b : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).eq a b = .ok true) :
    SetRep M ι w K b A := by
  have deep : ∀ {a b}, (tie Oracle.exec w 0).eq a b ≠ .ok true := fun e => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ra with ra | ra <;> rcases rb with rb | rb
  · obtain ⟨ga, wa, rfl⟩ := ra
    obtain ⟨gb, wb, -⟩ := rb
    exact .inl ⟨gb, wb, (eq_sound h hι w k ga gb wa wb e).1 rfl⟩
  · obtain ⟨⟨L, rfl⟩, hs, -⟩ := rb
    cases k with
    | zero => exact absurd e deep
    | succ k => exact absurd e (equal_ground_lazy ra.1 hs).1
  · obtain ⟨⟨L, rfl⟩, hs, -⟩ := ra
    cases k with
    | zero => exact absurd e deep
    | succ k => exact absurd e (equal_ground_lazy rb.1 hs).2
  · obtain ⟨⟨L, rfl⟩, hs, -⟩ := id ra
    obtain ⟨⟨L', rfl⟩, hs', -⟩ := rb
    cases k with
    | zero => exact absurd e deep
    | succ k => exact absurd e (equal_lazy_lazy hs hs')

/-- Where `=` answers of two values standing for sets, it answers whether
the sets are one. -/
theorem eq_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a b : Val} {A B : U} {r : Bool}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq A B) := by
  have deep : ∀ {a b r}, (tie Oracle.exec w 0).eq a b ≠ .ok r := fun e => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  rcases ra with ra | ra <;> rcases rb with rb | rb
  · exact eq_rep h hι ra rb e
  all_goals cases k with
    | zero => exact absurd e deep
    | succ k => ?_
  · obtain ⟨⟨L, rfl⟩, hs, -, hi⟩ := rb
    cases r
    · obtain ⟨⟨x, rfl⟩, hL⟩ := equal_lazy_false hs (.inl e)
      refine rep_of_holds isBool_eq ?_
      rw [holds_eq, ra.2.2, ofVal_set]
      simp only [Bool.false_eq_true, iff_false]
      intro hAB; exact not_infinite_enum h _ (hAB ▸ hi L rfl hL)
    · exact absurd e (equal_ground_lazy ra.1 hs).1
  · obtain ⟨⟨L, rfl⟩, hs, -, hi⟩ := ra
    cases r
    · obtain ⟨⟨x, rfl⟩, hL⟩ := equal_lazy_false hs (.inr e)
      refine rep_of_holds isBool_eq ?_
      rw [holds_eq, rb.2.2, ofVal_set]
      simp only [Bool.false_eq_true, iff_false]
      intro hAB; exact not_infinite_enum h _ (hAB ▸ hi L rfl hL)
    · exact absurd e (equal_ground_lazy rb.1 hs).2
  · obtain ⟨⟨L, rfl⟩, hs, -⟩ := ra
    obtain ⟨⟨L', rfl⟩, hs', -⟩ := rb
    exact absurd e (equal_lazy_lazy hs hs')

/-- `\in` of a value standing for a set, in a set of values standing for sets (`SetsRep`), where ref answers, is as
every model has it: `=` finds the value equal to one of them just when the sets are one (`eq_setRep`). -/
theorem SetsRep.mem (hι : M.Fresh ι) {n : _root_.Nat} {u : Val} {Y X : U} {out : List Val} {b : Bool}
    (ru : SetRep M ι w K u Y) (rs : SetsRep M ι w K out X) (e : (tie Oracle.exec w n).mem u (.set out) = .ok b) :
    Rep M ι (.bool b) (M.mem Y X) := by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases b
    · refine rep_of_holds (isBool_mem h) ⟨fun hm => ?_, fun hf => by cases hf⟩
      obtain ⟨v, hv, rv⟩ := rs.2 Y hm
      have ev := anyOf_false e _ (List.mem_map_of_mem (f := (tie Oracle.exec w k).eq u) hv)
      exact (holds_of_rep (eq_setRep h hι ru rv ev)).1 (holds_eq.2 rfl)
    · refine rep_of_holds (isBool_mem h) ⟨fun _ => rfl, fun _ => ?_⟩
      obtain ⟨m, hm, em⟩ := anyOf_true e
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
      obtain ⟨Y', hY, rv⟩ := rs.1 v hv
      have hq := holds_eq.1 ((holds_of_rep (eq_setRep h hι ru rv em)).2 rfl)
      exact hq ▸ hY

/-- `=` of two enumerated sets of values standing for sets, where ref answers, is as every model has it: the
sets of sets are one. Where a member is kept unevaluated, `=` asks `\in` of each member of one in the other; where
none is, `eq_rep` has it. -/
theorem SetsRep.eq (hι : M.Fresh ι) {n : _root_.Nat} {o₁ o₂ : List Val} {X₁ X₂ : U} {r : Bool}
    (r₁ : SetsRep M ι w K o₁ X₁) (r₂ : SetsRep M ι w K o₂ X₂)
    (e : (tie Oracle.exec w n).eq (.set o₁) (.set o₂) = .ok r) : Rep M ι (.bool r) (M.eq X₁ X₂) := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
  have e0 := e
  change (tie Oracle.exec w j).equal (.set o₁) (.set o₂) = .ok r at e
  by_cases hg : (o₁.all Val.ground && o₂.all Val.ground) = true
  · have rep : ∀ {o X}, SetsRep M ι w K o X → o.all Val.ground = true → Rep M ι (.set o) X := fun {o X} rs g => by
      refine SetsRep.rep_of_ground h rs (.set fun u hu => ?_)
      obtain ⟨Y, -, ru⟩ := rs.1 u hu
      exact SetRep.ground_of_ground ru (List.all_eq_true.1 g u hu)
    simp only [Bool.and_eq_true] at hg
    exact eq_rep h hι (rep r₁ hg.1) (rep r₂ hg.2) e0
  · rw [Ctx.equal_set] at e
    simp only [Bool.not_eq_true] at hg
    simp only [hg, Bool.not_false, Bool.or_true, ↓reduceIte] at e
    cases r
    · obtain ⟨m, hm, em⟩ := allOf_false e
      refine rep_of_holds isBool_eq ⟨fun hq => ?_, fun hf => by cases hf⟩
      simp only [List.mem_cons, List.mem_append, List.mem_map] at hm
      rcases hm with (rfl | ⟨u, hu, rfl⟩) | ⟨v, hv, rfl⟩
      · cases em
      · obtain ⟨Y, hY, ru⟩ := r₁.1 u hu
        have := holds_of_rep (SetsRep.mem h hι ru r₂ em)
        rw [← holds_eq.1 hq] at this
        exact absurd (this.1 hY) (by simp)
      · obtain ⟨Y, hY, rv⟩ := r₂.1 v hv
        have := holds_of_rep (SetsRep.mem h hι rv r₁ em)
        rw [holds_eq.1 hq] at this
        exact absurd (this.1 hY) (by simp)
    · have hall := allOf_true e
      refine rep_of_holds isBool_eq ⟨fun _ => rfl, fun _ => holds_eq.2 (ext h fun z => ⟨fun hz => ?_, fun hz => ?_⟩)⟩
      · obtain ⟨u, hu, ru⟩ := r₁.2 z hz
        exact (holds_of_rep (SetsRep.mem h hι ru r₂ (hall _ (by simp only [List.mem_cons, List.mem_append, List.mem_map]; exact .inl (.inr ⟨u, hu, rfl⟩))))).2 rfl
      · obtain ⟨v, hv, rv⟩ := r₂.2 z hz
        exact (holds_of_rep (SetsRep.mem h hι rv r₁ (hall _ (by simp only [List.mem_cons, List.mem_append, List.mem_map]; exact .inr ⟨v, hv, rfl⟩)))).2 rfl

/-- `=` of two enumerated sets of sets, each member standing for one, where ref answers: TRUE just when they
are one. -/
theorem setsRep_eq (hι : M.Fresh ι) {n : _root_.Nat} {o₁ o₂ : List Val} {X₁ X₂ : U} {b : Bool}
    (r₁ : SetsRep M ι w K o₁ X₁) (r₂ : SetsRep M ι w K o₂ X₂)
    (e : (tie Oracle.exec w n).strict2 "=" (.set o₁) (.set o₂) = .ok (.bool b)) : b = true ↔ X₁ = X₂ := by
  rw [strict2_eq] at e
  obtain ⟨r, er, hr⟩ := bool_map_ok e
  obtain rfl := Val.bool.inj hr
  exact (holds_of_rep (SetsRep.eq h hι r₁ r₂ er)).symm.trans holds_eq

/-- So of a domain kept unevaluated: `=` finds a function's domain apart
from it, or `\A` over it leaves it open. -/
theorem memRep_funSet_set (hι : M.Fresh ι) {a b : Val} {A B : U} (ra : SetRep M ι w K a A)
    (rb : MemRep M ι w K b B) : MemRep M ι w (K + 1) (.lazy (.funSet a b)) (M.FuncSet A B) := by
  rcases ra with ra | ra
  · exact memRep_funSet h hι ra rb
  obtain ⟨⟨L, rfl⟩, -⟩ := id ra
  intro n hn f r gf wf e
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    cases gf with
    | @fcn g g1 g2 g3 =>
      simp only [Val.isFcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ctx.domain, pure, Except.pure,
        bind, Except.bind] at e
      rcases et : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) (.lazy L) with _ | t
      · rw [et] at e; cases e
      rw [et] at e
      cases t
      · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at e; subst e
        have gk : Ground (.set (g.map Prod.fst)) := .set fun u hu => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact g1 p hp
        have hdom := holds_of_rep (eq_setRep h hι (.inl ⟨gk, wf_keys wf, rfl⟩) (.inr ra) et)
        rw [holds_eq, ofVal_keys h] at hdom
        rw [holds_mem_FuncSet h]
        simp only [Bool.false_eq_true, false_iff]
        intro hm; exact absurd hm.2.1 (by simpa using hdom)
      · have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
        cases L <;> simp [Ctx.all, hO, Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | _ => simp only [Val.isFcn, Bool.not_false, ↓reduceIte] at e; exact absurd e (notFcn_not_ok rfl)

theorem funSet_setRep (hι : M.Fresh ι) {k : _root_.Nat} {a b r : Val} {A B : U}
    (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B) (e : (tie Oracle.exec w k).strict "->" [a, b] = .ok r) :
    SetRep M ι w (K + 1) r (M.FuncSet A B) := by
  rw [strict_funSet] at e
  unfold Ctx.funSet at e
  have lazy : r = .lazy (.funSet a b) → SetRep M ι w (K + 1) r (M.FuncSet A B) := fun hr => by
    subst hr; exact setRep_lazy rfl (memRep_funSet_set h hι ra (rb.memRep h hι)) fun e => by simp [Lazy.infinite] at e
  rcases ra with ra | ⟨⟨L, rfl⟩, -⟩
  rotate_left
  · split at e
    · exact absurd e unknown_not_ok
    · split at e <;> first | (cases e; exact lazy rfl) | simp_all
  obtain ⟨ga, wa, rfl⟩ := ra
  split at e
  · exact absurd e unknown_not_ok
  split at e
  · cases e; exact .inl (funSet_empty_rep h)
  · rename_i ks hne _
    cases e
    obtain ⟨x, xs, rfl⟩ : ∃ x xs, ks = x :: xs := by
      cases ks with
      | nil => exact absurd rfl hne
      | cons x xs => exact ⟨x, xs, rfl⟩
    have := rb.rep_of_set.2.2
    exact .inl (funSet_none_rep h (.head _) (by rw [this, ofVal_nil]))
  · rename_i ks vs _ _ _
    rcases ed : (tie Oracle.exec w k).distinct ks with _ | ks'
    · rw [ed] at e; cases e
    rw [ed] at e; simp only [bind, Except.bind] at e
    split at e
    · rename_i ts ht
      cases e
      obtain ⟨gv, wv, hB⟩ := rb.rep_of_set
      cases ga with
      | @set _ gl =>
        rw [hB]
        exact .inl (funSet_rep h hι (fun u hu => ⟨gl u hu, wf_set.1 wa u hu⟩)
          (fun u hu => ⟨by cases gv with | set g => exact g u hu, wf_set.1 wv u hu⟩) ed ht)
    · cases e; exact lazy rfl
  · cases e; exact lazy rfl

/-- `{vs}` of values standing for sets, where each member of `X` some value
stands for: the values it keeps stand for the members of `X`. -/
theorem mkSet_setsRep (hι : M.Fresh ι) {k : _root_.Nat} {vs : List Val} {X : U} {r : Val}
    (hv : ∀ v ∈ vs, ∃ Y, M.holds (M.mem Y X) ∧ SetRep M ι w K v Y)
    (hX : ∀ Y, M.holds (M.mem Y X) → ∃ v ∈ vs, SetRep M ι w K v Y)
    (e : (tie Oracle.exec w k).mkSet vs = .ok r) : ∃ out, r = .set out ∧ SetsRep M ι w K out X := by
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
    exact ⟨u, hu, eq_true_setRep h hι rv ru eu⟩

omit h in
theorem sets_of_some : ∀ {vs : List Val} {ls : List (List Val)},
    vs.mapM (fun m => match m with | .set l => some l | _ => none) = some ls →
    (∀ v ∈ vs, ∃ l ∈ ls, v = .set l) ∧ ∀ l ∈ ls, .set l ∈ vs
  | [], ls, e => by simp at e; subst e; simp
  | v :: vs, ls, e => by
    rw [List.mapM_cons] at e
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨l, hl, ls', hls, rfl⟩ := e
    have ih := sets_of_some hls
    cases v with
    | set l0 =>
      simp only [Option.some.injEq] at hl; subst hl
      refine ⟨fun u hu => ?_, fun l' hl' => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨_, .head _, rfl⟩
        · obtain ⟨l', hl', e⟩ := ih.1 u hu; exact ⟨l', .tail _ hl', e⟩
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · exact .head _
        · exact .tail _ (ih.2 l' hl')
    | _ => simp at hl

/-- `UNION` of an enumerated set whose members are values standing for
sets: of those values all enumerated, enumerated; else kept unevaluated. -/
theorem union_setRep (hι : M.Fresh ι) {k : _root_.Nat} {vs : List Val} {r : Val} {S : U}
    (rs : SetsRep M ι w K vs S) (e : (tie Oracle.exec w k).strict1 "UNION" (.set vs) = .ok r) :
    SetRep M ι w (K + 1) r (M.UNION S) := by
  rw [strict1_union] at e
  simp only [asSet, pure, Except.pure, bind, Except.bind] at e
  split at e
  · simp [unknown, throw, throwThe, MonadExceptOf.throw] at e
  split at e
  · rename_i ls hm
    obtain ⟨hvl, hlv⟩ := sets_of_some hm
    -- each value enumerated, so of what it stands for
    have rep : ∀ v ∈ vs, ∀ Y, SetRep M ι w K v Y → Rep M ι v Y := fun v hv Y rv => by
      obtain ⟨l, -, rfl⟩ := hvl v hv; exact rv.rep_of_set
    have hu : ∀ u ∈ ls.flatten, Ground u ∧ M.Wf ι u := fun u hu => by
      obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
      obtain ⟨Y, -, rv⟩ := rs.1 _ (hlv l hl)
      obtain ⟨gl, wl, -⟩ := rep _ (hlv l hl) Y rv
      cases gl with
      | set g => exact ⟨g u hu, wf_set.1 wl u hu⟩
    have := mkSet_rep h hι hu e
    refine .inl ⟨this.1, this.2.1, ?_⟩
    rw [← this.2.2]
    apply ext h; intro z
    rw [holds_mem_UNION h, holds_mem_enum h]
    constructor
    · rintro ⟨Y, hY, hz⟩
      obtain ⟨v, hv, rv⟩ := rs.2 Y hY
      obtain ⟨l, hl, rfl⟩ := hvl v hv
      obtain ⟨-, -, rfl⟩ := rep _ hv Y rv
      rw [ofVal_set, holds_mem_enum h] at hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      exact List.mem_map_of_mem (List.mem_flatten.2 ⟨l, hl, hu⟩)
    · intro hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨l, hl, hu⟩ := List.mem_flatten.1 hu
      obtain ⟨Y, hY, rv⟩ := rs.1 _ (hlv l hl)
      obtain ⟨-, -, rfl⟩ := rep _ (hlv l hl) Y rv
      exact ⟨_, hY, by rw [ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem hu⟩
  · cases e
    exact setRep_lazy rfl (memRep_union h hι rs) (fun hi => by simp [Lazy.infinite] at hi)

end Manyanlib.Ref.Spec.Model
