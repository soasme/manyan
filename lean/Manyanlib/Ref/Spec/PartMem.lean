import Manyanlib.Ref.Spec.PartRep

/-!
# `\in` of a function ref has written out, whose values may be kept unevaluated

`MemRep` says what ref's `\in` gives a value with nothing kept unevaluated. A probe may keep a set
unevaluated: `<<SUBSET Nat>>` (`PartRep`), or be a set kept so (`SetRep`), as the values of such a
function are. `ProbeMem P` says what `\in` gives a probe of kind `P`, at the depth ref asks at:
`PartMemRep` for a function (`PartRep`), `SetMemRep` for a value standing for a set (`SetRep`).
Where the probe is ground it is `MemRep`'s (`PartMemRep.memRep`, `SetMemRep.memRep`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref Manyanlib.Ref.Ctx

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {w : World} {K : _root_.Nat}

/-- `v` stands for the set `S` as `\in` asks of a probe `a` standing for `A` (of kind `P`, at the depth
`\in` is asked at), at depths to `K`. -/
def ProbeMem (M : Model U) (P : _root_.Nat → Val → U → Prop) (w : World) (K : _root_.Nat) (v : Val) (S : U) : Prop :=
  ∀ n, n ≤ K → ∀ a r A, P n a A → (tie Oracle.exec w n).mem a v = .ok r → (r = true ↔ M.holds (M.mem A S))

/-- `v` stands for `S` as `\in` asks of a function ref has written out. -/
abbrev PartMemRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (S : U) : Prop :=
  ProbeMem M (PartRep M ι w) w K v S

/-- `v` stands for `S` as `\in` asks of a value standing for a set, kept unevaluated or not. -/
abbrev SetMemRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (S : U) : Prop :=
  ProbeMem M (SetRep M ι w) w K v S

omit K in
theorem canon_lazy (L : Lazy) : (Val.lazy L).canon = .lazy L := by
  rw [Val.canon] <;> first | rfl | (intro l; nofun) | (intro g; nofun)

omit K in
theorem SetRep.mono {K K' : _root_.Nat} {v : Val} {S : U} (r : SetRep M ι w K' v S) (hK : K ≤ K') :
    SetRep M ι w K v S :=
  r.elim .inl fun ⟨hl, hs, hm, hi⟩ => .inr ⟨hl, hs, fun n hn => hm n (Nat.le_trans hn hK), hi⟩

omit K in
theorem PartRep.mono {K K' : _root_.Nat} {v : Val} {F : U} (r : PartRep M ι w K' v F) (hK : K ≤ K') :
    PartRep M ι w K v F := by
  obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := r
  exact ⟨g, rfl, wf, gk, hF, hd, fun p hp => (hv p hp).mono hK⟩

/-- A probe kind a deeper probe is one of at a lower depth. -/
def ProbeMono (P : _root_.Nat → Val → U → Prop) : Prop := ∀ K K', K ≤ K' → ∀ a A, P K' a A → P K a A

theorem probeMono_setRep : ProbeMono (SetRep M ι w) := fun _ _ hK _ _ r => r.mono hK
theorem probeMono_partRep : ProbeMono (PartRep M ι w) := fun _ _ hK _ _ r => r.mono hK

omit K in
theorem ProbeMem.mono {P : _root_.Nat → Val → U → Prop} {K K' : _root_.Nat} {v : Val} {S : U}
    (r : ProbeMem M P w K' v S) (hK : K ≤ K') : ProbeMem M P w K v S :=
  fun n hn => r n (Nat.le_trans hn hK)

section
variable (h : M.Axioms) {P : _root_.Nat → Val → U → Prop} (hP : ProbeMono P)
include h hP

theorem ProbeMem.cup {a b : Val} {A B : U} (ra : ProbeMem M P w K a A) (rb : ProbeMem M P w K b B) :
    ProbeMem M P w (K + 1) (.lazy (.cup a b)) (M.union A B) := fun n hn z r Z pz e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rw [holds_mem_union h]
    have pz' := hP k (k + 1) (by omega) z Z pz
    cases r with
    | true =>
      simp only [true_iff]
      rcases anyOf_two_true e with e | e
      · exact .inl ((ra k (by omega) z true Z pz' e).1 rfl)
      · exact .inr ((rb k (by omega) z true Z pz' e).1 rfl)
    | false =>
      have hf := anyOf_false e
      have ea := hf _ (.head _)
      have eb := hf _ (.tail _ (.head _))
      simp only [Bool.false_eq_true, false_iff, not_or]
      exact ⟨fun hz => absurd ((ra k (by omega) z false Z pz' ea).2 hz) (by simp),
        fun hz => absurd ((rb k (by omega) z false Z pz' eb).2 hz) (by simp)⟩

theorem ProbeMem.diff {a b : Val} {A B : U} (ra : ProbeMem M P w K a A) (rb : ProbeMem M P w K b B) :
    ProbeMem M P w (K + 1) (.lazy (.diff a b)) (M.setminus A B) := fun n hn z r Z pz e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    have pz' := hP k (k + 1) (by omega) z Z pz
    obtain ⟨x, ex, e⟩ := bind_ok e
    obtain ⟨y, ey, e⟩ := bind_ok e
    cases e
    unfold setminus notin
    rw [holds_mem_subsetOf h, holds_not, ← ra k (by omega) z x Z pz' ex, ← rb k (by omega) z y Z pz' ey]
    cases x <;> cases y <;> simp

theorem ProbeMem.cap {a b : Val} {A B : U} (ra : ProbeMem M P w K a A) (rb : ProbeMem M P w K b B) :
    ProbeMem M P w (K + 1) (.lazy (.diff a (.lazy (.diff a b)))) (M.inter A B) := fun n hn z r Z pz e => by
  have D : ProbeMem M P w K (.lazy (.diff a b)) (M.setminus A B) := by
    cases K with
    | zero => exact fun n hn _ _ _ _ e => by cases n; exact (tie_mem_zero e).elim; omega
    | succ K => exact ProbeMem.diff h hP (ra.mono (by omega)) (rb.mono (by omega))
  have := ProbeMem.diff h hP ra D n hn z r Z pz e
  rw [this]
  unfold setminus notin inter
  rw [holds_mem_subsetOf h, holds_mem_subsetOf h, holds_not, holds_mem_subsetOf h, holds_not]
  exact ⟨fun ⟨ha, hn⟩ => ⟨ha, Classical.byContradiction fun hb => hn ⟨ha, hb⟩⟩, fun ⟨ha, hb⟩ => ⟨ha, fun ⟨_, hb'⟩ => hb' hb⟩⟩

end


section
variable (h : M.Axioms)
include h

/-- `\cup`, `\cap` and `\` kept unevaluated, as `\in` answers of a function ref has written out. -/
theorem PartMemRep.cup {a b : Val} {A B : U} (ra : PartMemRep M ι w K a A) (rb : PartMemRep M ι w K b B) :
    PartMemRep M ι w (K + 1) (.lazy (.cup a b)) (M.union A B) := ProbeMem.cup h probeMono_partRep ra rb

theorem PartMemRep.cap {a b : Val} {A B : U} (ra : PartMemRep M ι w K a A) (rb : PartMemRep M ι w K b B) :
    PartMemRep M ι w (K + 1) (.lazy (.diff a (.lazy (.diff a b)))) (M.inter A B) := ProbeMem.cap h probeMono_partRep ra rb

theorem PartMemRep.diff {a b : Val} {A B : U} (ra : PartMemRep M ι w K a A) (rb : PartMemRep M ι w K b B) :
    PartMemRep M ι w (K + 1) (.lazy (.diff a b)) (M.setminus A B) := ProbeMem.diff h probeMono_partRep ra rb

/-- The same, as `\in` answers of a value standing for a set. -/
theorem SetMemRep.cup {a b : Val} {A B : U} (ra : SetMemRep M ι w K a A) (rb : SetMemRep M ι w K b B) :
    SetMemRep M ι w (K + 1) (.lazy (.cup a b)) (M.union A B) := ProbeMem.cup h probeMono_setRep ra rb

theorem SetMemRep.cap {a b : Val} {A B : U} (ra : SetMemRep M ι w K a A) (rb : SetMemRep M ι w K b B) :
    SetMemRep M ι w (K + 1) (.lazy (.diff a (.lazy (.diff a b)))) (M.inter A B) := ProbeMem.cap h probeMono_setRep ra rb

theorem SetMemRep.diff {a b : Val} {A B : U} (ra : SetMemRep M ι w K a A) (rb : SetMemRep M ι w K b B) :
    SetMemRep M ι w (K + 1) (.lazy (.diff a b)) (M.setminus A B) := ProbeMem.diff h probeMono_setRep ra rb

end

/-! ## Where the probe is ground, and where `\in` answers nothing of one kept unevaluated -/

/-- `\in` of a set, of a ground function, answers as `MemRep` does. -/
theorem PartMemRep.memRep {v : Val} {S : U} (r : PartMemRep M ι w K v S) {n : _root_.Nat} (hn : n ≤ K)
    {g : List (Val × Val)} {b : Bool} (hg : Ground (.fcn g)) (wg : M.Wf ι (.fcn g)) (h : M.Axioms)
    (e : (tie Oracle.exec w n).mem (.fcn g) v = .ok b) : b = true ↔ M.holds (M.mem (M.ofVal ι (.fcn g)) S) :=
  r n hn _ b _ (PartRep.of_rep h ⟨hg, wg, rfl⟩) e

theorem SetMemRep.memRep {v : Val} {S : U} (r : SetMemRep M ι w K v S) : MemRep M ι w K v S :=
  fun n hn a b ga wa e => r n hn a b _ (.inl ⟨ga, wa, rfl⟩) e

omit K in
/-- What a function ref has written out is, or is not, a member of, as `\in` answers. -/
theorem PartMemRep.rep (h : M.Axioms) {n : _root_.Nat} {a v : Val} {b : Bool} {A X : U} (ra : PartRep M ι w n a A)
    (rs : PartMemRep M ι w n v X) (e : (tie Oracle.exec w n).mem a v = .ok b) : Rep M ι (.bool b) (M.mem A X) :=
  rep_of_holds (isBool_mem h) (rs n (Nat.le_refl _) a b A ra e).symm

/-- A set `MemRep` has, where `\in` answers nothing of a set kept unevaluated: `SetMemRep`. -/
theorem SetMemRep.of_memRep {v : Val} {S : U} (rv : MemRep M ι w K v S)
    (hs : ∀ n L r, (tie Oracle.exec w n).mem (.lazy L) v ≠ .ok r) : SetMemRep M ι w K v S :=
  fun n hn a r A pa e => by
    rcases pa with ⟨ga, wa, rfl⟩ | ⟨⟨L, rfl⟩, -⟩
    · exact rv n hn a r ga wa e
    · exact absurd e (hs n L r)

/-- A function or a set kept unevaluated: what `\in` answers nothing of in `Nat`, `Int` or `SUBSET S`. -/
def Odd (a : Val) : Prop := (∃ g, a = .fcn g) ∨ ∃ L, a = .lazy L

theorem mem_nat_odd {n : _root_.Nat} {a : Val} (ha : Odd a) {r : Bool} :
    (tie Oracle.exec w n).mem a (.lazy .nat) ≠ .ok r := fun e => by
  cases n with
  | zero => exact tie_mem_zero e
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rcases ha with ⟨g, rfl⟩ | ⟨L, rfl⟩ <;> exact apart_not_ok e

theorem mem_int_odd {n : _root_.Nat} {a : Val} (ha : Odd a) {r : Bool} :
    (tie Oracle.exec w n).mem a (.lazy .int) ≠ .ok r := fun e => by
  cases n with
  | zero => exact tie_mem_zero e
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rcases ha with ⟨g, rfl⟩ | ⟨L, rfl⟩ <;> exact apart_not_ok e

theorem mem_subset_odd {n : _root_.Nat} {a S : Val} (ha : Odd a) {r : Bool} :
    (tie Oracle.exec w n).mem a (.lazy (.subset S)) ≠ .ok r := fun e => by
  cases n with
  | zero => exact tie_mem_zero e
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    rcases ha with ⟨g, rfl⟩ | ⟨L, rfl⟩
    · simp only [Val.isSet, Bool.false_eq_true, ↓reduceIte] at e; exact apart_not_ok e
    · simp only [Val.isSet, Ctx.subseteq] at e
      cases L <;> simp [Ctx.all, Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw] at e


omit K in
theorem PartsRep.mono {K K' : _root_.Nat} {vs : List Val} {X : U} (r : PartsRep M ι w K' vs X) (hK : K ≤ K') :
    PartsRep M ι w K vs X :=
  ⟨fun v hv => let ⟨Y, hY, rv⟩ := r.1 v hv; ⟨Y, hY, rv.mono hK⟩,
   fun Y hY => let ⟨v, hv, rv⟩ := r.2 Y hY; ⟨v, hv, rv.mono hK⟩⟩

section
variable (h : M.Axioms) (hι : M.Fresh ι)
include h hι

/-- A set of functions ref enumerates: `\in` answers of a function ref has written out as `PartsRep.mem` does. -/
theorem PartMemRep.of_parts {out : List Val} {X : U} (rs : PartsRep M ι w K out X) :
    PartMemRep M ι w K (.set out) X := fun n hn a r A pa e =>
  (holds_of_rep (PartsRep.mem h hι pa (rs.mono hn) e)).symm

/-- `\in` of a value standing for a set, in a set `Rep` has, answers as `=` of two of them does. -/
theorem SetMemRep.of_rep {l : List Val} {S : U} (rv : Rep M ι (.set l) S) : SetMemRep M ι w K (.set l) S :=
  fun n hn a r A pa e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨gl, wl, rfl⟩ := rv
    cases gl with
    | @set l gl =>
      rw [ofVal_set, holds_mem_enum h]
      simp only [List.mem_map]
      have rx : ∀ x ∈ l, SetRep M ι w (k + 1) x (M.ofVal ι x) := fun x hx => .inl ⟨gl x hx, wf_set.1 wl x hx, rfl⟩
      cases r with
      | true =>
        obtain ⟨m, hm, em⟩ := anyOf_true e
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        have q := eq_setRep h hι (k := k) pa (rx x hx) em
        simp only [true_iff]
        exact ⟨x, hx, (holds_eq.1 ((holds_of_rep q).2 rfl)).symm⟩
      | false =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨x, hx, hax⟩
        have q := eq_setRep h hι (k := k) pa (rx x hx) (anyOf_false e _ (List.mem_map_of_mem hx))
        exact absurd (holds_eq.2 hax.symm) (by simpa using (holds_of_rep q).1)

end


/-- `Nat`, `Int` and `SUBSET S`, kept unevaluated: `\in` answers nothing of a function ref has written out. -/
theorem PartMemRep.nat {S : U} : PartMemRep M ι w K (.lazy .nat) S := fun n _ a r A pa e => by
  obtain ⟨g, rfl, -⟩ := pa
  exact absurd e (mem_nat_odd (.inl ⟨g, rfl⟩))

theorem PartMemRep.int {S : U} : PartMemRep M ι w K (.lazy .int) S := fun n _ a r A pa e => by
  obtain ⟨g, rfl, -⟩ := pa
  exact absurd e (mem_int_odd (.inl ⟨g, rfl⟩))

theorem PartMemRep.subset {v : Val} {S : U} : PartMemRep M ι w K (.lazy (.subset v)) S := fun n _ a r A pa e => by
  obtain ⟨g, rfl, -⟩ := pa
  exact absurd e (mem_subset_odd (.inl ⟨g, rfl⟩))

/-- `Nat` and `Int`, as `\in` answers of a value standing for a set. -/
theorem SetMemRep.nat (h : M.Axioms) (hι : M.Fresh ι) : SetMemRep M ι w K (.lazy .nat) M.Nat :=
  SetMemRep.of_memRep (memRep_nat h hι) fun _ L _ => mem_nat_odd (.inr ⟨L, rfl⟩)

theorem SetMemRep.int (h : M.Axioms) (hι : M.Fresh ι) : SetMemRep M ι w K (.lazy .int) M.Int :=
  SetMemRep.of_memRep (memRep_int h hι) fun _ L _ => mem_int_odd (.inr ⟨L, rfl⟩)


section
variable (h : M.Axioms) (hι : M.Fresh ι)
include h hι

/-- A function ref has written out, applied at a key it knows, gives what `F` gives there, kept
unevaluated or not. -/
theorem PartRep.app {g : List (Val × Val)} {F : U} (pf : PartRep M ι w K (.fcn g) F) {k : _root_.Nat}
    {u y : Val} (gu : Ground u) (wu : M.Wf ι u) (e : (tie Oracle.exec w k).app (.fcn g) u = .ok y) :
    SetRep M ι w K y (M.fapply F (M.ofVal ι u)) := by
  obtain ⟨g', hg, wf, gk, -, -, hv⟩ := pf
  cases hg
  cases k with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  | succ j =>
    change (tie Oracle.exec w j).apply (.fcn g) u = .ok y at e
    unfold Ctx.apply at e
    obtain ⟨p, hp, ea, rfl⟩ := lookupIn_rep h hι (n := j) rfl gu wu g
      (fun p hp => ⟨gk p hp, ((wf_fcn.1 wf).1 p hp).1⟩) e
    rw [ea]; exact hv p hp

/-- `\in [A -> B]` of a function ref has written out: its keys are `A`'s, and the value at each is
in `B`, as `\in` answers of `B` of a value standing for a set. -/
theorem PartMemRep.funSet {a b : Val} {A B : U} (ra : SetRep M ι w K a A) (rb : SetMemRep M ι w K b B) :
    PartMemRep M ι w (K + 1) (.lazy (.funSet a b)) (M.FuncSet A B) := fun n hn f r F pf e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := id pf
    simp only [Val.isFcn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Ctx.domain, pure, Except.pure,
      bind, Except.bind] at e
    rcases et : (tie Oracle.exec w k).eq (.set (g.map Prod.fst)) a with _ | t
    · rw [et] at e; cases e
    rw [et] at e
    have gkeys : Ground (.set (g.map Prod.fst)) := .set fun u hu => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu; exact gk p hp
    have hdom := (holds_of_rep (eq_setRep h hι (.inl ⟨gkeys, wf_keys wf, rfl⟩) ra et)).symm
    have hkeys : M.ofVal ι (.set (g.map Prod.fst)) = M.DOMAIN F := by
      rw [hd, ofVal_set, List.map_map]; rfl
    rw [hkeys, holds_eq] at hdom
    rw [holds_mem_FuncSet h]
    cases t
    · simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq] at e; subst e
      simp only [Bool.false_eq_true, false_iff]
      intro hm; exact absurd hm.2.1 (by simpa using hdom)
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
    have hdA : M.DOMAIN F = A := hdom.1 rfl
    rcases ra with ⟨ga, wa, rfl⟩ | ⟨⟨L, rfl⟩, -⟩
    rotate_left
    · cases L <;> simp [Ctx.all, Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw] at e
    cases ga with
    | @set l gl =>
      simp only [Ctx.all] at e
      have wl := wf_set.1 wa
      rw [strictAll_ok e]
      simp only [hF, hdA, true_and, ofVal_set, holds_mem_enum h, List.mem_map]
      have rv : ∀ u ∈ l, ∀ y, (tie Oracle.exec w k).app (.fcn g) u = .ok y →
          SetRep M ι w k y (M.fapply F (M.ofVal ι u)) := fun u hu y ey =>
        (PartRep.app h hι pf (gl u hu) (wl u hu) ey).mono (by omega)
      constructor
      · rintro hl x ⟨u, hu, rfl⟩
        obtain ⟨y, ey, em⟩ := bind_ok (hl u hu)
        exact (rb k (by omega) y true _ (rv u hu y ey) em).1 rfl
      · intro hx u hu
        obtain ⟨t, et'⟩ := strictAll_total e u hu
        obtain ⟨y, ey, em⟩ := bind_ok et'
        have := (rb k (by omega) y t _ (rv u hu y ey) em).2 (hx _ ⟨u, hu, rfl⟩)
        subst this; rw [ey]; exact em
    | _ => simp [Ctx.all, unknown, throw, throwThe, MonadExceptOf.throw] at e

end

section
variable (h : M.Axioms) (hι : M.Fresh ι)
include h hι

/-- `\in Seq(B)` of a function ref has written out: its keys are `1..n`, and the value at each is in `B`,
as `\in` answers of `B` of a value standing for a set. -/
theorem PartMemRep.seq {b : Val} {B : U} (rb : SetMemRep M ι w K b B) :
    PartMemRep M ι w (K + 1) (.lazy (.seq b)) (M.Seq B) := fun n hn f r F pf e => by
  cases n with
  | zero => exact (tie_mem_zero e).elim
  | succ k =>
    rw [tie_mem_succ] at e
    unfold Ctx.member at e
    obtain ⟨g, rfl, wf, gk, hF, hd, hv⟩ := id pf
    have hdom : M.DOMAIN F = M.DOMAIN (M.ofVal ι (.fcn g)) := by rw [ofVal_fcn, DOMAIN_Fcn h, hd]
    have hforce : (tie Oracle.exec w k).force (.fcn g) = pure (.fcn g) := rfl
    simp only [hforce, pure, Except.pure, bind, Except.bind] at e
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
        refine fcn_not_seq h wf (fun p hp => ?_) hs (n := n) (by rw [← hdom]; exact ((holds_mem_FuncSet h).1 hf).2.1)
        have := List.all_eq_true.1 hall p hp
        revert this; obtain ⟨k, v⟩ := p; cases k <;> simp
      · exact absurd e apart_not_ok
    · rw [hs] at e
      have hdl := seq_dom (ι := ι) h hs
      have hel : ∀ i (hi : i < l.length), SetRep M ι w k l[i] (M.fapply F (M.ofInt (i + 1))) := fun i hi => by
        have := (hv _ (seq_get hs hi)).mono (Nat.le_succ k)
        simpa using this
      have key : (r = true ↔ ∀ i (hi : i < l.length), M.holds (M.mem (M.fapply F (M.ofInt (i + 1))) B)) := by
        cases r
        · obtain ⟨m, hm, em⟩ := allOf_false e
          obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hm
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
          simp only [Bool.false_eq_true, false_iff]
          exact fun hl => by simpa using (rb k (by omega) _ false _ (hel i hi) em).2 (hl i hi)
        · simp only [true_iff]
          intro i hi
          exact (rb k (by omega) _ true _ (hel i hi) (allOf_true e _ (List.mem_map_of_mem (List.getElem_mem hi)))).1 rfl
      rw [key, holds_mem_Seq h]
      constructor
      · intro hl
        refine ⟨l.length, (holds_mem_FuncSet h).2 ⟨hF, by rw [hdom, hdl], fun x hx => ?_⟩⟩
        obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hx
        exact hl i hi
      · rintro ⟨n, hf⟩ i hi
        obtain ⟨-, hd', hS⟩ := (holds_mem_FuncSet h).1 hf
        apply hS
        rw [← hd', hdom, hdl, holds_mem_seqDom h]; exact ⟨i, hi, rfl⟩

end

section
variable (h : M.Axioms) (hι : M.Fresh ι)
include h hι

/-! ## `\cap` and `\` of sets of functions ref enumerates -/

omit hι in
theorem holds_mem_inter {z A B : U} :
    M.holds (M.mem z (M.inter A B)) ↔ M.holds (M.mem z A) ∧ M.holds (M.mem z B) := by
  unfold inter; rw [holds_mem_subsetOf h]

omit hι in
theorem holds_mem_setminus {z A B : U} :
    M.holds (M.mem z (M.setminus A B)) ↔ M.holds (M.mem z A) ∧ ¬ M.holds (M.mem z B) := by
  unfold setminus notin; rw [holds_mem_subsetOf h, holds_not]

/-- The members of a set of functions `X₁` that a test keeps, which finds each in a set `X₂` that `\in` answers of a
function ref has written out (`q = true`) or not (`q = false`), stand for the members of the set of functions `Z` that has those. -/
theorem mkSet_filter_partsRep {n : _root_.Nat} {o₁ l : List Val} {X₁ X₂ Z : U}
    {v₂ : Val} {p : Val → Ref.M Bool} {q : Bool} {r : Val} (r₁ : PartsRep M ι w K o₁ X₁)
    (r₂ : PartMemRep M ι w n v₂ X₂) (hn : n ≤ K)
    (hZ : ∀ Y, M.holds (M.mem Y Z) ↔ M.holds (M.mem Y X₁) ∧ (M.holds (M.mem Y X₂) ↔ q = true))
    (hp : ∀ u ∈ o₁, ∀ t, p u = .ok t → ∃ t', (tie Oracle.exec w n).mem u v₂ = .ok t' ∧ (t = true ↔ t' = q))
    (el : o₁.filterM p = .ok l) (e : (tie Oracle.exec w n).mkSet l = .ok r) :
    ∃ out, r = .set out ∧ PartsRep M ι w K out Z := by
  have mem2 : ∀ {u Y t'}, PartRep M ι w K u Y → (tie Oracle.exec w n).mem u v₂ = .ok t' →
      (M.holds (M.mem Y X₂) ↔ t' = true) := fun pu et => (r₂ n (Nat.le_refl _) _ _ _ (pu.mono hn) et).symm
  refine mkSet_partsRep h hι (X := Z) (fun u hu => ?_) (fun Y hY => ?_) e
  · obtain ⟨hu₁, et⟩ := (filterM_ok el u).1 hu
    obtain ⟨Y, hY, pu⟩ := r₁.1 u hu₁
    obtain ⟨t', em, ht⟩ := hp u hu₁ true et
    have htq : t' = q := ht.1 rfl
    subst htq
    exact ⟨Y, (hZ Y).2 ⟨hY, mem2 pu em⟩, pu⟩
  · obtain ⟨hY₁, hq⟩ := (hZ Y).1 hY
    obtain ⟨u, hu, pu⟩ := r₁.2 Y hY₁
    obtain ⟨t, et⟩ := filterM_total el u hu
    obtain ⟨t', em, ht⟩ := hp u hu t et
    have h2 := mem2 pu em
    refine ⟨u, (filterM_ok el u).2 ⟨hu, ?_⟩, pu⟩
    have : t' = q := by
      cases t' <;> cases q <;> simp_all
    have : t = true := ht.2 this
    rw [← this]; exact et

/-! ## What ref's `[S -> T]` and `SUBSET S` give, and `\in` of a function in it -/

omit hι in
theorem PartsRep.of_rep {l : List Val} {X : U} (rv : Rep M ι (.set l) X) (hl : ∀ x ∈ l, ∃ g, x = .fcn g) :
    PartsRep M ι w K l X := by
  obtain ⟨gl, wl, rfl⟩ := rv
  cases gl with
  | @set l gl =>
    have rep : ∀ v ∈ l, ∀ g, v = .fcn g → PartRep M ι w K v (M.ofVal ι v) := fun v hv g hg => by
      subst hg; exact PartRep.of_rep h ⟨gl _ hv, wf_set.1 wl _ hv, rfl⟩
    refine ⟨fun v hv => ?_, fun Y hY => ?_⟩
    · obtain ⟨g, hg⟩ := hl v hv
      exact ⟨_, by rw [ofVal_set, holds_mem_enum h]; exact List.mem_map_of_mem hv, rep v hv g hg⟩
    · rw [ofVal_set, holds_mem_enum h] at hY
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hY
      obtain ⟨g, hg⟩ := hl v hv
      exact ⟨v, hv, rep v hv g hg⟩

omit h hι in
theorem funSet_shape {c : Ctx} {a b r : Val} (e : c.funSet a b = .ok r) :
    (∃ l, r = .set l ∧ ∀ x ∈ l, ∃ g, x = .fcn g) ∨ r = .lazy (.funSet a b) := by
  unfold Ctx.funSet at e
  split at e
  · exact absurd e unknown_not_ok
  split at e
  · cases e; exact .inl ⟨_, rfl, by simp⟩
  · cases e; exact .inl ⟨[], rfl, by simp⟩
  · rcases ed : c.distinct _ with _ | ks'
    · rw [ed] at e; cases e
    rw [ed] at e; simp only [bind, Except.bind] at e
    split at e
    · cases e; exact .inl ⟨_, rfl, by simp⟩
    · cases e; exact .inr rfl
  · cases e; exact .inr rfl

/-- `[A -> B]` of ref's, where `A` is enumerated: a set of functions ref enumerates, whose members stand for
the members of the set of functions, or kept unevaluated, where `\in` of a function ref has written out
answers as every model has it (`PartMemRep.funSet`). -/
theorem funSet_partRep {k : _root_.Nat} {a b r : Val} {A B : U} (ra : SetRep M ι w K a A) (rb : SetRep M ι w K b B)
    (rm : b.isSet = true → SetMemRep M ι w K b B) (e : (tie Oracle.exec w k).strict "->" [a, b] = .ok r) :
    (∃ out, r = .set out ∧ PartsRep M ι w (K + 1) out (M.FuncSet A B)) ∨
      (r = .lazy (.funSet a b) ∧ PartMemRep M ι w (K + 1) r (M.FuncSet A B)) := by
  have rr := funSet_setRep h hι ra rb e
  rw [strict_funSet] at e
  have hb : b.isSet = true := by
    unfold Ctx.funSet at e
    by_cases hs : (!a.isSet || !b.isSet) = true
    · simp [hs, unknown, throw, throwThe, MonadExceptOf.throw] at e
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hs
      simpa using hs.2
  rcases funSet_shape e with ⟨l, rfl, hl⟩ | rfl
  · exact .inl ⟨l, rfl, PartsRep.of_rep h rr.rep_of_set hl⟩
  · exact .inr ⟨rfl, PartMemRep.funSet h hι ra (rm hb)⟩

/-- `Seq(B)` of ref's: the set of the empty sequence, which ref enumerates, or kept unevaluated, where `\in` of
a function ref has written out answers as every model has it (`PartMemRep.seq`). -/
theorem seq_partRep {k : _root_.Nat} {b r : Val} {B : U} (rb : SetRep M ι w K b B)
    (rm : b.isSet = true → SetMemRep M ι w K b B) (e : (tie Oracle.exec w k).strict "Seq" [b] = .ok r) :
    (∃ out, r = .set out ∧ PartsRep M ι w (K + 1) out (M.Seq B)) ∨
      (r = .lazy (.seq b) ∧ PartMemRep M ι w (K + 1) r (M.Seq B)) := by
  have rr := seq_setRep h hι rb e
  rw [strict_Seq] at e
  split at e
  · cases e
    exact .inl ⟨_, rfl, PartsRep.of_rep h rr.rep_of_set (by simp [Ref.tuple])⟩
  · split at e
    · rename_i hi; cases e; exact .inr ⟨rfl, PartMemRep.seq h hι (rm (by simpa using hi))⟩
    · exact absurd e unknown_not_ok

/-- A set `Rep` has, `\in` of a value standing for a set. -/
theorem SetMemRep.of_repSet {b : Val} {B : U} (rb : Rep M ι b B) (hs : b.isSet = true) : SetMemRep M ι w K b B := by
  obtain ⟨gb, wb, rfl⟩ := id rb
  cases gb with
  | set _ => exact SetMemRep.of_rep h hι rb
  | _ => simp [Val.isSet] at hs

/-- `SUBSET S` of ref's, in canonical form: `\in` of a value standing for a set answers as every model has it. -/
theorem subset_setMemRep {k : _root_.Nat} {a r : Val} {A : U} (ra : SetRep M ι w K a A)
    (e : (tie Oracle.exec w k).strict "SUBSET" [a] = .ok r) : SetMemRep M ι w (K + 1) r.canon (M.SUBSET A) := by
  have rr := subset_setRep h hι ra e
  rw [strict_SUBSET] at e
  have lazy : r = .lazy (.subset a) → SetMemRep M ι w (K + 1) r.canon (M.SUBSET A) := fun hr => by
    subst hr
    rw [canon_lazy]
    exact SetMemRep.of_memRep (memRep_subset h (ra.memRep h hι)) fun n L r => mem_subset_odd (.inr ⟨L, rfl⟩)
  cases a with
  | set l =>
    simp only at e
    split at e
    · cases e; exact lazy rfl
    · cases e
      have := rep_canon h rr.rep_of_set
      rw [canon_set] at this
      rw [canon_set]
      exact SetMemRep.of_rep h hι this
  | lazy L =>
    have hs : (Val.lazy L).isSet := by
      rcases ra with ra | ⟨-, hs, -⟩
      · cases ra.1
      · exact hs
    simp only [hs, ↓reduceIte] at e; cases e; exact lazy rfl
  | _ => simp [Val.isSet, unknown, throw, throwThe, MonadExceptOf.throw] at e

end

end Manyanlib.Ref.Spec.Model
