import Manyanlib.Ref.Spec.Arith

/-!
# Tuples and strings, in every model

`<<a1, ..., an>>` is `Append` folded over `<<>>` (Tuples.thy): the
function on `1..n` that maps `i` to `ai` (`tuple_eq`). So tuples with
different elements differ (`tuple_inj`), and so do different strings,
each the tuple of its characters as pairs of nibbles (`str_inj`).
-/
namespace Manyanlib.Ref.Spec.Model
variable {U : Type _}

/-- `s \o t`, as Sequences defines it. -/
def concat (M : Model U) (A B : U) : U :=
  M.Fcn (M.intvl (M.ofInt 1) (M.addint (M.Len A) (M.Len B)))
    fun k => M.cond (M.leq k (M.Len A)) (M.fapply A k) (M.fapply B (M.subint k (M.Len A)))

/-- `Tail(s)`, as Sequences defines it. -/
def tail (M : Model U) (A : U) : U :=
  M.Case (M.tuple [M.not (M.eq A (M.tuple []))])
    (M.tuple [M.Fcn (M.intvl (M.ofInt 1) (M.subint (M.Len A) (M.ofInt 1))) fun k => M.fapply A (M.addint k (M.ofInt 1))])

/-- `SubSeq(s, m, n)`, as Sequences defines it. -/
def subseq (M : Model U) (S A B : U) : U :=
  M.Fcn (M.intvl (M.ofInt 1) (M.addint (M.ofInt 1) (M.subint B A)))
    fun k => M.fapply S (M.addint k (M.subint A (M.ofInt 1)))

/-- `i + 1` to the `i`-th element of `l`. -/
def seqGraph (M : Model U) (l : List U) : List (U × U) :=
  ((List.range l.length).map fun (i : _root_.Nat) => M.ofInt ((i : _root_.Int) + 1)).zip l

/-- The sequence of `l`: the function on `1..n` that maps `i` to `l`'s `i`-th element. -/
def seqOf (M : Model U) (l : List U) : U :=
  M.Fcn (M.intvl M.one (M.ofInt l.length)) (M.lookup (seqGraph M l))

theorem eq_of_map_inj {α β} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l l' : List α}, l.map f = l'.map f → l = l'
  | [], [], _ => rfl
  | a :: l, b :: l', e => by
    simp only [List.map_cons, List.cons.injEq] at e; rw [hf _ _ e.1, eq_of_map_inj hf e.2]
  | [], _ :: _, e | _ :: _, [], e => by simp at e

variable {M : Model U} (h : M.Axioms)
include h

theorem one_eq : M.one = M.ofInt 1 := succ_ofInt h 0

theorem Fcn_congr {S : U} {e e' : U → U} (he : ∀ x, M.holds (M.mem x S) → e x = e' x) : M.Fcn S e = M.Fcn S e' := by
  apply h.fcnEqual _ _ (h.fcnIsAFcn _ _) (h.fcnIsAFcn _ _)
  · rw [DOMAIN_Fcn h, DOMAIN_Fcn h]; exact holds_eq.2 rfl
  · rw [holds_bAll, DOMAIN_Fcn h]
    intro x hx; rw [Fcn_apply h hx, Fcn_apply h hx, he x hx]; exact holds_eq.2 rfl

/-- `1..n`. -/
theorem holds_mem_seqDom {k : U} {n : _root_.Nat} :
    M.holds (M.mem k (M.intvl M.one (M.ofInt n))) ↔ ∃ i < n, k = M.ofInt (i + 1) := by
  rw [one_eq h, holds_mem_intvl h]
  constructor
  · rintro ⟨r, rfl, h1, h2⟩
    exact ⟨(r - 1).toNat, by omega, by congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, rfl, by omega, by omega⟩

theorem seqGraph_nodup (l : List U) : ((seqGraph M l).map Prod.fst).Nodup := by
  unfold seqGraph
  rw [List.map_fst_zip (by simp)]
  refine List.Pairwise.map _ (fun i j hne e => hne ?_) List.nodup_range
  have := ofInt_inj h e
  omega

theorem lookup_seq {l : List U} {i : _root_.Nat} (hi : i < l.length) :
    M.lookup (seqGraph M l) (M.ofInt (i + 1)) = l[i] := by
  apply lookup_of_mem (seqGraph_nodup h l)
  unfold seqGraph
  have hl : i < (((List.range l.length).map fun (i : _root_.Nat) => M.ofInt ((i : _root_.Int) + 1)).zip l).length := by
    simp [hi]
  have := List.getElem_mem hl
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range] at this
  exact this

theorem seqOf_apply {l : List U} {i : _root_.Nat} (hi : i < l.length) :
    M.fapply (M.seqOf l) (M.ofInt (i + 1)) = l[i] := by
  unfold seqOf
  rw [Fcn_apply h ((holds_mem_seqDom h).2 ⟨i, hi, rfl⟩), lookup_seq h hi]

theorem seqDom_inj {n m : _root_.Nat} (e : M.intvl M.one (M.ofInt n) = M.intvl M.one (M.ofInt m)) : n = m := by
  have k : ∀ {n m : _root_.Nat}, M.intvl M.one (M.ofInt n) = M.intvl M.one (M.ofInt m) → n < m → False := by
    intro n m e hl
    have : M.holds (M.mem (M.ofInt ((m - 1 : _root_.Nat) + 1)) (M.intvl M.one (M.ofInt m))) :=
      (holds_mem_seqDom h).2 ⟨m - 1, by omega, rfl⟩
    rw [← e, holds_mem_seqDom h] at this
    obtain ⟨i, hi, e'⟩ := this
    have := ofInt_inj h e'
    omega
  rcases Nat.lt_trichotomy n m with hl | rfl | hl
  · exact (k e hl).elim
  · rfl
  · exact (k e.symm hl).elim

/-- A function on `1..n` has length `n`. -/
theorem Len_of_DOMAIN {s : U} {n : _root_.Nat} (e : M.DOMAIN s = M.intvl M.one (M.ofInt n)) :
    M.Len s = M.ofInt n := by
  unfold Len
  rw [e]
  refine bChoose_eq h ((ofInt_mem_Nat h).2 (by omega)) (holds_eq.2 rfl) fun y hy e => ?_
  obtain ⟨m, rfl⟩ := Nat_numeral h hy
  exact congrArg (fun n : _root_.Nat => M.ofInt n) (seqDom_inj h (m := m) (holds_eq.1 e)).symm

theorem Len_seqOf (l : List U) : M.Len (M.seqOf l) = M.ofInt l.length := by
  unfold seqOf; exact Len_of_DOMAIN h (DOMAIN_Fcn h _ _)

omit h in
theorem emptySeq_eq : M.emptySeq = M.seqOf [] := by
  unfold emptySeq seqOf; congr

theorem Append_seqOf (l : List U) (a : U) : M.Append (M.seqOf l) a = M.seqOf (l ++ [a]) := by
  unfold Append
  rw [Len_seqOf h, succ_ofInt h]
  have hn : ((l ++ [a]).length : _root_.Int) = (l.length : _root_.Int) + 1 := by simp
  unfold seqOf
  rw [hn]
  apply Fcn_congr h
  intro k hk
  have hk' := hk
  rw [← hn, holds_mem_seqDom h] at hk'
  obtain ⟨i, hi, rfl⟩ := hk'
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  have hlk := lookup_seq h (l := l ++ [a]) (i := i) (by simp; omega)
  rw [hlk]
  by_cases e : i = l.length
  · subst e
    rw [cond_pos (holds_eq.2 (by congr 1)), List.getElem_append_right (by simp)]; simp
  · rw [cond_neg (fun e' => e (by have := ofInt_inj h (holds_eq.1 e'); omega)),
      Fcn_apply h ((holds_mem_seqDom h).2 ⟨i, by omega, rfl⟩), lookup_seq h (by omega : i < l.length),
      List.getElem_append_left]

theorem foldl_Append (l₀ l : List U) : l.foldl M.Append (M.seqOf l₀) = M.seqOf (l₀ ++ l) := by
  induction l generalizing l₀ with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, Append_seqOf h, ih]; simp

/-- `<<a1, ..., an>>` is the function on `1..n` that maps `i` to `ai`. -/
theorem tuple_eq (l : List U) : M.tuple l = M.seqOf l := by
  unfold tuple; rw [emptySeq_eq, foldl_Append h]; rfl

theorem seqOf_inj {l l' : List U} (e : M.seqOf l = M.seqOf l') : l = l' := by
  have hn : l.length = l'.length := by
    have := congrArg M.Len e
    rw [Len_seqOf h, Len_seqOf h] at this
    have := ofInt_inj h this; omega
  apply List.ext_getElem hn
  intro i h1 h2
  rw [← seqOf_apply h h1, ← seqOf_apply h h2, e]

theorem seqOf_Len_apply (l : List U) : M.Len (M.seqOf l) = M.ofInt l.length ∧
    ∀ i (hi : i < l.length), M.fapply (M.seqOf l) (M.ofInt (i + 1)) = l[i] :=
  ⟨Len_seqOf h l, fun _ hi => seqOf_apply h hi⟩

/-- `s \o t` as Sequences defines it, of sequences of `l₁` and `l₂`: the
sequence of `l₁ ++ l₂`. -/
theorem concat_seqOf {A B : U} {l₁ l₂ : List U} (hA : M.Len A = M.ofInt l₁.length)
    (fA : ∀ i (hi : i < l₁.length), M.fapply A (M.ofInt (i + 1)) = l₁[i])
    (hB : M.Len B = M.ofInt l₂.length) (fB : ∀ i (hi : i < l₂.length), M.fapply B (M.ofInt (i + 1)) = l₂[i]) :
    M.concat A B = M.seqOf (l₁ ++ l₂) := by
  unfold concat
  rw [hA, hB, addint_ofInt h, ← one_eq h]
  have hn : ((l₁ ++ l₂).length : _root_.Int) = l₁.length + l₂.length := by simp
  unfold seqOf
  rw [← hn]
  apply Fcn_congr h
  intro k hk
  obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hk
  rw [lookup_seq h hi]
  by_cases e : i < l₁.length
  · rw [cond_pos ((holds_leq_ofInt h).2 (by omega)), fA i e, List.getElem_append_left]
  · rw [cond_neg (fun e' => e (by have := (holds_leq_ofInt h).1 e'; omega)), subint_ofInt h]
    simp only [List.length_append] at hi
    have := fB (i - l₁.length) (by omega)
    rw [show ((i : _root_.Int) + 1 - l₁.length) = ((i - l₁.length : _root_.Nat) : _root_.Int) + 1 by omega, this,
      List.getElem_append_right (by omega)]

/-- Tuples with different elements differ. -/
theorem tuple_inj {l l' : List U} (e : M.tuple l = M.tuple l') : l = l' := by
  rw [tuple_eq h, tuple_eq h] at e; exact seqOf_inj h e

/-- Different strings differ. -/
theorem str_inj {s s' : _root_.String} (e : M.str s = M.str s') : s = s' := by
  unfold str at e
  have e := tuple_inj h e
  apply String.ext
  have hc : ∀ c c' : _root_.Char, M.char (M.numeral (c.toNat / 16)) (M.numeral (c.toNat % 16)) =
      M.char (M.numeral (c'.toNat / 16)) (M.numeral (c'.toNat % 16)) → c = c' := fun c c' e => by
    have e := tuple_inj h e
    simp only [List.cons.injEq, and_true] at e
    have h1 := numeral_inj h e.1
    have h2 := numeral_inj h e.2
    apply Char.toNat_inj.1
    have := Nat.div_add_mod c.toNat 16
    have := Nat.div_add_mod c'.toNat 16
    omega
  exact eq_of_map_inj hc e

/-- The values `CASE` chooses among are those of its true arms. -/
theorem holds_mem_caseArms {ps es : List U} (hl : ps.length = es.length) {x : U} :
    M.holds (M.mem x (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
      fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))) ↔
    ∃ i, ∃ hi : i < ps.length, M.holds ps[i] ∧ x = es[i]'(hl ▸ hi) := by
  rw [holds_mem_UNION h]
  constructor
  · rintro ⟨B, hB, hx⟩
    obtain ⟨k, hk, rfl⟩ := (holds_mem_setOfAll h).1 hB
    rw [tuple_eq h, seqOf, DOMAIN_Fcn h, holds_mem_seqDom h] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    rw [tuple_eq h, tuple_eq h, seqOf_apply h hi, seqOf_apply h (hl ▸ hi), CaseArm] at hx
    by_cases hp : M.holds ps[i]
    · rw [cond_pos hp, holds_mem_addElt h] at hx
      exact ⟨i, hi, hp, hx.resolve_right (not_mem_empty h x)⟩
    · rw [cond_neg hp] at hx; exact absurd hx (not_mem_empty h x)
  · rintro ⟨i, hi, hp, rfl⟩
    refine ⟨M.CaseArm (M.fapply (M.tuple ps) (M.ofInt (i + 1))) (M.fapply (M.tuple es) (M.ofInt (i + 1))),
      (holds_mem_setOfAll h).2 ⟨_, ?_, rfl⟩, ?_⟩
    · rw [tuple_eq h, seqOf, DOMAIN_Fcn h, holds_mem_seqDom h]; exact ⟨i, hi, rfl⟩
    · rw [tuple_eq h, tuple_eq h, seqOf_apply h hi, seqOf_apply h (hl ▸ hi), CaseArm, cond_pos hp,
        holds_mem_addElt h]
      exact .inl rfl

/-- `CASE` with a true arm, its true arms of one value, is that value. -/
theorem Case_eq {ps es : List U} (hl : ps.length = es.length) {u : U}
    (ht : ∃ i, ∃ hi : i < ps.length, M.holds ps[i])
    (hu : ∀ i (hi : i < ps.length), M.holds ps[i] → es[i]'(hl ▸ hi) = u) :
    M.Case (M.tuple ps) (M.tuple es) = u := by
  obtain ⟨i, hi, hp⟩ := ht
  have := M.chooseI (fun x => M.mem x (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
    fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))) es[i]
    ((holds_mem_caseArms h hl).2 ⟨i, hi, hp, rfl⟩)
  obtain ⟨j, hj, hq, e⟩ := (holds_mem_caseArms h hl).1 this
  unfold Case; rw [e]; exact hu j hj hq

theorem holds_none_tuple {ps : List U} :
    M.holds (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) ↔
    ∀ i (hi : i < ps.length), ¬ M.holds ps[i] := by
  rw [holds_bAll, tuple_eq h, seqOf, DOMAIN_Fcn h]
  constructor
  · intro ha i hi
    have := ha _ ((holds_mem_seqDom h).2 ⟨i, hi, rfl⟩)
    rwa [← seqOf, seqOf_apply h hi, holds_not] at this
  · intro ha k hk
    obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hk
    rw [← seqOf, seqOf_apply h hi, holds_not]; exact ha i hi

/-- `CASE ... [] OTHER -> o`, no arm true, is `o`. -/
theorem CaseOther_none {ps es : List U} (hl : ps.length = es.length) {o : U}
    (hn : ∀ i (hi : i < ps.length), ¬ M.holds ps[i]) : M.CaseOther (M.tuple ps) (M.tuple es) o = o := by
  have hc : M.holds (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) :=
    (holds_none_tuple h).2 hn
  have := M.chooseI (fun x => M.mem x (M.union (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
    fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))
    (M.CaseArm (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) o))) o
    ((holds_mem_union h).2 (.inr (by rw [CaseArm, cond_pos hc, holds_mem_addElt h]; exact .inl rfl)))
  unfold CaseOther
  rcases (holds_mem_union h).1 this with hx | hx
  · obtain ⟨i, hi, hp, -⟩ := (holds_mem_caseArms h hl).1 hx
    exact absurd hp (hn i hi)
  · have key : ∀ y, M.holds (M.mem y (M.CaseArm _ o)) → y = o := fun y hy => by
      rw [CaseArm, cond_pos hc, holds_mem_addElt h] at hy; exact hy.resolve_right (not_mem_empty h _)
    exact key _ hx

/-- `CASE ... [] OTHER -> o` with a true arm, its true arms of one value, is that value. -/
theorem CaseOther_eq {ps es : List U} (hl : ps.length = es.length) {o u : U}
    (ht : ∃ i, ∃ hi : i < ps.length, M.holds ps[i])
    (hu : ∀ i (hi : i < ps.length), M.holds ps[i] → es[i]'(hl ▸ hi) = u) :
    M.CaseOther (M.tuple ps) (M.tuple es) o = u := by
  obtain ⟨i, hi, hp⟩ := ht
  have hc : ¬ M.holds (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) :=
    fun hc => (holds_none_tuple h).1 hc i hi hp
  have := M.chooseI (fun x => M.mem x (M.union (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
    fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))
    (M.CaseArm (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) o))) es[i]
    ((holds_mem_union h).2 (.inl ((holds_mem_caseArms h hl).2 ⟨i, hi, hp, rfl⟩)))
  unfold CaseOther
  rcases (holds_mem_union h).1 this with hx | hx
  · obtain ⟨j, hj, hq, e⟩ := (holds_mem_caseArms h hl).1 hx
    rw [e]; exact hu j hj hq
  · have key : ∀ y, ¬ M.holds (M.mem y (M.CaseArm _ o)) := fun y hy => by
      rw [CaseArm, cond_neg hc] at hy; exact not_mem_empty h _ hy
    exact absurd hx (key _)

/-- A `CASE` with a true arm is the value of one. -/
theorem Case_arm {ps es : List U} (hl : ps.length = es.length)
    (ht : ∃ i, ∃ hi : i < ps.length, M.holds ps[i]) :
    ∃ j, ∃ hj : j < ps.length, M.holds ps[j] ∧ M.Case (M.tuple ps) (M.tuple es) = es[j]'(hl ▸ hj) := by
  obtain ⟨i, hi, hp⟩ := ht
  have := M.chooseI (fun x => M.mem x (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
    fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))) es[i]
    ((holds_mem_caseArms h hl).2 ⟨i, hi, hp, rfl⟩)
  obtain ⟨j, hj, hq, e⟩ := (holds_mem_caseArms h hl).1 this
  exact ⟨j, hj, hq, by unfold Case; exact e⟩

/-- A `CASE ... OTHER` with a true arm is the value of one. -/
theorem CaseOther_arm {ps es : List U} (hl : ps.length = es.length) {o : U}
    (ht : ∃ i, ∃ hi : i < ps.length, M.holds ps[i]) :
    ∃ j, ∃ hj : j < ps.length, M.holds ps[j] ∧ M.CaseOther (M.tuple ps) (M.tuple es) o = es[j]'(hl ▸ hj) := by
  obtain ⟨i, hi, hp⟩ := ht
  have hc : ¬ M.holds (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) :=
    fun hc => (holds_none_tuple h).1 hc i hi hp
  have := M.chooseI (fun x => M.mem x (M.union (M.UNION (M.setOfAll (M.DOMAIN (M.tuple ps))
    fun i => M.CaseArm (M.fapply (M.tuple ps) i) (M.fapply (M.tuple es) i)))
    (M.CaseArm (M.bAll (M.DOMAIN (M.tuple ps)) fun i => M.not (M.fapply (M.tuple ps) i)) o))) es[i]
    ((holds_mem_union h).2 (.inl ((holds_mem_caseArms h hl).2 ⟨i, hi, hp, rfl⟩)))
  rcases (holds_mem_union h).1 this with hx | hx
  · obtain ⟨j, hj, hq, e⟩ := (holds_mem_caseArms h hl).1 hx
    exact ⟨j, hj, hq, by unfold CaseOther; exact e⟩
  · rw [CaseArm, cond_neg hc] at hx; exact absurd hx (not_mem_empty h _)

/-- `Tail(s)` of a sequence of `x :: l`: the sequence of `l`. -/
theorem tail_seqOf {A x : U} {l : List U} (hA : M.Len A = M.ofInt (x :: l).length)
    (fA : ∀ i (hi : i < (x :: l).length), M.fapply A (M.ofInt (i + 1)) = (x :: l)[i]) : M.tail A = M.seqOf l := by
  unfold tail
  refine Case_eq h (by simp) ⟨0, by simp, ?_⟩ fun i hi _ => ?_
  · show M.holds (M.not _)
    rw [holds_not, holds_eq]
    intro e
    have := congrArg M.Len e
    rw [hA, tuple_eq h, Len_seqOf h] at this
    have := ofInt_inj h this
    simp at this; omega
  · obtain rfl : i = 0 := by simp at hi; omega
    show M.Fcn _ _ = _
    rw [hA, subint_ofInt h, ← one_eq h, show (((x :: l).length : _root_.Int) - 1) = l.length by simp]
    unfold seqOf
    apply Fcn_congr h
    intro k hk
    obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hk
    rw [lookup_seq h hi, one_eq h, addint_ofInt h,
      show ((i : _root_.Int) + 1 + 1) = ((i + 1 : _root_.Nat) : _root_.Int) + 1 by omega, fA (i + 1) (by simp; omega)]
    simp

/-- `SubSeq(s, m, n)`: the sequence of `s`'s values at `m..n`. -/
theorem subseq_seqOf {S : U} {m n : _root_.Int} {l : List U} (hl : l.length = (1 + n - m).toNat)
    (f : ∀ i (hi : i < l.length), M.fapply S (M.ofInt (i + m)) = l[i]) :
    M.subseq S (M.ofInt m) (M.ofInt n) = M.seqOf l := by
  unfold subseq seqOf
  have hd : M.intvl (M.ofInt 1) (M.ofInt (1 + (n - m))) = M.intvl M.one (M.ofInt l.length) :=
    ext h fun z => by rw [one_eq h, holds_mem_intvl h, holds_mem_intvl h]; exact exists_congr fun r => and_congr_right fun _ => by omega
  rw [subint_ofInt h, addint_ofInt h, hd]
  apply Fcn_congr h
  intro k hk
  obtain ⟨i, hi, rfl⟩ := (holds_mem_seqDom h).1 hk
  rw [subint_ofInt h, addint_ofInt h, lookup_seq h hi, show ((i : _root_.Int) + 1 + (m - 1)) = i + m by omega, f i hi]

end Manyanlib.Ref.Spec.Model
