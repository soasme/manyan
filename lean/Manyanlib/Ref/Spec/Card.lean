import Manyanlib.Ref.Spec.Arith
import Manyanlib.Ref.Spec.Sets
import Manyanlib.Ref.Spec.Tuples

/-!
# Cardinality and `^`, in every model

TLAPS's FiniteSets defines `Cardinality(S)` by a recursive function on
`SUBSET S`, `CHOOSE`n: `CS[T \in SUBSET S] == IF T = {} THEN 0 ELSE
1 + CS[T \ {CHOOSE x : x \in T}]`. Of a set of `n` distinct elements, every
model of the axioms gives it `n` (`card_enum`): a function counting the
elements of each subset satisfies the definition, so the one `CHOOSE`
picks does, and any that does counts. So with `^`, a recursive function
on `Nat` (`powOf_ofInt`).
-/
namespace Manyanlib.Ref.Spec.Model

variable {U : Type _}

/-- FiniteSets.tla's recursion on `SUBSET S`: `CS[T] == IF T = {} THEN 0 ELSE 1 + CS[T \ {CHOOSE x : x \in T}]`, of
`f` for `CS`. -/
def cardBody (M : Model U) (f T : U) : U :=
  M.cond (M.eq T (M.enum [])) (M.ofInt 0)
    (M.addint (M.ofInt 1) (M.fapply f (M.setminus T (M.enum [M.Choice fun x => M.mem x T]))))

/-- `Cardinality(S)`, as FiniteSets defines it. -/
noncomputable def cardOf (M : Model U) (S : U) : U :=
  M.fapply (M.Choice fun f => M.eq f (M.Fcn (M.SUBSET S) (cardBody M f))) S

variable {M : Model U} (h : M.Axioms)
include h

attribute [local instance] Classical.propDecidable in
/-- Of `n` distinct elements, some function meets FiniteSets' recursion on `SUBSET S`, and each that does counts them. -/
theorem card_fix {xs : List U} (hn : xs.Nodup) :
    (∃ f, M.holds (M.eq f (M.Fcn (M.SUBSET (M.enum xs)) (cardBody M f)))) ∧
    ∀ f, M.holds (M.eq f (M.Fcn (M.SUBSET (M.enum xs)) (cardBody M f))) → M.fapply f (M.enum xs) = M.ofInt xs.length := by
  classical
  let S := M.enum xs
  let cnt : U → _root_.Nat := fun T => (xs.filter fun x => decide (M.holds (M.mem x T))).length
  let body := cardBody M
  have inS : ∀ T, M.holds (M.mem T (M.SUBSET S)) → ∀ x, M.holds (M.mem x T) → x ∈ xs := fun T hT x hx =>
    (holds_mem_enum h).1 ((holds_mem_SUBSET h).1 hT x hx)
  -- A subset is empty just where it counts none.
  have zero : ∀ T, M.holds (M.mem T (M.SUBSET S)) → (T = M.enum [] ↔ cnt T = 0) := fun T hT => by
    constructor
    · rintro rfl
      simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro x _ hx; exact not_mem_empty h x hx
    · intro h0
      simp only [cnt, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq] at h0
      exact ext h fun x => ⟨fun hx => absurd hx (h0 x (inS T hT x hx)), fun hx => absurd hx (not_mem_empty h x)⟩
  -- Taking out one of its elements counts one fewer.
  have less : ∀ T x, M.holds (M.mem T (M.SUBSET S)) → M.holds (M.mem x T) →
      M.holds (M.mem (M.setminus T (M.enum [x])) (M.SUBSET S)) ∧ cnt (M.setminus T (M.enum [x])) + 1 = cnt T := by
    intro T x hT hx
    have hmem : ∀ y, M.holds (M.mem y (M.setminus T (M.enum [x]))) ↔ M.holds (M.mem y T) ∧ y ≠ x := fun y => by
      unfold setminus notin
      rw [holds_mem_subsetOf h, holds_not, holds_mem_enum h, List.mem_singleton]
    refine ⟨(holds_mem_SUBSET h).2 fun y hy => (holds_mem_SUBSET h).1 hT y ((hmem y).1 hy).1, ?_⟩
    simp only [cnt, hmem]
    have hf : (xs.filter fun y => decide (M.holds (M.mem y T) ∧ y ≠ x)) =
        (xs.filter fun y => decide (M.holds (M.mem y T))).erase x := by
      rw [List.Nodup.erase_eq_filter (hn.filter _), List.filter_filter]
      congr 1; funext y; by_cases e : y = x <;> simp [e]
    rw [hf, List.length_erase_of_mem (a := x) (List.mem_filter.2 ⟨inS T hT x hx, by simpa using hx⟩)]
    have : 0 < (xs.filter fun y => decide (M.holds (M.mem y T))).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨inS T hT x hx, by simpa using hx⟩)
    omega
  -- `CHOOSE x : x \in T` is in a set not empty.
  have pick : ∀ T, T ≠ M.enum [] → M.holds (M.mem (M.Choice fun x => M.mem x T) T) := fun T hne => by
    by_cases hx : ∃ x, M.holds (M.mem x T)
    · obtain ⟨x, hx⟩ := hx; exact M.chooseI (fun x => M.mem x T) x hx
    · exact absurd (ext h fun x => ⟨fun hx' => absurd ⟨x, hx'⟩ hx, fun hx' => absurd hx' (not_mem_empty h x)⟩) hne
  -- The function counting satisfies the definition.
  have hg : M.holds (M.eq (M.Fcn (M.SUBSET S) fun T => M.ofInt (cnt T))
      (M.Fcn (M.SUBSET S) (body (M.Fcn (M.SUBSET S) fun T => M.ofInt (cnt T))))) := by
    refine holds_eq.2 (Fcn_congr h fun T hT => ?_)
    by_cases he : T = M.enum []
    · simp only [body, cardBody]; rw [cond_pos (holds_eq.2 he), (zero T hT).1 he]; rfl
    · simp only [body, cardBody]
      rw [cond_neg (fun e => he (holds_eq.1 e))]
      obtain ⟨hT', hc⟩ := less T _ hT (pick T he)
      rw [Fcn_apply h hT', addint_ofInt h, ← hc]; congr 1; push_cast; omega
  refine ⟨⟨_, hg⟩, fun f hf => ?_⟩
  replace hf := holds_eq.1 hf
  have counts : ∀ k T, M.holds (M.mem T (M.SUBSET S)) → cnt T = k → M.fapply f T = M.ofInt k := by
    intro k
    induction k with
    | zero =>
      intro T hT hk
      rw [hf, Fcn_apply h hT]; simp only [cardBody]
      rw [cond_pos (holds_eq.2 ((zero T hT).2 hk))]; rfl
    | succ k ih =>
      intro T hT hk
      have he : T ≠ M.enum [] := fun e => by have := (zero T hT).1 e; omega
      rw [hf, Fcn_apply h hT]; simp only [cardBody]
      rw [cond_neg (fun e => he (holds_eq.1 e))]
      obtain ⟨hT', hc⟩ := less T _ hT (pick T he)
      rw [ih _ hT' (by omega), addint_ofInt h]; congr 1; push_cast; omega
  refine counts _ S ((holds_mem_SUBSET h).2 fun _ hx => hx) ?_
  simp only [cnt, S]
  rw [List.filter_eq_self.2 fun x hx => by simp [holds_mem_enum h, hx]]

/-- Of `n` distinct elements, `Cardinality` is `n`. -/
theorem card_enum {xs : List U} (hn : xs.Nodup) : cardOf M (M.enum xs) = M.ofInt xs.length :=
  (card_fix h hn).2 _ (M.chooseI (fun f => M.eq f (M.Fcn (M.SUBSET (M.enum xs)) (cardBody M f))) _ (card_fix h hn).1.choose_spec)

/-- `E[n \in Nat] == IF n = 0 THEN 1 ELSE a * E[n-1]`, `CHOOSE`n. -/
noncomputable def powFcn (M : Model U) (a : U) : U :=
  M.Choice fun f => M.eq f (M.Fcn M.Nat fun n =>
    M.cond (M.eq n (M.ofInt 0)) (M.ofInt 1) (M.multint a (M.fapply f (M.subint n (M.ofInt 1)))))

/-- `a ^ b`, as the prelude defines it after ProtoReals. -/
noncomputable def powOf (M : Model U) (a b : U) : U :=
  M.cond (M.conj (M.mem b M.Nat) (M.disj (M.not (M.eq a (M.ofInt 0))) (M.not (M.eq b (M.ofInt 0)))))
    (M.fapply (M.powFcn a) b)
    (M.cond (M.conj (M.mem b M.Int) (M.disj (M.eq a (M.ofInt 1)) (M.eq a (M.uminus (M.ofInt 1)))))
      (M.fapply (M.powFcn a) (M.uminus b)) (M.Choice fun _ => M.FALSE))

attribute [local instance] Classical.propDecidable in
/-- The function `CHOOSE` picks is the powers. -/
theorem powFcn_numeral (a : _root_.Int) (j : _root_.Nat) : M.fapply (M.powFcn (M.ofInt a)) (M.numeral j) = M.ofInt (a ^ j) := by
  let idx : U → _root_.Nat := fun n => if hn : ∃ j, n = M.numeral j then Classical.choose hn else 0
  have hidx : ∀ j, idx (M.numeral j) = j := fun j => by
    have hn : ∃ i, M.numeral j = M.numeral i := ⟨j, rfl⟩
    simp only [idx, hn, dite_true]
    exact (numeral_inj h (Classical.choose_spec hn)).symm
  let body : U → U → U := fun f n =>
    M.cond (M.eq n (M.ofInt 0)) (M.ofInt 1) (M.multint (M.ofInt a) (M.fapply f (M.subint n (M.ofInt 1))))
  have step : ∀ (f : U) (i : _root_.Nat), body f (M.numeral (i + 1)) =
      M.multint (M.ofInt a) (M.fapply f (M.numeral i)) := fun f i => by
    simp only [body]
    rw [cond_neg (A := M.eq (M.numeral (i + 1)) (M.ofInt 0))
      (fun e => Nat.succ_ne_zero i (numeral_inj h (m := 0) (holds_eq.1 e)))]
    congr 2
    show M.subint (M.ofInt (i + 1 : _root_.Nat)) (M.ofInt 1) = M.ofInt (i : _root_.Nat)
    rw [subint_ofInt h]; congr 1; omega
  have zero : ∀ f, body f (M.numeral 0) = M.ofInt 1 := fun f => cond_pos (holds_eq.2 rfl) _ _
  have hg : M.holds (M.eq (M.Fcn M.Nat fun n => M.ofInt (a ^ idx n))
      (M.Fcn M.Nat (body (M.Fcn M.Nat fun n => M.ofInt (a ^ idx n))))) := by
    refine holds_eq.2 (Fcn_congr h fun n hn => ?_)
    obtain ⟨j, rfl⟩ := Nat_numeral h hn
    cases j with
    | zero => rw [zero, hidx, Int.pow_zero]
    | succ i =>
      rw [step, Fcn_apply h (numeral_mem_Nat h i), hidx, hidx, multint_ofInt h, Int.pow_succ, Int.mul_comm]
  have hf := M.chooseI (fun f => M.eq f (M.Fcn M.Nat (body f))) _ hg
  show M.fapply (M.Choice fun f => M.eq f (M.Fcn M.Nat (body f))) (M.numeral j) = _
  generalize M.Choice (fun f => M.eq f (M.Fcn M.Nat (body f))) = f at hf ⊢
  replace hf := holds_eq.1 hf
  induction j with
  | zero => rw [hf, Fcn_apply h (numeral_mem_Nat h 0), zero, Int.pow_zero]
  | succ i ih => rw [hf, Fcn_apply h (numeral_mem_Nat h _), step, ih, multint_ofInt h, Int.pow_succ, Int.mul_comm]

/-- `a ^ b` of integers, a natural power but `0 ^ 0`, or a negative one of
`1` or `-1`, is the integer. -/
theorem powOf_ofInt {a b : _root_.Int} (hab : 0 < b ∨ (b = 0 ∧ a ≠ 0)) :
    M.powOf (M.ofInt a) (M.ofInt b) = M.ofInt (a ^ b.toNat) := by
  have hb : 0 ≤ b := by omega
  unfold powOf
  rw [cond_pos]
  · obtain ⟨j, rfl⟩ : ∃ j : _root_.Nat, b = j := ⟨b.toNat, by omega⟩
    exact powFcn_numeral h a j
  rw [holds_conj, holds_disj, holds_not, holds_not, holds_eq, holds_eq, ofInt_mem_Nat h]
  refine ⟨hb, ?_⟩
  rcases hab with hab | ⟨rfl, hab⟩
  · exact .inr fun e => by have := ofInt_inj h e; omega
  · exact .inl fun e => hab (ofInt_inj h e)

theorem powOf_ofInt_neg {a b : _root_.Int} (hb : b < 0) (ha : a = 1 ∨ a = -1) :
    M.powOf (M.ofInt a) (M.ofInt b) = M.ofInt (a ^ b.natAbs) := by
  unfold powOf
  rw [cond_neg, cond_pos]
  · rw [uminus_ofInt h]
    obtain ⟨j, hj⟩ : ∃ j : _root_.Nat, -b = j := ⟨b.natAbs, by omega⟩
    rw [hj, show b.natAbs = j by omega]
    exact powFcn_numeral h a j
  · rw [holds_conj, holds_disj, holds_eq, holds_eq, uminus_ofInt h]
    exact ⟨ofInt_mem_Int h b, ha.imp (congrArg _) (congrArg _)⟩
  · rw [holds_conj, ofInt_mem_Nat h]; exact fun ⟨e, _⟩ => by omega

/-- `F[i \in 0..Len(s)] == IF i = 0 THEN <<>> ELSE IF Test(s[i]) THEN
Append(F[i-1], s[i]) ELSE F[i-1]`, `CHOOSE`n. -/
noncomputable def selectFcn (M : Model U) (s : U) (T : U → U) : U :=
  M.Choice fun f => M.eq f (M.Fcn (M.intvl (M.ofInt 0) (M.Len s)) fun i =>
    M.cond (M.eq i (M.ofInt 0)) (M.tuple [])
      (M.cond (T (M.fapply s i)) (M.concat (M.fapply f (M.subint i (M.ofInt 1))) (M.tuple [M.fapply s i]))
        (M.fapply f (M.subint i (M.ofInt 1)))))

/-- `SelectSeq(s, Test)`, as Sequences defines it. -/
noncomputable def selectOf (M : Model U) (s : U) (T : U → U) : U := M.fapply (M.selectFcn s T) (M.Len s)

theorem concat_seqOf' (a b : List U) : M.concat (M.seqOf a) (M.seqOf b) = M.seqOf (a ++ b) :=
  concat_seqOf h (Len_seqOf h a) (fun _ hi => seqOf_apply h hi) (Len_seqOf h b) (fun _ hi => seqOf_apply h hi)

attribute [local instance] Classical.propDecidable in
/-- `SelectSeq` of a sequence: the elements `Test` holds of, in order. -/
theorem selectOf_seq {s : U} {l : List U} (hL : M.Len s = M.ofInt l.length)
    (hs : ∀ i (hi : i < l.length), M.fapply s (M.ofInt (i + 1)) = l[i]) (T : U → U) :
    M.selectOf s T = M.seqOf (l.filter fun u => decide (M.holds (T u))) := by
  let p : U → Bool := fun u => decide (M.holds (T u))
  let idx : U → _root_.Nat := fun k => if hk : ∃ j : _root_.Nat, k = M.ofInt j then Classical.choose hk else 0
  have hidx : ∀ j : _root_.Nat, idx (M.ofInt j) = j := fun j => by
    have hk : ∃ i : _root_.Nat, M.ofInt (j : _root_.Int) = M.ofInt (i : _root_.Int) := ⟨j, rfl⟩
    simp only [idx, hk, dite_true]
    have := ofInt_inj h (Classical.choose_spec hk); omega
  let D := M.intvl (M.ofInt 0) (M.ofInt l.length)
  have hD : ∀ k, M.holds (M.mem k D) ↔ ∃ j : _root_.Nat, j ≤ l.length ∧ k = M.ofInt j := fun k => by
    rw [holds_mem_intvl h]
    constructor
    · rintro ⟨r, rfl, h1, h2⟩; exact ⟨r.toNat, by omega, by congr 1; omega⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, rfl, by omega, by omega⟩
  let body : U → U → U := fun f i =>
    M.cond (M.eq i (M.ofInt 0)) (M.tuple [])
      (M.cond (T (M.fapply s i)) (M.concat (M.fapply f (M.subint i (M.ofInt 1))) (M.tuple [M.fapply s i]))
        (M.fapply f (M.subint i (M.ofInt 1))))
  have zero : ∀ f, body f (M.ofInt (0 : _root_.Nat)) = M.seqOf [] := fun f => by
    simp only [body]; rw [cond_pos (A := M.eq (M.ofInt ((0 : _root_.Nat) : _root_.Int)) (M.ofInt 0)) (holds_eq.2 rfl), tuple_eq h]
  have step : ∀ f (i : _root_.Nat) (hi : i < l.length), body f (M.ofInt (i + 1 : _root_.Nat)) =
      M.cond (T l[i]) (M.concat (M.fapply f (M.ofInt (i : _root_.Nat))) (M.seqOf [l[i]])) (M.fapply f (M.ofInt (i : _root_.Nat))) := by
    intro f i hi
    simp only [body]
    rw [cond_neg (A := M.eq (M.ofInt (i + 1 : _root_.Nat)) (M.ofInt 0)) (fun e => by have := ofInt_inj h (holds_eq.1 e); omega),
      subint_ofInt h, show ((i + 1 : _root_.Nat) : _root_.Int) - 1 = (i : _root_.Nat) by omega,
      show ((i + 1 : _root_.Nat) : _root_.Int) = (i : _root_.Int) + 1 by omega, hs i hi, tuple_eq h]
  have next : ∀ (i : _root_.Nat) (hi : i < l.length) (A : U), A = M.seqOf ((l.take i).filter p) →
      M.cond (T l[i]) (M.concat A (M.seqOf [l[i]])) A = M.seqOf ((l.take (i + 1)).filter p) := by
    intro i hi A hA
    rw [List.take_succ, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append, hA]
    by_cases ht : M.holds (T l[i])
    · rw [cond_pos ht, concat_seqOf' h]; simp [p, ht]
    · rw [cond_neg ht]; simp [p, ht]
  let g := M.Fcn D fun k => M.seqOf ((l.take (idx k)).filter p)
  have hg : M.holds (M.eq g (M.Fcn D (body g))) := by
    refine holds_eq.2 (Fcn_congr h fun k hk => ?_)
    obtain ⟨j, hj, rfl⟩ := (hD k).1 hk
    cases j with
    | zero => rw [zero, hidx]; rfl
    | succ i =>
      rw [step g i (by omega), Fcn_apply h ((hD _).2 ⟨i, by omega, rfl⟩), hidx, hidx]
      exact (next i (by omega) _ rfl).symm
  have hf := M.chooseI (fun f => M.eq f (M.Fcn D (body f))) _ hg
  unfold selectOf selectFcn
  rw [hL]
  show M.fapply (M.Choice fun f => M.eq f (M.Fcn D (body f))) (M.ofInt (l.length : _root_.Nat)) = _
  generalize M.Choice (fun f => M.eq f (M.Fcn D (body f))) = f at hf ⊢
  replace hf := holds_eq.1 hf
  have key : ∀ j ≤ l.length, M.fapply f (M.ofInt (j : _root_.Nat)) = M.seqOf ((l.take j).filter p) := by
    intro j hj
    induction j with
    | zero => rw [hf, Fcn_apply h ((hD _).2 ⟨0, hj, rfl⟩), zero]; rfl
    | succ i ih =>
      rw [hf, Fcn_apply h ((hD _).2 ⟨i + 1, hj, rfl⟩), step f i (by omega)]
      exact next i (by omega) _ (ih (by omega))
  rw [key _ (Nat.le_refl _), List.take_length]

attribute [local instance] Classical.propDecidable in
/-- `f[n \in Nat] == G(f, n)`, `G` at `n` of `f` only by `f[n - j]`, `1 <= j <= c` (so at `n < c` not of `f`
at all): the function `CHOOSE` picks satisfies it (strong recursion on `n`). -/
theorem natRecK_fix (c : _root_.Nat) (G : U → U → U)
    (hG : ∀ f f' n, (∀ j, 1 ≤ j → j ≤ c → j ≤ n →
      M.fapply f (M.numeral (n - j)) = M.fapply f' (M.numeral (n - j))) →
      G f (M.numeral n) = G f' (M.numeral n)) :
    let F := M.Choice fun f => M.eq f (M.Fcn M.Nat (G f))
    F = M.Fcn M.Nat (G F) := by
  intro F
  let idx : U → _root_.Nat := fun n => if hn : ∃ j, n = M.numeral j then Classical.choose hn else 0
  have hidx : ∀ j, idx (M.numeral j) = j := fun j => by
    have hn : ∃ i, M.numeral j = M.numeral i := ⟨j, rfl⟩
    simp only [idx, hn, dite_true]
    exact (numeral_inj h (Classical.choose_spec hn)).symm
  -- the value at `n`, from those below it
  let vals : _root_.Nat → U := WellFounded.fix (C := fun _ => U) Nat.lt_wfRel.wf fun n ih =>
    G (M.Fcn M.Nat fun m => if hm : idx m < n then ih (idx m) hm else M.emptyset) (M.numeral n)
  let g := M.Fcn M.Nat fun n => vals (idx n)
  have key : ∀ n, G g (M.numeral n) = vals n := fun n => by
    have e : vals n = G (M.Fcn M.Nat fun m => if hm : idx m < n then vals (idx m) else M.emptyset) (M.numeral n) :=
      WellFounded.fix_eq _ _ n
    rw [e]
    refine hG _ _ n fun j hj1 hjc hjn => ?_
    have hlt : n - j < n := by omega
    rw [Fcn_apply h (numeral_mem_Nat h _), Fcn_apply h (numeral_mem_Nat h _), hidx, dif_pos hlt]
  have hg : M.holds (M.eq g (M.Fcn M.Nat (G g))) := by
    refine holds_eq.2 (Fcn_congr h fun n hn => ?_)
    obtain ⟨j, rfl⟩ := Nat_numeral h hn
    rw [hidx, key]
  exact holds_eq.1 (M.chooseI (fun f => M.eq f (M.Fcn M.Nat (G f))) _ hg)

attribute [local instance] Classical.propDecidable in
/-- `f[n \in Nat] == G(f, n)`, `G` at `0` not of `f` and at `n + 1` of `f`
only by `f[n]`: the case `c = 1` of `natRecK_fix`. -/
theorem natRec_fix (G : U → U → U) (h0 : ∀ f f', G f (M.numeral 0) = G f' (M.numeral 0))
    (hs : ∀ f f' j, M.fapply f (M.numeral j) = M.fapply f' (M.numeral j) →
      G f (M.numeral (j + 1)) = G f' (M.numeral (j + 1))) :
    let F := M.Choice fun f => M.eq f (M.Fcn M.Nat (G f))
    F = M.Fcn M.Nat (G F) :=
  natRecK_fix h 1 G fun f f' n hj => by
    cases n with
    | zero => exact h0 f f'
    | succ j => exact hs f f' j (by simpa using hj 1 (Nat.le_refl _) (Nat.le_refl _) (Nat.succ_pos _))

end Manyanlib.Ref.Spec.Model
