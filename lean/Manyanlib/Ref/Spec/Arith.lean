import Manyanlib.Ref.Spec.Peano

/-!
# Integer arithmetic, in every model

Each element of `Int` is a numeral or the minus of one (`Int_ofInt`), so
a function on `Int` is given by its values at `ofInt z`, and the one
`int_primrec` chooses is the one its equations give (`primrec_ofInt`).
So `+`, `*`, `<=` and `\div` of numerals are Lean's.
-/
namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U} (h : M.Axioms)
include h

/-- `CHOOSE x \in S : P(x)` is the one `x` of `S` that `P` holds of, where it is one. -/
theorem bChoose_eq {S x : U} {P : U → U} (hx : M.holds (M.mem x S)) (hp : M.holds (P x))
    (hu : ∀ y, M.holds (M.mem y S) → M.holds (P y) → y = x) : M.bChoose S P = x := by
  have := M.chooseI (fun y => M.conj (M.mem y S) (P y)) x (holds_conj.2 ⟨hx, hp⟩)
  obtain ⟨h1, h2⟩ := holds_conj.1 this
  exact hu _ h1 h2

theorem Nat_numeral {k : U} (hk : M.holds (M.mem k M.Nat)) : ∃ n, k = M.numeral n := by
  let S := M.subsetOf M.Nat fun k => VN.prop M (∃ n, k = M.numeral n)
  have hS : ∀ x, M.holds (M.mem x S) ↔ M.holds (M.mem x M.Nat) ∧ ∃ n, x = M.numeral n := fun x => by
    rw [holds_mem_subsetOf h, VN.holds_prop]
  have hind := (peano h).ind S ((holds_mem_SUBSET h).2 fun x hx => ((hS x).1 hx).1)
    ⟨(hS _).2 ⟨(peano h).zero, 0, rfl⟩, fun n hn => by
      obtain ⟨hn', m, rfl⟩ := (hS n).1 hn
      exact (hS _).2 ⟨Succ_mem_Nat h hn', m + 1, (numeral_succ h m).symm⟩⟩
  exact ((hS k).1 (holds_bAll.1 hind k hk)).2

theorem ofInt_mem_Int (z : _root_.Int) : M.holds (M.mem (M.ofInt z) M.Int) := by
  cases z with
  | ofNat n => exact Nat_sub_Int h (numeral_mem_Nat h n)
  | negSucc n => exact ((holds_mem_FuncSet h).1 (peano h).cpl).2.2 _ (Nat_sub_Int h (numeral_mem_Nat h _))

theorem Int_ofInt {k : U} (hk : M.holds (M.mem k M.Int)) : ∃ z, k = M.ofInt z := by
  rw [(peano h).int, holds_mem_union h, holds_mem_setOfAll h] at hk
  rcases hk with hk | ⟨n, hn, rfl⟩
  · obtain ⟨n, rfl⟩ := Nat_numeral h hk; exact ⟨n, rfl⟩
  · obtain ⟨m, rfl⟩ := Nat_numeral h hn
    cases m with
    | zero => exact ⟨0, (peano h).cpl_zero⟩
    | succ m => exact ⟨.negSucc m, rfl⟩

theorem ofInt_mem_Nat {z : _root_.Int} : M.holds (M.mem (M.ofInt z) M.Nat) ↔ 0 ≤ z := by
  cases z with
  | ofNat n => exact ⟨fun _ => Int.natCast_nonneg n, fun _ => numeral_mem_Nat h n⟩
  | negSucc n => exact ⟨fun hm => (uminus_numeral_not_mem_Nat h n hm).elim, fun hz => by simp at hz⟩

theorem uminus_ofInt (z : _root_.Int) : M.uminus (M.ofInt z) = M.ofInt (-z) := by
  match z with
  | 0 => exact (peano h).cpl_zero
  | .ofNat (n + 1) => rfl
  | .negSucc n => exact (peano h).cpl_cpl _ (Nat_sub_Int h (numeral_mem_Nat h _))

theorem succ_ofInt (z : _root_.Int) : M.fapply M.succ (M.ofInt z) = M.ofInt (z + 1) := by
  cases z with
  | ofNat n => rw [ofInt, succ_nat h (numeral_mem_Nat h n), ← numeral_succ h]; rfl
  | negSucc m =>
    have hnot := uminus_numeral_not_mem_Nat h m
    unfold succ
    rw [Fcn_apply h (ofInt_mem_Int h _), ofInt, cond_neg hnot]
    have : M.bChoose M.Nat (fun k => M.eq (M.uminus (M.numeral (m + 1))) (M.uminus (M.fapply M.Succ k))) =
        M.numeral m := by
      refine bChoose_eq h (numeral_mem_Nat h m) (holds_eq.2 (by rw [numeral_succ h])) fun y hy e => ?_
      obtain ⟨j, rfl⟩ := Nat_numeral h hy
      rw [← numeral_succ h] at e
      have := ofInt_inj h (a := .negSucc m) (b := .negSucc j) (holds_eq.1 e)
      cases this; rfl
    rw [this, show (M.numeral m) = M.ofInt m from rfl, uminus_ofInt h]
    congr 1; omega

theorem pred_ofInt (z : _root_.Int) : M.fapply M.pred (M.ofInt z) = M.ofInt (z - 1) := by
  unfold pred
  rw [Fcn_apply h (ofInt_mem_Int h _)]
  refine bChoose_eq h (ofInt_mem_Int h _) (holds_eq.2 (by rw [succ_ofInt h]; congr 1; omega)) fun y hy e => ?_
  obtain ⟨w, rfl⟩ := Int_ofInt h hy
  rw [succ_ofInt h] at e
  have := ofInt_inj h (holds_eq.1 e)
  congr 1; omega

theorem bAll_Nat {Q : U → U} : M.holds (M.bAll M.Nat Q) ↔ ∀ m : _root_.Nat, M.holds (Q (M.numeral m)) := by
  rw [holds_bAll]
  exact ⟨fun hq m => hq _ (numeral_mem_Nat h m), fun hq k hk => by obtain ⟨m, rfl⟩ := Nat_numeral h hk; exact hq m⟩

theorem succ_numeral (m : _root_.Nat) : M.fapply M.succ (M.numeral m) = M.ofInt (m + 1) := succ_ofInt h m

theorem uminus_numeral (m : _root_.Nat) : M.uminus (M.numeral m) = M.ofInt (-m) := uminus_ofInt h m

/-- The function `int_primrec` chooses has at each integer the value its equations give. -/
theorem primrec_ofInt {S base : U} {pstep nstep : U → U → U → U} (g : _root_.Int → U)
    (hS : ∀ z, M.holds (M.mem (g z) S)) (h0 : g 0 = base)
    (hp : ∀ m : _root_.Nat, g (m + 1) = pstep (M.numeral m) (g m) (g (-m)))
    (hn : ∀ m : _root_.Nat, g (-(m + 1)) = nstep (M.numeral m) (g m) (g (-m))) (z : _root_.Int) :
    M.fapply (M.int_primrec S base pstep nstep) (M.ofInt z) = g z := by
  classical
  -- What a function on `Int` must satisfy, at the numerals.
  have eqs : ∀ f, M.holds (M.conj (M.eq (M.fapply f M.zero) base) <|
      M.conj (M.bAll M.Nat fun n => M.eq (M.fapply f (M.fapply M.succ n)) (pstep n (M.fapply f n) (M.fapply f (M.uminus n))))
        (M.bAll M.Nat fun n => M.eq (M.fapply f (M.uminus (M.fapply M.succ n))) (nstep n (M.fapply f n) (M.fapply f (M.uminus n))))) ↔
      M.fapply f (M.ofInt 0) = base ∧
      (∀ m : _root_.Nat, M.fapply f (M.ofInt (m + 1)) = pstep (M.numeral m) (M.fapply f (M.ofInt m)) (M.fapply f (M.ofInt (-m)))) ∧
      ∀ m : _root_.Nat, M.fapply f (M.ofInt (-(m + 1))) = nstep (M.numeral m) (M.fapply f (M.ofInt m)) (M.fapply f (M.ofInt (-m))) := by
    intro f
    rw [holds_conj, holds_conj, holds_eq, bAll_Nat h, bAll_Nat h]
    simp only [holds_eq, succ_numeral h, uminus_numeral h, uminus_ofInt h]
    rfl
  -- `g` as a function on `Int`
  let G : U → U := fun k => if hk : M.holds (M.mem k M.Int) then g (Classical.choose (Int_ofInt h hk)) else M.emptyset
  have hG : ∀ z, G (M.ofInt z) = g z := fun z => by
    simp only [G, dif_pos (ofInt_mem_Int h z)]
    rw [← ofInt_inj h (Classical.choose_spec (Int_ofInt h (ofInt_mem_Int h z)))]
  have hF : ∀ z, M.fapply (M.Fcn M.Int G) (M.ofInt z) = g z := fun z => by
    rw [Fcn_apply h (ofInt_mem_Int h z), hG]
  have hFS : M.holds (M.mem (M.Fcn M.Int G) (M.FuncSet M.Int S)) := Fcn_mem_FuncSet h fun k hk => by
    obtain ⟨z, rfl⟩ := Int_ofInt h hk; rw [hG]; exact hS z
  have hFP := (eqs (M.Fcn M.Int G)).2 ⟨by rw [hF]; exact h0, fun m => by rw [hF, hF, hF]; exact hp m,
    fun m => by rw [hF, hF, hF]; exact hn m⟩
  -- the function chosen
  let P : U → U := fun f => M.conj (M.eq (M.fapply f M.zero) base) <|
      M.conj (M.bAll M.Nat fun n => M.eq (M.fapply f (M.fapply M.succ n)) (pstep n (M.fapply f n) (M.fapply f (M.uminus n))))
        (M.bAll M.Nat fun n => M.eq (M.fapply f (M.uminus (M.fapply M.succ n))) (nstep n (M.fapply f n) (M.fapply f (M.uminus n))))
  have hc : M.holds (M.conj (M.mem (M.int_primrec S base pstep nstep) (M.FuncSet M.Int S)) (P (M.int_primrec S base pstep nstep))) :=
    M.chooseI (fun f => M.conj (M.mem f (M.FuncSet M.Int S)) (P f)) (M.Fcn M.Int G) (holds_conj.2 ⟨hFS, hFP⟩)
  obtain ⟨-, hc⟩ := holds_conj.1 hc
  obtain ⟨c0, cp, cn⟩ := (eqs _).1 hc
  have key : ∀ m : _root_.Nat, M.fapply (M.int_primrec S base pstep nstep) (M.ofInt m) = g m ∧
      M.fapply (M.int_primrec S base pstep nstep) (M.ofInt (-m)) = g (-m) := by
    intro m
    induction m with
    | zero => exact ⟨c0.trans h0.symm, c0.trans h0.symm⟩
    | succ m ih =>
      have e1 := cp m
      have e2 := cn m
      rw [ih.1, ih.2] at e1 e2
      have : ((m + 1 : _root_.Nat) : _root_.Int) = (m : _root_.Int) + 1 := by omega
      rw [this]
      exact ⟨e1.trans (hp m).symm, e2.trans (hn m).symm⟩
  rcases Int.natAbs_eq z with e | e <;> rw [e]
  · exact (key _).1
  · exact (key _).2

/-! ## The operators of Integers, on numerals -/

theorem addint_ofInt (a b : _root_.Int) : M.addint (M.ofInt a) (M.ofInt b) = M.ofInt (a + b) := by
  rw [h.addint_def _ _ (ofInt_mem_Int h a) (ofInt_mem_Int h b)]
  exact primrec_ofInt h (fun z => M.ofInt (a + z)) (fun _ => ofInt_mem_Int h _) (by rw [Int.add_zero])
    (fun m => by rw [succ_ofInt h]; congr 1; omega)
    (fun m => by rw [pred_ofInt h]; congr 1; omega) b

theorem subint_ofInt (a b : _root_.Int) : M.subint (M.ofInt a) (M.ofInt b) = M.ofInt (a - b) := by
  rw [subint, uminus_ofInt h, addint_ofInt h]; rfl

theorem multint_ofInt (a b : _root_.Int) : M.multint (M.ofInt a) (M.ofInt b) = M.ofInt (a * b) := by
  rw [h.multint_def _ _ (ofInt_mem_Int h a) (ofInt_mem_Int h b)]
  exact primrec_ofInt h (fun z => M.ofInt (a * z)) (fun _ => ofInt_mem_Int h _) (by rw [Int.mul_zero]; rfl)
    (fun m => by rw [addint_ofInt h]; congr 1; rw [Int.mul_add, Int.mul_one])
    (fun m => by rw [subint_ofInt h]; congr 1; rw [Int.mul_neg, Int.mul_neg, Int.mul_add, Int.mul_one]; omega) b

/-- `a <= b`, a Boolean. -/
theorem leq_ofInt (a b : _root_.Int) : M.leq (M.ofInt a) (M.ofInt b) = if a ≤ b then M.TRUE else M.FALSE := by
  rw [h.int_leq_def _ _ (ofInt_mem_Int h a) (ofInt_mem_Int h b), subint_ofInt h]
  split
  · exact (ofInt_mem_Nat h).2 (by omega)
  · rcases mem_bool h (M.ofInt (b - a)) M.Nat with e | e
    · exact absurd ((ofInt_mem_Nat h).1 e) (by omega)
    · exact e

theorem holds_leq_ofInt {a b : _root_.Int} : M.holds (M.leq (M.ofInt a) (M.ofInt b)) ↔ a ≤ b := by
  rw [leq_ofInt h]; split
  · exact ⟨fun _ => by assumption, fun _ => rfl⟩
  · exact ⟨fun e => absurd e M.falseE, fun e => absurd e ‹_›⟩

theorem holds_mem_intvl {k : U} {i j : _root_.Int} :
    M.holds (M.mem k (M.intvl (M.ofInt i) (M.ofInt j))) ↔ ∃ r, k = M.ofInt r ∧ i ≤ r ∧ r ≤ j := by
  unfold intvl
  rw [holds_mem_subsetOf h, holds_conj]
  constructor
  · rintro ⟨hk, hl⟩
    obtain ⟨r, rfl⟩ := Int_ofInt h hk
    exact ⟨r, rfl, (holds_leq_ofInt h).1 hl.1, (holds_leq_ofInt h).1 hl.2⟩
  · rintro ⟨r, rfl, hi, hj⟩
    exact ⟨ofInt_mem_Int h r, (holds_leq_ofInt h).2 hi, (holds_leq_ofInt h).2 hj⟩

/-- `a \div b`, for `b > 0`, rounds down. -/
theorem div_ofInt (a b : _root_.Int) (hb : 0 < b) : M.div (M.ofInt a) (M.ofInt b) = M.ofInt (a / b) := by
  rw [h.int_div_def _ _ (ofInt_mem_Int h a) (ofInt_mem_Int h b)]
  have one : M.one = M.ofInt 1 := succ_ofInt h 0
  rw [one, subint_ofInt h]
  refine bChoose_eq h (ofInt_mem_Int h _) ?_ fun y hy e => ?_
  · refine holds_bEx.2 ⟨M.ofInt (a % b), (holds_mem_intvl h (i := 0)).2 ⟨_, rfl, Int.emod_nonneg _ (by omega),
      by have := Int.emod_lt_of_pos a hb; omega⟩, holds_eq.2 ?_⟩
    rw [multint_ofInt h, addint_ofInt h]; congr 1
    have := _root_.Int.emod_add_ediv_mul a b; rw [_root_.Int.mul_comm] at this; omega
  · obtain ⟨q, rfl⟩ := Int_ofInt h hy
    obtain ⟨k, hk, e⟩ := holds_bEx.1 e
    obtain ⟨r, rfl, h0, h1⟩ := (holds_mem_intvl h (i := 0)).1 hk
    rw [multint_ofInt h, addint_ofInt h] at e
    have e := ofInt_inj h (holds_eq.1 e)
    congr 1
    exact ((Int.ediv_emod_unique hb).2 ⟨by omega, h0, by omega⟩).1.symm

theorem mod_ofInt (a b : _root_.Int) (hb : 0 < b) : M.mod (M.ofInt a) (M.ofInt b) = M.ofInt (a % b) := by
  rw [mod, div_ofInt h a b hb, multint_ofInt h, subint_ofInt h]; congr 1
  have := _root_.Int.emod_add_ediv_mul a b; rw [_root_.Int.mul_comm] at this; omega

/-- `\leq` on `Int` is antisymmetric. -/
theorem leq_antisymm (a b : U) (ha : M.holds (M.mem a M.Int)) (hb : M.holds (M.mem b M.Int))
    (h1 : M.holds (M.leq a b)) (h2 : M.holds (M.leq b a)) : a = b := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha
  obtain ⟨y, rfl⟩ := Int_ofInt h hb
  rw [holds_leq_ofInt h] at h1 h2
  rw [show x = y by omega]

theorem mem_Int_of_Nat (a : U) (ha : M.holds (M.mem a M.Nat)) : M.holds (M.mem a M.Int) := Nat_sub_Int h ha

/-- A member of `Int` that is not in `Nat` is below any member of `Nat`. -/
theorem leq_of_not_Nat (a b : U) (ha : M.holds (M.mem a M.Int)) (hna : ¬ M.holds (M.mem a M.Nat))
    (hb : M.holds (M.mem b M.Nat)) : M.holds (M.leq a b) := by
  obtain ⟨x, rfl⟩ := Int_ofInt h ha
  obtain ⟨y, rfl⟩ := Int_ofInt h (Nat_sub_Int h hb)
  rw [ofInt_mem_Nat h] at hna hb
  rw [holds_leq_ofInt h]; omega

/-- `CHOOSE x \in S : P(x)` is the same for sets with the same members, the conditions
agreeing on them. -/
theorem bChoose_congr {S S' : U} {P P' : U → U}
    (hS : ∀ y, M.holds (M.mem y S) ↔ M.holds (M.mem y S'))
    (hP : ∀ y, M.holds (M.mem y S) → (M.holds (P y) ↔ M.holds (P' y))) :
    M.bChoose S P = M.bChoose S' P' :=
  h.choose_det _ _ fun y => holds_iff.2 (by
    rw [holds_conj, holds_conj]
    exact ⟨fun ⟨a, b⟩ => ⟨(hS y).1 a, (hP y a).1 b⟩, fun ⟨a, b⟩ => ⟨(hS y).2 a, (hP y ((hS y).2 a)).2 b⟩⟩)

/-- `SetMax(S)`, its set any of the same members. -/
theorem bChoose_max_congr {S S' : U} (hS : ∀ y, M.holds (M.mem y S) ↔ M.holds (M.mem y S')) :
    M.bChoose S (fun u => M.bAll S fun v => M.leq v u) =
      M.bChoose S' (fun u => M.bAll S' fun v => M.leq v u) :=
  bChoose_congr h hS fun y _ => by
    simp only [holds_bAll]
    exact ⟨fun H v hv => H v ((hS v).2 hv), fun H v hv => H v ((hS v).1 hv)⟩

end Manyanlib.Ref.Spec.Model
