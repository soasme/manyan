import Manyanlib.Ref.Spec.Sets

/-!
# The integers, in every model

Integers.thy chooses `Succ`, `Nat`, `0`, the complement `-.` and `Int` as
some structure the extended Peano axioms describe. Every model has one:
the von Neumann naturals in `infinity`, the least set there with `{}` and
`n \cup {n}` for each of its `n`, and `-n` the pair `{Nat, n}`; foundation
keeps those pairs out of `Nat` and the steps one to one (`peano_exists`).
So what TLAPS chooses satisfies the axioms in every model (`peano`).
-/
namespace Manyanlib.Ref.Spec.Model
variable {U : Type _}

/-- `ExtendedPeano(I, N, Z, sc, cp)` as Lean propositions. -/
structure Peano (M : Model U) (I N Z sc cp : U) : Prop where
  zero : M.holds (M.mem Z N)
  succ : M.holds (M.mem sc (M.FuncSet N N))
  succ_ne : ∀ n, M.holds (M.mem n N) → M.fapply sc n ≠ Z
  succ_inj : ∀ m, M.holds (M.mem m N) → ∀ n, M.holds (M.mem n N) → M.fapply sc m = M.fapply sc n → m = n
  ind : ∀ S, M.holds (M.mem S (M.SUBSET N)) →
    (M.holds (M.mem Z S) ∧ ∀ n, M.holds (M.mem n S) → M.holds (M.mem (M.fapply sc n) S)) → M.holds (M.subset N S)
  cpl : M.holds (M.mem cp (M.FuncSet I I))
  int : I = M.union N (M.setOfAll N fun n => M.fapply cp n)
  cpl_zero : M.fapply cp Z = Z
  cpl_nat : ∀ k, M.holds (M.mem k N) → M.holds (M.mem (M.fapply cp k) N) → k = Z
  cpl_inj : ∀ k, M.holds (M.mem k I) → ∀ l, M.holds (M.mem l I) → M.fapply cp k = M.fapply cp l → k = l
  cpl_cpl : ∀ k, M.holds (M.mem k I) → M.fapply cp (M.fapply cp k) = k

theorem holds_ExtendedPeano {M : Model U} {I N Z sc cp : U} :
    M.holds (M.ExtendedPeano I N Z sc cp) ↔ M.Peano I N Z sc cp := by
  simp only [ExtendedPeano, holds_conj, holds_bAll, holds_imp, holds_eq, holds_not]
  exact ⟨fun ⟨a, b, c, d, e, f, g, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, i, j, k, l⟩,
    fun ⟨a, b, c, d, e, f, g, i, j, k, l⟩ => ⟨a, b, c, d, e, f, g, i, j, k, l⟩⟩

/-! ## The von Neumann construction -/

namespace VN
variable (M : Model U)

noncomputable def prop (p : Prop) : U := by classical exact if p then M.TRUE else M.FALSE
def suc (x : U) : U := M.union (M.addElt x M.emptyset) x
def N : U := M.subsetOf M.infinity fun n => M.bAll (M.SUBSET M.infinity) fun S =>
  M.imp (M.conj (M.mem M.emptyset S) (M.bAll S fun y => M.mem (suc M y) S)) (M.mem n S)
def sc : U := M.Fcn (N M) (suc M)
/-- `-n`, for `n` not `0`. -/
def neg (n : U) : U := M.upair (N M) n
def negz (n : U) : U := M.cond (M.eq n M.emptyset) M.emptyset (neg M n)
def I : U := M.union (N M) (M.setOfAll (N M) (negz M))
def cpf (k : U) : U := M.cond (M.mem k (N M)) (negz M k) (M.bChoose (N M) fun n => M.eq k (neg M n))
def cp : U := M.Fcn (I M) (cpf M)

variable {M} (h : M.Axioms)

theorem holds_prop {p : Prop} : M.holds (prop M p) ↔ p := by
  unfold prop; by_cases hp : p <;> simp [hp, holds, M.falseE]

include h

theorem holds_mem_single {z a : U} : M.holds (M.mem z (M.addElt a M.emptyset)) ↔ z = a := by
  rw [holds_mem_addElt h]; simp [not_mem_empty h z]

theorem holds_notin {a A : U} : M.holds (M.notin a A) ↔ ¬ M.holds (M.mem a A) := holds_not

theorem not_mem_self (a : U) : ¬ M.holds (M.mem a a) := by
  intro ha
  rcases holds_disj.1 (h.foundation (M.addElt a M.emptyset)) with e | e
  · exact not_mem_empty h a (holds_eq.1 e ▸ (holds_mem_single h).2 rfl)
  · obtain ⟨x, hx, hall⟩ := holds_bEx.1 e
    rw [holds_mem_single h] at hx; subst hx
    exact (holds_notin h).1 (holds_bAll.1 hall x ha) ((holds_mem_single h).2 rfl)

theorem not_mem_cycle {a b : U} (hab : M.holds (M.mem a b)) (hba : M.holds (M.mem b a)) : False := by
  rcases holds_disj.1 (h.foundation (M.upair a b)) with e | e
  · exact not_mem_empty h a (holds_eq.1 e ▸ (holds_mem_upair h).2 (.inl rfl))
  · obtain ⟨x, hx, hall⟩ := holds_bEx.1 e
    rcases (holds_mem_upair h).1 hx with rfl | rfl
    · exact (holds_notin h).1 (holds_bAll.1 hall b hba) ((holds_mem_upair h).2 (.inr rfl))
    · exact (holds_notin h).1 (holds_bAll.1 hall _ hab) ((holds_mem_upair h).2 (.inl rfl))

theorem holds_mem_suc {z x : U} : M.holds (M.mem z (suc M x)) ↔ z = x ∨ M.holds (M.mem z x) := by
  unfold suc; rw [holds_mem_union h, holds_mem_single h]

theorem suc_ne_empty (x : U) : suc M x ≠ M.emptyset := fun e =>
  not_mem_empty h x (e ▸ (holds_mem_suc h).2 (.inl rfl))

theorem suc_inj {a b : U} (e : suc M a = suc M b) : a = b := by
  have ha : M.holds (M.mem a (suc M b)) := e ▸ (holds_mem_suc h).2 (.inl rfl)
  have hb : M.holds (M.mem b (suc M a)) := e ▸ (holds_mem_suc h).2 (.inl rfl)
  rcases (holds_mem_suc h).1 ha with ha | ha
  · exact ha
  rcases (holds_mem_suc h).1 hb with hb | hb
  · exact hb.symm
  exact (not_mem_cycle h ha hb).elim

theorem holds_mem_N {n : U} : M.holds (M.mem n (N M)) ↔ M.holds (M.mem n M.infinity) ∧
    ∀ S, (∀ x, M.holds (M.mem x S) → M.holds (M.mem x M.infinity)) → M.holds (M.mem M.emptyset S) →
      (∀ y, M.holds (M.mem y S) → M.holds (M.mem (suc M y) S)) → M.holds (M.mem n S) := by
  unfold N
  rw [holds_mem_subsetOf h, holds_bAll]
  simp only [holds_imp, holds_conj, holds_bAll, holds_mem_SUBSET h]
  exact ⟨fun ⟨a, b⟩ => ⟨a, fun S s z y => b S s ⟨z, y⟩⟩, fun ⟨a, b⟩ => ⟨a, fun S s ⟨z, y⟩ => b S s z y⟩⟩

theorem empty_mem_infinity : M.holds (M.mem M.emptyset M.infinity) := (holds_conj.1 h.infinity).1

theorem suc_mem_infinity {x : U} (hx : M.holds (M.mem x M.infinity)) : M.holds (M.mem (suc M x) M.infinity) :=
  holds_bAll.1 (holds_conj.1 h.infinity).2 x hx

theorem empty_mem_N : M.holds (M.mem M.emptyset (N M)) :=
  (holds_mem_N h).2 ⟨empty_mem_infinity h, fun _ _ z _ => z⟩

theorem suc_mem_N {n : U} (hn : M.holds (M.mem n (N M))) : M.holds (M.mem (suc M n) (N M)) := by
  obtain ⟨hi, hS⟩ := (holds_mem_N h).1 hn
  exact (holds_mem_N h).2 ⟨suc_mem_infinity h hi, fun S s z y => y n (hS S s z y)⟩

/-- Induction over `N`. -/
theorem N_ind {P : U → Prop} (z : P M.emptyset)
    (s : ∀ n, M.holds (M.mem n (N M)) → P n → P (suc M n)) : ∀ n, M.holds (M.mem n (N M)) → P n := by
  intro n hn
  let S := M.subsetOf M.infinity fun x => prop M (M.holds (M.mem x (N M)) ∧ P x)
  have hS : ∀ x, M.holds (M.mem x S) ↔ M.holds (M.mem x M.infinity) ∧ M.holds (M.mem x (N M)) ∧ P x := by
    intro x; rw [holds_mem_subsetOf h, holds_prop]
  have := ((holds_mem_N h).1 hn).2 S (fun x hx => ((hS x).1 hx).1)
    ((hS _).2 ⟨empty_mem_infinity h, empty_mem_N h, z⟩)
    (fun y hy => by
      obtain ⟨hi, hN, hP⟩ := (hS y).1 hy
      exact (hS _).2 ⟨suc_mem_infinity h hi, suc_mem_N h hN, s y hN hP⟩)
  exact ((hS n).1 this).2.2

theorem sc_apply {n : U} (hn : M.holds (M.mem n (N M))) : M.fapply (sc M) n = suc M n := Fcn_apply h hn

/-! ### The negatives -/

theorem N_mem_neg (n : U) : M.holds (M.mem (N M) (neg M n)) := (holds_mem_upair h).2 (.inl rfl)

theorem neg_not_mem_N (n : U) : ¬ M.holds (M.mem (neg M n) (N M)) := fun hn =>
  not_mem_cycle h (N_mem_neg h n) hn

theorem neg_ne_empty (n : U) : neg M n ≠ M.emptyset := fun e =>
  not_mem_empty h _ (e ▸ N_mem_neg h n)

theorem neg_inj {n m : U} (hn : M.holds (M.mem n (N M))) (e : neg M n = neg M m) : n = m := by
  have : M.holds (M.mem n (neg M m)) := e ▸ (holds_mem_upair h).2 (.inr rfl)
  rcases (holds_mem_upair h).1 this with rfl | rfl
  · exact (not_mem_self h _ hn).elim
  · rfl

omit h in
theorem negz_zero : negz M M.emptyset = M.emptyset := cond_pos (holds_eq.2 rfl) _ _

omit h in
theorem negz_pos {n : U} (hn : n ≠ M.emptyset) : negz M n = neg M n := cond_neg (fun e => hn (holds_eq.1 e)) _ _

theorem holds_mem_I {k : U} : M.holds (M.mem k (I M)) ↔
    M.holds (M.mem k (N M)) ∨ ∃ n, M.holds (M.mem n (N M)) ∧ n ≠ M.emptyset ∧ k = neg M n := by
  unfold I; rw [holds_mem_union h, holds_mem_setOfAll h]
  constructor
  · rintro (hk | ⟨n, hn, rfl⟩)
    · exact .inl hk
    · by_cases e : n = M.emptyset
      · subst e; rw [negz_zero]; exact .inl (empty_mem_N h)
      · exact .inr ⟨n, hn, e, negz_pos e⟩
  · rintro (hk | ⟨n, hn, e, rfl⟩)
    · exact .inl hk
    · exact .inr ⟨n, hn, (negz_pos e).symm⟩

omit h in
theorem cpf_nat {k : U} (hk : M.holds (M.mem k (N M))) : cpf M k = negz M k := cond_pos hk _ _

theorem cpf_neg {n : U} (hn : M.holds (M.mem n (N M))) : cpf M (neg M n) = n := by
  unfold cpf; rw [cond_neg (neg_not_mem_N h n)]
  have := M.chooseI (fun m => M.conj (M.mem m (N M)) (M.eq (neg M n) (neg M m))) n
    (holds_conj.2 ⟨hn, holds_eq.2 rfl⟩)
  obtain ⟨hm, e⟩ := holds_conj.1 this
  exact (neg_inj h hn (holds_eq.1 e)).symm

theorem cp_apply {k : U} (hk : M.holds (M.mem k (I M))) : M.fapply (cp M) k = cpf M k := Fcn_apply h hk

theorem N_sub_I {k : U} (hk : M.holds (M.mem k (N M))) : M.holds (M.mem k (I M)) := (holds_mem_I h).2 (.inl hk)

theorem negz_mem_I {n : U} (hn : M.holds (M.mem n (N M))) : M.holds (M.mem (negz M n) (I M)) := by
  by_cases e : n = M.emptyset
  · subst e; rw [negz_zero]; exact N_sub_I h (empty_mem_N h)
  · rw [negz_pos e]; exact (holds_mem_I h).2 (.inr ⟨n, hn, e, rfl⟩)

/-- `-.` on the integers built: `n` to `-n`, `-n` to `n`. -/
theorem cp_cases {k : U} (hk : M.holds (M.mem k (I M))) :
    (M.holds (M.mem k (N M)) ∧ M.fapply (cp M) k = negz M k) ∨
    ∃ n, M.holds (M.mem n (N M)) ∧ n ≠ M.emptyset ∧ k = neg M n ∧ M.fapply (cp M) k = n := by
  rw [cp_apply h hk]
  rcases (holds_mem_I h).1 hk with hn | ⟨n, hn, e, rfl⟩
  · exact .inl ⟨hn, cpf_nat hn⟩
  · exact .inr ⟨n, hn, e, rfl, cpf_neg h hn⟩

theorem peano_VN : M.Peano (I M) (N M) M.emptyset (sc M) (cp M) where
  zero := empty_mem_N h
  succ := Fcn_mem_FuncSet h fun _ hn => suc_mem_N h hn
  succ_ne n hn := by rw [sc_apply h hn]; exact suc_ne_empty h n
  succ_inj m hm n hn e := by rw [sc_apply h hm, sc_apply h hn] at e; exact suc_inj h e
  ind S hS := fun ⟨z, s⟩ => by
    rw [holds_mem_SUBSET h] at hS
    refine holds_bAll.2 (N_ind h z (fun n hn hP => ?_))
    rw [← sc_apply h hn]; exact s n hP
  cpl := by
    rw [show cp M = M.Fcn (I M) (cpf M) from rfl]
    refine Fcn_mem_FuncSet h fun k hk => ?_
    rw [← cp_apply h hk]
    rcases cp_cases h hk with ⟨hn, e⟩ | ⟨n, hn, -, -, e⟩ <;> rw [e]
    · exact negz_mem_I h hn
    · exact N_sub_I h hn
  int := by
    unfold I; congr 1
    apply ext h; intro y
    rw [holds_mem_setOfAll h, holds_mem_setOfAll h]
    refine exists_congr fun n => and_congr_right fun hn => ?_
    rw [cp_apply h (N_sub_I h hn), cpf_nat hn]
  cpl_zero := by rw [cp_apply h (N_sub_I h (empty_mem_N h)), cpf_nat (empty_mem_N h), negz_zero]
  cpl_nat k hk hc := by
    rw [cp_apply h (N_sub_I h hk), cpf_nat hk] at hc
    by_cases e : k = M.emptyset
    · exact e
    · rw [negz_pos e] at hc; exact (neg_not_mem_N h k hc).elim
  cpl_inj k hk l hl e := by
    have negz_N {n} (hn : M.holds (M.mem n (N M))) (hz : M.holds (M.mem (negz M n) (N M))) : n = M.emptyset := by
      by_cases e : n = M.emptyset
      · exact e
      · rw [negz_pos e] at hz; exact (neg_not_mem_N h n hz).elim
    rcases cp_cases h hk with ⟨hkn, ek⟩ | ⟨n, hn, hn0, rfl, ek⟩ <;>
    rcases cp_cases h hl with ⟨hln, el⟩ | ⟨m, hm, hm0, rfl, el⟩ <;> rw [ek, el] at e
    · by_cases k0 : k = M.emptyset
      · subst k0; rw [negz_zero] at e
        exact (negz_N hln (e ▸ empty_mem_N h)).symm
      · by_cases l0 : l = M.emptyset
        · subst l0; rw [negz_zero] at e; exact negz_N hkn (e ▸ empty_mem_N h)
        · rw [negz_pos k0, negz_pos l0] at e; exact neg_inj h hkn e
    · have k0 := negz_N hkn (e ▸ hm); subst k0; rw [negz_zero] at e; exact (hm0 e.symm).elim
    · have l0 := negz_N hln (e ▸ hn); subst l0; rw [negz_zero] at e; exact (hn0 e).elim
    · rw [e]
  cpl_cpl k hk := by
    rcases cp_cases h hk with ⟨hn, e⟩ | ⟨n, hn, hn0, rfl, e⟩ <;> rw [e]
    · by_cases k0 : k = M.emptyset
      · subst k0; rw [negz_zero, cp_apply h hk, cpf_nat hn, negz_zero]
      · rw [negz_pos k0, cp_apply h ((holds_mem_I h).2 (.inr ⟨k, hn, k0, rfl⟩)), cpf_neg h hn]
    · rw [cp_apply h (N_sub_I h hn), cpf_nat hn, negz_pos hn0]

end VN

variable {M : Model U} (h : M.Axioms)
include h

theorem peano_exists : ∃ I N Z sc cp, M.Peano I N Z sc cp := ⟨_, _, _, _, _, VN.peano_VN h⟩

/-- What Integers.thy chooses satisfies the extended Peano axioms. -/
theorem peano : M.Peano M.Int M.Nat M.zero M.Succ M.intCplt := by
  have dom {I N Z sc cp : U} (p : M.Peano I N Z sc cp) : M.DOMAIN sc = N ∧ M.DOMAIN cp = I :=
    ⟨((holds_mem_FuncSet h).1 p.succ).2.1, ((holds_mem_FuncSet h).1 p.cpl).2.1⟩
  obtain ⟨I, N, Z, sc, cp, p⟩ := peano_exists h
  -- `Succ`
  have hs : M.holds (M.Ex fun cp => M.Ex fun I => M.Ex fun N => M.Ex fun Z =>
      M.ExtendedPeano I N Z M.Succ cp) := M.chooseI (fun sc => M.Ex fun cp => M.Ex fun I => M.Ex fun N => M.Ex fun Z =>
    M.ExtendedPeano I N Z sc cp) sc
    (holds_Ex.2 ⟨cp, holds_Ex.2 ⟨I, holds_Ex.2 ⟨N, holds_Ex.2 ⟨Z, holds_ExtendedPeano.2 p⟩⟩⟩⟩)
  obtain ⟨cp, I, N, Z, p⟩ : ∃ cp I N Z, M.Peano I N Z M.Succ cp := by
    simp only [holds_Ex, holds_ExtendedPeano] at hs; exact hs
  have hN : M.Nat = N := (dom p).1
  subst hN
  -- `0`
  have hz : M.holds (M.Ex fun cp => M.Ex fun I => M.ExtendedPeano I M.Nat M.zero M.Succ cp) := M.chooseI (fun Z => M.Ex fun cp => M.Ex fun I => M.ExtendedPeano I M.Nat Z M.Succ cp) Z
    (holds_Ex.2 ⟨cp, holds_Ex.2 ⟨I, holds_ExtendedPeano.2 p⟩⟩)
  obtain ⟨cp, I, p⟩ : ∃ cp I, M.Peano I M.Nat M.zero M.Succ cp := by
    simp only [holds_Ex, holds_ExtendedPeano] at hz; exact hz
  -- `-.`
  have hc : M.holds (M.Ex fun I => M.ExtendedPeano I M.Nat M.zero M.Succ M.intCplt) := M.chooseI (fun cp => M.Ex fun I => M.ExtendedPeano I M.Nat M.zero M.Succ cp) cp
    (holds_Ex.2 ⟨I, holds_ExtendedPeano.2 p⟩)
  obtain ⟨I, p⟩ : ∃ I, M.Peano I M.Nat M.zero M.Succ M.intCplt := by
    simp only [holds_Ex, holds_ExtendedPeano] at hc; exact hc
  have hI : M.Int = I := (dom p).2
  subst hI
  exact p

/-! ## Numerals -/

theorem Nat_sub_Int {n : U} (hn : M.holds (M.mem n M.Nat)) : M.holds (M.mem n M.Int) := by
  rw [(peano h).int, holds_mem_union h]; exact .inl hn

theorem Succ_mem_Nat {n : U} (hn : M.holds (M.mem n M.Nat)) : M.holds (M.mem (M.fapply M.Succ n) M.Nat) :=
  ((holds_mem_FuncSet h).1 (peano h).succ).2.2 n hn

/-- `succ` is `Succ` on `Nat`. -/
theorem succ_nat {n : U} (hn : M.holds (M.mem n M.Nat)) : M.fapply M.succ n = M.fapply M.Succ n := by
  unfold succ; rw [Fcn_apply h (Nat_sub_Int h hn), cond_pos hn]

theorem numeral_mem_Nat : ∀ n, M.holds (M.mem (M.numeral n) M.Nat)
  | 0 => (peano h).zero
  | n + 1 => by rw [numeral, succ_nat h (numeral_mem_Nat n)]; exact Succ_mem_Nat h (numeral_mem_Nat n)

theorem numeral_succ (n : _root_.Nat) : M.numeral (n + 1) = M.fapply M.Succ (M.numeral n) := by
  rw [numeral, succ_nat h (numeral_mem_Nat h n)]

theorem numeral_inj : ∀ {n m : _root_.Nat}, M.numeral n = M.numeral m → n = m
  | 0, 0, _ => rfl
  | 0, m + 1, e => ((peano h).succ_ne _ (numeral_mem_Nat h m) (by rw [← numeral_succ h]; exact e.symm)).elim
  | n + 1, 0, e => ((peano h).succ_ne _ (numeral_mem_Nat h n) (by rw [← numeral_succ h]; exact e)).elim
  | n + 1, m + 1, e => by
    rw [numeral_succ h, numeral_succ h] at e
    rw [numeral_inj ((peano h).succ_inj _ (numeral_mem_Nat h n) _ (numeral_mem_Nat h m) e)]

theorem uminus_numeral_not_mem_Nat (n : _root_.Nat) : ¬ M.holds (M.mem (M.uminus (M.numeral (n + 1))) M.Nat) :=
  fun hm => nomatch numeral_inj (n := n + 1) (m := 0) h ((peano h).cpl_nat _ (numeral_mem_Nat h _) hm)

/-- Distinct integers are distinct in every model. -/
theorem ofInt_inj {a b : _root_.Int} (e : M.ofInt a = M.ofInt b) : a = b := by
  cases a <;> cases b <;> simp only [ofInt] at e
  · rw [numeral_inj h e]
  · exact (uminus_numeral_not_mem_Nat h _ (e ▸ numeral_mem_Nat h _)).elim
  · exact (uminus_numeral_not_mem_Nat h _ (e.symm ▸ numeral_mem_Nat h _)).elim
  · have := (peano h).cpl_inj _ (Nat_sub_Int h (numeral_mem_Nat h _)) _ (Nat_sub_Int h (numeral_mem_Nat h _)) e
    rw [Nat.succ_inj.1 (numeral_inj h this)]

end Manyanlib.Ref.Spec.Model
