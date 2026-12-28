import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Spec.Instance
import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Spec.Temporal
import Manyanlib.Ref.Open

/-!
# Laws of TLA⁺, of the definition

What *Specifying Systems* says of the operators, proved of the definition
(`Logic.lean`, `Den.lean`, `tden` of `Spec/Temporal.lean`), each with
its section. The definition is what a reader trusts, and no test runs
it: a law here is false of a definition that misreads what it speaks of
(`tests/ref_spec_mutants.py`).
-/
namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

section
variable (h : M.Axioms)
include h

/-! ## CHOOSE and the conditionals (§16.1.2, §16.1.4) -/

omit h in
/-- `CHOOSE x : P(x)` satisfies `P` where some value does. -/
theorem law_choose {P : U → U} (hx : ∃ x, M.holds (P x)) : M.holds (P (M.Choice P)) :=
  hx.elim fun x hx => M.chooseI P x hx

/-- Conditions true of the same values choose the same value. -/
theorem law_choose_ext {P Q : U → U} (e : ∀ x, M.holds (P x) ↔ M.holds (Q x)) : M.Choice P = M.Choice Q :=
  h.choose_det P Q fun x => holds_iff.2 (e x)

/-- So a `CHOOSE` no value satisfies is one value, whatever its condition. -/
theorem law_choose_none {P : U → U} (e : ∀ x, ¬ M.holds (P x)) : M.Choice P = M.default :=
  law_choose_ext h fun x => ⟨fun hx => absurd hx (e x), fun hx => absurd hx not_holds_false⟩

omit h in
private theorem holds_ofProp_aux {P : Prop} : M.holds (M.ofProp P) ↔ P := by
  unfold ofProp; split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · exact ⟨fun e => absurd e not_holds_false, fun e => absurd e ‹_›⟩

/-- `CASE` with a true guard, its true arms saying one thing, is that (the
choice function picks one of them). -/
theorem caseSat_agree {gs : List (Prop × Prop)} {o : Option Prop} {P : Prop}
    (ht : ∃ g ∈ gs, g.1) (hu : ∀ g ∈ gs, g.1 → (g.2 ↔ P)) : M.caseSat gs o ↔ P := by
  have hl : (gs.map (M.ofProp ·.1)).length = (gs.map (M.ofProp ·.2)).length := by simp
  have hP : ∀ i (hi : i < (gs.map (M.ofProp ·.1)).length), M.holds (gs.map (M.ofProp ·.1))[i] →
      (gs.map (M.ofProp ·.2))[i]'(hl ▸ hi) = M.ofProp P := fun i hi hp => by
    simp only [List.getElem_map] at hp ⊢
    rw [holds_ofProp_aux] at hp
    exact congrArg M.ofProp (propext (hu _ (List.getElem_mem _) hp))
  have hex : ∃ i, ∃ hi : i < (gs.map (M.ofProp ·.1)).length, M.holds (gs.map (M.ofProp ·.1))[i] := by
    obtain ⟨g, hg, hg1⟩ := ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨i, by simpa using hi, by simpa [holds_ofProp_aux] using hg1⟩
  unfold caseSat
  cases o
  · simp only
    rw [Case_eq h hl hex hP, holds_ofProp_aux]
  · simp only
    rw [CaseOther_eq h hl hex hP, holds_ofProp_aux]

/-- `CASE ... [] OTHER -> p`, no guard true, is `p`. -/
theorem caseSat_other {gs : List (Prop × Prop)} {p : Prop}
    (hn : ∀ g ∈ gs, ¬ g.1) : M.caseSat gs (some p) ↔ p := by
  have hl : (gs.map (M.ofProp ·.1)).length = (gs.map (M.ofProp ·.2)).length := by simp
  unfold caseSat
  simp only
  rw [CaseOther_none h hl, holds_ofProp_aux]
  intro i hi hp
  simp only [List.getElem_map] at hp
  rw [holds_ofProp_aux] at hp
  exact hn _ (List.getElem_mem _) hp

/-- `CASE`'s guards and arms leave no value open: the first guard that holds has
each later one that holds say the same, or none holds and there is an `OTHER`. -/
def CaseSettled : List (Prop × Prop) → Bool → Prop
  | [], other => other = true
  | (g, a) :: gs, other => (g ∧ ∀ p ∈ gs, p.1 → (p.2 ↔ a)) ∨ (¬ g ∧ CaseSettled gs other)

/-- Of guards that leave no value open, what the choice picks is the first true
guard's arm, else `OTHER`'s. -/
theorem caseSat_first {gs : List (Prop × Prop)} {o : Option Prop} (hs : CaseSettled gs o.isSome) :
    M.caseSat gs o ↔ caseFirst gs (o.getD False) := by
  have aux : ∀ (gs : List (Prop × Prop)) (b : Bool) (ob : Prop), CaseSettled gs b →
      ((∃ g ∈ gs, g.1) → ∃ P, (∀ g ∈ gs, g.1 → (g.2 ↔ P)) ∧ (caseFirst gs ob ↔ P)) ∧
      ((∀ g ∈ gs, ¬ g.1) → b = true ∧ (caseFirst gs ob ↔ ob)) := by
    intro gs b ob
    induction gs with
    | nil => intro hs; exact ⟨fun ⟨g, hg, _⟩ => by simp at hg, fun _ => ⟨hs, by simp [caseFirst]⟩⟩
    | cons q gs ih =>
      obtain ⟨g, a⟩ := q
      rintro (⟨hg, hl⟩ | ⟨hg, hr⟩)
      · refine ⟨fun _ => ⟨a, fun p hp hp1 => ?_, by simp [caseFirst, hg]⟩, fun hn => absurd hg (hn _ (.head _))⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Iff.rfl
        · exact hl _ hp hp1
      · obtain ⟨ih1, ih2⟩ := ih hr
        refine ⟨fun ⟨p, hp, hp1⟩ => ?_, fun hn => ?_⟩
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact absurd hp1 hg
          obtain ⟨P, hP, hf⟩ := ih1 ⟨p, hp, hp1⟩
          exact ⟨P, fun p' hp' hp'1 => by
            rcases List.mem_cons.1 hp' with rfl | hp'
            · exact absurd hp'1 hg
            · exact hP _ hp' hp'1, by simp [caseFirst, hg, hf]⟩
        · obtain ⟨h1, h2⟩ := ih2 fun g' hg' => hn g' (.tail _ hg')
          exact ⟨h1, by simp [caseFirst, hg, h2]⟩
  obtain ⟨h1, h2⟩ := aux gs o.isSome (o.getD False) hs
  by_cases ht : ∃ g ∈ gs, g.1
  · obtain ⟨P, hP, hf⟩ := h1 ht
    rw [hf]; exact caseSat_agree h ht hP
  · have ht' : ∀ g ∈ gs, ¬ g.1 := fun g hg hg1 => ht ⟨g, hg, hg1⟩
    obtain ⟨hb, hf⟩ := h2 ht'
    cases o with
    | none => simp at hb
    | some p => rw [caseSat_other h ht']; simpa using hf.symm

omit h in
theorem law_if {p a b : U} : M.op "IF" [p, a, b] = @ite _ (M.holds p) (Classical.propDecidable _) a b := by
  by_cases hp : M.holds p
  · rw [if_pos hp]; exact cond_pos hp _ _
  · rw [if_neg hp]; exact cond_neg hp _ _

/-! ## Sets (§16.1.6) -/

/-- Sets are equal where they have the same elements. -/
theorem law_set_ext {S T : U} : M.holds (M.op "=" [S, T]) ↔ ∀ x, M.holds (M.mem x S) ↔ M.holds (M.mem x T) :=
  holds_eq.trans ⟨fun e _ => e ▸ Iff.rfl, ext h⟩

omit h in
theorem law_subseteq {S T : U} : M.holds (M.op "\\subseteq" [S, T]) ↔ ∀ x, M.holds (M.mem x S) → M.holds (M.mem x T) :=
  holds_bAll

omit h in
/-- `S \subset T` is `S \subseteq T /\ S # T`. -/
theorem law_subset {S T : U} : M.holds (M.op "\\subset" [S, T]) ↔ M.holds (M.op "\\subseteq" [S, T]) ∧ S ≠ T := by
  show M.holds (M.conj _ (M.not _)) ↔ _; rw [holds_conj, holds_not, holds_eq]; rfl

omit h in
theorem law_supseteq {S T : U} : M.op "\\supseteq" [S, T] = M.op "\\subseteq" [T, S] := rfl

omit h in
/-- `S \supset T` is `T \subset S`. -/
theorem law_supset {S T : U} : M.holds (M.op "\\supset" [S, T]) ↔ M.holds (M.op "\\subset" [T, S]) := by
  rw [law_subset]; show M.holds (M.conj _ (M.not _)) ↔ _
  rw [holds_conj, holds_not, holds_eq]; exact and_congr_right fun _ => Iff.rfl

theorem law_union {x S T : U} : M.holds (M.mem x (M.op "\\cup" [S, T])) ↔ M.holds (M.mem x S) ∨ M.holds (M.mem x T) :=
  holds_mem_union h
theorem law_inter {x S T : U} : M.holds (M.mem x (M.op "\\cap" [S, T])) ↔ M.holds (M.mem x S) ∧ M.holds (M.mem x T) :=
  holds_mem_subsetOf h
theorem law_diff {x S T : U} : M.holds (M.mem x (M.op "\\" [S, T])) ↔ M.holds (M.mem x S) ∧ ¬ M.holds (M.mem x T) :=
  (holds_mem_subsetOf h).trans (and_congr_right fun _ => holds_not)
theorem law_enum {x : U} {l : List U} : M.holds (M.mem x (M.op "{}" l)) ↔ x ∈ l := holds_mem_enum h
theorem law_SUBSET {x S : U} : M.holds (M.mem x (M.op "SUBSET" [S])) ↔ M.holds (M.op "\\subseteq" [x, S]) :=
  (holds_mem_SUBSET h).trans law_subseteq.symm
theorem law_UNION {x S : U} : M.holds (M.mem x (M.op "UNION" [S])) ↔ ∃ B, M.holds (M.mem B S) ∧ M.holds (M.mem x B) :=
  holds_mem_UNION h

/-! ## Functions (§16.1.7) -/

/-- `[x \in S |-> e]` at `v` in `S`. -/
theorem law_app {S v : U} {e : U → U} (hv : M.holds (M.mem v S)) : M.op "app" [M.Fcn S e, v] = e v := Fcn_apply h hv

theorem law_domain {S : U} {e : U → U} : M.op "DOMAIN" [M.Fcn S e] = S := DOMAIN_Fcn h S e

/-- Functions are equal where their domains are and their values on them. -/
theorem law_fcn_ext {S T : U} {e g : U → U} :
    M.Fcn S e = M.Fcn T g ↔ S = T ∧ ∀ x, M.holds (M.mem x S) → e x = g x := by
  constructor
  · intro he
    have hd : S = T := by rw [← DOMAIN_Fcn h S e, he, DOMAIN_Fcn h]
    refine ⟨hd, fun x hx => ?_⟩
    rw [← Fcn_apply h (e := e) hx, he, Fcn_apply h (hd ▸ hx)]
  · rintro ⟨rfl, he⟩; exact Fcn_congr h he

/-- `[S -> T]`: the functions with domain `S` and values in `T`. -/
theorem law_funcs {f S T : U} : M.holds (M.mem f (M.op "->" [S, T])) ↔
    M.holds (M.isAFcn f) ∧ M.DOMAIN f = S ∧ ∀ x, M.holds (M.mem x S) → M.holds (M.mem (M.fapply f x) T) :=
  holds_mem_FuncSet h

/-- `EXCEPT` keeps the domain. -/
theorem law_except_domain (f k : U) (p : List U) (e : U → U) : M.DOMAIN (M.update f (k :: p) e) = M.DOMAIN f :=
  DOMAIN_Fcn h _ _

/-- `[f EXCEPT ![k] = e]` at `k`: `e`, its `@` being `f[k]`. -/
theorem law_except_at {f k : U} {e : U → U} (hk : M.holds (M.mem k (M.DOMAIN f))) :
    M.fapply (M.update f [k] e) k = e (M.fapply f k) := by
  show M.fapply (M.Fcn _ _) k = _
  rw [Fcn_apply h hk]; exact cond_pos (holds_eq.2 rfl) _ _

/-- Elsewhere, `f`'s value. -/
theorem law_except_other {f k x : U} {p : List U} {e : U → U} (hx : M.holds (M.mem x (M.DOMAIN f))) (ne : x ≠ k) :
    M.fapply (M.update f (k :: p) e) x = M.fapply f x := by
  show M.fapply (M.Fcn _ _) x = _
  rw [Fcn_apply h hx]; exact cond_neg (fun e => ne (holds_eq.1 e)) _ _

omit h in
/-- `[f EXCEPT ![k].p = e]` is `[f EXCEPT ![k] = [@ EXCEPT !.p = e]]`. -/
theorem law_except_path (f k j : U) (p : List U) (e : U → U) :
    M.update f (k :: j :: p) e = M.update f [k] fun old => M.update old (j :: p) e := rfl

/-- `f @@ g`, of TLC: `f`'s value on `f`'s domain, `g`'s on the rest of `g`'s. -/
theorem law_extend {f g x : U} (hx : M.holds (M.mem x (M.op "\\cup" [M.DOMAIN f, M.DOMAIN g]))) :
    (M.holds (M.mem x (M.DOMAIN f)) → M.fapply (M.op "@@" [f, g]) x = M.fapply f x) ∧
    (¬ M.holds (M.mem x (M.DOMAIN f)) → M.fapply (M.op "@@" [f, g]) x = M.fapply g x) := by
  show (_ → M.fapply (M.Fcn _ _) x = _) ∧ (_ → M.fapply (M.Fcn _ _) x = _)
  rw [Fcn_apply h (show M.holds (M.mem x (M.union _ _)) from hx)]
  exact ⟨fun hd => cond_pos hd _ _, fun hd => cond_neg hd _ _⟩

/-! ## Tuples and numbers (§16.1.9, §16.1.11) -/

/-- `<<a1, ..., an>>[i]`. -/
theorem law_tuple {l : List U} {i : _root_.Nat} (hi : i < l.length) :
    M.op "app" [M.op "<<>>" l, M.ofInt (i + 1)] = l[i] := by
  show M.fapply (M.tuple l) _ = _; rw [tuple_eq h]; exact seqOf_apply h hi

/-- `a = b * (a \div b) + a % b`, `a % b` in `0 .. b - 1`, of `b > 0`. -/
theorem law_divmod (a b : _root_.Int) (hb : 0 < b) :
    M.ofInt a = M.op "+" [M.op "*" [M.ofInt b, M.op "\\div" [M.ofInt a, M.ofInt b]], M.op "%" [M.ofInt a, M.ofInt b]] ∧
    M.holds (M.mem (M.op "%" [M.ofInt a, M.ofInt b]) (M.op ".." [M.ofInt 0, M.ofInt (b - 1)])) := by
  show M.ofInt a = M.addint (M.multint _ (M.div _ _)) (M.mod _ _) ∧ M.holds (M.mem (M.mod _ _) (M.intvl _ _))
  rw [mod_ofInt h a b hb, div_ofInt h a b hb, multint_ofInt h, addint_ofInt h]
  refine ⟨congrArg _ (_root_.Int.mul_ediv_add_emod a b).symm, (holds_mem_intvl h).2 ⟨_, rfl, ?_, ?_⟩⟩
  · exact _root_.Int.emod_nonneg _ (by omega)
  · have := _root_.Int.emod_lt_of_pos a hb; omega

/-! ## Actions (§16.2.3) -/

omit h in
/-- `e'` is `e` in the next state. -/
theorem law_prime (e : Exp U) (s t : _root_.String → U) :
    M.prim "'" [e] { cur := s, nxt := t } = e { cur := t, nxt := t, primed := true } := rfl

omit h in
/-- `e''` is not TLA⁺ (§16.2.3, SANY rejects it): its value is left open. -/
theorem law_prime_twice (e : Exp U) (m : Moment U) (hm : m.primed = false) :
    M.prim "'" [M.prim "'" [e]] m = M.default := by
  show M.prime (M.prime e) m = _; unfold prime; simp [hm]

omit h in
/-- A prime of an operator of TLAPS's is the operator of its operands primed. -/
theorem law_prime_op {o : _root_.String} (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED", "\\cdot"]) (es : List (Exp U))
    (s t : _root_.String → U) : M.prim "'" [M.prim o es] { cur := s, nxt := t } =
      M.prim o (es.map fun e => M.prim "'" [e]) { cur := s, nxt := t } := by
  have k : ∀ (es : List (Exp U)) m, M.prim o es m = M.op o (es.map (· m)) := fun es m => by
    unfold prim; split <;> first | rfl | simp at ho
  rw [law_prime, k, k, List.map_map]; rfl

omit h in
/-- `UNCHANGED v` is `v' = v`. -/
theorem law_unchanged (v : Exp U) (m : Moment U) :
    M.holds (M.prim "UNCHANGED" [v] m) ↔ M.prim "'" [v] m = v m := holds_eq

omit h in
/-- `[A]_v` is `A \/ v' = v`. -/
theorem law_box (A v : Exp U) (m : Moment U) :
    M.holds (M.prim "[A]_" [A, v] m) ↔ M.holds (A m) ∨ M.prim "'" [v] m = v m := by
  show M.holds (M.disj _ _) ↔ _; rw [holds_disj, holds_eq]; rfl

omit h in
/-- `<<A>>_v` is `A /\ v' # v`. -/
theorem law_angle (A v : Exp U) (m : Moment U) :
    M.holds (M.prim "<<A>>_" [A, v] m) ↔ M.holds (A m) ∧ M.prim "'" [v] m ≠ v m := by
  show M.holds (M.conj _ (M.not _)) ↔ _; rw [holds_conj, holds_not, holds_eq]; rfl

omit h in
/-- `~[A]_v` is `<<~A>>_v`. -/
theorem law_box_angle (A v : Exp U) (m : Moment U) :
    ¬ M.holds (M.prim "[A]_" [A, v] m) ↔ M.holds (M.prim "<<A>>_" [M.prim "~" [A], v] m) := by
  rw [law_box, law_angle, not_or]; exact and_congr_left fun _ => holds_not.symm

omit h in
/-- `ENABLED A` is true of a state from which some state makes an `A` step. -/
theorem law_enabled (A : Exp U) (m : Moment U) :
    M.holds (M.prim "ENABLED" [A] m) ↔ ∃ t, M.holds (A { cur := m.cur, nxt := t }) := by
  show M.holds (M.ofProp _) ↔ _
  unfold ofProp; split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · exact ⟨fun e => absurd e not_holds_false, fun e => absurd e ‹_›⟩

omit h in
/-- A step of `A` is one `ENABLED A` allows. -/
theorem law_step_enabled {A : Exp U} {s t : _root_.String → U} (hA : M.holds (A { cur := s, nxt := t })) :
    M.holds (M.prim "ENABLED" [A] { cur := s, nxt := t }) := (law_enabled A _).2 ⟨t, hA⟩

omit h in
/-- `A \cdot B` is true of a step from `s` to `u` where some state `t` makes
an `A` step from `s` and a `B` step to `u`: `A`'s primes are `t`'s values,
`B`'s unprimed names are `t`'s, its primes `u`'s (*Specifying Systems* §16.2.3, the
composition of actions). -/
theorem law_cdot (A B : Exp U) (s u : _root_.String → U) :
    M.holds (M.prim "\\cdot" [A, B] { cur := s, nxt := u }) ↔
      ∃ t, M.holds (A { cur := s, nxt := t }) ∧ M.holds (B { cur := t, nxt := u }) := by
  show M.holds (M.ofProp _) ↔ _
  unfold ofProp; split
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩
  · exact ⟨fun e => absurd e not_holds_false, fun e => absurd e ‹_›⟩

omit h in
/-- `ENABLED (A \cdot B)` is true of `s` where some `t` makes an `A` step from `s`
and `B` is enabled in `t`: the primes inside `ENABLED` are of the one step. -/
theorem law_enabled_cdot (A B : Exp U) (m : Moment U) :
    M.holds (M.prim "ENABLED" [M.prim "\\cdot" [A, B]] m) ↔
      ∃ t, M.holds (A { cur := m.cur, nxt := t }) ∧
        ∃ u, M.holds (B { cur := t, nxt := u }) := by
  rw [law_enabled]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, hA, hB⟩ := (law_cdot A B _ _).1 hu
    exact ⟨t, hA, u, hB⟩
  · rintro ⟨t, hA, u, hB⟩
    exact ⟨u, (law_cdot A B _ _).2 ⟨t, hA, hB⟩⟩

/-! ## Operators (§16.1.5, §17.3): an argument means what it does where it is used -/

omit h in
/-- `LET F(x) == d IN F(e)` is `LET x == e IN d`: `e` is read where `x` is,
in the next state under a prime. -/
theorem law_let_op {ρ : Scope U} {F x : _root_.String} {d e : Expr} (hl : ∀ ps b, e ≠ .lambda ps b)
    (hv : ∀ g, e = .name g → g ≠ F ∧ ∀ f, ρ.lookup g ≠ some (.op f))
    (free : ∀ μ, M.den ((F, μ) :: ρ) e = M.den ρ e) :
    M.den ρ (.letIn F [x] d (.op F [e])) = M.den ρ (.letIn x [] e d) := by
  have ha : ∀ μ, M.denArgs ((F, μ) :: ρ) [e] = [.exp (M.den ρ e)] := fun μ => by
    rw [← free μ]
    cases e with
    | lambda ps b => exact absurd rfl (hl ps b)
    | name g =>
      obtain ⟨hg, hv⟩ := hv g rfl
      have hg : (g == F) = false := beq_eq_false_iff_ne.2 hg
      simp only [denArgs]
      split
      · next hl => simp only [List.lookup, hg] at hl; exact absurd hl (hv _)
      · rfl
    | _ => simp only [denArgs]
  rw [den, den]
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true]
  rw [den, List.lookup_cons_self]
  simp only [ha]
  rfl

/-- `Permutations(S)`, of TLC (§14.4): the functions from `S` onto `S`. -/
theorem law_permutations : ∃ F, M.preludeScope.lookup "Permutations" = some (.op F) ∧
    ∀ (S : Exp U) (m : Moment U) (f : U), M.holds (M.mem f (F [.exp S] m)) ↔
      M.holds (M.mem f (M.op "->" [S m, S m])) ∧
      ∀ w, M.holds (M.mem w (S m)) → ∃ v, M.holds (M.mem v (S m)) ∧ M.fapply f v = w := by
  refine ⟨_, by simp only [preludeScope, scopeOf, prelude, List.foldl, List.lookup]; rfl, fun S m f => ?_⟩
  refine (holds_mem_subsetOf h).trans (and_congr Iff.rfl (holds_bAll.trans ?_))
  exact forall_congr' fun w => imp_congr_right fun _ =>
    holds_bEx.trans (exists_congr fun v => and_congr_right fun _ => holds_eq)

/-! ## Instances (§17.8) -/

omit h in
/-- `I(p) == INSTANCE N`: `I!D(p, q)` is `D(q)` where the parameters are `p`. -/
theorem law_inst_op {ps : List _root_.String} {ρ : Scope U} {mean : Scope U → Meaning U} {p q : List (Arg U)}
    {f : List (Arg U) → Exp U} (hp : ps ≠ []) (hl : p.length = ps.length) (hf : mean (M.bindParams ps p ++ ρ) = .op f) :
    ∃ g, M.withParams ps ρ mean = .op g ∧ g (p ++ q) = f q := by
  unfold withParams
  rw [if_neg (by simpa using hp)]
  refine ⟨_, rfl, ?_⟩
  simp only [← hl, List.take_left, List.drop_left, hf]

omit h in
/-- What an instance substitutes for a constant or variable means what it
does here, at each moment: under a prime, in the next state. -/
theorem law_inst_subst (ρ : Scope U) (e : Expr) : M.substMeaning 0 ρ e = .exp (M.den ρ e) := rfl

end

/-! ## Temporal formulas (§8, §16.2.4), as `tden` reads them -/
section
variable {ρ : Scope U} {τ : TScope U} {F G : Expr} {b : Behavior U}

/-- The behavior `b` from its `i`th state. -/
def suffix (b : Behavior U) (i : _root_.Nat) : Behavior U := fun k => b (i + k)

theorem suffix_suffix (b : Behavior U) (i j : _root_.Nat) : suffix (suffix b i) j = suffix b (i + j) := by
  funext k; simp [suffix, Nat.add_assoc]

theorem suffix_zero (b : Behavior U) : suffix b 0 = b := by funext k; simp [suffix]

/-- A temporal operator the scope does not name means what `tprim` says. -/
theorem tden_temporal {o : _root_.String} {args : List Expr} (ho : temporalOps.contains o = true) (hτ : τ.lookup o = none)
    (hn : o ≠ "\\EE" ∧ o ≠ "\\AA") :
    M.tden ρ τ (.op o args) b ↔ M.tdenList ρ τ args fun ps => M.tprim ρ o args ps b := by
  have ht : tem τ (.op o args) = true := by rw [tem]; simp only [ho, Bool.true_or]
  rw [M.tden_op hn]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ]

/-- A formula not temporal is of the behavior's first step (§16.2.4). -/
theorem law_tstep {e : Expr} {b' : Behavior U} (h : tem τ e = false) (h0 : b 0 = b' 0) (h1 : b 1 = b' 1) :
    M.tden ρ τ e b ↔ M.tden ρ τ e b' := by
  have q : ∀ b, M.tden ρ τ e b ↔ M.atom ρ e b := fun b => by
    cases e with
    | name x =>
      unfold tem at h; unfold tden
      split
      · next t ht => rw [ht] at h; cases h
      · rfl
    | bind k x s body => cases k <;> (unfold tden; rw [h]; rfl)
    | op o args => rw [M.tden_op (tem_op_ne h)]; simp only [h]; rfl
    | _ => unfold tden; rw [h]; rfl
  rw [q, q]; unfold atom; rw [h0, h1]

/-- `\E x \in S : F` of a value in `S` that makes `F` true. -/
theorem law_texists {x : _root_.String} {s : Expr} {u : U} (ht : tem τ (.bind .ex x s F) = true)
    (hu : M.inBound ρ s u b) (hF : M.tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) F b) :
    M.tden ρ τ (.bind .ex x s F) b := by
  rw [tden]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ⟨u, hu, hF⟩

/-- `\A x \in S : F` of each value in `S`. -/
theorem law_tforall {x : _root_.String} {s : Expr} {u : U} (ht : tem τ (.bind .all x s F) = true)
    (hu : M.inBound ρ s u b) (hF : M.tden ρ τ (.bind .all x s F) b) :
    M.tden ((x, .exp fun _ => u) :: ρ) ((x, none) :: τ) F b := by
  rw [tden] at hF; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hF; exact hF u hu

/-- `CASE p1 -> e1 [] ... [] pn -> en` is `CHOOSE v : (p1 /\ v = e1) \/ ... \/ (pn /\ v = en)`
(§16.1.4, §6.3): where a guard is true and all true arms mean `P`, so does the `CASE`. -/
theorem law_tCase_agree (h : M.Axioms) {arms : List (Expr × Expr)} {other : Option Expr} {P : Prop}
    (ht : tem τ (.case arms other) = true) (hg : ∃ q ∈ arms, M.atom ρ q.1 b)
    (hu : ∀ q ∈ arms, M.atom ρ q.1 b → (M.tden ρ τ q.2 b ↔ P)) :
    M.tden ρ τ (.case arms other) b ↔ P := by
  rw [tden]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [tdenArms_eq, tdenOther_eq]
  obtain ⟨q0, hq0, hq01⟩ := hg
  refine caseSat_agree h ⟨_, List.mem_map.2 ⟨q0, hq0, rfl⟩, hq01⟩ fun g hg hg1 => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
  exact hu q hq hg1

/-- `CASE p1 -> e1 [] ... [] pn -> en`, one guard true, is its arm (§16.1.4, §6.3):
`CHOOSE v : (p1 /\ v = e1) \/ ...` has the arm's value the only one to pick. -/
theorem law_tCase_one (h : M.Axioms) {arms : List (Expr × Expr)} {other : Option Expr} {i : _root_.Nat} (hi : i < arms.length)
    (ht : tem τ (.case arms other) = true) (hg : M.atom ρ arms[i].1 b)
    (hn : ∀ j (hj : j < arms.length), j ≠ i → ¬ M.atom ρ arms[j].1 b) :
    M.tden ρ τ (.case arms other) b ↔ M.tden ρ τ arms[i].2 b := by
  rw [law_tCase_agree h (P := M.tden ρ τ arms[i].2 b) ht ⟨_, List.getElem_mem hi, hg⟩]
  intro q hq hq1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  by_cases e : j = i
  · subst e; exact Iff.rfl
  · exact absurd hq1 (hn j hj e)

/-- `[]F`: `F` of each suffix. -/
theorem law_tbox (hτ : τ.lookup "[]" = none) :
    M.tden ρ τ (.op "[]" [F]) b ↔ ∀ i, M.tden ρ τ F (suffix b i) := by
  rw [tden_temporal (by decide) hτ (by decide)]; simp only [tdenList, tprim]; rfl

/-- `<>F` is `~[]~F`: `F` of some suffix. -/
theorem law_tdiamond (hτ : τ.lookup "<>" = none) :
    M.tden ρ τ (.op "<>" [F]) b ↔ ∃ i, M.tden ρ τ F (suffix b i) := by
  rw [tden_temporal (by decide) hτ (by decide)]; simp only [tdenList, tprim, Classical.not_forall_not]; rfl

/-- `[]F` implies `F`. -/
theorem law_tbox_now (hτ : τ.lookup "[]" = none) (s : M.tden ρ τ (.op "[]" [F]) b) : M.tden ρ τ F b :=
  suffix_zero b ▸ (law_tbox hτ).1 s 0

/-- `[][]F` is `[]F`. -/
theorem law_tbox_box (hτ : τ.lookup "[]" = none) :
    M.tden ρ τ (.op "[]" [.op "[]" [F]]) b ↔ M.tden ρ τ (.op "[]" [F]) b := by
  rw [law_tbox hτ]
  refine ⟨fun s => suffix_zero b ▸ s 0, fun s i => (law_tbox hτ).2 fun j => ?_⟩
  rw [suffix_suffix]; exact (law_tbox hτ).1 s _

/-- `F ~> G` is `[](F => <>G)`: each suffix of `F` has one of `G`, itself or a later. -/
theorem law_tleadsto (hτ : τ.lookup "~>" = none) :
    M.tden ρ τ (.op "~>" [F, G]) b ↔ ∀ i, M.tden ρ τ F (suffix b i) → ∃ j, M.tden ρ τ G (suffix b (i + j)) := by
  rw [tden_temporal (by decide) hτ (by decide)]; simp only [tdenList, tprim, Classical.not_forall_not]
  simp only [← suffix_suffix]; rfl

/-- `F ~> F`. -/
theorem law_tleadsto_refl (hτ : τ.lookup "~>" = none) : M.tden ρ τ (.op "~>" [F, F]) b :=
  (law_tleadsto hτ).2 fun _ s => ⟨0, s⟩

/-- `WF_v(A)` is `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v` (§8.4). -/
theorem law_twf {A v : Expr} (hτ : τ.lookup "WF_" = none) :
    M.tden ρ τ (.op "WF_" [v, A]) b ↔
      (∀ i, ∃ j, ¬ M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b (i + j))) ∨
      (∀ i, ∃ j, M.atom ρ (.op "<<A>>_" [A.unmark, v]) (suffix b (i + j))) := by
  rw [tden_temporal (by decide) hτ (by decide)]; simp only [tdenList, tprim]
  have e : ∀ i j, (fun k => b (i + (j + k))) = suffix b (i + j) := fun i j => by funext k; simp [suffix, Nat.add_assoc]
  simp only [e]
  constructor
  · intro h
    refine Classical.or_iff_not_imp_left.2 fun hn i => ?_
    obtain ⟨n, hn⟩ := Classical.not_forall.1 hn
    have hn : ∀ j, M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b (n + j)) := fun j =>
      Classical.not_not.1 fun hj => hn ⟨j, hj⟩
    obtain ⟨j, hj⟩ := Classical.not_forall_not.1 (h (i + n) fun j => by
      have := hn (i + j); rwa [show n + (i + j) = i + n + j by omega] at this)
    exact ⟨n + j, by rwa [show i + (n + j) = i + n + j by omega]⟩
  · rintro (h | h) i hE hA
    · obtain ⟨j, hj⟩ := h i; exact hj (hE j)
    · obtain ⟨j, hj⟩ := h i; exact hA j hj

/-- `SF_v(A)` is `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v` (§8.4). -/
theorem law_tsf {A v : Expr} (hτ : τ.lookup "SF_" = none) :
    M.tden ρ τ (.op "SF_" [v, A]) b ↔
      (∃ i, ∀ j, ¬ M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b (i + j))) ∨
      (∀ i, ∃ j, M.atom ρ (.op "<<A>>_" [A.unmark, v]) (suffix b (i + j))) := by
  rw [tden_temporal (by decide) hτ (by decide)]; simp only [tdenList, tprim]
  have e : ∀ i j, (fun k => b (i + (j + k))) = suffix b (i + j) := fun i j => by funext k; simp [suffix, Nat.add_assoc]
  simp only [e]
  exact (sf_logic (fun i => M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b i))
    (fun i => M.atom ρ (.op "<<A>>_" [A.unmark, v]) (suffix b i))).symm

/-- `SF_v(A)` implies `WF_v(A)` (§8.5). -/
theorem law_tsf_wf {A v : Expr} (hs : τ.lookup "SF_" = none) (hw : τ.lookup "WF_" = none)
    (s : M.tden ρ τ (.op "SF_" [v, A]) b) : M.tden ρ τ (.op "WF_" [v, A]) b := by
  refine (law_twf hw).2 (((law_tsf hs).1 s).imp_left fun ⟨n, hn⟩ i => ⟨n, ?_⟩)
  have := hn i; rwa [Nat.add_comm] at this

/-! ### `\EE` and `\AA` (Lamport, *The Temporal Logic of Actions*, §8.2) -/

/-- A behavior is itself with stuttering steps added: none. -/
theorem stutterEq_refl {S : Type _} (σ : _root_.Nat → S) : StutterEq σ σ :=
  have r : Stretches σ σ := ⟨id, rfl, fun _ => .inr rfl, fun n => ⟨n, rfl⟩, fun _ => rfl⟩
  ⟨σ, r, r⟩

theorem stutterEq_symm {S : Type _} {σ ρ : _root_.Nat → S} : StutterEq σ ρ → StutterEq ρ σ :=
  fun ⟨τ, a, b⟩ => ⟨τ, b, a⟩

/-- A behavior with stuttering added or removed takes the states it had. -/
theorem stutterEq_state {S : Type _} {σ ρ : _root_.Nat → S} (h : StutterEq σ ρ) (k : _root_.Nat) : ∃ m, ρ k = σ m := by
  obtain ⟨τ, ⟨f, -, -, hf, hσ⟩, ⟨g, -, -, -, hρ⟩⟩ := h
  obtain ⟨m, hm⟩ := hf (g k)
  exact ⟨m, by rw [hρ, hσ, hm]⟩

/-- `\EE h : F` holds of a behavior that has, once stuttering is added, a
value of `h` at each moment that makes `F` true; `F` read with `h` a
variable (§8.2, formula (49)). -/
theorem law_tEE {h : _root_.String} :
    M.tden ρ τ (.op "\\EE" [.lambda [h] F]) b ↔
      ∃ (r : Behavior U) (v : _root_.Nat → U), StutterEq b r ∧
        M.tden (M.hidden [h] ρ) ((h, none) :: τ) F fun k x => if x = h then v k else r k x :=
  Iff.rfl

/-- `\EE h : F`, of a behavior of the variables `vars`, is `Hidden`
(`Open.lean`), which also asks that each state of the behavior it makes be
of them: the states of a behavior with stuttering added or removed are its own. -/
theorem law_tEE_hidden {vars : List _root_.String} {h : _root_.String} (hb : ∀ k, M.StateOf vars (b k)) :
    M.tden ρ τ (.op "\\EE" [.lambda [h] F]) b ↔ M.Hidden vars ρ τ h F b :=
  ⟨fun ⟨r, v, e, t⟩ => ⟨r, v, e, fun k => (stutterEq_state e k).elim fun m hm => hm ▸ hb m, t⟩,
   fun ⟨r, v, e, _, t⟩ => ⟨r, v, e, t⟩⟩

/-- Of `hs` hidden, `P` of a behavior is `P` of it with its own values. -/
theorem hide_intro {P : Behavior U → Prop} {σ : Behavior U} (hP : P σ) : ∀ hs : List _root_.String, hide hs P σ
  | [] => hP
  | h :: hs => ⟨σ, fun k => σ k h, stutterEq_refl σ, by
    have e : (fun k x => if x = h then σ k h else σ k x) = σ := by
      funext k x; by_cases hx : x = h <;> simp [hx]
    rw [e]; exact hide_intro hP hs⟩

theorem hide_mono {P Q : Behavior U → Prop} (hPQ : ∀ σ, P σ → Q σ) :
    ∀ (hs : List _root_.String) {σ : Behavior U}, hide hs P σ → hide hs Q σ
  | [], _, h => hPQ _ h
  | _ :: hs, _, ⟨r, v, e, h⟩ => ⟨r, v, e, hide_mono hPQ hs h⟩

/-- A behavior that satisfies `F`, its `h` as it is, satisfies `\EE h : F` (§8.2). -/
theorem law_tEE_intro {hs : List _root_.String} (hF : M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b) :
    M.tden ρ τ (.op "\\EE" [.lambda hs F]) b :=
  hide_intro hF hs

/-- `\EE` keeps what `F` implies of `G`, where each behavior does. -/
theorem law_tEE_mono {hs : List _root_.String}
    (hFG : ∀ b, M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b → M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) G b)
    (h : M.tden ρ τ (.op "\\EE" [.lambda hs F]) b) : M.tden ρ τ (.op "\\EE" [.lambda hs G]) b :=
  hide_mono hFG hs h

/-- `\AA h : F` is `~\EE h : ~F`: no behavior with `σ`'s stuttering added or removed and `h` given other
values falsifies `F` (§8.2). -/
theorem law_tAA {hs : List _root_.String} :
    M.tden ρ τ (.op "\\AA" [.lambda hs F]) b ↔
      ¬ hide hs (fun b => ¬ M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b) b :=
  Iff.rfl

/-- `\AA h : F` implies `F`, `h` as it is. -/
theorem law_tAA_elim {hs : List _root_.String} (h : M.tden ρ τ (.op "\\AA" [.lambda hs F]) b) :
    M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b :=
  Classical.not_not.1 fun hn => h (hide_intro hn hs)

/-- `\AA` keeps what `F` implies of `G`, where each behavior does. -/
theorem law_tAA_mono {hs : List _root_.String}
    (hFG : ∀ b, M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b → M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) G b)
    (h : M.tden ρ τ (.op "\\AA" [.lambda hs F]) b) : M.tden ρ τ (.op "\\AA" [.lambda hs G]) b :=
  fun hn => h (hide_mono (fun _ hg hf => hg (hFG _ hf)) hs hn)

/-! ### An instance's `ENABLED` in a larger atom (§17.8, #289)

`ENABLED A` where an instance marks `A` is read through `A`'s twin where it
is a whole atom (`atom`); so too where `~`, `/\\`, `\\/`, `=>` and `<=>`
join it to the rest of an atom, which these laws say of any atom, marked or
not. -/

/-- `~` of `den` is `Model.not` of its operand. -/
theorem den_not (hρ : ρ.lookup "~" = none) {m : Moment U} : M.den ρ (.op "~" [a]) m = M.not (M.den ρ a m) := by
  rw [den]; simp only [hρ]; rfl

theorem law_atom_not (hρ : ρ.lookup "~" = none) : M.atom ρ (.op "~" [a]) b ↔ ¬ M.atom ρ a b := by
  by_cases hm : marksIn a = true
  · simp only [atom, atomAt, hm, ite_true]
  · have hm' : marksIn a = false := by simpa using hm
    rw [atom_plain M hm', atom_plain M (by simpa [marksIn] using hm'), ← holds_not, den_not hρ]

theorem law_atom_or (hρ : ρ.lookup "\\/" = none) : M.atom ρ (.op "\\/" [a, c]) b ↔ M.atom ρ a b ∨ M.atom ρ c b := by
  by_cases hm : (marksIn a || marksIn c) = true
  · simp only [atom, atomAt, hm, ite_true]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
    rw [atom_plain M hm.1, atom_plain M hm.2, atom_plain M (by simp [marksIn, hm.1, hm.2]), ← holds_disj]
    rw [den]; simp only [hρ]; rfl

theorem law_atom_imp (hρ : ρ.lookup "=>" = none) : M.atom ρ (.op "=>" [a, c]) b ↔ (M.atom ρ a b → M.atom ρ c b) := by
  by_cases hm : (marksIn a || marksIn c) = true
  · simp only [atom, atomAt, hm, ite_true]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
    rw [atom_plain M hm.1, atom_plain M hm.2, atom_plain M (by simp [marksIn, hm.1, hm.2]), ← holds_imp]
    rw [den]; simp only [hρ]; rfl

theorem law_atom_iff (hρ : ρ.lookup "<=>" = none) : M.atom ρ (.op "<=>" [a, c]) b ↔ (M.atom ρ a b ↔ M.atom ρ c b) := by
  by_cases hm : (marksIn a || marksIn c) = true
  · simp only [atom, atomAt, hm, ite_true]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
    rw [atom_plain M hm.1, atom_plain M hm.2, atom_plain M (by simp [marksIn, hm.1, hm.2]), ← holds_iff]
    rw [den]; simp only [hρ]; rfl

theorem law_atom_and (hρ : ρ.lookup "/\\" = none) : M.atom ρ (.op "/\\" [a, c]) b ↔ M.atom ρ a b ∧ M.atom ρ c b := by
  by_cases hm : (marksIn a || marksIn c) = true
  · simp only [atom, atomAt, hm, ite_true]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hm
    rw [atom_plain M hm.1, atom_plain M hm.2, atom_plain M (by simp [marksIn, hm.1, hm.2]), ← holds_conj]
    rw [den]; simp only [hρ]; rfl

/-- `~F` is the negation of `F`, whatever `F` is: `~ENABLED I!A` of an instance's `ENABLED` is
the negation of `ENABLED` of the twin (#289). -/
theorem law_tnot (hτ : τ.lookup "~" = none) (hρ : ρ.lookup "~" = none) :
    M.tden ρ τ (.op "~" [F]) b ↔ ¬ M.tden ρ τ F b := by
  by_cases ht : tem τ F = true
  · have h1 : tem τ (.op "~" [F]) = true := by simp [tem, temList, ht, temporalOps, hτ]
    rw [M.tden_op (by decide)]
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ, tdenList, tprim]
  · have ht' : tem τ F = false := by simpa using ht
    have h1 : tem τ (.op "~" [F]) = false := by simp [tem, temList, ht', temporalOps, hτ]
    rw [M.tden_quiet h1, M.tden_quiet ht', law_atom_not hρ]

/-- `\AA h : F` is `~\EE h : ~F` (§8.2): the two read each `F`, so also one with an
instance's `ENABLED` inside an atom (`law_tnot`). -/
theorem law_tAA_EE {hs : List _root_.String} (hτ : (hs.map ((·, none)) ++ τ).lookup "~" = none)
    (hρ : (M.hidden hs ρ).lookup "~" = none) :
    M.tden ρ τ (.op "\\AA" [.lambda hs F]) b ↔ ¬ M.tden ρ τ (.op "\\EE" [.lambda hs (.op "~" [F])]) b := by
  have e : ∀ b, ¬ M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) F b ↔
      M.tden (M.hidden hs ρ) (hs.map ((·, none)) ++ τ) (.op "~" [F]) b := fun b => (law_tnot hτ hρ).symm
  exact not_congr ⟨hide_mono (fun b => (e b).1) hs, hide_mono (fun b => (e b).2) hs⟩

/-! ### `F -+-> G` (§16.2.4)

`tden` asks the behavior that extends a prefix to start with it, as the
prefix's states are; `WhilePlus` (`Open.lean`) asks it also to be of the
variables `vars`, every other name `default`. Dropping that lets an
extension give a name outside `vars` another value, which changes nothing
where `F` and `G` read none: a constant is in `ρ`, not in a state. A formula
that reads a name of the state outside `vars` it may (`x = 1` of an `x` that
is not in `vars`: true of an extension that sets `x`, of none that leaves it
`default`), and then the two differ, so the law says of `F` and `G` that they
do not (`OnlyVars`). -/

/-- `F` reads no name of a behavior's states but `vars`. -/
def OnlyVars (vars : List _root_.String) (ρ : Scope U) (τ : TScope U) (F : Expr) : Prop :=
  ∀ t t' : Behavior U, (∀ k, ∀ x ∈ vars, t k x = t' k x) → (M.tden ρ τ F t ↔ M.tden ρ τ F t')

/-- `F -+-> G` of `tden`: `F => G` of the behavior, and `G` of the first `n + 1` states of it where `F` is of the
first `n`, each of some behavior that starts with them (§16.2.4). -/
theorem law_tWhile_def (hτ : τ.lookup "-+->" = none) :
    M.tden ρ τ (.op "-+->" [F, G]) b ↔ (M.tden ρ τ F b → M.tden ρ τ G b) ∧
      ∀ n, (∃ t : Behavior U, (∀ i < n, t i = b i) ∧ M.tden ρ τ F t) →
        ∃ t : Behavior U, (∀ i < n + 1, t i = b i) ∧ M.tden ρ τ G t := by
  have h1 : tem τ (.op "-+->" [F, G]) = true := by simp [tem, temporalOps]
  rw [M.tden_op (by decide)]
  simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ, tdenList, tprim]

/-- Of a behavior of `vars`, `F -+-> G` is `WhilePlus` (`Open.lean`), where `F` and `G` read no other names. -/
theorem law_tWhile {vars : List _root_.String} (hτ : τ.lookup "-+->" = none) (hb : ∀ k, M.StateOf vars (b k))
    (hF : M.OnlyVars vars ρ τ F) (hG : M.OnlyVars vars ρ τ G) :
    M.tden ρ τ (.op "-+->" [F, G]) b ↔ M.WhilePlus vars ρ τ F G b := by
  rw [law_tWhile_def hτ]
  simp only [WhilePlus, PrefixSat]
  -- the states of `t` with every name outside `vars` made `default` are a behavior of `vars`
  let cl : Behavior U → Behavior U := fun t k x => if x ∈ vars then t k x else M.default
  have hcl : ∀ t, (∀ k, M.StateOf vars (cl t k)) := fun t k x hx => by simp [cl, hx]
  have hag : ∀ t, ∀ k, ∀ x ∈ vars, t k x = cl t k x := fun t k x hx => by simp [cl, hx]
  have hpre : ∀ t n, (∀ i < n, t i = b i) → ∀ i < n, cl t i = b i := fun t n h i hi => by
    funext x; by_cases hx : x ∈ vars
    · simp [cl, hx, h i hi]
    · simp [cl, hx, hb i x hx]
  refine and_congr Iff.rfl ⟨fun h n ⟨t, _, ht, ft⟩ => ?_, fun h n ⟨t, ht, ft⟩ => ?_⟩
  · obtain ⟨u, hu, gu⟩ := h n ⟨t, ht, ft⟩
    exact ⟨cl u, hcl u, hpre u _ hu, (hG _ _ (hag u)).1 gu⟩
  · obtain ⟨u, _, hu, gu⟩ := h n ⟨cl t, hcl t, hpre t n ht, (hF _ _ (hag t)).1 ft⟩
    exact ⟨u, hu, gu⟩

end
end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref

/-- `temporal` finds a temporal operator. -/
theorem temporal_op {c : Ctx} {ρ : Env} {o : String} (args : List Expr) (ho : ["[]", "<>", "~>", "WF_", "SF_"].contains o = true) :
    temporal c ρ 64 (.op o args) = true := by
  unfold temporal; rw [temporal.go]; simp only [ho, ite_true]; rfl

end Manyanlib.Ref
