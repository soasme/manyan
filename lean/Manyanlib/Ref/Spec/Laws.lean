import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Spec.Instance
import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Spec.Temporal

/-!
# Laws of TLA⁺, of the definition

What *Specifying Systems* says of the operators, proved of the definition
(`Logic.lean`, `Den.lean`, `tden` of `Spec/Temporal.lean`, `TSat`), each
with its section. The definition is what a reader trusts, and no test runs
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
theorem law_prime_op {o : _root_.String} (ho : o ∉ ["'", "UNCHANGED", "[A]_", "<<A>>_", "ENABLED"]) (es : List (Exp U))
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
theorem tden_temporal {o : _root_.String} {args : List Expr} (ho : temporalOps.contains o = true) (hτ : τ.lookup o = none) :
    M.tden ρ τ (.op o args) b ↔ M.tdenList ρ τ args fun ps => M.tprim ρ o args ps b := by
  have ht : tem τ (.op o args) = true := by rw [tem]; simp only [ho, Bool.true_or]
  rw [tden]; simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ]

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

/-- `[]F`: `F` of each suffix. -/
theorem law_tbox (hτ : τ.lookup "[]" = none) :
    M.tden ρ τ (.op "[]" [F]) b ↔ ∀ i, M.tden ρ τ F (suffix b i) := by
  rw [tden_temporal (by decide) hτ]; simp only [tdenList, tprim]; rfl

/-- `<>F` is `~[]~F`: `F` of some suffix. -/
theorem law_tdiamond (hτ : τ.lookup "<>" = none) :
    M.tden ρ τ (.op "<>" [F]) b ↔ ∃ i, M.tden ρ τ F (suffix b i) := by
  rw [tden_temporal (by decide) hτ]; simp only [tdenList, tprim, Classical.not_forall_not]; rfl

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
  rw [tden_temporal (by decide) hτ]; simp only [tdenList, tprim, Classical.not_forall_not]
  simp only [← suffix_suffix]; rfl

/-- `F ~> F`. -/
theorem law_tleadsto_refl (hτ : τ.lookup "~>" = none) : M.tden ρ τ (.op "~>" [F, F]) b :=
  (law_tleadsto hτ).2 fun _ s => ⟨0, s⟩

/-- `WF_v(A)` is `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v` (§8.4). -/
theorem law_twf {A v : Expr} (hτ : τ.lookup "WF_" = none) :
    M.tden ρ τ (.op "WF_" [v, A]) b ↔
      (∀ i, ∃ j, ¬ M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b (i + j))) ∨
      (∀ i, ∃ j, M.atom ρ (.op "<<A>>_" [A.unmark, v]) (suffix b (i + j))) := by
  rw [tden_temporal (by decide) hτ]; simp only [tdenList, tprim]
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
  rw [tden_temporal (by decide) hτ]; simp only [tdenList, tprim]
  have e : ∀ i j, (fun k => b (i + (j + k))) = suffix b (i + j) := fun i j => by funext k; simp [suffix, Nat.add_assoc]
  simp only [e]
  exact (sf_logic (fun i => M.atom ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (suffix b i))
    (fun i => M.atom ρ (.op "<<A>>_" [A.unmark, v]) (suffix b i))).symm

/-- `SF_v(A)` implies `WF_v(A)` (§8.5). -/
theorem law_tsf_wf {A v : Expr} (hs : τ.lookup "SF_" = none) (hw : τ.lookup "WF_" = none)
    (s : M.tden ρ τ (.op "SF_" [v, A]) b) : M.tden ρ τ (.op "WF_" [v, A]) b := by
  refine (law_twf hw).2 (((law_tsf hs).1 s).imp_left fun ⟨n, hn⟩ i => ⟨n, ?_⟩)
  have := hn i; rwa [Nat.add_comm] at this

end
end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref
/-! ## Temporal formulas (§8, §16.2.4) -/
variable {c : Ctx} {ρ : Env} {F G : Expr} {d : Nat} {b : Nat → State}

/-- The behavior `b` from its `i`th state. -/
def after (b : Nat → State) (i : Nat) : Nat → State := fun k => b (i + k)

theorem after_after (b : Nat → State) (i j : Nat) : after (after b i) j = after b (i + j) := by
  funext k; simp [after, Nat.add_assoc]

theorem after_zero (b : Nat → State) : after b 0 = b := by funext k; simp [after]

theorem temporal_op {o : String} (args : List Expr) (ho : ["[]", "<>", "~>", "WF_", "SF_"].contains o = true) :
    temporal c ρ 64 (.op o args) = true := by
  unfold temporal; rw [temporal.go]; simp only [ho, ite_true]; rfl

section
variable (hd : ¬ d > 1000)
include hd

/-- `[]F`: `F` of each suffix. -/
theorem law_always :
    TSat c ρ (.op "[]" [F]) d b ↔ ∀ i, TSat c ρ F d (after b i) := by
  rw [TSat]; simp only [temporal_op (o := "[]") _ (by decide), hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]; exact Iff.rfl

/-- `<>F` is `~[]~F`: `F` of some suffix. -/
theorem law_eventually :
    TSat c ρ (.op "<>" [F]) d b ↔ ∃ i, TSat c ρ F d (after b i) := by
  rw [TSat]; simp only [temporal_op (o := "<>") _ (by decide), hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, Classical.not_forall_not]
  exact Iff.rfl

/-- `[]F` implies `F`. -/
theorem law_always_now (s : TSat c ρ (.op "[]" [F]) d b) :
    TSat c ρ F d b := after_zero b ▸ (law_always hd).1 s 0

/-- `[][]F` is `[]F`. -/
theorem law_always_always :
    TSat c ρ (.op "[]" [.op "[]" [F]]) d b ↔ TSat c ρ (.op "[]" [F]) d b := by
  rw [law_always hd]
  refine ⟨fun s => after_zero b ▸ s 0, fun s i => (law_always hd).2 fun j => ?_⟩
  rw [after_after]; exact (law_always hd).1 s _

/-- `F ~> G` is `[](F => <>G)`: each suffix of `F` has one of `G`, itself or a later. -/
theorem law_leadsto :
    TSat c ρ (.op "~>" [F, G]) d b ↔ ∀ i, TSat c ρ F d (after b i) → ∃ j, TSat c ρ G d (after b (i + j)) := by
  rw [TSat]; simp only [temporal_op (o := "~>") _ (by decide), hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, Classical.not_forall_not]
  simp only [← after_after]; exact Iff.rfl

/-- `F ~> F`. -/
theorem law_leadsto_refl : TSat c ρ (.op "~>" [F, F]) d b :=
  (law_leadsto hd).2 fun i s => ⟨0, s⟩

/-- `WF_v(A)` is `[]<>~ENABLED <<A>>_v \/ []<><<A>>_v` (§8.4). -/
theorem law_wf {A v : Expr} :
    TSat c ρ (.op "WF_" [v, A]) d b ↔
      (∀ i, ∃ j, ¬ Atom c ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (after b (i + j))) ∨
      (∀ i, ∃ j, Atom c ρ (.op "<<A>>_" [A.unmark, v]) (after b (i + j))) := by
  rw [TSat]; simp only [temporal_op (o := "WF_") _ (by decide), hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
  have e : ∀ i j, (fun k => b (i + (j + k))) = after b (i + j) := fun i j => by funext k; simp [after, Nat.add_assoc]
  simp only [e]
  constructor
  · intro h
    refine Classical.or_iff_not_imp_left.2 fun hn i => ?_
    obtain ⟨n, hn⟩ := Classical.not_forall.1 hn
    have hn : ∀ j, Atom c ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (after b (n + j)) := fun j =>
      Classical.not_not.1 fun hj => hn ⟨j, hj⟩
    obtain ⟨j, hj⟩ := Classical.not_forall_not.1 (h (i + n) fun j => by
      have := hn (i + j); rwa [show n + (i + j) = i + n + j by omega] at this)
    exact ⟨n + j, by rwa [show i + (n + j) = i + n + j by omega]⟩
  · rintro (h | h) i hE hA
    · obtain ⟨j, hj⟩ := h i; exact hj (hE j)
    · obtain ⟨j, hj⟩ := h i; exact hA j hj

/-- `SF_v(A)` is `<>[]~ENABLED <<A>>_v \/ []<><<A>>_v` (§8.4). -/
theorem law_sf {A v : Expr} :
    TSat c ρ (.op "SF_" [v, A]) d b ↔
      (∃ i, ∀ j, ¬ Atom c ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (after b (i + j))) ∨
      (∀ i, ∃ j, Atom c ρ (.op "<<A>>_" [A.unmark, v]) (after b (i + j))) := by
  rw [TSat]; simp only [temporal_op (o := "SF_") _ (by decide), hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
  have e : ∀ i j, (fun k => b (i + (j + k))) = after b (i + j) := fun i j => by funext k; simp [after, Nat.add_assoc]
  simp only [e]
  exact (sf_logic (fun i => Atom c ρ (.op "ENABLED" [.op "<<A>>_" [A, v]]) (after b i))
    (fun i => Atom c ρ (.op "<<A>>_" [A.unmark, v]) (after b i))).symm

/-- `SF_v(A)` implies `WF_v(A)` (§8.5). -/
theorem law_sf_wf {A v : Expr} (s : TSat c ρ (.op "SF_" [v, A]) d b) :
    TSat c ρ (.op "WF_" [v, A]) d b := by
  refine (law_wf hd).2 (((law_sf hd).1 s).imp_left fun ⟨n, hn⟩ i => ⟨n, ?_⟩)
  have := hn i; rwa [Nat.add_comm] at this

end
end Manyanlib.Ref
