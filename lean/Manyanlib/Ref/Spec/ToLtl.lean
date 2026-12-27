import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.Liveness

/-! # What `toLtl` writes is what the prover states

The prover's liveness theorems are of `Ltl.Sat` of `ltlBox`, `ltlLeadsTo`,
`ltlWF` and `ltlSF` (`Spec/Liveness.lean`). Here the checker's `toLtl`,
of the TLA⁺ formula each stands for, is proved to write a formula that
holds of the same behaviors, so no theorem rests on a copy by hand.

`Writes c r ρ k e H`: `toLtl` writes a formula of `e` (of `~e`), and it,
its atoms read by `r`, holds of the behaviors where `H` does (does not);
`k` bounds the definitions it expands. It composes: `writes_atom`,
`writes_box`, `writes_leadsTo`, `writes_wf`, `writes_sf`, then
`writes_and`, `writes_imp` and `writes_name`.

An atom is a `leaf`: a part of constant level `toLtl` folds to its value,
any other it keeps, with `ρ`. `Reads c r ρ e A` says `A` agrees with both:
with the value in every state where `e` is folded, else with `r`'s reading.

Whether `toLtl` reads a part as temporal (`temporal`) the kernel cannot
compute, so it is proved: not, of an expression that names no temporal
operator or definition (`temporal_calm`); so, of one that reaches one
(`Hot`, `temporal_hot`). -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} (M : Model U) (c : Ctx) (r : Expr × Env → Exp U) (ρ : Env)

/-- `A` is what `toLtl`'s atom of `e` means, folded or not. -/
def Reads (e : Expr) (A : Exp U) : Prop :=
  (∀ g, constBool c ρ e = some g → ∀ m, M.holds (A m) ↔ g = true) ∧ (constBool c ρ e = none → r (e, ρ) = A)

/-- `toLtl` writes a formula of `e` (of `~e`, if not `pos`), and it holds
where `H` does (does not). -/
def Writes (k : _root_.Nat) (e : Expr) (H : (_root_.Nat → _root_.String → U) → Prop) : Prop :=
  ∀ pos d, d + k ≤ 1001 → ∃ f, toLtl c ρ pos e d = .ok f ∧
    ∀ b, f.Sat (fun a => stepI M (r a)) b ↔ (H b ↔ pos = true)

variable {M c r ρ}

omit M in
/-- `mapM` of parts each answered answers, the parts those of each. -/
theorem mapM_parts {α β} {f : α → Ref.M β} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b ∧ P a b) →
    ∃ bs, l.mapM f = .ok bs ∧ (∀ b ∈ bs, ∃ a ∈ l, P a b) ∧ ∀ a ∈ l, ∃ b ∈ bs, P a b
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb, pb⟩ := h a (.head _)
    obtain ⟨bs, hbs, p1, p2⟩ := mapM_parts (l := l) fun a ha => h a (.tail _ ha)
    refine ⟨b :: bs, by simp only [List.mapM_cons, hb, hbs]; rfl, ?_, ?_⟩
    · exact List.forall_mem_cons.2 ⟨⟨a, .head _, pb⟩, fun y hy =>
        have ⟨x, hx, px⟩ := p1 y hy
        ⟨x, .tail _ hx, px⟩⟩
    · exact List.forall_mem_cons.2 ⟨⟨b, .head _, pb⟩, fun y hy =>
        have ⟨x, hx, px⟩ := p2 y hy
        ⟨x, .tail _ hx, px⟩⟩

theorem reads_of_atom {e : Expr} {A : Exp U} (hf : constBool c ρ e = none) (hr : r (e, ρ) = A) :
    M.Reads c r ρ e A :=
  ⟨fun _ h => (Option.some_ne_none _ (h ▸ hf)).elim, fun _ => hr⟩

theorem leaf_reads {e : Expr} {A : Exp U} (h : M.Reads c r ρ e A) (pos : Bool) (b : _root_.Nat → _root_.String → U) :
    (leaf c ρ pos e).Sat (fun a => stepI M (r a)) b ↔ (Ltl.atom A pos).Sat (stepI M) b := by
  unfold leaf
  cases hg : constBool c ρ e with
  | some g =>
    have := h.1 g hg ⟨b 0, b 1, false⟩
    cases g <;> cases pos <;> simp_all [Ltl.Sat, stepI]
  | none => simp only [Ltl.Sat, stepI, h.2 hg]

theorem toLtl_leaf {e : Expr} (ht : temporal c ρ 64 e = false) (pos : Bool) (d : _root_.Nat)
    (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    toLtl c ρ pos e d = .ok (leaf c ρ pos e) := by
  unfold toLtl; simp [ht, pure, Except.pure, leafAtom_vals hρ]

/-- A part not temporal: `e` of the first step. -/
theorem writes_atom {k : _root_.Nat} {e : Expr} {A : Exp U} (ht : temporal c ρ 64 e = false) (h : M.Reads c r ρ e A)
    (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ k e ((Ltl.atom A true).Sat (stepI M)) := by
  intro pos d _
  refine ⟨_, toLtl_leaf ht pos d hρ, fun b => ?_⟩
  rw [leaf_reads h]
  cases pos <;> simp [Ltl.Sat, stepI]

/-- `[]x`, `x` not temporal: `ltlBox`. -/
theorem writes_box {k : _root_.Nat} {x : Expr} {P : Exp U} (ht : temporal c ρ 64 x = false)
    (h : M.Reads c r ρ x P) (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "[]" [x]) ((ltlBox P).Sat (stepI M)) := by
  intro pos d hk
  have hT : temporal c ρ 64 (.op "[]" [x]) = true := temporal_op _ (by decide)
  have hd : ¬ d > 1000 := by omega
  refine ⟨if pos then .always (leaf c ρ pos x) else .eventually (leaf c ρ pos x), ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, toLtl_leaf ht _ _ hρ]
    rfl
  cases pos <;>
    simp only [ltlBox, Ltl.Sat, leaf_reads h, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI]

/-- `p ~> q`, neither temporal: `ltlLeadsTo`. -/
theorem writes_leadsTo {k : _root_.Nat} {p q : Expr} {P Q : Exp U} (hp : temporal c ρ 64 p = false)
    (hq : temporal c ρ 64 q = false) (rp : M.Reads c r ρ p P) (rq : M.Reads c r ρ q Q)
    (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "~>" [p, q]) ((ltlLeadsTo P Q).Sat (stepI M)) := by
  intro pos d hk
  have hT : temporal c ρ 64 (.op "~>" [p, q]) = true := temporal_op _ (by decide)
  have hd : ¬ d > 1000 := by omega
  refine ⟨if pos then .always (.disj (leaf c ρ (!pos) p) (.eventually (leaf c ρ pos q)))
    else .eventually (.conj (leaf c ρ (!pos) p) (.always (leaf c ρ pos q))), ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, toLtl_leaf hp _ _ hρ, toLtl_leaf hq _ _ hρ]
    cases pos <;> rfl
  cases pos <;>
    simp only [ltlLeadsTo, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads rp, leaf_reads rq, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

/-- `WF_v(a)`: `ltlWF`. -/
theorem writes_wf {k : _root_.Nat} {v a : Expr} {A V : Exp U}
    (re : M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (M.prim "ENABLED" [M.prim "<<A>>_" [A, V]]))
    (ra : M.Reads c r ρ (.op "<<A>>_" [a.unmark, v]) (M.prim "<<A>>_" [A, V]))
    (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "WF_" [v, a]) ((ltlWF M A V).Sat (stepI M)) := by
  intro pos d hk
  have hT : temporal c ρ 64 (.op "WF_" [v, a]) = true := temporal_op _ (by decide)
  have hd : ¬ d > 1000 := by omega
  let ne := leaf c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]])
  let aa := leaf c ρ pos (.op "<<A>>_" [a.unmark, v])
  refine ⟨if pos then .always (.eventually (.disj ne aa)) else .eventually (.always (.conj ne aa)), ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, leafAtom_vals hρ]
    cases pos <;> rfl
  cases pos <;>
    simp only [ne, aa, ltlWF, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads re, leaf_reads ra, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

/-- `SF_v(a)`: `ltlSF`. -/
theorem writes_sf {k : _root_.Nat} {v a : Expr} {A V : Exp U}
    (re : M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]]) (M.prim "ENABLED" [M.prim "<<A>>_" [A, V]]))
    (ra : M.Reads c r ρ (.op "<<A>>_" [a.unmark, v]) (M.prim "<<A>>_" [A, V]))
    (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "SF_" [v, a]) ((ltlSF M A V).Sat (stepI M)) := by
  intro pos d hk
  have hT : temporal c ρ 64 (.op "SF_" [v, a]) = true := temporal_op _ (by decide)
  have hd : ¬ d > 1000 := by omega
  let ne := leaf c ρ (!pos) (.op "ENABLED" [.op "<<A>>_" [a, v]])
  let aa := leaf c ρ pos (.op "<<A>>_" [a.unmark, v])
  refine ⟨if pos then .disj (.eventually (.always ne)) (.always (.eventually aa))
    else .conj (.always (.eventually ne)) (.eventually (.always aa)), ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [hT, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, leafAtom_vals hρ]
    cases pos <;> rfl
  cases pos <;>
    simp only [ne, aa, ltlSF, Ltl.Sat, Ltl.conj_sat, Ltl.disj_sat, leaf_reads re, leaf_reads ra, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;>
    simp [stepI, Classical.not_forall]

/-- `\A x \in s : b`, of the values `vs` ref computes for `s`: `b` of each. -/
theorem writes_all {k : _root_.Nat} {x : _root_.String} {s b : Expr} {vs : List Val}
    {H : Val → (_root_.Nat → _root_.String → U) → Prop} (hs : c.ev .empty ρ s = .ok (.set vs))
    (ht : temporal c ρ 64 (.bind .all x s b) = true)
    (h : ∀ v ∈ vs, M.Writes c r ((x, .val v) :: ρ) k b (H v)) :
    M.Writes c r ρ (k + 1) (.bind .all x s b) (fun g => ∀ v ∈ vs, H v g) := by
  intro pos d hk
  have hd : ¬ d > 1000 := by omega
  obtain ⟨parts, hp, ip1, ip2⟩ := mapM_parts (l := vs) (f := fun v => toLtl c ((x, .val v) :: ρ) pos b d)
    (P := fun v f => ∀ g, f.Sat (fun a => stepI M (r a)) g ↔ (H v g ↔ pos = true)) fun v hv => h v hv pos d (by omega)
  refine ⟨parts.foldl (if true == pos then .conj else .disj) (if true == pos then .tt else .ff), ?_, fun g => ?_⟩
  · unfold toLtl
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, hs, asSet, pure, Except.pure, bind,
      Except.bind]
    erw [hp]
  have conj : ∀ (l : List Formula) (f : Formula), (l.foldl .conj f).Sat (fun a => stepI M (r a)) g ↔
      f.Sat (fun a => stepI M (r a)) g ∧ ∀ q ∈ l, q.Sat (fun a => stepI M (r a)) g := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => intro f; simp [ih, Ltl.conj_sat, and_assoc]
  have disj : ∀ (l : List Formula) (f : Formula), (l.foldl .disj f).Sat (fun a => stepI M (r a)) g ↔
      f.Sat (fun a => stepI M (r a)) g ∨ ∃ q ∈ l, q.Sat (fun a => stepI M (r a)) g := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => intro f; simp [ih, Ltl.disj_sat, or_assoc]
  cases pos <;> simp only [beq_iff_eq, Bool.true_eq_false, Bool.false_eq_true, iff_false, iff_true, ite_false, ite_true]
  · simp only [disj, Ltl.Sat, false_or, Classical.not_forall]
    constructor
    · rintro ⟨q, hq, sq⟩
      obtain ⟨v, hv, iv⟩ := ip1 q hq
      exact ⟨v, hv, fun c => by simpa [c] using (iv g).1 sq⟩
    · rintro ⟨v, hv, nv⟩
      obtain ⟨q, hq, iq⟩ := ip2 v hv
      exact ⟨q, hq, (iq g).2 (by simpa using nv)⟩
  · simp only [conj, Ltl.Sat, true_and]
    constructor
    · intro hq v hv
      obtain ⟨q, hm, iv⟩ := ip2 v hv
      simpa using (iv g).1 (hq q hm)
    · intro hv q hq
      obtain ⟨v, hm, iv⟩ := ip1 q hq
      exact (iv g).2 (by simpa using hv v hm)

/-- A constant set's members are the images of its values, so what holds of
each value holds of each member, and the other way. -/
theorem forall_set (h : M.Axioms) (ι : _root_.String → U) {A : Exp U} {vs : List Val}
    (hA : ∀ m, A m = M.ofVal ι (.set vs)) (P : U → Prop) :
    (∀ v ∈ vs, P (M.ofVal ι v)) ↔ ∀ u, (∀ m, M.holds (M.mem u (A m))) → P u := by
  have mem : ∀ u m, M.holds (M.mem u (A m)) ↔ ∃ v ∈ vs, M.ofVal ι v = u := fun u m => by
    rw [hA, ofVal_set, holds_mem_enum h, List.mem_map]
  refine ⟨fun hp u hu => ?_, fun hp v hv => hp _ fun m => (mem _ m).2 ⟨v, hv, rfl⟩⟩
  obtain ⟨v, hv, rfl⟩ := (mem u ⟨fun _ => M.default, fun _ => M.default, false⟩).1 (hu _)
  exact hp v hv

theorem writes_and {k : _root_.Nat} {a g : Expr} {Ha Hg : (_root_.Nat → _root_.String → U) → Prop}
    (ht : temporal c ρ 64 (.op "/\\" [a, g]) = true) (ha : M.Writes c r ρ k a Ha) (hg : M.Writes c r ρ k g Hg) :
    M.Writes c r ρ (k + 1) (.op "/\\" [a, g]) (fun b => Ha b ∧ Hg b) := by
  intro pos d hk
  have hd : ¬ d > 1000 := by omega
  obtain ⟨F, hF, iF⟩ := ha pos d (by omega)
  obtain ⟨G, hG, iG⟩ := hg pos d (by omega)
  refine ⟨if pos then .conj F G else .disj F G, ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, hF, hG]
    rfl
  have iF := iF b
  have iG := iG b
  cases pos <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_false, ite_true] at iF iG ⊢
  · rw [Ltl.disj_sat, iF, iG, Classical.not_and_iff_not_or_not]
  · rw [Ltl.conj_sat, iF, iG]

theorem writes_imp {k : _root_.Nat} {a g : Expr} {Ha Hg : (_root_.Nat → _root_.String → U) → Prop}
    (ht : temporal c ρ 64 (.op "=>" [a, g]) = true) (ha : M.Writes c r ρ k a Ha) (hg : M.Writes c r ρ k g Hg) :
    M.Writes c r ρ (k + 1) (.op "=>" [a, g]) (fun b => Ha b → Hg b) := by
  intro pos d hk
  have hd : ¬ d > 1000 := by omega
  obtain ⟨F, hF, iF⟩ := ha (!pos) d (by omega)
  obtain ⟨G, hG, iG⟩ := hg pos d (by omega)
  refine ⟨if pos then .disj F G else .conj F G, ?_, fun b => ?_⟩
  · unfold toLtl
    simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false, hF, hG]
    rfl
  have iF := iF b
  have iG := iG b
  cases pos <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, iff_false, iff_true, ite_false,
    ite_true] at iF iG ⊢
  · rw [Ltl.conj_sat, iF, iG, Classical.not_imp]
  · rw [Ltl.disj_sat, iF, iG]
    by_cases h : Ha b <;> simp [h]

/-- A name of a temporal formula: its definition's. -/
theorem writes_name {k : _root_.Nat} {x : _root_.String} {d : Expr} {ρ' : Env}
    {H : (_root_.Nat → _root_.String → U) → Prop} (ht : temporal c ρ 64 (.name x) = true)
    (hx : c.lookup ρ x = some (.expr d ρ') ∨ c.lookup ρ x = some (.op [] d ρ')) (h : M.Writes c r ρ' k d H)
 :
    M.Writes c r ρ (k + 1) (.name x) H := by
  intro pos n hk
  have hd : ¬ n > 1000 := by omega
  obtain ⟨f, hf, i⟩ := h pos (n + 1) (by omega)
  refine ⟨f, ?_, i⟩
  unfold toLtl
  simp only [ht, hd, Bool.not_true, Bool.false_eq_true, ite_false, dite_false]
  rcases hx with hx | hx <;> rw [hx] <;> exact hf

/-- A formula proved of every behavior is one `toLtl`'s holds of. -/
theorem sat_of_writes {k : _root_.Nat} {e : Expr} {H : (_root_.Nat → _root_.String → U) → Prop}
    (w : M.Writes c r ρ k e H) (hk : k ≤ 1001) (h : ∀ b, H b) :
    ∃ f, toLtl c ρ true e 0 = .ok f ∧ ∀ b, f.Sat (fun a => stepI M (r a)) b :=
  have ⟨f, hf, i⟩ := w true 0 (by omega)
  ⟨f, hf, fun b => (i b).2 (iff_of_true (h b) rfl)⟩

/-! ## Read in a scope

`r` reads each atom of an expression no instance marks as `den` does in
`Δ`: the prover's `sem` (`fun a => M.den (S M c) a.1`), and the checker's
`atomIn` (`atomIn_reads`). The atoms of `WF_v(a)` and `SF_v(a)` are not
of constant level, so `toLtl` folds neither (`constBool_action`). -/

/-- `ENABLED`, `<<A>>_v` and `[A]_v` no definition names are not folded. -/
theorem constBool_action {o : _root_.String} {args : List Expr} (ho : o ∈ ["ENABLED", "<<A>>_", "[A]_"])
    (hc : c.lookup ρ o = none) : constBool c ρ (.op o args) = none := by
  have hs : (o == "IF" || Ctx.strictOps.contains o) = false := by
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    rcases List.mem_cons.1 ho with rfl | ho
    · decide
    cases ho
  have hl : c.constLevel 100 ρ (.op o args) = false := by
    simp only [Ctx.constLevel, hc, hs, Bool.false_and]
  simp [constBool, hl]

/-- The checker's reading of an atom (`property_holds_model`), of a
formula with no value bound. -/
theorem atomIn_reads {ι : _root_.String → U} {κ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (e : Expr) (h : ∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) :
    atomIn M ι κ defs [] e = M.sem κ defs e := by
  rw [atomIn_of_none h, semIn_nil]

section
variable {Δ : Scope U} {v a : Expr} (hE : Δ.lookup "ENABLED" = none) (hA : Δ.lookup "<<A>>_" = none)
  (hr : ∀ e, (∀ y, e = .op "ENABLED" [y] → enabledMarks y = none) → r (e, ρ) = M.den Δ e)
  (ha : a.unmark = a) (hm : enabledMarks (.op "<<A>>_" [a, v]) = none)
  (cE : c.lookup ρ "ENABLED" = none) (cA : c.lookup ρ "<<A>>_" = none)
include hE hA hr hm cE cA

theorem reads_fair :
    M.Reads c r ρ (.op "ENABLED" [.op "<<A>>_" [a, v]])
        (M.prim "ENABLED" [M.prim "<<A>>_" [M.den Δ a, M.den Δ v]]) ∧
      M.Reads c r ρ (.op "<<A>>_" [a, v]) (M.prim "<<A>>_" [M.den Δ a, M.den Δ v]) := by
  refine ⟨reads_of_atom (constBool_action (by decide) cE) ?_, reads_of_atom (constBool_action (by decide) cA) ?_⟩
  · rw [hr _ (fun y h => by cases h; exact hm), den_prim1 hE, den_prim2 hA]
  · rw [hr _ (fun y h => by simp at h), den_prim2 hA]

include ha

theorem writes_wf_den {k : _root_.Nat} (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "WF_" [v, a]) ((ltlWF M (M.den Δ a) (M.den Δ v)).Sat (stepI M)) :=
  have h := reads_fair hE hA hr hm cE cA
  writes_wf h.1 (by rw [ha]; exact h.2) hρ

theorem writes_sf_den {k : _root_.Nat} (hρ : ρ.any (·.2.isClosure) = false := by first | rfl | decide) :
    M.Writes c r ρ (k + 1) (.op "SF_" [v, a]) ((ltlSF M (M.den Δ a) (M.den Δ v)).Sat (stepI M)) :=
  have h := reads_fair hE hA hr hm cE cA
  writes_sf h.1 (by rw [ha]; exact h.2) hρ

end

end Manyanlib.Ref.Spec.Model

/-! ## Which formulas are temporal -/

namespace Manyanlib.Ref

/-- The temporal operators, as `temporal` has them. -/
def temporalOps : List String := ["[]", "<>", "~>", "WF_", "SF_"]

mutual
/-- `e` names no temporal operator, and nothing of `T`. -/
def calm (T : List String) : Expr → Bool
  | .op o args => !temporalOps.contains o && !T.contains o && calms T args
  | .name x => !T.contains x
  | .letIn _ _ d b => calm T d && calm T b
  | .bind _ _ S b => calm T S && calm T b
  | .case arms o => calmArms T arms && calmOpt T o
  | _ => true
def calms (T : List String) : List Expr → Bool
  | [] => true
  | e :: es => calm T e && calms T es
def calmArm (T : List String) : Expr × Expr → Bool
  | (p, e) => calm T p && calm T e
def calmArms (T : List String) : List (Expr × Expr) → Bool
  | [] => true
  | a :: as => calmArm T a && calmArms T as
def calmOpt (T : List String) : Option Expr → Bool
  | none => true
  | some e => calm T e
end

/-- Each definition of `c`'s world not of `T` is calm. -/
def CalmWorld (c : Ctx) (T : List String) : Prop :=
  ∀ x, x ∉ T → ∀ e ρ, (c.lookup [] x = some (.expr e ρ) ∨ ∃ ps, c.lookup [] x = some (.op ps e ρ)) →
    ρ = [] ∧ calm T e = true

/-- Where `c`'s definitions are a module's, its constants given `Γ`'s
values: each definition is in it as it is written, so `T` and each calm one
make it calm. -/
theorem calmWorld_of {D : List (String × List String × Expr)} {T vars : List String} {Γ : List (String × Val)}
    {c : Ctx} (hw : c.w.defs = (Spec.Model.modWorld Γ D vars).defs)
    (h : (D.all fun d => T.contains d.1 || calm T d.2.2) = true) : CalmWorld c T := by
  intro x hx e ρ hl
  have key : ∀ (L : List (String × List String × Expr)) (v : Def), (Spec.Model.defsEnv L).lookup x = some v →
      ∃ ps b, (x, ps, b) ∈ L ∧ v = if ps.isEmpty then .expr b [] else .op ps b [] := by
    intro L
    induction L with
    | nil => intro v h; cases h
    | cons d L ih =>
      obtain ⟨y, ps, b⟩ := d
      intro v h
      simp only [Spec.Model.defsEnv, List.map_cons, List.lookup] at h
      split at h
      · next heq =>
        cases eq_of_beq heq
        exact ⟨ps, b, .head _, (Option.some.inj h).symm⟩
      · obtain ⟨ps', b', hm, hv⟩ := ih v h
        exact ⟨ps', b', .tail _ hm, hv⟩
  -- what is not a value is a definition's, not a constant's
  have vals : ∀ (Γ : List (String × Val)) v, (Spec.Model.constEnv Γ).lookup x = some v → ∃ w, v = .val w := by
    intro Γ
    induction Γ with
    | nil => intro v h; cases h
    | cons p Γ ih =>
      intro v h
      simp only [Spec.Model.constEnv, List.map_cons, List.lookup] at h
      split at h
      · exact ⟨p.2, (Option.some.inj h).symm⟩
      · exact ih v h
  have hD : ∀ v, c.lookup [] x = some v → (∀ w, v ≠ .val w) → (Spec.Model.defsEnv D).lookup x = some v :=
    fun v hv hn => by
      have : ((Spec.Model.constEnv Γ).lookup x).or ((Spec.Model.defsEnv D).lookup x) = some v := by
        rw [← List.lookup_append]; simpa [Ctx.lookup, hw, Spec.Model.modWorld] using hv
      cases hc : (Spec.Model.constEnv Γ).lookup x with
      | none => rwa [hc] at this
      | some u =>
        rw [hc] at this
        obtain ⟨w, rfl⟩ := vals Γ u hc
        exact absurd (Option.some.inj this).symm (hn w)
  have fin : ∀ ps b, (x, ps, b) ∈ D → calm T b = true := fun ps b hm => by
    have := List.all_eq_true.1 h _ hm
    simpa [hx] using this
  rcases hl with hl | ⟨qs, hl⟩ <;> obtain ⟨ps, b, hm, hv⟩ := key D _ (hD _ hl (fun _ h => by cases h)) <;> split at hv <;>
    cases hv <;> exact ⟨rfl, fin _ _ hm⟩

/-- Which expressions are of constant level, a context's definitions and
variables say, not how deep it evaluates. -/
theorem constLevel_congr {c c' : Ctx} (hd : c.w.defs = c'.w.defs) (hv : c.w.vars = c'.w.vars) :
    ∀ n, c.constLevel n = c'.constLevel n
  | 0 => by funext ρ e; simp [Ctx.constLevel]
  | n + 1 => by
    funext ρ e
    have hl : ∀ ρ x, c.lookup ρ x = c'.lookup ρ x := fun ρ x => by simp [Ctx.lookup, hd]
    have ha : c.arg = c'.arg := by
      funext ρ e
      cases e <;> simp only [Ctx.arg, hd]
    cases e <;> simp only [Ctx.constLevel, hl, ha, hv, hd, constLevel_congr hd hv n]

/-- `toLtl` folds no part of a level not constant, however deep it evaluates. -/
theorem constBool_none {c c' : Ctx} {ρ : Env} {e : Expr} (hd : c.w.defs = c'.w.defs) (hv : c.w.vars = c'.w.vars)
    (h : c'.constLevel 100 ρ e = false) : constBool c ρ e = none := by
  simp [constBool, constLevel_congr hd hv, h]

namespace Temporal
variable {c : Ctx} {T : List String}

/-- `m` answers `v` from any names seen, and adds none of `T`. -/
def Says (T : List String) (m : StateM (List String) Bool) (v : Bool) : Prop :=
  ∀ s : List String, (m s).1 = v ∧ ∀ x ∈ (m s).2, x ∈ T → x ∈ s

theorem says_pure (v : Bool) : Says T (pure v) v := fun _ => ⟨rfl, fun _ h _ => h⟩

theorem says_bind {m : StateM (List String) Bool} {k : Bool → StateM (List String) Bool} {v w : Bool}
    (hm : Says T m v) (hk : Says T (k v) w) : Says T (m >>= k) w := fun s => by
  have h := hm s
  show ((k (m s).1) (m s).2).1 = w ∧ ∀ x ∈ ((k (m s).1) (m s).2).2, x ∈ T → x ∈ s
  rw [h.1]
  exact ⟨(hk _).1, fun x hx ht => h.2 x ((hk _).2 x hx ht) ht⟩

theorem says_or {a b : StateM (List String) Bool} (ha : Says T a false) (hb : Says T b false) :
    Says T (do pure ((← a) || (← b))) false :=
  says_bind ha (says_bind (k := fun y => pure (false || y)) hb (says_pure false))

theorem expand_eq {c : Ctx} {ρ : Env} (x : String) (k : Nat) (b : Expr) (s : List String) (hx : ρ.lookup x = none) :
    temporal.expand c ρ x [] k b s = if s.contains x then (false, s) else temporal.go c [] k b (x :: s) := by
  rw [temporal.expand]
  simp only [hx, Option.isNone_none, ↓reduceIte]
  show (if s.contains x = true then (StateT.pure false : StateM (List String) Bool)
    else StateT.bind (modify fun s => x :: s) fun _ => temporal.go c [] k b) s = _
  split <;> rfl

theorem says_any {α} {f : α → StateM (List String) Bool} :
    ∀ {l : List α}, (∀ a ∈ l, Says T (f a) false) → Says T (l.anyM f) false
  | [], _ => says_pure _
  | a :: l, h => by
    rw [List.anyM]
    exact says_bind (h a (.head _)) (says_any fun b hb => h b (.tail _ hb))

theorem calms_mem : ∀ {es : List Expr}, calms T es = true → ∀ e ∈ es, calm T e = true
  | _ :: _, h, e, he => by
    simp only [calms, Bool.and_eq_true] at h
    cases he with
    | head => exact h.1
    | tail _ he => exact calms_mem h.2 e he

theorem calmArms_mem : ∀ {as : List (Expr × Expr)}, calmArms T as = true → ∀ a ∈ as,
    calm T a.1 = true ∧ calm T a.2 = true
  | (_, _) :: _, h, a, ha => by
    simp only [calmArms, Bool.and_eq_true] at h
    cases ha with
    | head => simpa [calmArm] using h.1
    | tail _ ha => exact calmArms_mem h.2 a ha

/-- `ρ` binds values only. -/
def Values (ρ : Env) : Prop := ∀ x d, ρ.lookup x = some d → ∃ v, d = .val v

theorem values_nil : Values [] := fun _ _ h => by cases h

theorem values_cons {ρ : Env} (h : Values ρ) (x : String) (v : Val) : Values ((x, .val v) :: ρ) := fun y d hd => by
  simp only [List.lookup] at hd
  split at hd
  · exact ⟨v, (Option.some.inj hd).symm⟩
  · exact h y d hd

/-- What a name stands for, not a value, `ρ` does not bind. -/
theorem lookup_def {c : Ctx} {ρ : Env} (hρ : Values ρ) {x : String} {d : Def} (hd : c.lookup ρ x = some d)
    (hn : ∀ v, d ≠ .val v) : ρ.lookup x = none ∧ c.lookup [] x = some d := by
  cases h : ρ.lookup x with
  | none => exact ⟨rfl, by simpa [Ctx.lookup, h] using hd⟩
  | some d' =>
    obtain ⟨v, rfl⟩ := hρ x d' h
    have : d = .val v := by simpa [Ctx.lookup, h] using hd.symm
    exact absurd this (hn v)

theorem says_go (w : CalmWorld c T) (ρ : Env) (hρ : Values ρ) (depth : Nat) (e : Expr) (he : calm T e = true) :
    Says T (temporal.go c ρ depth e) false := by
  -- expanding a definition not of `T`
  have expand : ∀ (x : String) (k : Nat) (b : Expr), ρ.lookup x = none → x ∉ T → calm T b = true → k < depth →
      Says T (temporal.expand c ρ x [] k b) false := by
    intro x k b hn hx hb hk s
    rw [expand_eq (hx := hn)]
    by_cases h : s.contains x = true
    · simp only [h, ite_true]; exact ⟨trivial, fun _ h _ => h⟩
    · have := says_go w [] values_nil k b hb (x :: s)
      simp only [h, Bool.false_eq_true, ite_false]
      refine ⟨this.1, fun y hy ht => ?_⟩
      cases this.2 y hy ht with
      | head => exact absurd ht hx
      | tail _ h => exact h
  match e, he with
  | .op o args, he =>
    unfold temporal.go
    simp only [calm, Bool.and_eq_true, Bool.not_eq_true'] at he
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    have h1' : ["[]", "<>", "~>", "WF_", "SF_"].contains o = false := h1
    have ho : o ∉ T := by simpa using h2
    simp only [h1', Bool.false_eq_true, ite_false]
    refine says_bind (says_any fun ⟨a, ha⟩ _ => ?_) ?_
    · have := List.sizeOf_lt_of_mem ha
      exact says_go w ρ hρ depth a (calms_mem h3 a ha)
    · simp only [Bool.false_eq_true, ite_false]
      cases depth with
      | zero => exact says_pure _
      | succ k =>
        show Says T (match c.lookup ρ o with
          | some (.op _ body ρ') => temporal.expand c ρ o ρ' k body
          | _ => pure false) false
        split
        · next ps body ρ' hl =>
          obtain ⟨hn, hl⟩ := lookup_def hρ hl (fun _ h => by cases h)
          obtain ⟨rfl, hb⟩ := w o ho body ρ' (.inr ⟨_, hl⟩)
          exact expand o k body hn ho hb (Nat.lt_succ_self _)
        · exact says_pure _
  | .name x, he =>
    unfold temporal.go
    have hx : x ∉ T := by simpa [calm] using he
    cases depth with
    | zero => exact says_pure _
    | succ k =>
      show Says T (match c.lookup ρ x with
        | some (.expr e ρ') | some (.op [] e ρ') => temporal.expand c ρ x ρ' k e
        | _ => pure false) false
      split
      · next b ρ' hl =>
        obtain ⟨hn, hl⟩ := lookup_def hρ hl (fun _ h => by cases h)
        obtain ⟨rfl, hb⟩ := w x hx b ρ' (.inl hl)
        exact expand x k b hn hx hb (Nat.lt_succ_self _)
      · next b ρ' hl =>
        obtain ⟨hn, hl⟩ := lookup_def hρ hl (fun _ h => by cases h)
        obtain ⟨rfl, hb⟩ := w x hx b ρ' (.inr ⟨_, hl⟩)
        exact expand x k b hn hx hb (Nat.lt_succ_self _)
      · exact says_pure _
  | .letIn x ps d b, he =>
    unfold temporal.go
    simp only [calm, Bool.and_eq_true] at he
    exact says_or (says_go w ρ hρ depth d he.1) (says_go w ρ hρ depth b he.2)
  | .bind q x S b, he =>
    unfold temporal.go
    simp only [calm, Bool.and_eq_true] at he
    exact says_or (says_go w ρ hρ depth S he.1) (says_go w ρ hρ depth b he.2)
  | .case arms o, he =>
    unfold temporal.go
    simp only [calm, Bool.and_eq_true] at he
    refine says_bind (says_any fun ⟨(p, e'), ha⟩ _ => ?_) ?_
    · have := calmArms_mem he.1 _ ha
      have := List.sizeOf_lt_of_mem ha
      exact says_or (says_go w ρ hρ depth p (calmArms_mem he.1 _ ha).1)
        (says_go w ρ hρ depth e' (calmArms_mem he.1 _ ha).2)
    · simp only [Bool.false_eq_true, ite_false]
      have other : ∀ e', o = some e' → Says T (temporal.go c ρ depth e') false := fun e' h => by
        have : sizeOf e' < sizeOf o := by subst h; simp
        exact says_go w ρ hρ depth e' (by simpa [h, calmOpt] using he.2)
      cases o with
      | none => exact says_pure _
      | some e' => exact other e' rfl
  | .bool _, _ | .int _, _ | .str _, _ | .lambda .., _ | .record _, _ | .recordSet _, _ | .except .., _ =>
    unfold temporal.go; exact says_pure _
termination_by (depth, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp at *; omega)

end Temporal

theorem temporal_calm {c : Ctx} {T : List String} (w : CalmWorld c T) {e : Expr} (he : calm T e = true)
    (depth : Nat) : temporal c [] depth e = false :=
  (Temporal.says_go w [] Temporal.values_nil depth e he []).1

theorem temporal_calm_values {c : Ctx} {T : List String} (w : CalmWorld c T) {ρ : Env} (hρ : Temporal.Values ρ)
    {e : Expr} (he : calm T e = true) (depth : Nat) : temporal c ρ depth e = false :=
  (Temporal.says_go w ρ hρ depth e he []).1

/-- `\A x \in s` of a temporal operator, `s` calm, is temporal. -/
theorem temporal_all {c : Ctx} {T : List String} (w : CalmWorld c T) {x o : String} {s : Expr} {args : List Expr}
    (hs : calm T s = true) (ho : temporalOps.contains o = true) (depth : Nat) :
    temporal c [] depth (.bind .all x s (.op o args)) = true := by
  have h1 := Temporal.says_go w [] Temporal.values_nil depth s hs []
  show (temporal.go c [] depth (.bind .all x s (.op o args)) []).1 = true
  -- the body is temporal from any names seen
  have hb : ∀ seen : List String, (temporal.go c [] depth (.op o args) seen).1 = true := fun seen => by
    unfold temporal.go
    change ["[]", "<>", "~>", "WF_", "SF_"].contains o = true at ho
    simp only [ho, ite_true]; rfl
  rw [temporal.go.eq_def]
  simp only [bind, StateT.bind, pure]
  revert h1
  generalize temporal.go c [] depth s [] = r
  obtain ⟨v, s'⟩ := r
  rintro ⟨rfl, -⟩
  dsimp only
  have := hb s'
  revert this
  generalize temporal.go c [] depth (.op o args) s' = r
  obtain ⟨v, s''⟩ := r
  rintro rfl
  rfl


/-- `e` reaches a temporal operator within `n` definitions, by the
operands of its operators and by names of `T` not in `seen`. -/
inductive Hot (c : Ctx) (T : List String) : List String → Nat → Expr → Prop
  | op {seen n o args} : temporalOps.contains o = true → Hot c T seen n (.op o args)
  | left {seen n o a b} : temporalOps.contains o = false → Hot c T seen n a → Hot c T seen n (.op o [a, b])
  | right {seen n o a b} : temporalOps.contains o = false → calm T a = true → Hot c T seen n b →
      Hot c T seen n (.op o [a, b])
  | name {seen n x d} : x ∈ T → x ∉ seen → (c.lookup [] x = some (.expr d []) ∨ c.lookup [] x = some (.op [] d [])) →
      Hot c T (x :: seen) n d → Hot c T seen (n + 1) (.name x)

theorem temporal_hot {c : Ctx} {T : List String} (w : CalmWorld c T) {n : Nat} {e : Expr} (h : Hot c T [] n e)
    {depth : Nat} (hn : n ≤ depth) : temporal c [] depth e = true := by
  suffices ∀ seen n e, Hot c T seen n e → ∀ depth, n ≤ depth → ∀ s : List String, (∀ x ∈ s, x ∈ T → x ∈ seen) →
      (temporal.go c [] depth e s).1 = true from this _ _ _ h _ hn [] fun _ h => by cases h
  intro seen n e h
  induction h with
  | op ho =>
    intro depth _ s _
    unfold temporal.go
    change ["[]", "<>", "~>", "WF_", "SF_"].contains _ = true at ho
    simp only [ho, ite_true]; rfl
  | left ho _ ih =>
    intro depth hn s hs
    unfold temporal.go
    change ["[]", "<>", "~>", "WF_", "SF_"].contains _ = false at ho
    simp only [ho, Bool.false_eq_true, ite_false, List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
      List.anyM]
    have := ih depth hn s hs
    simp only [bind, StateT.bind, pure]
    revert this
    generalize temporal.go c [] depth _ s = r
    obtain ⟨v, s'⟩ := r
    rintro rfl
    rfl
  | right ho ha _ ih =>
    intro depth hn s hs
    unfold temporal.go
    change ["[]", "<>", "~>", "WF_", "SF_"].contains _ = false at ho
    simp only [ho, Bool.false_eq_true, ite_false, List.attach_cons, List.attach_nil, List.map_nil, List.map_cons,
      List.anyM]
    have h1 := Temporal.says_go w [] Temporal.values_nil depth _ ha s
    have h2 := ih depth hn _ fun x hx ht => hs x (h1.2 x hx ht) ht
    simp only [bind, StateT.bind, pure]
    revert h1 h2
    generalize temporal.go c [] depth _ s = r
    obtain ⟨v, s'⟩ := r
    rintro h1 h2
    obtain rfl : v = false := h1.1
    revert h2
    simp only [StateT.bind, bind]
    generalize temporal.go c [] depth _ s' = r'
    obtain ⟨v', s''⟩ := r'
    rintro rfl
    rfl
  | @name seen n x d hx hns hl _ ih =>
    intro depth hn s hs
    obtain ⟨k, rfl⟩ : ∃ k, depth = k + 1 := ⟨depth - 1, by omega⟩
    have h : s.contains x = false := by
      simpa using fun h => hns (hs x h hx)
    have := ih k (by omega) (x :: s) fun y hy ht => by
      cases hy with
      | head => exact .head _
      | tail _ hy => exact .tail _ (hs y hy ht)
    have e : temporal.expand c [] x [] k d s = temporal.go c [] k d (x :: s) := by
      rw [Temporal.expand_eq (hx := by rfl)]; simp only [h, Bool.false_eq_true, ite_false]
    unfold temporal.go
    show ((match c.lookup [] x with
      | some (.expr e ρ') | some (.op [] e ρ') => temporal.expand c [] x ρ' k e
      | _ => pure false : StateM (List String) Bool) s).1 = true
    rcases hl with hl | hl <;> simp only [hl, e, this]

end Manyanlib.Ref
