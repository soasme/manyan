import Lean
import Manyanlib.Ref.Spec.Laws
import Manyanlib.Ref.Spec.TlaArith
import Manyanlib.Ref.Spec.TlaSeq
import Manyanlib.Ref.Spec.Lazy
import Manyanlib.Ref.Spec.CardAxiom
import Manyanlib.Ref.Spec.Pointwise

/-! # `tla`: a goal of TLAPS's model as a goal of Lean's own

What `manyan-sem prove` writes a goal of is in a model of TLAPS's axioms:
`M.holds (M.mem x (M.enum [a, b]))`, `M.fapply (M.update f [k] e) x`.
`tla_simp` turns these into Lean's propositions (`x = a ∨ x = b`, an
`if`), which `grind` then closes or leaves. Each fact here is an `iff` or
an equation of the model that holds in every model of the axioms. -/

namespace Manyanlib.Ref.Spec.Model
variable {U : Type _} {M : Model U}

theorem str_eq_iff (h : M.Axioms) {a b : _root_.String} : M.str a = M.str b ↔ a = b :=
  ⟨str_inj h, congrArg _⟩

theorem tuple_eq_iff (h : M.Axioms) {l l' : List U} : M.tuple l = M.tuple l' ↔ l = l' :=
  ⟨tuple_inj h, congrArg _⟩

/-- `k \in a..b`, its bounds any values. -/
theorem holds_mem_intvl' (h : M.Axioms) {k a b : U} :
    M.holds (M.mem k (M.intvl a b)) ↔ M.holds (M.mem k M.Int) ∧ M.holds (M.leq a k) ∧ M.holds (M.leq k b) := by
  unfold intvl; rw [holds_mem_subsetOf h, holds_conj]

/-- `A \cap B = B \cap A`, as `inter` unfolds. -/
theorem inter_comm (h : M.Axioms) (A B : U) :
    M.subsetOf A (fun x => M.mem x B) = M.subsetOf B (fun x => M.mem x A) :=
  ext h fun x => by rw [holds_mem_subsetOf h, holds_mem_subsetOf h]; exact and_comm

open Classical in
/-- `[f EXCEPT ![k] = e][x]`, `x` in `f`'s domain. -/
theorem update_apply (h : M.Axioms) {f k x : U} {e : U → U} (hx : M.holds (M.mem x (M.DOMAIN f))) :
    M.fapply (M.update f [k] e) x = if x = k then e (M.fapply f k) else M.fapply f x := by
  split
  · next e' => subst e'; exact law_except_at h hx
  · next ne => exact law_except_other h hx ne

/-- `(IF c THEN f ELSE g)[x]`: each of `f`, `g` read at `x`, an `update` or `Fcn` of them too. -/
theorem fapply_ite {c : Prop} [Decidable c] (f g x : U) :
    M.fapply (if c then f else g) x = if c then M.fapply f x else M.fapply g x := by
  split <;> rfl

/-- `![k][q]...` is `![k] = [@ EXCEPT ![q]...]`, which `update_apply` reads. -/
theorem update_path (f k q : U) (p : List U) (e : U → U) :
    M.update f (k :: q :: p) e = M.update f [k] fun old => M.update old (q :: p) e := rfl

theorem DOMAIN_update (h : M.Axioms) (f k : U) (p : List U) (e : U → U) :
    M.DOMAIN (M.update f (k :: p) e) = M.DOMAIN f := law_except_domain h f k p e

/-- `[f EXCEPT ![k] = e] \in [S -> T]`. -/
theorem update_mem_FuncSet (h : M.Axioms) {f k S T : U} {e : U → U} :
    M.holds (M.mem (M.update f [k] e) (M.FuncSet S T)) ↔
      M.DOMAIN f = S ∧ ∀ x, M.holds (M.mem x S) → M.holds (M.mem (M.fapply (M.update f [k] e) x) T) := by
  rw [holds_mem_FuncSet h, DOMAIN_update h]
  exact ⟨fun ⟨_, d, v⟩ => ⟨d, v⟩, fun ⟨d, v⟩ => ⟨h.fcnIsAFcn _ _, d, v⟩⟩

/-- `\E x \in a..b : P(x)`, by its first value `a`. -/
theorem exists_intvl_lo {a b : U} {P : U → Prop} (hm : M.holds (M.mem a (M.intvl a b)))
    (hp : M.holds (M.mem a (M.intvl a b)) → P a) : ∃ x, M.holds (M.mem x (M.intvl a b)) ∧ P x :=
  ⟨a, hm, hp hm⟩

/-! ## Records -/

/-- `[k1 |-> e1, ...]`, as `den` has it: a function on the fields. -/
noncomputable def record (M : Model U) (fs : List (_root_.String × U)) : U :=
  M.Fcn (M.enum (fs.map fun f => M.str f.1)) fun y =>
    M.Case (M.tuple (fs.map fun f => M.eq y (M.str f.1))) (M.tuple (fs.map (·.2)))

/-- `[k1 : S1, ...]`. -/
noncomputable def recordSet (M : Model U) (fs : List (_root_.String × U)) : U :=
  M.EnumFuncSet (M.tuple (fs.map fun f => M.str f.1)) (M.tuple (fs.map (·.2)))

/-- No field twice, as a `Bool` `simp` computes. -/
def distinct : List _root_.String → Bool
  | [] => true
  | k :: ks => !ks.contains k && distinct ks

theorem nodup_of_distinct : ∀ {ks : List _root_.String}, distinct ks = true → ks.Nodup
  | [], _ => .nil
  | k :: ks, e => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at e
    refine List.nodup_cons.2 ⟨fun hk => ?_, nodup_of_distinct e.2⟩
    rw [List.contains_iff_mem.2 hk] at e; exact absurd e.1 (by decide)

private theorem denFields_map (ρ : Scope U) : ∀ fs : List (_root_.String × Expr),
    M.denFields ρ fs = fs.map (M.den ρ ·.2)
  | [] => by rw [Model.denFields]; rfl
  | _ :: fs => by rw [Model.denFields, denFields_map ρ fs]; rfl

theorem den_record (ρ : Scope U) (fs : List (_root_.String × Expr)) :
    M.den ρ (.record fs) = fun m => M.record (fs.map fun f => (f.1, M.den ρ f.2 m)) := by
  funext m; rw [Model.den, denFields_map]; simp only [record, List.map_map]; rfl

theorem den_recordSet (ρ : Scope U) (fs : List (_root_.String × Expr)) :
    M.den ρ (.recordSet fs) = fun m => M.recordSet (fs.map fun f => (f.1, M.den ρ f.2 m)) := by
  funext m; rw [Model.den, denFields_map]; simp only [recordSet, List.map_map]; rfl

theorem lookup_getElem : ∀ {fs : List (_root_.String × U)} {k : _root_.String}, (fs.map (·.1)).contains k = true →
    ∃ i, ∃ hi : i < fs.length, fs[i].1 = k ∧ fs.lookup k = some fs[i].2
  | [], _, e => by simp at e
  | (k', v) :: fs, k, e => by
    by_cases hk : k = k'
    · subst hk; exact ⟨0, by simp, rfl, by simp [List.lookup]⟩
    · have hb : (k == k') = false := beq_false_of_ne hk
      have e' : (fs.map (·.1)).contains k = true := by
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_true] at e
        rcases e with e | e
        · exact absurd (by simpa using e) hk
        · exact e
      obtain ⟨i, hi, h1, h2⟩ := lookup_getElem e'
      exact ⟨i + 1, by simp; omega, h1, by simpa [List.lookup, hb] using h2⟩

/-- A record at one of its fields. -/
theorem record_apply (h : M.Axioms) {fs : List (_root_.String × U)} {k : _root_.String}
    (hd : distinct (fs.map (·.1)) = true) (hk : (fs.map (·.1)).contains k = true) :
    M.fapply (M.record fs) (M.str k) = (fs.lookup k).getD M.default := by
  obtain ⟨i, hi, h1, h2⟩ := lookup_getElem hk
  rw [h2, Option.getD_some, record, Fcn_apply h ((holds_mem_enum h).2 (List.mem_map.2 ⟨_, List.getElem_mem hi, by rw [h1]⟩))]
  refine Case_eq h (by simp) ⟨i, by simpa using hi, by simp [holds_eq, h1]⟩ fun j hj e => ?_
  simp only [List.getElem_map, holds_eq] at e ⊢
  have hj' : j < fs.length := by simpa using hj
  have : j = i := ((nodup_of_distinct hd).getElem_inj (hi := by simpa using hj') (hj := by simpa using hi)).1
    (by simp only [List.getElem_map]; rw [h1]; exact (str_inj h e).symm)
  subst this; rfl

theorem isAFcn_record (h : M.Axioms) (fs : List (_root_.String × U)) : M.holds (M.isAFcn (M.record fs)) :=
  h.fcnIsAFcn _ _

theorem DOMAIN_record (h : M.Axioms) (fs : List (_root_.String × U)) :
    M.DOMAIN (M.record fs) = M.enum (fs.map fun f => M.str f.1) := DOMAIN_Fcn h _ _

theorem lookup_at {fs : List (_root_.String × U)} (hd : distinct (fs.map (·.1)) = true) {i : _root_.Nat}
    (hi : i < fs.length) : fs.lookup fs[i].1 = some fs[i].2 := by
  obtain ⟨j, hj, h1, h2⟩ := lookup_getElem (fs := fs) (k := fs[i].1)
    (List.contains_iff_mem.2 (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩))
  have : j = i := ((nodup_of_distinct hd).getElem_inj (hi := by simpa using hj) (hj := by simpa using hi)).1
    (by simpa using h1)
  subst this; exact h2

/-- Two functions of one domain: equal just when they agree on it. -/
theorem fcn_eq_iff (h : M.Axioms) {f g : U} (hf : M.holds (M.isAFcn f)) (hg : M.holds (M.isAFcn g))
    (hd : M.DOMAIN f = M.DOMAIN g) :
    f = g ↔ ∀ x, M.holds (M.mem x (M.DOMAIN f)) → M.fapply f x = M.fapply g x :=
  ⟨fun q _ _ => q ▸ rfl, fun q => h.fcnEqual f g hf hg (holds_eq.2 hd)
    (holds_bAll.2 fun x hx => holds_eq.2 (q x (hd ▸ hx)))⟩

/-- Two records of the same fields, in the same order: equal just when
their values are. -/
theorem record_eq_iff (h : M.Axioms) {fs gs : List (_root_.String × U)} (hd : distinct (fs.map (·.1)) = true)
    (hk : (fs.map (·.1) == gs.map (·.1)) = true) : M.record fs = M.record gs ↔ fs.map (·.2) = gs.map (·.2) := by
  have hk : fs.map (·.1) = gs.map (·.1) := beq_iff_eq.1 hk
  have hd' : distinct (gs.map (·.1)) = true := hk ▸ hd
  have hl : fs.length = gs.length := by simpa using congrArg List.length hk
  have key : ∀ i (h1 : i < fs.length) (h2 : i < gs.length), fs[i].1 = gs[i].1 := fun i h1 h2 => by
    have := congrArg (·[i]?) hk; simpa [h1, h2] using this
  constructor
  · intro e
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have h1' : i < fs.length := by simpa using h1
    have h2' : i < gs.length := by simpa using h2
    have a := record_apply h hd (k := fs[i].1) (List.contains_iff_mem.2 (List.mem_map.2 ⟨_, List.getElem_mem h1', rfl⟩))
    have b := record_apply h hd' (k := gs[i].1) (List.contains_iff_mem.2 (List.mem_map.2 ⟨_, List.getElem_mem h2', rfl⟩))
    rw [lookup_at hd h1', Option.getD_some] at a
    rw [lookup_at hd' h2', Option.getD_some, ← key i h1' h2', ← e, a] at b
    simpa using b
  · intro e
    have : fs = gs := by
      rw [← List.zip_unzip fs, ← List.zip_unzip gs]; simp only [List.unzip_fst, List.unzip_snd, hk, e]
    rw [this]

/-- Records of different fields differ: a field of `fs` is not `gs`'s. -/
theorem record_eq_false (h : M.Axioms) {fs gs : List (_root_.String × U)}
    (hk : ((fs.map (·.1)).any fun k => !(gs.map (·.1)).contains k) = true) : (M.record fs = M.record gs) ↔ False := by
  refine ⟨fun e => ?_, False.elim⟩
  obtain ⟨k, hk, hn⟩ := List.any_eq_true.1 hk
  have hm : M.holds (M.mem (M.str k) (M.DOMAIN (M.record fs))) := by
    rw [DOMAIN_record h, holds_mem_enum h]
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
    exact List.mem_map.2 ⟨f, hf, rfl⟩
  rw [e, DOMAIN_record h, holds_mem_enum h] at hm
  obtain ⟨g, hg, e'⟩ := List.mem_map.1 hm
  have : (gs.map (·.1)).contains k = true :=
    List.contains_iff_mem.2 (List.mem_map.2 ⟨g, hg, str_inj h e'⟩)
  rw [this] at hn; exact absurd hn (by decide)

theorem record_eq_false' (h : M.Axioms) {fs gs : List (_root_.String × U)}
    (hk : ((gs.map (·.1)).any fun k => !(fs.map (·.1)).contains k) = true) : (M.record fs = M.record gs) ↔ False :=
  ⟨fun e => (record_eq_false h hk).1 e.symm, False.elim⟩

/-- Records of more fields than another's differ. -/
theorem record_ne_length (h : M.Axioms) {fs gs : List (_root_.String × U)} (hd : distinct (fs.map (·.1)) = true)
    (hl : gs.length < fs.length) : M.record fs ≠ M.record gs := by
  intro e
  have sub : fs.map (·.1) ⊆ gs.map (·.1) := fun k hk => by
    have hm : M.holds (M.mem (M.str k) (M.DOMAIN (M.record fs))) := by
      rw [DOMAIN_record h, holds_mem_enum h]
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hk
      exact List.mem_map.2 ⟨f, hf, rfl⟩
    rw [e, DOMAIN_record h, holds_mem_enum h] at hm
    obtain ⟨g, hg, e'⟩ := List.mem_map.1 hm
    exact List.mem_map.2 ⟨g, hg, str_inj h e'⟩
  have := List.Nodup.length_le_of_subset (nodup_of_distinct hd) sub
  simp only [List.length_map] at this; omega

/-- `r \in [k1 : S1, ...]`. -/
theorem holds_mem_recordSet (h : M.Axioms) {r : U} {fs : List (_root_.String × U)} :
    M.holds (M.mem r (M.recordSet fs)) ↔ M.holds (M.isAFcn r) ∧ M.DOMAIN r = M.enum (fs.map fun f => M.str f.1) ∧
      ∀ f ∈ fs, M.holds (M.mem (M.fapply r (M.str f.1)) f.2) := by
  rw [recordSet, holds_mem_EnumFuncSet h (by simp)]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun a f hf => ?_, fun a i h1 h2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    have := a i (by simpa using hi) (by simpa using hi)
    simp only [List.getElem_map] at this; exact this
  · simpa using a _ (List.getElem_mem (by simpa using h1))

theorem holds_ofProp' {P : Prop} : M.holds (M.ofProp P) ↔ P := by
  unfold ofProp
  by_cases hP : P
  · simp only [hP, ↓reduceIte, iff_true]; rfl
  · simp only [hP, ↓reduceIte, iff_false]; exact not_holds_false

/-- `S \subseteq T`. -/
theorem holds_subset {S T : U} :
    M.holds (M.subset S T) ↔ ∀ x, M.holds (M.mem x S) → M.holds (M.mem x T) := law_subseteq

theorem isAFcn_update (h : M.Axioms) (f k : U) (p : List U) (e : U → U) :
    M.holds (M.isAFcn (M.update f (k :: p) e)) := h.fcnIsAFcn _ _

/-! ### `= TRUE`, `= FALSE` of a Boolean -/

theorem not_eq_TRUE {A : U} : M.not A = M.TRUE ↔ ¬ M.holds A := holds_not
theorem conj_eq_TRUE {A B : U} : M.conj A B = M.TRUE ↔ M.holds A ∧ M.holds B := holds_conj
theorem disj_eq_TRUE {A B : U} : M.disj A B = M.TRUE ↔ M.holds A ∨ M.holds B := holds_disj
theorem imp_eq_TRUE {A B : U} : M.imp A B = M.TRUE ↔ (M.holds A → M.holds B) := holds_imp
theorem eq_eq_TRUE {a b : U} : M.eq a b = M.TRUE ↔ a = b := holds_eq

/-- A value the connectives give is `FALSE` where it does not hold. -/
private theorem cond_eq_FALSE {A x y : U} (hx : x = M.TRUE ∨ x = M.FALSE) (hy : y = M.TRUE ∨ y = M.FALSE) :
    M.cond A x y = M.FALSE ↔ ¬ M.holds (M.cond A x y) := by
  have hb : ∀ z : U, (z = M.TRUE ∨ z = M.FALSE) → (z = M.FALSE ↔ ¬ M.holds z) := fun z hz => by
    rcases hz with rfl | rfl
    · exact ⟨fun e => absurd e true_ne_false, fun n => absurd rfl n⟩
    · exact ⟨fun _ => not_holds_false, fun _ => rfl⟩
  by_cases hA : M.holds A
  · rw [cond_pos hA]; exact hb x hx
  · rw [cond_neg hA]; exact hb y hy

theorem not_eq_FALSE {A : U} : M.not A = M.FALSE ↔ M.holds A := by
  rw [show M.not A = M.cond A M.FALSE M.TRUE from rfl, cond_eq_FALSE (.inr rfl) (.inl rfl),
    show M.cond A M.FALSE M.TRUE = M.not A from rfl, holds_not, Classical.not_not]

theorem conj_eq_FALSE {A B : U} : M.conj A B = M.FALSE ↔ ¬ (M.holds A ∧ M.holds B) := by
  rw [← holds_conj]; unfold conj
  by_cases hB : M.holds B
  · exact cond_eq_FALSE (.inl (cond_pos hB _ _)) (.inr rfl)
  · exact cond_eq_FALSE (.inr (cond_neg hB _ _)) (.inr rfl)

theorem disj_eq_FALSE {A B : U} : M.disj A B = M.FALSE ↔ ¬ (M.holds A ∨ M.holds B) := by
  rw [← holds_disj]; unfold disj
  by_cases hB : M.holds B
  · exact cond_eq_FALSE (.inl rfl) (.inl (cond_pos hB _ _))
  · exact cond_eq_FALSE (.inl rfl) (.inr (cond_neg hB _ _))

theorem imp_eq_FALSE {A B : U} : M.imp A B = M.FALSE ↔ ¬ (M.holds A → M.holds B) := by
  rw [← holds_imp]; unfold imp
  by_cases hB : M.holds B
  · exact cond_eq_FALSE (.inl (cond_pos hB _ _)) (.inl rfl)
  · exact cond_eq_FALSE (.inr (cond_neg hB _ _)) (.inl rfl)

theorem eq_eq_FALSE {a b : U} : M.eq a b = M.FALSE ↔ a ≠ b :=
  ⟨fun e h => by subst h; exact true_ne_false ((M.refl a).symm.trans e), eq_false⟩

/-- `x \in A \X B`. -/
theorem holds_mem_pair (h : M.Axioms) {x A B : U} :
    M.holds (M.mem x (M.Product (M.tuple [A, B]))) ↔
      ∃ a b, M.holds (M.mem a A) ∧ M.holds (M.mem b B) ∧ x = M.tuple [a, b] := by
  constructor
  · rw [holds_mem_Product h]
    intro ⟨hf, hd, he⟩
    refine ⟨_, _, he 0 (by simp), he 1 (by simp), ?_⟩
    rw [tuple_eq h]; unfold seqOf
    refine (holds_eq.1 hf).trans ((law_fcn_ext h).2 ⟨hd, fun k hk => ?_⟩)
    have hk' := hk
    rw [hd] at hk'
    obtain ⟨z, rfl, h1, h2⟩ := (holds_mem_intvl h (i := 1) (j := 2)).1 hk'
    obtain rfl | rfl : z = 1 ∨ z = 2 := by omega
    · exact (seqOf_apply h (l := [_, _]) (i := 0) (by simp)).symm.trans (Fcn_apply h (by have := hk; rw [hd] at this; exact this))
    · exact (seqOf_apply h (l := [_, _]) (i := 1) (by simp)).symm.trans (Fcn_apply h (by have := hk; rw [hd] at this; exact this))
  · intro ⟨a, b, ha, hb, e⟩
    rw [e, holds_mem_Product h, tuple_eq h]
    refine ⟨h.fcnIsAFcn _ _, by unfold seqOf; rw [DOMAIN_Fcn h]; rfl, fun i hi => ?_⟩
    have hi' : i < 2 := hi
    rw [seqOf_apply h (l := [a, b]) hi']
    match i, hi' with
    | 0, _ => exact ha
    | 1, _ => exact hb

/-- `<<a, ...>>[1]`. -/
theorem tuple_apply_one (h : M.Axioms) (a : U) (l : List U) : M.fapply (M.tuple (a :: l)) (M.ofInt 1) = a := by
  rw [tuple_eq h]; exact seqOf_apply h (i := 0) (by simp)

/-- `<<a, b, ...>>[2]`. -/
theorem tuple_apply_two (h : M.Axioms) (a b : U) (l : List U) :
    M.fapply (M.tuple (a :: b :: l)) (M.ofInt 2) = b := by
  rw [tuple_eq h]; exact seqOf_apply h (i := 1) (by simp)

end Manyanlib.Ref.Spec.Model

open Lean Meta Elab Tactic in
/-- `tla_witness`: of a goal `∃ t : String → U, G t`, `G` an action's
next state (`ENABLED`), `t` the state its equations `t "x" = e` give:
`fun y => if y = "x" then e else ...`. -/
elab "tla_witness" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  unless tgt.isAppOfArity ``Exists 2 do throwError "tla_witness: not ∃"
  let ty := tgt.getArg! 0
  let p := tgt.getArg! 1
  let eqs ← withLocalDeclD `t ty fun t => do
    let body ← instantiateMVars (← whnfR (mkApp p t))
    let mut out : Array (String × Expr) := #[]
    let mut todo : List Expr := [body]
    -- the subterms, those under binders left out
    while !todo.isEmpty do
      let e := todo.head!
      todo := todo.tail!
      if e.isAppOfArity ``Eq 3 then
        for (l, r) in [(e.getArg! 1, e.getArg! 2), (e.getArg! 2, e.getArg! 1)] do
          if l.isApp && l.appFn! == t then
            if let .lit (.strVal x) := l.appArg! then
              if !r.containsFVar t.fvarId! && !r.hasLooseBVars && !out.any (·.1 == x) then
                out := out.push (x, r)
      match e with
      | .app f a => todo := f :: a :: todo
      | .mdata _ b => todo := b :: todo
      | _ => pure ()
    pure out
  if eqs.isEmpty then throwError "tla_witness: no equation of the next state"
  let w ← withLocalDeclD `y (mkConst ``String) fun y => do
    let mut v := eqs[0]!.2
    for (x, e) in eqs.reverse do
      v ← mkAppM ``ite #[← mkEq y (mkStrLit x), e, v]
    mkLambdaFVars #[y] v
  let ws ← Term.exprToSyntax w
  evalTactic (← `(tactic| refine ⟨$ws, ?_⟩))
  evalTactic (← `(tactic| simp only [String.reduceEq, ite_true, ite_false]))

open Lean Meta Elab Tactic in
/-- The sets `{x \in S : P(x)}` the goal and the context name, each once. -/
def diagSets : TacticM (Array Expr) := withMainContext do
  let mut sets : Array Expr := #[]
  let mut types := #[← instantiateMVars (← (← getMainGoal).getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
  for t in types do
    let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
      let acc := if e.isAppOfArity ``Manyanlib.Ref.Spec.Model.subsetOf 4 && !e.hasLooseBVars && !acc.contains e
        then acc.push e else acc
      match e with
      | .app f a => go a (go f acc)
      | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
      | .mdata _ b => go b acc
      | _ => acc
    sets := go t sets
  return sets

open Lean Meta Elab Tactic in
/-- `tla_diag h`: of each set `{x \in S : P(x)}` a goal or hypothesis names,
whether each value the context has, the set itself one, is in it. No term
of the goal need say so, as none does in a diagonal argument. Each hypothesis
`∀ x : U, (∀ y, … x …) → …`, a bound `\A x \in SUBSET S`, is applied to it too:
a step's `DEFINE`d set is one. -/
elab "tla_diag " h:term : tactic => withMainContext do
  let h ← elabTerm h none
  for D in ← diagSets do
    let U ← inferType D
    let mut ys := #[D]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if ← isDefEq d.type U then ys := ys.push d.toExpr
    for y in ys do
      let fact ← mkAppOptM ``Manyanlib.Ref.Spec.Model.holds_mem_subsetOf
        #[none, D.getArg! 1, h, y, D.getArg! 2, D.getArg! 3]
      liftMetaTactic fun g => do
        let (_, g) ← (← g.assert `diag (← inferType fact) fact).intro1P
        pure [g]
    -- each hypothesis `∀ x : U, (∀ y, … x …) → …`, a bound `\A x \in SUBSET S`, at the
    -- set: `grind` has no pattern for it, as `x` stays under the inner binder
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        let ty ← instantiateMVars d.type
        if let .forallE _ dom (.forallE _ (.forallE _ _ inner _) _ _) _ := ty then
          if inner.hasLooseBVar 1 && (← isDefEq dom U) then
            let fact := mkApp d.toExpr D
            liftMetaTactic fun g => do
              let (_, g) ← (← g.assert `inst (← inferType fact) fact).intro1P
              pure [g]

open Lean Elab Command in
/-- `#require_macro k`: an error unless the syntax `k` has a macro. A step's
`first` catches the absence of a tactic whose `macro_rules` failed, and ends in
`sorry` with no step tried. -/
elab "#require_macro " k:ident : command => do
  let kind ← liftCoreM <| realizeGlobalConstNoOverload k
  if (macroAttribute.getEntries (← getEnv) kind).isEmpty then
    throwError "the syntax `{kind}` has no macro: no step would be tried"

open Lean Meta Elab Tactic in
/-- `rfl` that only the kernel checks: the elaborator's own check of a module
rewritten evaluates the rewriting past `maxRecDepth` for a long module. -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let some (_, a, _) := (← g.getType).eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkEqRefl a)
  return []

namespace TlaFrame
open Lean Meta Elab Tactic

/-- `e` is `t "x"`, a state variable. -/
def frameVar (e : Expr) : Bool := e.isApp && e.appFn!.isFVar && e.appArg!.isStringLit

/-- The state functions `t` of `t "x"` in `e`. -/
def frameFns (e : Expr) : Array FVarId := Id.run do
  let mut ts : Array FVarId := #[]
  let mut todo := [e]
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    if frameVar e && !ts.contains e.appFn!.fvarId! then ts := ts.push e.appFn!.fvarId!
    match e with
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  return ts

/-- The branches of a step: cases of each `∧`, `∨` and `∃` hypothesis that mentions one of `ts`. -/
partial def frameSplit (ts : Array FVarId) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if (ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 || ty.isAppOfArity ``Exists 2) &&
          ty.hasAnyFVar (ts.contains ·) then
        return (← (← g.cases d.fvarId).toList.mapM fun c => frameSplit ts c.mvarId).flatten
  return [g]

/-- A proof of `T` from `p : ty`, or from a conjunct of it. -/
partial def frameFind (T p ty : Expr) : MetaM (Option Expr) := do
  if ← withReducible <| isDefEq ty T then return some p
  if ty.isAppOfArity ``And 2 then
    let (a, b) := (ty.appFn!.appArg!, ty.appArg!)
    if let some r ← frameFind T (mkApp3 (mkConst ``And.left) a b p) a then return some r
    frameFind T (mkApp3 (mkConst ``And.right) a b p) b
  else return none

/-- One branch: `t "x"` rewritten to `s "x"` by each hypothesis `t "x" = s "x"`; whether a
hypothesis says the result, which closes it. -/
def frameLeaf (ts : Array FVarId) (g : MVarId) : MetaM Bool := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if let some (_, l, r) := d.type.eq? then
      if frameVar l && frameVar r && ts.contains l.appFn!.fvarId! && !ts.contains r.appFn!.fvarId! then
        if let some w ← observing? (g.rewrite (← g.getType) d.toExpr) then
          g ← g.replaceTargetEq w.eNew w.eqProof
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if let some pf ← frameFind (← g.getType) d.toExpr (← instantiateMVars d.type) then
        g.assign pf
        return true
  return false

/-- The `∧` and `∃` hypotheses that mention a state function, taken apart. -/
partial def nextSplit (g : MVarId) : MetaM MVarId := g.withContext do
  let mut ts : Array FVarId := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      for t in frameFns (← instantiateMVars d.type) do
        unless ts.contains t do ts := ts.push t
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if (ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2) && ty.hasAnyFVar (ts.contains ·) then
        if let [c] := (← g.cases d.fvarId).toList then return ← nextSplit c.mvarId
  return g

end TlaFrame

open Lean Meta Elab Tactic TlaFrame in
/-- `tla_frame`: of a goal about the next state `t`, the hypotheses split into
the branches of the step (`frameSplit`), and in each, the goal's `t "x"` rewritten
to `s "x"` by the hypotheses `t "x" = s "x"` (`UNCHANGED`); the goal is then a
conjunct of a hypothesis, the invariant before the step. It fails, leaving the
goal as it was, where a branch changes a variable of the goal. The idea is Veil's
`veil_frame` (Apache-2.0, verse-lab/veil, `Backend/Tactic/Frame.lean`): an
unchanged variable keeps its invariant, with no solver. -/
elab "tla_frame" : tactic => do
  let g ← getMainGoal
  let ts := frameFns (← instantiateMVars (← g.getType))
  if ts.isEmpty then throwError "tla_frame: the goal mentions no state variable"
  let leaves ← frameSplit ts g
  unless ← leaves.allM fun l => frameLeaf ts l do
    throwError "tla_frame: a branch of the step changes a variable of the goal"
  replaceMainGoal []

namespace Manyanlib.Ref.Spec
open Manyanlib.Ref.Spec.Model

/-- A conditional holds where its branch does. -/
theorem holds_cond {U : Type _} {M : Model U} {p a b : U} :
    M.holds (M.cond p a b) ↔ (M.holds p → M.holds a) ∧ (¬ M.holds p → M.holds b) := by
  by_cases hp : M.holds p
  · rw [cond_pos hp]; simp [hp]
  · rw [cond_neg hp]; simp [hp]

open Classical in
/-- `IF a = b` as Lean's: `simp` leaves a `holds` alone inside an `if`'s condition. -/
theorem cond_eq {U : Type _} (M : Model U) (a b x y : U) :
    M.cond (M.eq a b) x y = if a = b then x else y := by
  split
  · exact (M.condI _ x y).1 ((Model.holds_eq ..).2 (by assumption))
  · exact (M.condI _ x y).2 fun h => by exact absurd ((Model.holds_eq ..).1 h) (by assumption)

open Lean Elab Tactic in
/-- `tla_capped t`: `t` within twice Lean's default heartbeats (`GCD3_1_qed` needs more than
the default), and within `tla.wallSecs` seconds if that is set; running out of either a failure
`first` passes over, as running out of the theorem's is not. -/
elab "tla_capped " t:tactic : tactic =>
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 400000 * 1000 }) <| withWallCap (evalTactic t))
    fun _ => throwError "tla_capped: out of heartbeats, or failed"

/-- An operator's argument that is the same at every moment. -/
def Arg.const {U : Type _} (e : U) : Arg U := .exp fun _ => e

theorem arg_const {U : Type _} (e : U) : (Arg.exp fun _ => e : Arg U) = Arg.const e := rfl

open Lean Meta Elab Tactic in
/-- `tla_opaque`: of each operator `X` a step has no `DEF` of, the goal and hypotheses
say `X(a)` as `f [a]`, `f` the operator as an unknown, and each argument the same at
every moment as `Arg.const a`. `grind` takes `X(a)` for a term to instantiate a `∀` with;
the `match` on `X`'s meaning, with `a` inside lambdas, gives it nothing to match. Where `X` reads its
arguments only where it is applied (`Spec/Pointwise.lean`), `f [e1, e2]` at a moment is `f` of the constant
arguments `e1 m` and `e2 m` (`norm_X`), or `g` of the values (`val_X`, `X` reading no variable): so
`X(x, y)` of `x = M` and `y = N`, and the facts cited of `X(M, N)`, are of one term. -/
elab "tla_opaque" : tactic => withMainContext do
  let mut seen : Array Lean.Expr := #[]
  let mut todo : List Lean.Expr := [← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do todo := (← instantiateMVars d.type) :: todo
  while !todo.isEmpty do
    let e : Lean.Expr := todo.head!
    todo := todo.tail!
    if e.isAppOfArity ``List.lookup 5 && e.getArg! 3 matches Lean.Expr.lit (.strVal _) && !e.hasLooseBVars && !seen.contains e then
      seen := seen.push e
    match e with
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  for lk in seen do
    let Lean.Expr.lit (.strVal x) := lk.getArg! 3 | continue
    let some c ← observing? (realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"lookup_{x}"))) | continue
    let cst ← mkConstWithFreshMVarLevels c
    let (args, _, ty) ← forallMetaTelescope (← inferType cst)
    let some (_, lhs, rhs) := ty.eq? | continue
    unless ← isDefEq lhs lk do continue
    let pf ← instantiateMVars (mkAppN cst args)
    let mean := (← instantiateMVars rhs).appArg!
    -- an operator that reads its arguments where it is applied is kept as such: of expressions it is
    -- that of their values at the moment, or a function of their values (`agree_`, `norm_`, `val_`)
    let fact (pre : String) : TacticM (Option Name) := observing? (realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"{pre}_{x}")))
    let lkS ← Term.exprToSyntax lk
    let obt ← `(tactic| obtain ⟨f, hf⟩ : ∃ f, $lkS = some ($(← Term.exprToSyntax mean.appFn!) f) :=
      ⟨$(← Term.exprToSyntax mean.appArg!), $(← Term.exprToSyntax pf)⟩)
    let app (c : Name) : TacticM Term := do
      Term.exprToSyntax (← instantiateMVars (mkAppN (← mkConstWithFreshMVarLevels c) args))
    if let some v ← fact "val" then
      let v ← app v
      evalTactic (← `(tactic| (
        $obt
        obtain ⟨g, hg, hg'⟩ := $v f hf
        simp (config := { failIfUnchanged := false, decide := true }) only [hf, hg, hg', arg_const, free_var] at *
        clear hg hg')))
    else if let some n ← fact "norm" then
      let n ← app n
      evalTactic (← `(tactic| (
        $obt
        have hn := $n f hf
        simp (config := { failIfUnchanged := false, decide := true }) only [hf, hn, arg_const, free_var] at *
        clear hn)))
    else
      evalTactic (← `(tactic| (
        $obt
        simp (config := { failIfUnchanged := false }) only [hf, arg_const] at *)))

open Lean Meta Elab Tactic in
/-- `tla_rigid`: of each definition `X` a step has no `DEF` of, whose body reads no state variable
(`ProcSet == 0..N-1`), `X` as one value at every moment, so that it is the same term at a step's
two states. `X` is not unfolded: its value is unknown, as `DEF` has it. -/
elab "tla_rigid" : tactic => withMainContext do
  let mut seen : Array Lean.Expr := #[]
  let mut todo : List Lean.Expr := [← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do todo := (← instantiateMVars d.type) :: todo
  while !todo.isEmpty do
    let e : Lean.Expr := todo.head!
    todo := todo.tail!
    if e.isAppOfArity ``List.lookup 5 && e.getArg! 3 matches Lean.Expr.lit (.strVal _) && !e.hasLooseBVars && !seen.contains e then
      seen := seen.push e
    match e with
    | .app f a => todo := f :: a :: todo
    | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
    | .mdata _ b => todo := b :: todo
    | _ => pure ()
  for lk in seen do
    let Lean.Expr.lit (.strVal x) := lk.getArg! 3 | continue
    let some c ← observing? (realizeGlobalConstNoOverload (mkIdent (.mkSimple s!"lookup_{x}"))) | continue
    let cst ← mkConstWithFreshMVarLevels c
    let (args, _, ty) ← forallMetaTelescope (← inferType cst)
    let some (_, lhs, rhs) := ty.eq? | continue
    unless ← isDefEq lhs lk do continue
    let pf ← instantiateMVars (mkAppN cst args)
    let mean := (← instantiateMVars rhs).appArg!
    let Md := mkIdent `M.default
    -- `rfl` proves it only of a definition that reads no variable
    try
      evalTactic (← `(tactic| (
        obtain ⟨e, hf⟩ : ∃ e, $(← Term.exprToSyntax lk) = some ($(← Term.exprToSyntax mean.appFn!) fun _ => e) :=
          ⟨$(← Term.exprToSyntax mean.appArg!) { cur := fun _ => $Md, nxt := fun _ => $Md },
            by rw [$(← Term.exprToSyntax pf):term]; exact congrArg (fun f => some ($(← Term.exprToSyntax mean.appFn!) f)) (funext fun _ => rfl)⟩
        simp (config := { failIfUnchanged := false }) only [hf] at *)))
    catch _ => pure ()

/-- `tla_grind h`: `grind` with the facts of the model's functions, sets, records and sequences. -/
syntax "tla_grind " term : tactic

/-- `tla_lo h`: of a goal `\E x \in a..b : P(x)`, or a disjunction of one, the value `a`: the
interval has it where `a <= b`, and `P(a)` is then a goal of `tla_finish`, `a..b` a set the
context says. -/
syntax "tla_lo " term : tactic

-- Bounded: a `grind` that has not closed the goal by 100000 thousand heartbeats (the most one
-- that did cost, in the proofs this was measured on, was 81000) is not going to, and a step
-- of `tla_branch; all_goals tla_grind` runs one for each branch. Heartbeats differ between toolchains: measure again
-- (`bench/probe/tb-grind/README.md`) when the toolchain changes.
macro_rules
  | `(tactic| tla_grind $h) => `(tactic| tla_bounded 100000 (
    grind (splits := 64) [holds_mem_intvl' $h, str_inj $h, ofInt_inj $h, tuple_apply_one $h, tuple_apply_two $h, isAFcn_record $h, DOMAIN_record $h, holds_mem_enum $h,
      holds_mem_union $h, holds_subset, holds_mem_recordSet $h, distinct, record_apply $h, record_eq_iff $h,
      record_ne_length $h, update_apply $h, Fcn_apply $h, ($h).fcnIsAFcn, DOMAIN_Fcn $h,
      isAFcn_update $h, DOMAIN_update $h, holds_leq_ofInt $h, ofInt_mem_Int $h, ofInt_mem_Nat $h, addint_ofInt $h, subint_ofInt $h,
      holds_mem_subsetOf $h, holds_mem_setOfAll $h, holds_mem_SUBSET $h, holds_mem_UNION $h, subint_mem_Int $h, mod_mem_intvl $h,
      empty_mem_Seq $h, Len_mem_Nat $h, Seq_apply_mem $h, Len_eq_zero $h, Head_mem $h, Tail_mem $h, Len_Tail $h,
      concat_mem $h, Len_concat $h, Append_mem $h, Len_Append $h]))

open Lean Meta Elab Tactic TlaFrame in
/-- `tla_branch`: of a goal about the next state, one goal for each branch of the
step (`frameSplit`: the cases of each `\/` hypothesis that mentions a state function
of the goal). `grind` does not take the cases of `[A]_v`'s disjuncts first, and
loses itself in the cases of the invariant's `\/`, so the update of a branch,
`t "x" = [s "x" EXCEPT ![k] = e]`, is never read. -/
elab "tla_branch" : tactic => do
  let g ← getMainGoal
  let ts := frameFns (← instantiateMVars (← g.getType))
  if ts.isEmpty then throwError "tla_branch: the goal mentions no state variable"
  -- no EXCEPT, no update to read: the cases would only cost
  unless (← g.withContext getLCtx).any fun d =>
      !d.isImplementationDetail && (d.type.find? (·.isConstOf ``Model.update)).isSome do
    throwError "tla_branch: no hypothesis updates a function"
  let leaves ← frameSplit ts g
  if leaves.length < 2 then throwError "tla_branch: the step has one branch"
  replaceMainGoal leaves

open Lean Meta Elab Tactic _root_.TlaFrame in
/-- `tla_goal_fcn`: fails unless the goal has `fapply` of an `update`, a `Fcn`, an `if` or a state
variable `t "x"`: a goal `tla_read` can open. -/
elab "tla_goal_fcn" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  unless (g.find? fun e => e.isAppOfArity ``Model.fapply 4 &&
      ((e.getArg! 2).getAppFn.isConstOf ``Model.update || (e.getArg! 2).getAppFn.isConstOf ``Model.Fcn ||
        (e.getArg! 2).getAppFn.isConstOf ``ite || frameVar (e.getArg! 2))).isSome do
    throwError "tla_goal_fcn: nothing to read"

open Lean Meta Elab Tactic in
/-- `tla_members`: each hypothesis `∀ x, x \in S -> P x` at each `y` of the context with `y \in S`
(and of the facts so made, the `∧` taken apart, up to six times over): the instances of a
bound `\A x \in S`, which `tla_arith` has no pattern for. -/
elab "tla_members" : tactic => do
  let memOf (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr) :=
    if e.isAppOf ``Model.holds then
      let m := e.appArg!
      if m.isAppOf ``Model.mem then some (m.appFn!.appArg!, m.appArg!) else none
    else none
  for _ in [0:6] do
    let mut changed := false
    -- the `∧`, apart
    for d in ← withMainContext getLCtx do
      unless d.isImplementationDetail do
        if (← instantiateMVars d.type).isAppOfArity ``And 2 then
          let cs ← (← getMainGoal).cases d.fvarId
          replaceMainGoal (cs.toList.map (·.mvarId))
    let (facts, foralls, seen) ← withMainContext do
      let mut facts : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
      let mut foralls : Array Lean.Expr := #[]
      let mut seen : Array Lean.Expr := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          let ty ← instantiateMVars d.type
          seen := seen.push ty
          if let some (y, S) := memOf ty then
            if y.isFVar then facts := facts.push (d.toExpr, y, S)
          if let .forallE _ _ (.forallE _ m _ _) _ := ty then
            if let some (x, S) := memOf m then
              if x.isBVar && x.bvarIdx! == 0 && !S.hasLooseBVars then foralls := foralls.push d.toExpr
      pure (facts, foralls, seen)
    let mut seen := seen
    for d in foralls do
      let S ← withMainContext do
        let .forallE _ _ (.forallE _ m _ _) _ := ← instantiateMVars (← inferType d) | unreachable!
        pure (memOf m).get!.2
      for (hy, y, S') in facts do
        if S == S' then
          -- the facts of its `∧`, each once
          let mut todo := [mkApp2 d y hy]
          while !todo.isEmpty do
            let fact := todo.head!
            todo := todo.tail!
            let ty ← withMainContext do whnfR (← instantiateMVars (← inferType fact))
            if ty.isAppOfArity ``And 2 then
              todo := mkApp3 (mkConst ``And.left) ty.appFn!.appArg! ty.appArg! fact ::
                mkApp3 (mkConst ``And.right) ty.appFn!.appArg! ty.appArg! fact :: todo
            else unless seen.contains ty do
              seen := seen.push ty
              changed := true
              liftMetaTactic fun g => do
                let (_, g) ← (← g.assert `inst ty fact).intro1P
                pure [g]
    unless changed do break

/-- `tla_read h`, `h : M.Axioms`: `fapply (update f [k] e) x` and `fapply (Fcn S e) x` read, by
`update_apply` where `x \in DOMAIN f` and `Fcn_apply` where `x \in S`, each from the context:
the hypothesis, or what `grind` makes of it (`DOMAIN f = S` of `f \in [S -> T]`). It fails if
nothing is read. -/
syntax "tla_read " term : tactic

/-- `tla_ext h`, `h : M.Axioms`: of a goal and a hypothesis `a # b` of functions, the goal
negated and `a = b` shown, by `fcn_eq_iff`: both functions, of one domain, equal at each point
of it. Each of those is a goal of `tla_close`. -/
syntax "tla_ext " term : tactic

/-- `tla_close_plain h`, `h : M.Axioms`: a goal of the model's connectives,
sets and functions as Lean's, closed by `grind` with the facts above. -/
syntax "tla_close_plain " term : tactic

/-- `tla_close h`: `tla_close_plain h` of each operator no `DEF` opens as an unknown
(`tla_opaque`), else of the operators as they are: a step that reads an operator's
meaning has `grind` match on it, not on an unknown. -/
syntax "tla_close " term : tactic

open Lean Meta Elab Tactic in
/-- `tla_stutter`: a goal `A \/ t "x" = s "x"`, the `[A]_v` of a step (the equation read, too). -/
elab "tla_stutter" : tactic => withMainContext do
  let t ← whnfR (← getMainTarget)
  unless t.isAppOfArity ``Or 2 && t.appArg!.eq?.isSome do
    throwError "tla_stutter: not `A \\/ a = b`"
open Lean Meta Elab Tactic in
/-- The facts of cited theorems (`late_i`) in the context. -/
def lateFacts : TacticM (Array FVarId) := withMainContext do
  let ds := (← getLCtx).foldl (init := #[]) fun acc d =>
    if !d.isImplementationDetail && (d.userName.toString.startsWith "late_") then acc.push d.fvarId else acc
  if ds.isEmpty then throwError "no cited theorem's fact"
  pure ds

open Lean Meta Elab Tactic in
/-- `tla_drop_late`: the facts of cited theorems cleared: a goal that does not need them
is closed more surely without, as they give `grind` terms to instantiate them with. -/
elab "tla_drop_late" : tactic => do
  let ds ← lateFacts
  liftMetaTactic fun g => do pure [← g.tryClearMany ds]

open Lean Meta Elab Tactic in
/-- `tla_have_late`: fails where no fact of a cited theorem is in the context. -/
elab "tla_have_late" : tactic => do let _ ← lateFacts

namespace Manyanlib.Ref.Spec.Model
/-- A value quantified over with the integer it is: the integer alone. -/
theorem forall_ofInt_swap {U : Type _} {M : Model U} (Q : U → _root_.Int → Prop) :
    (∀ (x : U) (z : _root_.Int), x = M.ofInt z → Q x z) ↔ ∀ z : _root_.Int, Q (M.ofInt z) z :=
  ⟨fun H z => H _ z rfl, fun H _ z e => e ▸ H z⟩

end Manyanlib.Ref.Spec.Model

/-- `tla_arith h` with the facts of `tla_grind` for the rest: a goal of integers where an operator's value
(`GCD(x, y) = GCD(M, N)`) and a conditional of the step are as well to be used. -/
syntax "tla_arith_grind " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla_arith_grind $h) => `(tactic| tla_bounded 400000 (
    simp (config := { failIfUnchanged := false }) only [holds_mem_intvl $h, mem_Int_iff $h, mem_Nat_iff $h,
      Model.less, holds_imp, holds_conj, holds_disj, holds_iff, holds_eq, holds_not, holds_bAll, holds_bEx,
      holds_All, holds_Ex, forall_exists_index, and_imp, forall_ofInt_swap, ofInt_eq_iff $h, holds_leq_ofInt $h,
      addint_ofInt $h, subint_ofInt $h, multint_ofInt $h] at *
    all_goals intros
    all_goals try and_intros
    all_goals tla_grind $h))
open Lean in
/-- The functions `f` of `f[k]` in `e` that are no local and name no bound variable. -/
partial def appliedFns (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let acc := if e.isAppOfArity ``Manyanlib.Ref.Spec.Model.fapply 4 && !(e.getArg! 2).hasLooseBVars &&
      !(e.getArg! 2).isFVar && !acc.contains (e.getArg! 2) then acc.push (e.getArg! 2) else acc
  match e with
  | .app f a => appliedFns a (appliedFns f acc)
  | .lam _ t b _ | .forallE _ t b _ => appliedFns b (appliedFns t acc)
  | .mdata _ b => appliedFns b acc
  | _ => acc

open Lean Meta Elab Tactic in
/-- `tla_inst`: of a goal that is a negation, its hypothesis, and each hypothesis
`∀ x : A, P x` at each local of type `A`, `P → Q` at a local that says `P`, and at each
function `f` a hypothesis applies, `f[k]`, where `f` is a term of no bound variable.
Three rounds, each at what the one before left: the instances, and the witnesses
of their `∃`; the functions are those of the first two rounds. `grind` takes no instance of a hypothesis
whose bound variable is all of its pattern, as with `∀ S, (∀ x, x \in S) => FALSE` and
the `x` of a goal, or `Cantor`'s `f`, with `[x \in S |-> x]` of another hypothesis. -/
elab "tla_inst" : tactic => do
  if (← whnf (← instantiateMVars (← (← getMainGoal).getType))).isForall then
    liftMetaTactic fun g => do pure [(← g.intro1).2]
  let mut fns : Array Lean.Expr := #[]
  let mut added := false
  for round in [0:3] do
    let (new, fs) ← withMainContext do
      let lctx ← getLCtx
      let mut types : Array Lean.Expr := #[]
      for d in lctx do
        unless d.isImplementationDetail do types := types.push (← instantiateMVars d.type)
      let fs := if round < 2 then types.foldl (init := fns) fun acc ty => appliedFns ty acc else fns
      let locals := lctx.foldl (init := (#[] : Array Lean.Expr)) fun acc y =>
        if y.isImplementationDetail then acc else acc.push y.toExpr
      let mut facts : Array Lean.Expr := #[]
      for d in lctx do
        unless d.isImplementationDetail do
          if let .forallE _ a _ _ ← instantiateMVars d.type then
            -- `P → Q` at a local that says `P`, `∀ x, ...` at each `x`
            for y in (if ← isProp a then locals else locals ++ fs) do
              if y != d.toExpr && (← isDefEq (← inferType y) a) then facts := facts.push (mkApp d.toExpr y)
      let mut new := false
      for f in facts.extract 0 64 do
        let ty ← instantiateMVars (← inferType f)
        unless types.contains ty do
          new := true
          liftMetaTactic fun g => do
            let (_, g) ← (← g.assert `inst ty f).intro1P
            pure [g]
      pure (new, fs)
    added := added || new
    fns := fs
    -- the witnesses of the instances, each a local the next round takes
    for _ in [0:8] do
      let some d ← withMainContext do
        (← getLCtx).findDeclM? fun d => do
          if !d.isImplementationDetail && (← instantiateMVars d.type).isAppOfArity ``Exists 2 then pure (some d) else pure none
        | break
      liftMetaTactic fun g => do pure ((← g.cases d.fvarId).toList.map (·.mvarId))
  unless added do throwError "tla_inst: nothing to instantiate"


/-- The goals of `tla_close` that frame does not close: `grind` with the facts above, else
with the diagonal sets of the context, else the integers, else each branch of the step. -/
syntax "tla_finish " term : tactic
macro_rules
  | `(tactic| tla_finish $h) => `(tactic| (
    first
      | tla_grind $h
      | (tla_diag $h
         simp (config := { failIfUnchanged := false }) only [holds_not, holds_conj, holds_disj, holds_eq, Model.notin] at *
         tla_grind $h)
      | (tla_inst
         simp (config := { failIfUnchanged := false }) only [not_holds_false] at *
         tla_grind $h)
      | tla_arith $h
      | (tla_goal_fcn
         tla_members
         tla_arith $h)
      | (tla_have_late; tla_arith_grind $h)
      | tla_lo $h
      | (tla_branch
         all_goals first
           | tla_grind $h
           | (tla_goal_fcn
              tla_read $h
              tla_close $h))))

macro_rules
  | `(tactic| tla_lo $h) => `(tactic| (
    first
      | (refine exists_intvl_lo ?_ ?_
         · simp (config := { failIfUnchanged := false }) only [holds_mem_intvl' $h, mem_Nat_iff $h, Model.less, holds_conj,
             holds_leq_ofInt $h, ofInt_mem_Int $h, holds_not, holds_imp, holds_disj] at *
           all_goals try and_intros
           all_goals tla_cases
           all_goals try tla_ints $h
           all_goals omega
         · intro _
           tla_finish $h)
      | (refine Or.inl ?_; tla_lo $h)
      | (refine Or.inr ?_; tla_lo $h)))

open Lean Meta Elab Tactic _root_.TlaFrame in
/-- `tla_split`: the `∧` and `∃` of the hypotheses that mention a state function, taken apart. -/
elab "tla_split" : tactic => do replaceMainGoal [← nextSplit (← getMainGoal)]

open Lean Meta Elab Tactic _root_.TlaFrame in
/-- `tla_next`: the equations `t "x" = e` of a next state (`e` with an `update`), rewritten in
all the other hypotheses and the goal: what `update` and `Fcn` there are, `tla_read` reads. It
fails where it rewrites nothing. -/
elab "tla_next" : tactic => do
  evalTactic (← `(tactic| tla_split))
  let mut changed := false
  for d in ← withMainContext getLCtx do
    unless d.isImplementationDetail do
      if let some (_, l, r) := (← instantiateMVars d.type).eq? then
        if frameVar l && !r.containsFVar l.appFn!.fvarId! && (r.find? (·.isConstOf ``Model.update)).isSome then
          let s ← saveState
          try
            withMainContext do evalTactic (← `(tactic| simp only [$(← Term.exprToSyntax d.toExpr):term] at *))
            changed := true
          catch _ => s.restore
  unless changed do throwError "tla_next: no equation of a next state to rewrite"

open Lean Meta Elab Tactic in
/-- `tla_redex`: fails unless the goal or a hypothesis has `fapply` of an `update`, a `Fcn` or an
`if`: something to read. -/
elab "tla_redex" : tactic => withMainContext do
  let redex (e : Lean.Expr) : Bool :=
    (e.find? fun e => e.isAppOfArity ``Model.fapply 4 && (e.getArg! 2).getAppFn.isConst &&
      [``Model.update, ``Model.Fcn, ``ite].contains (e.getArg! 2).getAppFn.constName!).isSome
  let mut found := redex (← instantiateMVars (← getMainTarget))
  for d in ← getLCtx do
    unless d.isImplementationDetail do found := found || redex (← instantiateMVars d.type)
  unless found do throwError "tla_redex: nothing to read"

macro_rules
  | `(tactic| tla_read $h) => `(tactic|
    first
      | (tla_next
         try (tla_redex
              simp (config := { contextual := true })
                (disch := first | assumption | tla_bounded 100000 grind)
                only [update_apply $h, Fcn_apply $h, fapply_ite, eq_self, ↓reduceIte] at *))
      | (tla_redex
         simp (config := { contextual := true })
           (disch := first | assumption | tla_bounded 100000 grind)
           only [update_apply $h, Fcn_apply $h, fapply_ite, eq_self, ↓reduceIte] at *))

open Lean Meta Elab Tactic in
elab_rules : tactic
  | `(tactic| tla_ext $h) => do
    -- a goal `a = b`, one a function built by `Fcn` or `update`: equal where they agree
    if let some (_, a, b) := (← whnfR (← getMainTarget)).eq? then
      if [a, b].any fun e => e.isAppOf ``Model.Fcn || e.isAppOf ``Model.update then
        evalTactic (← `(tactic| (
          refine (fcn_eq_iff $h ?_ ?_ ?_).2 ?_
          all_goals tla_close $h)))
        return
      -- or one of them an `if` of such functions
      if [a, b].any fun e => e.isAppOf ``ite &&
          (e.find? fun e => e.isAppOf ``Model.Fcn || e.isAppOf ``Model.update).isSome then
        evalTactic (← `(tactic| (
          split
          all_goals tla_close $h)))
        return
    evalTactic (← `(tactic| tla_split))
    evalTactic (← `(tactic| try tla_next))
    evalTactic (← `(tactic| try refine Classical.byContradiction fun _ => ?_))
    let ds ← withMainContext do
      let mut ds : Array Lean.Expr := #[]
      for d in ← getLCtx do
        if !d.isImplementationDetail && d.type.isAppOfArity ``Not 1 && d.type.appArg!.isAppOfArity ``Eq 3 &&
            (d.type.find? fun e => e.isAppOf ``Model.Fcn || e.isAppOf ``Model.update).isSome then
          ds := ds.push d.toExpr
      pure ds
    let mut why := m!"no hypothesis `a # b` of functions"
    for d in ds do
      let s ← saveState
      try
        withMainContext do
          evalTactic (← `(tactic| (
            refine ($(← Term.exprToSyntax d)) ?_
            clear $(← Term.exprToSyntax d)
            refine (fcn_eq_iff $h ?_ ?_ ?_).2 ?_
            all_goals tla_close $h)))
        return
      catch e => why := why ++ m!"\n{d}: " ++ e.toMessageData; s.restore
    throwError "tla_ext: {why}"
open Lean Meta Elab Tactic in
/-- `tla_set_witness h`: of a goal `∃ A, G A`, a set `{x \in S : P(x)}` the goal or
context names (`diagSets`) for `A`, where `tla_finish` then closes `G`. A diagonal
argument's `WITNESS` is such a set. -/
elab "tla_set_witness " h:term : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless tgt.isAppOfArity ``Exists 2 do throwError "tla_set_witness: not ∃"
  let U := tgt.getArg! 0
  for D in ← diagSets do
    if ← isDefEq (← inferType D) U then
      let s ← saveState
      try
        evalTactic (← `(tactic| refine ⟨$(← Term.exprToSyntax D), ?_⟩))
        evalTactic (← `(tactic| tla_finish $h))
        return
      catch _ => s.restore
  throwError "tla_set_witness: no set closes it"

/-- `tla_choose h`, `h : M.Axioms`: a goal `CHOOSE x \in S : P(x) = a`, closed by showing `a`
is the one value of `S` that `P` holds of, or `= CHOOSE x \in S' : P(x)`, `SetMax` of a set
with the members of `S`. -/
syntax "tla_choose " term : tactic

macro_rules
  | `(tactic| tla_choose $h) => `(tactic| (
    have hanti := Model.leq_antisymm $h
    have hnotnat := Model.leq_of_not_Nat $h
    have hnatint := Model.mem_Int_of_Nat $h
    first
      | (refine Model.bChoose_max_congr $h ?_; tla_close $h)
      | (refine Model.bChoose_eq $h ?_ ?_ ?_ <;> tla_close $h)))
open Lean Elab Tactic in
-- Where the caller's heartbeats are more than `tla_capped`'s, the unknowns have 50000 thousand
-- of them, for a `grind` on unknowns to instantiate a `∀` with has a search that may not end,
-- and the operators as they are 500000 thousand: more than `tla_capped`'s, so that a `tla_close`
-- they reach bounds the unknowns again, and so that running out of the caller's leaves no step
-- after them. A step the unknowns ran out of heartbeats on, whether the operators as they are
-- then ran out or failed, has the unknowns again with the caller's: `ReturnMutex_13` of Allocator
-- closes in 770000 thousand of them, `Refinement_12_2_qed` of Peterson and
-- `ShowsSafety_T_17_25_31_qed` of Voting_proof close past the first bound too.
elab_rules : tactic
  | `(tactic| tla_close $h) => do
    let unk ← `(tactic| (tla_opaque; tla_close_plain $h))
    let plain ← `(tactic| tla_close_plain $h)
    let bounded (n : Nat) (t : Syntax) : TacticM Unit :=
      withoutRecover <| withCurrHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) <| evalTactic t
    if (← readThe Core.Context).maxHeartbeats ≤ 400000 * 1000 then
      let s ← saveState
      try evalTactic unk catch _ => s.restore; evalTactic plain
    else
      let s ← saveState
      -- `none`: closed; `some b`: not, `b` for running out of heartbeats
      let out ← tryCatchRuntimeEx (do bounded 50000 unk; pure none)
        fun ex => do s.restore; pure (some ex.isRuntime)
      let some ranOut := out | return
      let s ← saveState
      let out' ← tryCatchRuntimeEx (do bounded 500000 plain; pure none)
        fun ex => do s.restore; pure (some ex.isRuntime)
      let some _ := out' | return
      if ranOut then
        tryCatchRuntimeEx (withoutRecover <| evalTactic unk)
          fun _ => do s.restore; throwError "tla_close: out of heartbeats, or failed"
      else throwError "tla_close: failed"

macro_rules
  | `(tactic| tla_close_plain $h) => `(tactic| (
    simp (config := { failIfUnchanged := false }) only [not_eq_TRUE, conj_eq_TRUE, disj_eq_TRUE, imp_eq_TRUE, eq_eq_TRUE, not_eq_FALSE, conj_eq_FALSE,
    disj_eq_FALSE, imp_eq_FALSE, eq_eq_FALSE, holds_cond, holds_imp, holds_conj, holds_disj, holds_iff, holds_eq, holds_bAll, holds_bEx, holds_All, holds_Ex, holds_not, Model.notin, not_holds_false, imp_false, not_exists,
      holds_ofProp',
      holds_mem_enum $h, holds_mem_union $h, holds_mem_FuncSet $h, update_path, isAFcn_update $h, DOMAIN_update $h,
      ($h).fcnIsAFcn, DOMAIN_Fcn $h, str_eq_iff $h, ofInt_eq_iff $h, tuple_eq_iff $h, List.mem_cons,
      List.not_mem_nil, or_false, List.cons.injEq, and_true, holds_subset, holds_mem_recordSet $h,
      isAFcn_record $h, DOMAIN_record $h, record_apply $h, record_eq_iff $h, fcn_eq_iff $h, record_eq_false $h, record_eq_false' $h,
      distinct, List.contains_cons, List.contains_nil, List.any_cons, List.any_nil, List.map_cons, List.map_nil,
      List.lookup, String.reduceBEq, List.cons_beq_cons, List.nil_beq_eq, List.isEmpty_nil, List.isEmpty_cons, Bool.and_true, Bool.true_and,
      Bool.or_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.or_true, Bool.true_or, Option.getD_some,
      List.forall_mem_cons, List.forall_mem_nil, forall_const, ite_true, ite_false,
      holds_mem_subsetOf $h, holds_mem_setOfAll $h, holds_mem_SUBSET $h, holds_mem_UNION $h, inter, setminus,
      holds_mem_pair $h, tuple_apply_one $h, tuple_apply_two $h, isFin_fold, inter_comm $h] at *
    all_goals intros
    all_goals try and_intros
    all_goals try tla_witness
    all_goals first
      | tla_frame
      -- `fapply (update f [k] e) x`, `fapply (Fcn S e) x`: read, and the rest again.
      | (tla_goal_fcn
         tla_read $h
         tla_close $h)
      -- Two functions, one of them said to differ: they do not.
      | (tla_goal_fcn
         tla_ext $h)
      | (tla_drop_late; tla_finish $h)
      | tla_finish $h
      | tla_set_witness $h
      -- `[A]_v`: the step `A`, as a goal of its own.
      | (tla_stutter
         first
           | (refine Or.inl ?_
              tla_close $h)
           | (refine Or.inr ?_
              tla_close $h))
      -- Last, as doing it for every goal costs `TwoPhase` a step: a conjunct for each
      -- field of a record set's member, and again.
      | (simp only [forall_eq_or_imp, forall_eq] at *
         tla_close $h)
      -- A `CHOOSE` of a set: `SetMax` of sets alike, or the one value it is (`bChoose_eq`),
      -- with the order of `Int` at hand.
      | tla_choose $h
      -- Last, each `IF a = b` as Lean's `if`, and one `grind` of few splits: all of
      -- `tla_close` again runs out of memory on a goal that does not close.
      | tla_bounded 200000 (
          simp only [Spec.cond_eq] at *
          grind (splits := 8) [str_inj $h, ofInt_inj $h, update_apply $h])))

end Manyanlib.Ref.Spec
