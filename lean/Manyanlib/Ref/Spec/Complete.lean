import Manyanlib.Ref.Spec.Unread
import Manyanlib.Ref.Spec.Verdict
import Manyanlib.Ref.Spec.VerdictQuant
import Manyanlib.Ref.GenComplete
import Manyanlib.Ref.Temporal
import Manyanlib.Ref.Validate
import Manyanlib.Ref.Blind
import Manyanlib.Ref.Spec.OpenEval

/-!
# Every state a model allows, enumerated

Where ref enumerates the states an initial predicate or an action of
the fragment allows, every state a model of TLAPS's axioms allows is one
of them: of ref's values, and among those ref lists. The model's state
`m` is any; ref's, as enumeration builds it, gives some variables, each
a value whose meaning is `m`'s (`Part`), and every condition ref finds
FALSE of it is FALSE of `m` (`ev_sound`): a condition reads no variable
the state does not give. `x' = e` gives `x` the value of `e`, which is
`m`'s; `x' \in S` one of `S`'s, one of which is `m`'s.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

/-- The moment of a step from a state, whose variables the model's `cr` gives, to the model's state `m`, or of none,
of `m` alone. -/
noncomputable def mom (M : Model U) (cr : _root_.String → U) : Option State → (_root_.String → U) → Moment U
  | some _, m => { cur := cr, nxt := m }
  | none, m => { cur := m, nxt := m }

/-- The variables `t` gives, each a value whose meaning is `m`'s. -/
def Part (M : Model U) (ι : _root_.String → U) (t : State) (m : _root_.String → U) : Prop :=
  ∀ x v, t.lookup x = some v → Rep M ι v (m x)

theorem stRep_part {cr : _root_.String → U} {ι : _root_.String → U} {s : Option State} {t : State}
    {m : _root_.String → U} (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    (ht : Part M ι t m) : StRep M ι (nextAt s t) (mom M cr s m) := by
  cases s with
  | none => exact ⟨fun _ => rfl, fun x v e => ht x v (by simpa using e), fun h => by simp [nextAt] at h⟩
  | some s0 =>
    exact ⟨fun e => (by cases e), fun x v e => hs s0 rfl x v (by simpa using e),
      fun _ t' et x v e => by cases et; exact ht x v e⟩

theorem part_put {ι : _root_.String → U} {t : State} {m : _root_.String → U} (hp : Part M ι t m) (g : Gen) {x v}
    (r : Rep M ι v (m x)) : Part M ι (g.put t x v) m := by
  intro y u e
  rw [g.put_lookup] at e
  split at e
  · split at e
    · rename_i hyx; cases e; rw [beq_iff_eq.1 hyx]; exact r
    · exact hp y u e
  · cases e

/-- `$self` stands for a value, where it stands for anything. -/
theorem EnvRep.self_val {ι : _root_.String → U} {Δ : Env} {w : World} {N O R} {ρ : Env}
    {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {d : Def}
    (e : (ρ.lookup "$self" <|> Δ.lookup "$self") = some d) : ∃ L, d = .val L := by
  have ne : ∀ {x : _root_.String}, x ∉ reserved → ("$self" == x) = false := fun hx =>
    beq_false_of_ne fun h => hx (h ▸ by simp [reserved])
  induction hr with
  | nil hD _ => rw [DefsRep] at hD; rw [show ([] : Env).lookup "$self" = none from rfl, (hD.1 "$self" (by simp [reserved])).1] at e; cases e
  | val hx _ _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e
  | expr hx _ _ _ _ _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e
  | op hx _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e
  | setExpr hx _ _ _ _ _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e
  | self _ ih => simp only [List.lookup, beq_self_eq_true] at e; cases e; exact ⟨_, rfl⟩
  | fcn hf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => simp only [List.lookup, ne hf] at e; exact ih e
  | recNat hn _ _ _ _ ih => simp only [List.lookup, ne hn.hf] at e; exact ih e
  | fcnLit hf _ _ _ _ _ _ _ ih => simp only [List.lookup, ne hf] at e; exact ih e
  | hide hx _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e
  | hideVal hx _ _ ih => simp only [List.lookup, ne hx] at e; exact ih e

/-- A name that stands for an operator is no name ref reserves. -/
theorem EnvRep.op_free {ι : _root_.String → U} {Δ : Env} {w : World} {N O R} {ρ : Env}
    {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {f ps d ρ₀}
    (e : (ρ.lookup f <|> Δ.lookup f) = some (.op ps d ρ₀)) : f ∉ reserved := by
  intro hf
  by_cases hs : f = "$self"
  · subst hs; obtain ⟨_, e'⟩ := hr.self_val e; cases e'
  · rw [(hr.lookup_prelude hf hs).1] at e; cases e

/-- The arguments of a call of what no name ref reserves are of the fragment. -/
theorem Core.call_inv {O R f} {args : List Expr} (ce : Core θ O R (.op f args)) (hf : f ∉ reserved) :
    ArgFit θ O R f args ∧ LamFit θ O R f args ∧
    (∀ j a, args[j]? = some a → opArgLike O a = true → kindAt θ f j = true ∧ OpArgOk θ R a) ∧ f ∉ R ∧
    θ.sets f = false ∧ (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) := by
  cases ce with
  | op ho _ => exact absurd (reserved_of_core ho) hf
  | call _ hargs hsets hnames hlam1 hlam2 hk hfR hfs hna => exact ⟨⟨hargs, hsets, hnames⟩, ⟨hlam1, hlam2⟩, hk, hfR, hfs, hna⟩
  | memSet ho _ _ | eqSet ho _ _ | eqFcn ho _ _ | eqPart ho _ _ | memPart ho _ _ | eqSets ho _ _ => exact absurd (reserved_of_core (by rcases ho with rfl | rfl <;> decide)) hf
  | subSet => exact absurd (reserved_of_core (by decide)) hf
  | pre ho _ => exact absurd (pre_reserved _ ho) hf
  | preSet ho _ => exact absurd (by rcases ho with rfl | rfl | rfl <;> decide) hf
  | prime => exact absurd (by simp [reserved]) hf
  | unchanged => exact absurd (by simp [reserved]) hf
  | enabled => exact absurd (by simp [reserved]) hf
  | boxAct | angleAct | boxSet | angleSet | cdot | cdotU => exact absurd (by simp [reserved]) hf
  | appSelf | appMap | appFcn => exact absurd (reserved_of_core (by decide)) hf

/-- An element of a set ref has is one of its values. -/
theorem rep_elem (h : M.Axioms) {ι : _root_.String → U} {vs : List Val} {A z : U} (r : Rep M ι (.set vs) A)
    (hz : M.holds (M.mem z A)) : ∃ v ∈ vs, Rep M ι v z := by
  obtain ⟨g, wf, rfl⟩ := r
  rw [ofVal_set, holds_mem_enum h] at hz
  obtain ⟨v, hv, e⟩ := List.mem_map.1 hz
  cases g with
  | set hg => exact ⟨v, hv, hg v hv, wf_set.1 wf v hv, e.symm⟩

/-- A subset of a set ref has is one of its sublists' sets. -/
theorem rep_subset (h : M.Axioms) {ι : _root_.String → U} {vs : List Val} {A B : U} (r : Rep M ι (.set vs) A)
    (hs : ∀ z, M.holds (M.mem z B) → M.holds (M.mem z A)) : ∃ sub ∈ sublists vs, Rep M ι (Val.set sub).canon B := by
  classical
  obtain ⟨g, wf, rfl⟩ := r
  cases g with
  | set hg =>
  let p : Val → Bool := fun v => decide (M.holds (M.mem (M.ofVal ι v) B))
  refine ⟨vs.filter p, filter_mem_sublists p vs, rep_canon h ⟨.set fun a ha => hg a (List.mem_filter.1 ha).1,
    wf_set.2 fun a ha => wf_set.1 wf a (List.mem_filter.1 ha).1, ?_⟩⟩
  rw [ofVal_set]
  apply ext h
  intro z
  rw [holds_mem_enum h]
  constructor
  · intro hz
    have hz' := hs z hz
    rw [ofVal_set, holds_mem_enum h] at hz'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz'
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨hv, by simpa [p] using hz⟩)
  · intro hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
    simpa [p] using (List.mem_filter.1 hv).2

/-- A name ref finds no definition of is no operator's. -/
theorem EnvRep.not_op {ι : _root_.String → U} {Δ : Env} {w : World} (hw : w.defs = Δ) {n N O R}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {o : _root_.String}
    (hl : (tie Oracle.exec w n).lookup ρ o = none) : o ∉ O := by
  intro ho
  rw [lookup_eq, hw] at hl
  rcases hr.lookup (hr.ops o ho) with ⟨-, -, hn⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1 | ⟨_, h1⟩ | ⟨_, h1⟩, -⟩ |
    ⟨_, _, _, _, _, _, _, h1, -⟩
  · exact hn ho
  all_goals rw [hl] at h1; cases h1

/-- The arguments of an operator no definition names but `\in`,
`\subseteq`, `app`, `Cardinality`, `IsFiniteSet`, `PrintT`, `[A]_` and `<<A>>_`
(`Core.act_inv`), are of the fragment. -/
theorem Core.args_inv {O R o} {args : List Expr} (ce : Core θ O R (.op o args)) (hO : o ∉ O)
    (hm : o ∉ ["\\in", "\\notin", "\\subseteq", "=", "#", "app", "Cardinality", "IsFiniteSet", "PrintT", "[A]_", "<<A>>_"]) :
    ∀ a ∈ args, Core θ O R a := by
  cases ce with
  | op _ hargs => exact hargs
  | call ho _ => exact absurd ho hO
  | memSet ho' _ _ | eqSet ho' _ _ | eqFcn ho' _ _ | eqPart ho' _ _ | memPart ho' _ _ | eqSets ho' _ _ => rcases ho' with rfl | rfl <;> simp at hm
  | subSet => simp at hm
  | pre _ hargs => exact hargs
  | preSet ho => rcases ho with rfl | rfl | rfl <;> simp at hm
  | prime c => intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact c
  | unchanged c => intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact c
  | enabled _ c => intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact c
  | cdot _ ca cb | cdotU _ _ _ ca cb => intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption
  | boxAct | angleAct | boxSet | angleSet | appSelf | appMap | appFcn => simp at hm

/-- `[A]_v` and `<<A>>_v`: `A` of the fragment, `v` too or one of `Nat`,
`Int` and `STRING`. -/
theorem Core.act_inv {O R o} {a v : Expr} (ce : Core θ O R (.op o [a, v])) (hO : o ∉ O)
    (ho : o = "[A]_" ∨ o = "<<A>>_") :
    Core θ O R a ∧ (Core θ O R v ∨ ∃ x ∈ ["Nat", "Int", "STRING"], v = .name x) := by
  cases ce with
  | op ho' _ => rcases ho with rfl | rfl <;> exact absurd ho' (by decide)
  | memSet ho' | eqSet ho' | eqFcn ho' | eqPart ho' | memPart ho' | eqSets ho' => rcases ho with rfl | rfl <;> exact absurd ho' (by decide)
  | pre ho' _ => rcases ho with rfl | rfl <;> exact absurd ho' (by simp only [List.length_cons, List.length_nil]; decide)
  | call ho' _ => exact absurd ho' hO
  | subSet | appSelf | appMap | appFcn | cdot | cdotU => simp at ho
  | boxAct ca cv | angleAct ca cv => exact ⟨ca, .inl cv⟩
  | boxSet ca hx | angleSet ca hx => exact ⟨ca, .inr ⟨_, hx, rfl⟩⟩

/-- The operators of the fragment no definition names. -/
theorem Core.op_known {O R o} {args : List Expr} (ce : Core θ O R (.op o args)) (hO : o ∉ O) :
    o ∈ coreOps ∨ (o, args.length) ∈ preOps ∨ o = "'" ∨ o = "UNCHANGED" ∨ o = "[A]_" ∨ o = "<<A>>_" ∨ o = "ENABLED" ∨
      o = "\\cdot" := by
  cases ce with
  | op ho _ => exact .inl ho
  | call ho _ => exact absurd ho hO
  | memSet ho _ _ | eqSet ho _ _ | eqFcn ho _ _ | eqPart ho _ _ | memPart ho _ _ | eqSets ho _ _ => exact .inl (by rcases ho with rfl | rfl <;> decide)
  | subSet => exact .inl (by decide)
  | pre ho _ => exact .inr (.inl ho)
  | preSet ho _ => exact .inr (.inl (by rw [List.length_singleton]; rcases ho with rfl | rfl | rfl <;> decide))
  | prime _ => exact .inr (.inr (.inl rfl))
  | unchanged _ => exact .inr (.inr (.inr (.inl rfl)))
  | boxAct _ _ | boxSet _ _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | angleAct _ _ | angleSet _ _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | enabled _ _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | cdot _ _ _ | cdotU _ _ _ _ _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
  | appSelf | appMap | appFcn => exact .inl (by decide)

/-- `a \in S`: `a` of the fragment, `S` of its sets, or `a` a tuple, a record or a function of set expressions. -/
theorem Core.set_inv {O R o} {a S : Expr} (ce : Core θ O R (.op o [a, S])) (hO : o ∉ O) (ho : o = "\\in") :
    (Core θ O R a ∧ SetE θ O R S) ∨ PartE θ O R a := by
  cases ce with
  | op _ hargs => exact .inl ⟨hargs a (by simp), .core (hargs S (by simp))⟩
  | call ho' _ => exact absurd ho' hO
  | memSet _ ca cs => exact .inl ⟨ca, cs⟩
  | memPart _ cp _ => exact .inr cp
  | pre _ hargs => exact .inl ⟨hargs a (by simp), .core (hargs S (by simp))⟩
  | eqSet ho' | eqFcn ho' | eqPart ho' | eqSets ho' => rcases ho' with rfl | rfl <;> exact absurd ho (by decide)
  | subSet | boxAct | angleAct | boxSet | angleSet | appSelf | appMap | appFcn | cdot | cdotU => exact absurd ho (by decide)

/-- `a \subseteq S`: `a` and `S` of the fragment's sets. -/
theorem Core.sub_inv {O R o} {a S : Expr} (ce : Core θ O R (.op o [a, S])) (hO : o ∉ O) (ho : o = "\\subseteq") :
    SetE θ O R a ∧ SetE θ O R S := by
  cases ce with
  | op _ hargs => exact ⟨.core (hargs a (by simp)), .core (hargs S (by simp))⟩
  | call ho' _ => exact absurd ho' hO
  | subSet ca cs => exact ⟨ca, cs⟩
  | pre _ hargs => exact ⟨.core (hargs a (by simp)), .core (hargs S (by simp))⟩
  | memSet ho' | eqSet ho' | eqFcn ho' | eqPart ho' | memPart ho' | eqSets ho' => rcases ho' with rfl | rfl <;> exact absurd ho (by decide)
  | boxAct | angleAct | boxSet | angleSet | appSelf | appMap | appFcn | cdot | cdotU => exact absurd ho (by decide)

/-- `a = b` and `a # b`, where `a` is no set of set expressions: both of the fragment, or both of its sets, or both of
its functions, or both of its tuples and records of set expressions. -/
theorem Core.eq_inv {O R o} {a b : Expr} (ce : Core θ O R (.op o [a, b])) (hO : o ∉ O) (ho : o = "=" ∨ o = "#")
    (hs : ¬ SetsE θ O R a) :
    (Core θ O R a ∧ Core θ O R b) ∨ (SetE θ O R a ∧ SetE θ O R b) ∨ (FcnE θ O R a ∧ FcnE θ O R b) ∨
      (PartL θ O R a ∧ PartL θ O R b) := by
  cases ce with
  | op _ hargs => exact .inl ⟨hargs a (by simp), hargs b (by simp)⟩
  | call ho' _ => exact absurd ho' hO
  | eqSet _ ca cb => exact .inr (.inl ⟨ca, cb⟩)
  | eqFcn _ ca cb => exact .inr (.inr (.inl ⟨ca, cb⟩))
  | eqPart _ ca cb => exact .inr (.inr (.inr ⟨ca, cb⟩))
  | eqSets _ ca _ => exact absurd ca hs
  | pre ho' _ => rcases ho with rfl | rfl <;> exact absurd ho' (by simp only [List.length_cons, List.length_nil]; decide)
  | memSet ho' | memPart ho' => rcases ho with rfl | rfl <;> rcases ho' with h | h <;> exact absurd h (by decide)
  | subSet | boxAct | angleAct | boxSet | angleSet | appSelf | appMap | appFcn | cdot | cdotU => rcases ho with h | h <;> exact absurd h (by decide)

/-- `A \cdot B`: `A` and `B` of the fragment, and a module with no recursive operator. -/
theorem Core.cdot_inv {O R o} {a b : Expr} (ce : Core θ O R (.op o [a, b])) (hO : o ∉ O) (ho : o = "\\cdot") :
    (θ.enab = true ∨ θ.cdotU = true) ∧ Core θ O R a ∧ Core θ O R b := by
  cases ce with
  | op ho' _ => subst ho; exact absurd ho' (by decide)
  | call ho' _ => exact absurd ho' hO
  | memSet ho' _ _ | eqSet ho' _ _ | eqFcn ho' _ _ | eqPart ho' _ _ | memPart ho' _ _ | eqSets ho' _ _ =>
    subst ho; rcases ho' with h | h <;> exact absurd h (by decide)
  | pre ho' _ => subst ho; exact absurd ho' (by simp only [List.length_cons, List.length_nil]; decide)
  | subSet | boxAct | angleAct | boxSet | angleSet | appSelf | appMap | appFcn => simp at ho
  | cdot hen ca cb => exact ⟨.inl hen, ca, cb⟩
  | cdotU hcu _ _ ca cb => exact ⟨.inr hcu, ca, cb⟩

theorem isBool_ofProp {P : Prop} : M.IsBool (M.ofProp P) := by
  unfold ofProp
  split
  · exact isBool_true
  · exact isBool_false

theorem holds_ofProp {P : Prop} : M.holds (M.ofProp P) ↔ P := by
  unfold ofProp
  by_cases hP : P
  · simp only [hP, ↓reduceIte, iff_true]; rfl
  · simp only [hP, ↓reduceIte, iff_false]; exact not_holds_false

section
variable (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {Δ' : Scope U}
  {w : World} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars)
  (hE : EnabledOk M ι θ Δ w)
include h hι hw hv hE

omit h hι in
/-- The variable ref finds `e` names is what `e` means, in any moment. -/
theorem var_M {n} {s : Option State} : ∀ fuel {N O R} {ρ : Env} {ρ' : Scope U} (e : Expr) (x : _root_.String),
    fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e → (Gen.mk (tie Oracle.exec w n) s).var fuel ρ e = some x →
    ∀ mo, M.den ρ' e mo = mo.cur x
  | 0, _, _, _, _, _, _, _, _, _, _, hg, _ => by cases hg
  | fuel + 1, N, O, R, ρ, ρ', e, x, hN, hr, ce, hg, mo => by
    cases e with
    | name y =>
      simp only [Gen.var] at hg
      cases ce with
      | name hy hy' hyO hyR =>
      have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ y
      rw [hw] at hl
      rcases hr.lookup hy with ⟨h1, h2, -⟩ | ⟨_, _, h1, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
        ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
        ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
      · rw [hl, h1] at hg
        simp only [tie_w] at hg
        split at hg
        · rename_i hc
          cases hg
          have hb : x ≠ "BOOLEAN" := fun e => hv "BOOLEAN" (by simp) (e ▸ List.contains_iff_mem.1 hc)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
          rw [den, h2]
          simp only [free]
          split <;> simp_all
        · cases hg
      · rw [hl, h1] at hg; cases hg
      · rw [hl, h1] at hg
        rw [den, h2]
        exact var_M fuel d x (by omega) r0 cd hg mo
      all_goals exact absurd hx (by assumption)
    | op f args =>
      simp only [Gen.var] at hg
      split at hg
      · rename_i ps d ρ₀ hlk
        split at hg
        · rename_i hlen
          have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ f
          rw [hw, hlk] at hl
          have hf := hr.op_free hl.symm
          obtain ⟨hargs, hlam, hka, hfR, hfs, hna⟩ := ce.call_inv hf
          rcases hr.lookup hf with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps', d', ρ₀', G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
          all_goals first | exact absurd hJ hfR | (rw [← hl] at h1; cases h1)
          obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka hna h2 hb
            (by simpa using hlen)
          rcases e with e | ⟨-, -, -, i, T, H, hc, hf, hvs⟩
          · rw [e]
            exact var_M fuel _ x (by omega) r1 (cd.core hfs) hg mo
          · -- recursive: of each operator `fuel` expansions fix, the body names `x`
            obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
            rw [hc]
            refine hf (i, _, mo) _ ?_
            rw [Nat.add_right_comm]; refine fixedAt_of fun G' hG' => ?_
            obtain ⟨_, r', e'⟩ := hvs N' (by omega) G' hG'
            rw [← e' mo]
            exact var_M fuel _ x (by omega) r' (cd.core hfs) hg mo
        · cases hg
      · cases hg
    | _ => simp [Gen.var] at hg

omit h hι hw hv hE in
/-- `LET x(ps) == d IN body`: `body` of the fragment where `x` stands for `d`. -/
theorem letIn_env {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {x ps d body}
    (ce : Core θ O R (.letIn x ps d body)) : ∃ O' R' ρ'',
      EnvRep M ι θ Δ w N O' R' ((x, if ps.isEmpty then .expr d ρ else .op ps d ρ) :: ρ) ρ'' ∧ Core θ O' R' body ∧
      M.den ρ' (.letIn x ps d body) = M.den ρ'' body := by
  cases ce with
  | letIn hx hR cd cb hcd => exact ⟨_, _, _, .expr hx hR cd hr hr (.of_off hcd), cb, by rw [den]; rfl⟩
  | letSet hx hR cd cb hcd => exact ⟨_, _, _, .setExpr hx hR cd hr hr (.of_off hcd), cb, by rw [den]; rfl⟩
  | letFcn hx hfc hR hy hyk hyR cs cd hself cb hcd =>
    exact ⟨_, _, _, .fcnLit hx hfc hR ⟨hy, hyk, hyR, cs, cd, hself⟩ hr hr hcd, cb, by rw [den]; rfl⟩
  | letOp hx hps hp hpR hfo hsl cd cr cs cb hcd =>
    have e : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
    refine ⟨_, _, _, ?_, cb, by rw [den, e]; rfl⟩
    rw [e]; exact .op hx hps hp hpR (ks := θ x) (kf := θ x) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd
  | letRecNat hf hfc hx hxR hxf cn pa pb cb hfl hcd =>
    exact ⟨_, _, _, .recNat ⟨hf, hfc, hfl, hcd, hx, hxR, hxf, cn, pa, pb⟩ hr hr hcd, cb, by rw [den]; rfl⟩

omit h hι hv hE in
/-- A name of the fragment that stands for an expression means it. -/
theorem name_expr {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {y : _root_.String}
    (ce : Core θ O R (.name y)) {n d ρ₀} (hl : (tie Oracle.exec w n).lookup ρ y = some (.expr d ρ₀)) :
    ∃ O₀ R₀ ρ₀', EnvRep M ι θ Δ w N O₀ R₀ ρ₀ ρ₀' ∧ Core θ O₀ R₀ d ∧ M.den ρ' (.name y) = M.den ρ₀' d := by
  cases ce with
  | name hy _ hyO hyR =>
  rw [lookup_eq, hw] at hl
  rcases hr.lookup hy with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨O₀, R₀, d', ρ₁, ρ₀', h1, h2, cd, r0, -⟩ |
    ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
  · rw [hl] at h1; cases h1
  · rw [hl] at h1; cases h1
  · rw [hl] at h1; cases h1
    exact ⟨O₀, R₀, ρ₀', r0, cd, by rw [den, h2]⟩
  all_goals exact absurd hx (by assumption)

omit h hι hv hE in
/-- No name of the fragment stands for an operator of no parameters. -/
theorem name_op_nil {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {y : _root_.String}
    (ce : Core θ O R (.name y)) {n d ρ₀} (hl : (tie Oracle.exec w n).lookup ρ y = some (.op [] d ρ₀)) : False := by
  cases ce with
  | name hy _ hyO hyR =>
  rw [lookup_eq, hw] at hl
  rcases hr.lookup hy with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, -, -, -, hx⟩ | ⟨_, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, _, -, -, -, -, -, hx, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, -, -, -, hx, -⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
  all_goals first | (rw [hl] at h1; cases h1) | exact absurd hx (by assumption)

omit h hι hv hE in
/-- A function of the fragment that names a variable, or is `x'` or a definition's name for one, is one `Core`
gives: a definition kept unevaluated, or `EXCEPT`ed, is none. -/
theorem FcnE.core_of_target {n} {s : Option State} {fuel N O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {x : _root_.String}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cf : FcnE θ O R e)
    (hg : (Gen.mk (tie Oracle.exec w n) s).target fuel ρ e = some x) : Core θ O R e := by
  cases cf with
  | core c => exact c
  | except _ _ _ _ _ => cases fuel with
    | zero => cases hg
    | succ f => simp [Gen.target] at hg
  | lit _ _ _ _ _ _ => cases fuel with
    | zero => cases hg
    | succ f => simp [Gen.target] at hg
  | @name _ _ f hO hR hc =>
    exfalso
    have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ f
    rw [hw] at hl
    rcases hr.fcn_def hO hR hc with ⟨ps, d, ρ₀, hps, h1⟩ | ⟨_, _, y, s', e, ρ₀, _, h1, -⟩
    · cases ps with
      | nil => exact hps rfl
      | cons =>
        rcases fuel with _ | _ | fuel <;> simp [Gen.target, Gen.var, hl, h1] at hg
    · rcases fuel with _ | _ | _ | fuel <;> simp [Gen.target, Gen.var, hl, h1] at hg

omit h hι hv hE in
/-- A tuple, a record or a function of set expressions names no variable. -/
theorem PartE.not_target {n} {s : Option State} {fuel N O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {x : _root_.String}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartE θ O R e)
    (hg : (Gen.mk (tie Oracle.exec w n) s).target fuel ρ e = some x) : False := by
  induction fuel generalizing N O R ρ ρ' e with
  | zero => simp [Gen.target] at hg
  | succ fuel ih =>
    cases cp with
    | tuple _ =>
      have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ "<<>>"
      rw [hw, (hr.lookup_core (show "<<>>" ∈ coreOps by decide)).1] at hl
      rcases fuel with _ | fuel <;> simp [Gen.target, Gen.var, hl] at hg
    | record _ => rcases fuel with _ | fuel <;> simp [Gen.target] at hg
    | fcn _ _ _ _ | except _ _ _ _ | exceptAt _ _ => rcases fuel with _ | fuel <;> simp [Gen.target] at hg
    | @letOp _ _ y ps d body hx hps hp hpR hfo hsl cd cr cs cb hcd =>
      have e : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
      simp only [Gen.target, e, Bool.false_eq_true, ↓reduceIte] at hg
      exact ih (.op hx hps hp hpR (ks := θ y) (kf := θ y) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd) cb hg

omit h hι hv hE in
/-- A set of set expressions names no variable. -/
theorem SetsE.not_target {n} {s : Option State} {fuel N O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {x : _root_.String}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cs : SetsE θ O R e)
    (hg : (Gen.mk (tie Oracle.exec w n) s).target fuel ρ e = some x) : False := by
  cases cs with
  | lit _ =>
    have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ "{}"
    rw [hw, (hr.lookup_core (show "{}" ∈ coreOps by decide)).1] at hl
    rcases fuel with _ | _ | fuel <;> simp [Gen.target, Gen.var, hl] at hg
  | map _ _ _ _ => rcases fuel with _ | fuel <;> simp [Gen.target] at hg

omit h hι hv hE in
/-- So does a function of set expressions ref keeps unevaluated. -/
theorem PartL.not_target {n} {s : Option State} {fuel N O R} {ρ : Env} {ρ' : Scope U} {e : Expr} {x : _root_.String}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (cp : PartL θ O R e)
    (hg : (Gen.mk (tie Oracle.exec w n) s).target fuel ρ e = some x) : False := by
  cases cp with
  | part cp => exact cp.not_target hw hr hg
  | fcn _ _ _ _ => rcases fuel with _ | _ | fuel <;> simp [Gen.target] at hg

omit h hι in
/-- `var_M` of a set expression: the names it adds stand for set definitions. -/
theorem var_M_set {n} {s : Option State} : ∀ fuel {N O R} {ρ : Env} {ρ' : Scope U} (e : Expr) (x : _root_.String),
    fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R e → (Gen.mk (tie Oracle.exec w n) s).var fuel ρ e = some x →
    ∀ mo, M.den ρ' e mo = mo.cur x
  | 0, _, _, _, _, _, _, _, _, _, _, hg, _ => by cases hg
  | fuel + 1, N, O, R, ρ, ρ', e, x, hN, hr, cs, hg, mo => by
    have viaOp : ∀ {f args}, f ∈ reserved → f ∉ prelude.map (·.1) → f ≠ "$self" →
        (Gen.mk (tie Oracle.exec w n) s).var (fuel + 1) ρ (.op f args) = none := fun hf hp hs => by
      simp only [Gen.var]; rw [lookup_eq, hw, (hr.lookup_op hf hp hs).1]
    have viaName : ∀ {y}, y ∈ ["Nat", "Int", "STRING"] →
        (Gen.mk (tie Oracle.exec w n) s).var (fuel + 1) ρ (.name y) = none := by
      intro y hy
      have hp : y ∉ prelude.map (·.1) := by simp at hy; rcases hy with rfl | rfl | rfl <;> decide
      simp only [Gen.var]
      rw [lookup_eq, hw, (hr.lookup_op (by simp at hy; rcases hy with rfl | rfl | rfl <;> simp [reserved]) hp
        (by simp at hy; rcases hy with rfl | rfl | rfl <;> decide)).1]
      simp only [tie_w]
      split
      · rename_i hc; exact absurd (List.contains_iff_mem.1 hc) (hv y (by simp at hy; rcases hy with rfl | rfl | rfl <;> simp))
      · rfl
    cases cs with
    | core ce => exact var_M hw hv hE (fuel + 1) e x hN hr ce hg mo
    | @name _ _ y hy hy' hyR =>
      by_cases hyO : y ∈ O
      · simp only [Gen.var] at hg
        have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ y
        rw [hw] at hl
        rcases hr.lookup hy with ⟨-, -, hx⟩ | ⟨_, _, h1, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ |
          ⟨ps, d, ρ₀, G, h1, -, hb, -⟩ | ⟨O₀, R₀, d, ρ₀, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hx⟩ |
          ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
        · exact absurd hyO hx
        · rw [hl, h1] at hg; cases hg
        · rw [hl, h1] at hg
          rw [den, h2]
          exact var_M hw hv hE fuel d x (by omega) r0 cd hg mo
        · obtain ⟨_, _, _, _, _, hps, -⟩ := hb
          rw [hl, h1] at hg
          cases ps with
          | nil => exact absurd rfl hps
          | cons => cases hg
        · rw [hl, h1] at hg
          rw [den, h2]
          exact var_M_set fuel d x (by omega) r0 cd hg mo
        all_goals first | exact absurd hx hyR | exact absurd hx.1 hyR
      · exact var_M hw hv hE (fuel + 1) _ x hN hr (.name hy hy' hyO hyR) hg mo
    | nat => rw [viaName (by simp)] at hg; cases hg
    | int => rw [viaName (by simp)] at hg; cases hg
    | string => rw [viaName (by simp)] at hg; cases hg
    | subset | seq | funSet | product =>
      rw [viaOp (by simp [reserved]) (by decide) (by decide)] at hg; cases hg
    | setBin ho =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;>
        (rw [viaOp (reserved_of_core (by decide)) (by decide) (by decide)] at hg; cases hg)
    | ite => rw [viaOp (reserved_of_core (by decide)) (by decide) (by decide)] at hg; cases hg
    | recordSet | filter | case => simp [Gen.var] at hg
    | unionMap | unionEnum | unionSet _ | domMap | domFcn | mapApp | tupleApp | recApp | exceptApp | exceptAtApp => rw [viaOp (reserved_of_core (by decide)) (by decide) (by decide)] at hg; cases hg
    | prime => rw [viaOp (by simp [reserved]) (by decide) (by decide)] at hg; cases hg
    | letIn | letSet | letOp => simp [Gen.var] at hg
    | @call _ _ f args _ hargs hsets hnames hlam1 hlam2 hka hfR hna =>
      simp only [Gen.var] at hg
      split at hg
      · rename_i ps d ρ₀ hlk
        split at hg
        · rename_i hlen
          have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ f
          rw [hw, hlk] at hl
          have hf := hr.op_free hl.symm
          rcases hr.lookup hf with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps', d', ρ₀', G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
          all_goals first | exact absurd hJ hfR | (rw [← hl] at h1; cases h1)
          obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw ⟨hargs, hsets, hnames⟩ ⟨hlam1, hlam2⟩ hka hna h2 hb
            (by simpa using hlen)
          rcases e with e | ⟨-, -, -, i, T, H, hc, hf, hvs⟩
          · rw [e]
            exact var_M_set fuel _ x (by omega) r1 cd.setE hg mo
          · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
            rw [hc]
            refine hf (i, _, mo) _ ?_
            rw [Nat.add_right_comm]; refine fixedAt_of fun G' hG' => ?_
            obtain ⟨_, r', e'⟩ := hvs N' (by omega) G' hG'
            rw [← e' mo]
            exact var_M_set fuel _ x (by omega) r' cd.setE hg mo
        · cases hg
      · cases hg

omit h hι in
/-- The variable `x = e` gives a value is what the model's state gives `x`. -/
theorem target_M {cr : _root_.String → U} {n} {s : Option State} {m : _root_.String → U} : ∀ fuel {N O R} {ρ : Env} {ρ' : Scope U}
    (l : Expr) (x : _root_.String), fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R l →
    (Gen.mk (tie Oracle.exec w n) s).target fuel ρ l = some x → M.den ρ' l (mom M cr s m) = m x
  | 0, _, _, _, _, _, _, _, _, _, _, hg => by cases hg
  | fuel + 1, N, O, R, ρ, ρ', l, x, hN, hr, ce, hg => by
    have viaVar : ∀ {e}, Core θ O R e → (if (Gen.mk (tie Oracle.exec w n) s).cur.isNone then
        (Gen.mk (tie Oracle.exec w n) s).var fuel ρ e else none) = some x → M.den ρ' e (mom M cr s m) = m x := by
      intro e ce hg
      split at hg
      · rename_i hs
        cases s with
        | some _ => cases hs
        | none => exact var_M hw hv hE fuel e x (by omega) hr ce hg _
      · cases hg
    unfold Gen.target at hg
    split at hg
    next => cases hg
    next =>
      rename_i n' e he
      cases he
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
      split at hg
      · rename_i hc
        obtain ⟨hs, -⟩ := hc
        cases s with
        | none => cases hs
        | some s0 =>
          have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
          have ce' := ce.args_inv (fun ho => hr.ops _ ho (by simp [reserved])) (by decide) e (by simp)
          rw [den, l.2]
          show M.prime (M.den ρ' e) _ = m x
          unfold prime
          simp only [mom, Bool.false_eq_true, ↓reduceIte]
          exact var_M hw hv hE fuel e x (by omega) hr ce' hg _
      · cases hg
    next =>
      rename_i n' y ps d body he
      cases he
      obtain ⟨O', R', ρ'', hr', cb, e⟩ := letIn_env hr ce
      rw [e]
      exact target_M fuel body x (by omega) hr' cb hg
    next =>
      rename_i n' y he
      cases he
      split at hg
      · rename_i d ρ₀ hl
        obtain ⟨O₀, R₀, ρ₀', r0, cd, e⟩ := name_expr hw hr ce hl
        split at hg <;> first | (rw [e]; exact target_M fuel _ x (by omega) r0 cd hg) | exact viaVar ce hg
      · rename_i d ρ₀ hl; exact (name_op_nil hw hr ce hl).elim
      · exact viaVar ce hg
    next =>
      rename_i n' o args _ he
      cases he
      exact viaVar ce hg
    next => cases hg

omit h hι in
/-- `target_M` of a set expression. -/
theorem target_M_set {cr : _root_.String → U} {n} {s : Option State} {m : _root_.String → U} : ∀ fuel {N O R} {ρ : Env} {ρ' : Scope U}
    (l : Expr) (x : _root_.String), fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → SetE θ O R l →
    (Gen.mk (tie Oracle.exec w n) s).target fuel ρ l = some x → M.den ρ' l (mom M cr s m) = m x
  | 0, _, _, _, _, _, _, _, _, _, _, hg => by cases hg
  | fuel + 1, N, O, R, ρ, ρ', l, x, hN, hr, cs, hg => by
    have viaVar : ∀ {e}, SetE θ O R e → (if (Gen.mk (tie Oracle.exec w n) s).cur.isNone then
        (Gen.mk (tie Oracle.exec w n) s).var fuel ρ e else none) = some x → M.den ρ' e (mom M cr s m) = m x := by
      intro e ce hg
      split at hg
      · rename_i hs
        cases s with
        | some _ => cases hs
        | none => exact var_M_set hw hv hE fuel e x (by omega) hr ce hg _
      · cases hg
    cases cs with
    | core ce => exact target_M hw hv hE (fuel + 1) l x hN hr ce hg
    | @name _ _ y hy hy' hyR =>
      by_cases hyO : y ∈ O
      · have cs : SetE θ O R (.name y) := .name hy hy' hyR
        simp only [Gen.target] at hg
        have hl := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ y
        rw [hw] at hl
        split at hg
        · rename_i d ρ₀ hl'
          rw [hl] at hl'
          rcases hr.lookup hy with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨O₀, R₀, d', ρ₁, ρ₀', h1, h2, cd, r0, -⟩ |
            ⟨_, _, _, _, h1, -⟩ | ⟨O₀, R₀, d', ρ₁, ρ₀', h1, h2, cd, r0, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hx⟩ |
            ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1
            split at hg <;> first | (rw [den, h2]; exact target_M hw hv hE fuel _ x (by omega) r0 cd hg) | exact viaVar cs hg
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1
            split at hg <;> first | (rw [den, h2]; exact target_M_set fuel _ x (by omega) r0 cd hg) | exact viaVar cs hg
          all_goals first | exact absurd hx hyR | exact absurd hx.1 hyR
        · rename_i d ρ₀ hl'
          rw [hl] at hl'
          rcases hr.lookup hy with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps, _, _, _, h1, -, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, -, -, -, -, -, -, hx⟩ |
            ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, hx⟩ | ⟨_, _, -, -, hx⟩ | ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, hx⟩
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1
          · rw [hl'] at h1; cases h1; obtain ⟨_, _, _, _, _, hps, -⟩ := hb; exact absurd rfl hps
          · rw [hl'] at h1; cases h1
          all_goals first | exact absurd hx hyR | exact absurd hx.1 hyR
        · exact viaVar cs hg
      · exact target_M hw hv hE (fuel + 1) _ x hN hr (.name hy hy' hyO hyR) hg
    | nat | int | string =>
      simp only [Gen.target] at hg
      rw [lookup_eq, hw, (hr.lookup_op (by simp [reserved]) (by decide) (by decide)).1] at hg
      first | exact viaVar .nat hg | exact viaVar .int hg | exact viaVar .string hg
    | subset ca => unfold Gen.target at hg; exact viaVar (.subset ca) hg
    | seq ca => unfold Gen.target at hg; exact viaVar (.seq ca) hg
    | funSet ca cb => unfold Gen.target at hg; exact viaVar (.funSet ca cb) hg
    | product cs => unfold Gen.target at hg; exact viaVar (.product cs) hg
    | setBin ho ca cb =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl <;> (unfold Gen.target at hg; exact viaVar (.setBin (by simp) ca cb) hg)
    | ite cp ca cb => unfold Gen.target at hg; exact viaVar (.ite cp ca cb) hg
    | recordSet | filter | case => simp [Gen.target] at hg
    | unionMap h1 h2 c1 c2 => unfold Gen.target at hg; exact viaVar (.unionMap h1 h2 c1 c2) hg
    | unionEnum cbs => unfold Gen.target at hg; exact viaVar (.unionEnum cbs) hg
    | unionSet ca => unfold Gen.target at hg; exact viaVar (.unionSet ca) hg
    | domMap h1 h2 c1 c2 => unfold Gen.target at hg; exact viaVar (.domMap h1 h2 c1 c2) hg
    | domFcn cf => unfold Gen.target at hg; exact viaVar (.domFcn cf) hg
    | mapApp h1 h2 c1 c2 hs ca => unfold Gen.target at hg; exact viaVar (.mapApp h1 h2 c1 c2 hs ca) hg
    | tupleApp cbs ca => unfold Gen.target at hg; exact viaVar (.tupleApp cbs ca) hg
    | recApp cfs ca => unfold Gen.target at hg; exact viaVar (.recApp cfs ca) hg
    | exceptApp cf ck cc hpl ca => unfold Gen.target at hg; exact viaVar (.exceptApp cf ck cc hpl ca) hg
    | exceptAtApp cf ck ca => unfold Gen.target at hg; exact viaVar (.exceptAtApp cf ck ca) hg
    | letIn hx hR cd cb hcd =>
      simp only [Gen.target, List.isEmpty_nil, ↓reduceIte] at hg
      rw [den]; exact target_M_set fuel _ x (by omega) (.expr hx hR cd hr hr (.of_off hcd)) cb hg
    | letSet hx hR cd cb hcd =>
      simp only [Gen.target, List.isEmpty_nil, ↓reduceIte] at hg
      rw [den]; exact target_M_set fuel _ x (by omega) (.setExpr hx hR cd hr hr (.of_off hcd)) cb hg
    | @letOp _ _ y ps d body hx hps hp hpR hfo hsl cd cr cs cb hcd =>
      have e : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
      simp only [Gen.target, e, Bool.false_eq_true, ↓reduceIte] at hg
      rw [den, e]
      exact target_M_set fuel _ x (by omega)
        (.op hx hps hp hpR (ks := θ y) (kf := θ y) (fun _ h => ⟨h, h⟩) hfo hsl (.inl fun _ _ => rfl) (.mk cd cr cs) hr hr hcd) cb hg
    | @prime _ _ e ce =>
      simp only [Gen.target, Bool.and_eq_true, Option.isNone_iff_eq_none] at hg
      split at hg
      · rename_i hc
        obtain ⟨hs, -⟩ := hc
        cases s with
        | none => cases hs
        | some s0 =>
          have l := hr.lookup_op (show "'" ∈ reserved by simp [reserved]) (by decide) (by decide)
          rw [den, l.2]
          show M.prime (M.den ρ' e) _ = m x
          unfold prime
          simp only [mom, Bool.false_eq_true, ↓reduceIte]
          exact var_M_set hw hv hE fuel e x (by omega) hr ce hg _
      · cases hg
    | @call _ _ f args ho hargs hsets hnames hlam1 hlam2 hka hfR hna =>
      have cs : SetE θ O R (.op f args) := .call ho hargs hsets hnames hlam1 hlam2 hka hfR hna
      unfold Gen.target at hg
      split at hg
      next => cases hg
      next => rename_i he; cases he; exact absurd (hr.ops _ ho) (by simp [reserved])
      next => rename_i he; cases he
      next => rename_i he; cases he
      next =>
        rename_i he1 he2
        cases Nat.succ.inj he1; cases he2; exact viaVar cs hg
      next => cases hg

omit h hι hw in
/-- A variable means the moment's value of it. -/
theorem den_var {N O R} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {y : _root_.String}
    (ce : Core θ O R (.name y)) (hl : (ρ.lookup y <|> Δ.lookup y) = none) (hy : y ∈ w.vars) (mo : Moment U) :
    M.den ρ' (.name y) mo = mo.cur y := by
  cases ce with
  | name hy0 hy' _ _ =>
  rcases hr.lookup hy0 with ⟨-, h2, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1 | ⟨_, h1⟩ | ⟨_, h1⟩, -⟩ |
    ⟨_, _, _, _, _, _, _, h1, -⟩
  · have hb : y ≠ "BOOLEAN" := fun e => hv "BOOLEAN" (by simp) (e ▸ hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy'
    rw [den, h2]
    simp only [free]
    split <;> simp_all
  all_goals rw [hl] at h1; cases h1

omit hι in
/-- What ref finds `UNCHANGED v` keeps, `xs`, gives `v` its value: one
function `φ` of the moment's values, the same in every scope that
stands for ref's, and telling apart any two that differ on `xs`. -/
theorem leaves_val {n} {s : Option State} : ∀ fuel (ρ : Env) (v : Expr) (xs : List _root_.String),
    (Gen.mk (tie Oracle.exec w n) s).leaves fuel ρ v = some xs →
    ∃ φ : (_root_.String → U) → U, (∀ c1 c2, φ c1 = φ c2 → ∀ x ∈ xs, c1 x = c2 x) ∧
      ∀ {N O R} {ρ' : Scope U}, fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R v →
        ∀ mo, M.den ρ' v mo = φ mo.cur
  | 0, _, _, _, hg => by cases hg
  | fuel + 1, ρ, v, xs, hg => by
    unfold Gen.leaves at hg
    split at hg
    next => cases hg
    next =>
      rename_i n' y he
      cases he
      split at hg
      · rename_i hn
        rw [lookup_eq, hw] at hn
        split at hg
        · rename_i hc
          cases hg
          have hy : y ∈ w.vars := by simpa [tie_w] using hc
          refine ⟨fun c => c y, fun c1 c2 e x hx => ?_, fun _ hr ce mo => den_var hv hE hr ce hn hy mo⟩
          simp only [List.mem_singleton] at hx; subst hx; exact e
        · cases hg
      · rename_i d ρ₀ hlk
        obtain ⟨φ, hi, hφ⟩ := leaves_val fuel ρ₀ d xs hg
        refine ⟨φ, hi, fun hN hr ce mo => ?_⟩
        obtain ⟨O₀, R₀, ρ₀', r0, cd, e⟩ := name_expr hw hr ce hlk
        rw [e]
        exact hφ (by omega) r0 cd mo
      · rename_i d ρ₀ hlk
        obtain ⟨φ, hi, -⟩ := leaves_val fuel ρ₀ d xs hg
        exact ⟨φ, hi, fun _ hr ce => (name_op_nil hw hr ce hlk).elim⟩
      · cases hg
    next =>
      rename_i n' vs he
      cases he
      split at hg
      · simp only [Functor.map, Option.map_eq_some_iff] at hg
        obtain ⟨ls, hm, rfl⟩ := hg
        obtain ⟨hlen, hget⟩ := mapM_some_get hm
        have hφ := fun i (hi : i < vs.length) => leaves_val fuel _ vs[i] _ (hget i hi)
        let Φ := fun (i : Fin vs.length) => Classical.choose (hφ i i.2)
        refine ⟨fun c => M.op "<<>>" (List.ofFn fun i => Φ i c), fun c1 c2 e x hx => ?_, fun hN hr ce mo => ?_⟩
        · obtain ⟨li, hli, hxi⟩ := List.mem_flatten.1 hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hli
          have e' : Φ ⟨i, hlen ▸ hi⟩ c1 = Φ ⟨i, hlen ▸ hi⟩ c2 := by
            have e2 := congrArg (fun l => l[i]?) (tuple_inj h e)
            simpa [List.getElem?_ofFn, hlen ▸ hi] using e2
          exact (Classical.choose_spec (hφ i (hlen ▸ hi))).1 c1 c2 e' x hxi
        · have l := hr.lookup_core (o := "<<>>") (by decide)
          have cs := ce.args_inv (fun ho => hr.ops _ ho (reserved_of_core (by decide))) (by decide)
          rw [den_coreOp (by decide) l.2]
          congr 1
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp only [List.getElem_map, List.getElem_ofFn]
          have hi : i < vs.length := by simpa using h1
          exact (Classical.choose_spec (hφ i hi)).2 (by omega) hr (cs _ (List.getElem_mem hi)) mo
      · cases hg
    next =>
      rename_i n' f args _ he
      cases he
      split at hg
      · rename_i ps d ρ₀ hlk
        split at hg
        · rename_i hlen
          obtain ⟨φ, hi, hφ⟩ := leaves_val fuel _ d xs hg
          refine ⟨φ, hi, fun {N _ _ _} hN hr ce mo => ?_⟩
          rw [lookup_eq, hw] at hlk
          have hf := hr.op_free hlk
          obtain ⟨hargs, hlam, hka, hfR, hfs, hna⟩ := ce.call_inv hf
          rcases hr.lookup hf with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps', d', ρ₀', G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
          all_goals first | exact absurd hJ hfR | (rw [hlk] at h1; cases h1)
          obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka hna h2 hb
            (by simpa using hlen)
          rcases e with e | ⟨-, -, -, i, T, H, hc, hf, hvs⟩
          · rw [e]
            exact hφ (by omega) r1 (cd.core hfs) mo
          · -- recursive: the body's value is `φ` whatever the operator's meaning
            obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
            rw [hc]
            refine hf (i, _, mo) _ ?_
            rw [Nat.add_right_comm]; refine fixedAt_of fun G' hG' => ?_
            obtain ⟨_, r', e'⟩ := hvs N' (by omega) G' hG'
            rw [← e' mo]
            exact hφ (by omega) r' (cd.core hfs) mo
        · cases hg
      · cases hg
    next => cases hg

omit hι in
/-- Where `v` means the same at two moments, the variables ref finds
`UNCHANGED v` keeps are the same at both. -/
theorem leaves_den {n} {s : Option State} {fuel N O R} {ρ : Env} {ρ' : Scope U} {v : Expr}
    {xs : List _root_.String} (hN : fuel ≤ N) (hr : EnvRep M ι θ Δ w N O R ρ ρ') (ce : Core θ O R v)
    (hg : (Gen.mk (tie Oracle.exec w n) s).leaves fuel ρ v = some xs)
    (mo1 mo2 : Moment U) (e : M.den ρ' v mo1 = M.den ρ' v mo2) : ∀ x ∈ xs, mo1.cur x = mo2.cur x := by
  obtain ⟨φ, hi, hφ⟩ := leaves_val h hw hv hE fuel ρ v xs hg
  rw [hφ hN hr ce, hφ hN hr ce] at e
  exact hi _ _ e

omit hι hw hv hE in
/-- What `keep` adds to `t`, the current state's values of variables
the model's state keeps, are the model's. -/
theorem keep_part {cr : _root_.String → U} {n} {s0 : State} {m : _root_.String → U} (hs0 : CurRep M ι cr s0) {xs : List _root_.String}
    (hk : ∀ x ∈ xs, m x = cr x) :
    ∀ t t1, State.Ordered w.vars t → Part M ι t m →
      (Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs = some t1 →
      State.Ordered w.vars t1 ∧ t.Sub t1 ∧ Part M ι t1 m := by
  induction xs with
  | nil => intro t t1 ho hp hg; simp [Gen.keep, pure] at hg; subst hg; exact ⟨ho, .refl _, hp⟩
  | cons x xs ih =>
    intro t t1 ho hp hg
    unfold Gen.keep at hg
    rw [List.foldlM_cons] at hg
    have ih' := ih (fun y hy => hk y (.tail _ hy))
    by_cases hx : (t.lookup x).isSome
    · simp only [hx, ite_true] at hg
      exact ih' t t1 ho hp hg
    · simp only [hx, Bool.false_eq_true, ite_false] at hg
      have hxn : t.lookup x = none := by
        cases hq : t.lookup x with
        | none => rfl
        | some _ => simp [hq] at hx
      cases hu : s0.lookup x with
      | none => rw [hu] at hg; cases hg
      | some u =>
        rw [hu] at hg
        simp only [Option.bind_some] at hg
        split at hg
        · have r : Rep M ι u.canon (m x) := by
            have := hs0 _ _ hu
            rw [hk x (.head _)]
            exact rep_canon h this
          have ho2 := put_ordered_tie (O := Oracle.exec) (w := w) n (some s0) t x u.canon
          obtain ⟨a1, a2, a3⟩ := ih' _ t1 ho2 (part_put hp _ r) (by unfold Gen.keep; exact hg)
          refine ⟨a1, State.Sub.trans (Gen.sub_put _ ?_ hxn _) a2, a3⟩
          rw [show (Gen.mk (tie Oracle.exec w n) (some s0)).c.w = w from tie_w _ _ _]; exact ho
        · cases hg

/-- A condition keeps `t` where it holds of the model's state. -/
theorem guard_M {cr : _root_.String → U} {n O R} {s : Option State} {t : State} {m : _root_.String → U}
    (hst : StRep M ι (nextAt s t) (mom M cr s m)) {ρ : Env} {ρ' : Scope U}
    {N} (hN : n ≤ N) (hr : EnvRep M ι θ Δ w N O R ρ ρ') {e : Expr} (ce : Core θ O R e) (hh : M.holds (M.den ρ' e (mom M cr s m))) {ts}
    (hts : (do pure (if (← (Gen.mk (tie Oracle.exec w n) s).cond t ρ e) == some false then [] else [t]) :
      Ref.M (List State)) = .ok ts) : t ∈ ts := by
  cases hc : (Gen.mk (tie Oracle.exec w n) s).cond t ρ e with
  | error => rw [hc] at hts; cases hts
  | ok b =>
    rw [hc] at hts
    cases hts
    by_cases hb : b = some false
    · subst hb
      exfalso
      unfold Gen.cond at hc
      split at hc
      · rename_i b' hb'
        cases hc
        have r := ev_sound h hι hw hv hE hst hr hN ce (bind_asBool hb')
        exact absurd ((holds_of_rep r).1 hh) (by simp)
      · cases hc
      · cases hc
    · simp [hb]

/-- A condition ref decides is as the model has it. -/
theorem cond_M {cr : _root_.String → U} {n O R} {s : Option State} {t : State} {m : _root_.String → U}
    (hst : StRep M ι (nextAt s t) (mom M cr s m)) {ρ : Env} {ρ' : Scope U}
    {N} (hN : n ≤ N) (hr : EnvRep M ι θ Δ w N O R ρ ρ') {p : Expr} (cp : Core θ O R p) {b : Bool}
    (hc : (Gen.mk (tie Oracle.exec w n) s).cond t ρ p = .ok (some b)) :
    M.holds (M.den ρ' p (mom M cr s m)) ↔ b = true := by
  unfold Gen.cond at hc
  split at hc
  · rename_i b' hb'
    cases hc
    exact holds_of_rep (ev_sound h hι hw hv hE hst hr hN cp (bind_asBool hb'))
  all_goals cases hc

/-- `UNCHANGED v` where the model's state keeps `v`: what ref keeps of
the current state is the model's. -/
theorem keeps_M {cr : _root_.String → U} {n} {s0 t : State} {m : _root_.String → U} (hs0 : CurRep M ι cr s0)
    (ho : State.Ordered w.vars t) (hp : Part M ι t m) {fuel O R}
    {ρ : Env} {ρ' : Scope U} {N} (hN : n ≤ N) (hF : fuel ≤ N) (hr : EnvRep M ι θ Δ w N O R ρ ρ') {e v : Expr} {xs : List _root_.String}
    (ce : Core θ O R e) (hh : M.holds (M.den ρ' e (mom M cr (some s0) m))) (cv : Core θ O R v)
    (hlv : (Gen.mk (tie Oracle.exec w n) (some s0)).leaves fuel ρ v = some xs)
    (heq : M.den ρ' v { mom M cr (some s0) m with cur := m, primed := true } = M.den ρ' v (mom M cr (some s0) m)) {r}
    (hg : (do pure (if (← (Gen.mk (tie Oracle.exec w n) (some s0)).cond
        (((Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs).getD t) ρ e) == some false then []
        else [((Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs).getD t]) : Ref.M (List State)) = .ok r) :
    ∃ u ∈ r, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u := by
  have hk : ∀ x ∈ xs, m x = cr x :=
    leaves_den h hw hv hE hF hr cv hlv _ _ heq
  have hs : ∀ s1, some s0 = some s1 → CurRep M ι cr s1 := fun _ e => by cases e; exact hs0
  cases hkp : (Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs with
  | none =>
    rw [hkp] at hg
    exact ⟨t, guard_M h hι hw hv hE (stRep_part hs hp) hN hr ce hh hg, hp, .refl _, ho⟩
  | some t1 =>
    rw [hkp] at hg
    obtain ⟨o1, s1, p1⟩ := keep_part h hs0 hk t t1 ho hp hkp
    exact ⟨t1, guard_M h hι hw hv hE (stRep_part hs p1) hN hr ce hh hg, p1, s1, o1⟩

/-- Where no state ref lists extending `t` is the model's, `e` is FALSE
there, in every scope standing for ref's whose operators are expanded
`fuel` times past `n`. Through a recursive operator, FALSE in every
expansion, so the value its expansions fix (`fixedAt_of`). -/
theorem states_none {cr : _root_.String → U} (n : _root_.Nat) (s : Option State) (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    (m : _root_.String → U) :
    ∀ fuel t ρ e ts {N O R} {ρ' : Scope U}, n + fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
    State.Ordered w.vars t → Part M ι t m → (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ e = .ok ts →
    ¬ (∃ u ∈ ts, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u) → M.den ρ' e (mom M cr s m) = M.FALSE
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, _ => by cases hg
  | fuel + 1, t, ρ, e, ts, N, O, R, ρ', hN, hr, ce, ho, hp, hg, hno => by
    have hst := stRep_part hs hp
    -- `states_M`, of `fuel`
    have ihM : ∀ t ρ e ts {N O R} {ρ' : Scope U}, n + fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        State.Ordered w.vars t → Part M ι t m → (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ e = .ok ts →
        M.holds (M.den ρ' e (mom M cr s m)) → ∃ u ∈ ts, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u :=
      fun t ρ e ts _ _ _ _ hN hr ce ho hp hg hh => Classical.byContradiction fun hn => by
        rw [states_none n s hs m fuel t ρ e ts hN hr ce ho hp hg hn] at hh
        exact not_holds_false hh
    -- the same, from another state, as `A \cdot B` asks of its second action
    have ihM2 : ∀ (s' : Option State) (cr' : _root_.String → U), (∀ s0, s' = some s0 → CurRep M ι cr' s0) →
        ∀ (m' : _root_.String → U) t ρ e ts {N O R} {ρ' : Scope U}, n + fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
        State.Ordered w.vars t → Part M ι t m' → (Gen.mk (tie Oracle.exec w n) s').states fuel t ρ e = .ok ts →
        M.holds (M.den ρ' e (mom M cr' s' m')) → ∃ u ∈ ts, Part M ι u m' ∧ State.Sub t u ∧ State.Ordered w.vars u :=
      fun s' cr' hs' m' t ρ e ts _ _ _ _ hN hr ce ho hp hg hh => Classical.byContradiction fun hn => by
        rw [states_none n s' hs' m' fuel t ρ e ts hN hr ce ho hp hg hn] at hh
        exact not_holds_false hh
    have byHolds : ∀ {X : U}, M.IsBool X →
        (M.holds X → ∃ u ∈ ts, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u) → X = M.FALSE :=
      fun hb hx => hb.resolve_left fun e => hno (hx e)
    have guard : M.holds (M.den ρ' e (mom M cr s m)) →
        (do pure (if (← (Gen.mk (tie Oracle.exec w n) s).cond t ρ e) == some false then [] else [t]) :
          Ref.M (List State)) = .ok ts → ∃ u ∈ ts, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u :=
      fun hh hts => ⟨t, guard_M h hι hw hv hE hst (by omega) hr ce hh hts, hp, State.Sub.refl t, ho⟩
    -- a condition ref keeps `t` at: FALSE where `t` is not the model's
    have guardF : ∀ {r}, (do pure (if (← (Gen.mk (tie Oracle.exec w n) s).cond t ρ e) == some false then []
        else [t]) : Ref.M (List State)) = .ok r → (∀ u ∈ r, u ∈ ts) → M.den ρ' e (mom M cr s m) = M.FALSE := by
      intro r hts hsub
      cases hc : (Gen.mk (tie Oracle.exec w n) s).cond t ρ e with
      | error => rw [hc] at hts; cases hts
      | ok b =>
        rw [hc] at hts
        cases hts
        by_cases hb : b = some false
        · subst hb
          unfold Gen.cond at hc
          split at hc
          · rename_i b' hb'
            cases hc
            have r := ev_sound h hι hw hv hE hst hr (by omega) ce (bind_asBool hb')
            rw [r.2.2, ofVal_bool]
            rfl
          all_goals cases hc
        · exact absurd ⟨t, hsub t (by simp [hb]), hp, .refl _, ho⟩ hno
    unfold Gen.states at hg
    split at hg
    next f args =>
      split at hg
      next ps body ρf hl =>
        split at hg
        next hlen =>
          have hl' := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ f
          rw [hw, hl] at hl'
          have hf := hr.op_free hl'.symm
          obtain ⟨hargs, hlam, hka, hfR, hfs, hna⟩ := ce.call_inv hf
          rcases hr.lookup hf with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps', d', ρ₀', G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
          all_goals first | exact absurd hJ hfR | (rw [← hl'] at h1; cases h1)
          obtain ⟨_, _, _, cd, r1, e⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka hna h2 hb
            (by simpa using hlen)
          rcases e with e | ⟨-, -, -, i, T, H, hc, hf, hvs⟩
          · rw [e]
            exact states_none n s hs m fuel t _ body ts (by omega) r1 (cd.core hfs) ho hp hg hno
          · -- recursive: FALSE whatever the operator's meaning, so fixed FALSE
            obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
            rw [hc]
            refine hf (_, _) _ ?_
            rw [Nat.add_right_comm]; refine fixedAt_of fun G' hG' => ?_
            obtain ⟨_, r', e'⟩ := hvs N' (by omega) G' hG'
            rw [← e']
            exact states_none n s hs m fuel t _ body ts (by omega) r' (cd.core hfs) ho hp hg hno
        next => exact guardF hg fun _ hu => hu
      next => exact guardF hg fun _ hu => hu
      next hl =>
        dsimp only at hl
        split at hg
        next a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          refine byHolds (by rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]; exact isBool_conj) fun hh => ?_
          rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2] at hh
          obtain ⟨ha, hb⟩ := holds_conj.1 hh
          cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
          | error => rw [ha1] at hg; cases hg
          | ok la =>
            rw [ha1] at hg
            obtain ⟨u1, hu1, hp1, ht1, ho1⟩ := ihM t ρ a la (by omega) hr (cs a (by simp)) ho hp ha1 ha
            obtain ⟨lb, hlb, hsub⟩ := flatMapM_ok hg u1 hu1
            obtain ⟨u2, hu2, hp2, ht2, ho2⟩ := ihM u1 ρ b lb (by omega) hr (cs b (by simp)) ho1 hp1 hlb hb
            exact ⟨u2, hsub u2 hu2, hp2, ht1.trans ht2, ho2⟩
        next a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          refine byHolds (by rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]; exact isBool_disj) fun hh => ?_
          rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2] at hh
          cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
          | error => rw [ha1] at hg; cases hg
          | ok la =>
            cases hb1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ b with
            | error => rw [ha1, hb1] at hg; cases hg
            | ok lb =>
              rw [ha1, hb1] at hg; cases hg
              rcases holds_disj.1 hh with ha | hb
              · obtain ⟨u, hu, h'⟩ := ihM t ρ a la (by omega) hr (cs a (by simp)) ho hp ha1 ha
                exact ⟨u, List.mem_append_left _ hu, h'⟩
              · obtain ⟨u, hu, h'⟩ := ihM t ρ b lb (by omega) hr (cs b (by simp)) ho hp hb1 hb
                exact ⟨u, List.mem_append_right _ hu, h'⟩
        next a v =>
          dsimp only at hg
          obtain ⟨ca, cv⟩ := ce.act_inv (hr.not_op hw hl) (.inl rfl)
          have l := hr.lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
          refine byHolds (by rw [den, l.2]; exact isBool_disj) fun hh => ?_
          obtain ⟨f, r, hf, hrr, rfl⟩ := append2_ok hg
          have hh' := hh
          rw [den, l.2] at hh'
          change M.holds (M.disj (M.den ρ' a _) (M.eq (M.prime (M.den ρ' v) _) (M.den ρ' v _))) at hh'
          rcases holds_disj.1 hh' with ha | hu
          · obtain ⟨u, hu, h'⟩ := ihM t ρ a f (by omega) hr ca ho hp hf ha
            exact ⟨u, List.mem_append_left _ hu, h'⟩
          · rcases cv with cv | ⟨x, hx, rfl⟩
            rotate_left
            · -- a subscript `Nat`, `Int` or `STRING` has no variables: no leaves
              have hlv : ∀ s0, (Gen.mk (tie Oracle.exec w n) s0).leaves fuel ρ (.name x) = none := fun s0 => by
                have hx' : x = "Nat" ∨ x = "Int" ∨ x = "STRING" := by simpa using hx
                obtain ⟨l1, -⟩ := hr.lookup_op (o := x) (by rcases hx' with rfl | rfl | rfl <;> simp [reserved])
                  (by rcases hx' with rfl | rfl | rfl <;> decide) (by rcases hx' with rfl | rfl | rfl <;> decide)
                have hxv := hv x (by rcases hx' with rfl | rfl | rfl <;> simp)
                cases fuel with
                | zero => rfl
                | succ k => simp [Gen.leaves, lookup_eq, hw, l1, tie_w, hxv]
              cases s with
              | none => exact ⟨t, List.mem_append_right _ (guard_M h hι hw hv hE hst (by omega) hr ce hh hrr), hp, .refl _, ho⟩
              | some s0 =>
                rw [hlv] at hrr
                exact ⟨t, List.mem_append_right _ (guard_M h hι hw hv hE hst (by omega) hr ce hh hrr), hp, .refl _, ho⟩
            cases s with
            | none => exact ⟨t, List.mem_append_right _ (guard_M h hι hw hv hE hst (by omega) hr ce hh hrr), hp, .refl _, ho⟩
            | some s0 =>
              cases hlv : (Gen.mk (tie Oracle.exec w n) (some s0)).leaves fuel ρ v with
              | none =>
                rw [hlv] at hrr
                exact ⟨t, List.mem_append_right _ (guard_M h hι hw hv hE hst (by omega) hr ce hh hrr), hp, .refl _, ho⟩
              | some xs =>
                rw [hlv] at hrr
                have e := holds_eq.1 hu
                unfold prime at e
                simp only [mom, Bool.false_eq_true, ↓reduceIte] at e
                obtain ⟨u, hu', h'⟩ := keeps_M h hι hw hv hE (hs s0 rfl) ho hp (by omega) (by omega) hr ce hh cv hlv e hrr
                exact ⟨u, List.mem_append_right _ hu', h'⟩
        next a v =>
          dsimp only at hg
          have ca := (ce.act_inv (hr.not_op hw hl) (.inr rfl)).1
          have l := hr.lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
          refine byHolds (by rw [den, l.2]; exact isBool_conj) fun hh => ?_
          rw [den, l.2] at hh
          change M.holds (M.conj (M.den ρ' a _) _) at hh
          exact ihM t ρ a ts (by omega) hr ca ho hp hg (holds_conj.1 hh).1
        next p a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]
          change M.cond (M.den ρ' p (mom M cr s m)) (M.den ρ' a (mom M cr s m)) (M.den ρ' b (mom M cr s m)) = M.FALSE
          have ca := cs a (by simp)
          have cb := cs b (by simp)
          cases hc : (Gen.mk (tie Oracle.exec w n) s).cond t ρ p with
          | error => rw [hc] at hg; cases hg
          | ok c =>
            rw [hc] at hg
            cases c with
            | none =>
              cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
              | error => rw [ha1] at hg; cases hg
              | ok la =>
                cases hb1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ b with
                | error => rw [ha1, hb1] at hg; cases hg
                | ok lb =>
                  rw [ha1, hb1] at hg; cases hg
                  rw [states_none n s hs m fuel t ρ a la (by omega) hr ca ho hp ha1
                      fun ⟨u, hu, h'⟩ => hno ⟨u, List.mem_append_left _ hu, h'⟩,
                    states_none n s hs m fuel t ρ b lb (by omega) hr cb ho hp hb1
                      fun ⟨u, hu, h'⟩ => hno ⟨u, List.mem_append_right _ hu, h'⟩]
                  by_cases hP : M.holds (M.den ρ' p (mom M cr s m))
                  · rw [cond_pos hP]
                  · rw [cond_neg hP]
            | some c =>
              have hP := cond_M h hι hw hv hE hst (by omega) hr (cs p (by simp)) hc
              cases c
              · rw [cond_neg (fun x => by simpa using hP.1 x)]
                exact states_none n s hs m fuel t ρ b ts (by omega) hr cb ho hp hg hno
              · rw [cond_pos (hP.2 rfl)]
                exact states_none n s hs m fuel t ρ a ts (by omega) hr ca ho hp hg hno
        next l r =>
          dsimp only at hg
          have cs0 := fun hn => ce.eq_inv (hr.not_op hw hl) (.inl rfl) hn
          refine byHolds (by rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]; exact isBool_eq) fun hh => ?_
          split at hg
          next x hx =>
            have cs := cs0 (fun cl => cl.not_target hw hr hx)
            split at hg
            next => exact guard hh hg
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ r with
              | error => rw [he] at hg; cases hg
              | ok rv =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                split at hg
                next hgr =>
                  cases hg
                  have he' : (tie Oracle.exec w n).ev (nextAt s t) ρ r = .ok rv := he
                  have r1 : Rep M ι rv (M.den ρ' r (mom M cr s m)) := by
                    rcases cs with ⟨-, cr⟩ | ⟨-, cr⟩ | ⟨-, cr⟩ | ⟨-, cr⟩
                    · exact ev_sound h hι hw hv hE hst hr (by omega) cr he'
                    · rcases ev_set_sound h hι hw hv hE hst hr (by omega) cr he' with r1 | ⟨⟨L, rfl⟩, -⟩
                      · exact r1
                      · simp [Val.ground] at hgr
                    · rcases ev_fcn_sound h hι hw hv hE hst hr (by omega) cr he' with r1 | ⟨-, L, x, e, ρ₀, σ₀, rfl, -⟩
                      · exact r1
                      · simp [Val.ground] at hgr
                    · exact (ev_part_sound h hι hw hv hE hst hr (by omega) cr he').rep h (ground_of_canon rv (ev_canon he') hgr)
                  rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2] at hh
                  have e1 : M.den ρ' l (mom M cr s m) = M.den ρ' r (mom M cr s m) := holds_eq.1 hh
                  have e2 : M.den ρ' l (mom M cr s m) = m x := by
                    rcases cs with ⟨cl, -⟩ | ⟨cl, -⟩ | ⟨cl, -⟩ | ⟨cl, -⟩
                    · exact target_M hw hv hE fuel l x (by omega) hr cl hx
                    · exact target_M_set hw hv hE fuel l x (by omega) hr cl hx
                    · exact target_M hw hv hE fuel l x (by omega) hr (cl.core_of_target hw hr hx) hx
                    · exact (cl.not_target hw hr hx).elim
                  rw [e2] at e1
                  refine ⟨_, .head _, part_put hp _ (e1 ▸ r1), Gen.sub_put _ ?_ hxn _, put_ordered_tie _ _ _ _ _⟩
                  rw [show (Gen.mk (tie Oracle.exec w n) s).c.w = w from tie_w _ _ _]; exact ho
                next => cases hg
          next => exact guard hh hg
        next l S =>
          dsimp only at hg
          obtain ⟨cl, cS⟩ := ce.sub_inv (hr.not_op hw hl) rfl
          refine byHolds (by rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]; exact isBool_All) fun hh => ?_
          split at hg
          next x hx =>
            split at hg
            next => exact guard hh hg
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
              | error => rw [he] at hg; cases hg
              | ok SV =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                cases SV with
                | set vs =>
                  dsimp only at hg
                  split at hg
                  next =>
                    cases hg
                    have rS := ev_set_sound h hι hw hv hE hst hr (by omega) cS
                      (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok (.set vs) from he)
                    rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2] at hh
                    change M.holds (M.subset (M.den ρ' l (mom M cr s m)) (M.den ρ' S (mom M cr s m))) at hh
                    rw [target_M_set hw hv hE fuel l x (by omega) hr cl hx] at hh
                    obtain ⟨sub, hsub, rsub⟩ := rep_subset h rS.rep_of_set (fun z hz => holds_bAll.1 hh z hz)
                    refine ⟨_, List.mem_map_of_mem hsub, part_put hp _ rsub, Gen.sub_put _ ?_ hxn _,
                      put_ordered_tie _ _ _ _ _⟩
                    rw [show (Gen.mk (tie Oracle.exec w n) s).c.w = w from tie_w _ _ _]; exact ho
                  next => cases hg
                | _ => cases hg
          next => exact guard hh hg
        next l S =>
          dsimp only at hg
          have key := ce.set_inv (hr.not_op hw hl) rfl
          refine byHolds (by rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2]; exact isBool_mem h) fun hh => ?_
          split at hg
          next x hx =>
            obtain ⟨cl, cS⟩ := key.resolve_right fun cp => cp.not_target hw hr hx
            split at hg
            next => exact guard hh hg
            next hnone =>
              have hxn : t.lookup x = none := by
                cases hq : t.lookup x with
                | none => rfl
                | some _ => simp [hq] at hnone
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
              | error => rw [he] at hg; cases hg
              | ok SV =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                cases hset : asSet SV with
                | error => rw [hset] at hg; cases hg
                | ok vs =>
                  rw [hset] at hg
                  simp only at hg
                  split at hg
                  next =>
                    cases hg
                    have rS := ev_set_sound h hι hw hv hE hst hr (by omega) cS
                      (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok SV from he)
                    rw [asSet_ok hset] at rS
                    rw [den_coreOp (by decide) (hr.lookup_core (by decide)).2] at hh
                    change M.holds (M.mem (M.den ρ' l (mom M cr s m)) (M.den ρ' S (mom M cr s m))) at hh
                    rw [target_M hw hv hE fuel l x (by omega) hr cl hx] at hh
                    obtain ⟨v, hv', rv⟩ := rep_elem h rS.rep_of_set hh
                    refine ⟨_, List.mem_map_of_mem hv', part_put hp _ rv, Gen.sub_put _ ?_ hxn _,
                      put_ordered_tie _ _ _ _ _⟩
                    rw [show (Gen.mk (tie Oracle.exec w n) s).c.w = w from tie_w _ _ _]; exact ho
                  next => cases hg
          next => exact guard hh hg
        next v =>
          dsimp only at hg
          have cv := ce.args_inv (hr.not_op hw hl) (by decide) v (by simp)
          have l := hr.lookup_op (show "UNCHANGED" ∈ reserved by simp [reserved]) (by decide) (by decide)
          refine byHolds (by rw [den, l.2]; exact isBool_eq) fun hh => ?_
          cases s with
          | none => exact guard hh hg
          | some s0 =>
            cases hlv : (Gen.mk (tie Oracle.exec w n) (some s0)).leaves fuel ρ v with
            | none => rw [hlv] at hg; exact guard hh hg
            | some xs =>
              rw [hlv] at hg
              have hh' := hh
              rw [den, l.2] at hh'
              change M.holds (M.eq (M.prime (M.den ρ' v) _) (M.den ρ' v _)) at hh'
              have e := holds_eq.1 hh'
              unfold prime at e
              simp only [mom, Bool.false_eq_true, ↓reduceIte] at e
              exact keeps_M h hι hw hv hE (hs s0 rfl) ho hp (by omega) (by omega) hr ce hh cv hlv e hg
        next a b =>
          dsimp only at hg
          obtain ⟨-, ca, cb⟩ := ce.cdot_inv (hr.not_op hw hl) rfl
          have l := hr.lookup_op (show "\\cdot" ∈ reserved by simp [reserved]) (by decide) (by decide)
          have hden : ∀ m', M.den ρ' (.op "\\cdot" [a, b]) m' = M.ofProp (∃ t', M.holds (M.den ρ' a { cur := m'.cur, nxt := t' }) ∧
              M.holds (M.den ρ' b { cur := t', nxt := m'.nxt })) := fun m' => by rw [den, l.2]; rfl
          refine byHolds (by rw [hden]; exact isBool_ofProp) fun hh => ?_
          cases s with
          | none => exact guard hh hg
          | some s0 =>
            rw [hden, holds_ofProp] at hh
            obtain ⟨t', hA, hB⟩ := hh
            unfold Gen.cdotStates at hg
            dsimp only at hg
            cases hla : (Gen.mk (tie Oracle.exec w n) (some s0)).states fuel [] ρ a with
            | error => simp only [hla, bind, Except.bind] at hg; cases hg
            | ok la =>
              cases hms : fillStates (tie Oracle.exec w n) (some s0) false la with
              | error => simp only [hla, hms, bind, Except.bind] at hg; cases hg
              | ok ms =>
                simp only [hla, hms, bind, Except.bind] at hg
                obtain ⟨u1, hu1, hpu1, -, -⟩ := ihM2 (some s0) cr hs t' [] ρ a la (by omega) hr ca ordered_nil
                  (fun _ _ e => by cases e) hla hA
                obtain ⟨m1, hm1, hsub⟩ := (fillStates_lookup hms).2 u1 hu1
                obtain ⟨lb, hlb, hsb⟩ := flatMapM_ok hg m1 hm1
                obtain ⟨u, hu, hpu, hsu, hou⟩ := ihM2 (some m1) t' (fun _ e => by
                    cases e; exact fun x v e => hpu1 x v (hsub x v e)) m t ρ b lb (by omega) hr cb ho hp hlb hB
                exact ⟨u, hsb u hu, hpu, hsu, hou⟩
        next => exact guardF hg fun _ hu => hu
    next x S body =>
      cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
      | error => rw [he] at hg; cases hg
      | ok SV =>
        have hSne : S ≠ .name "$any" := by
          rintro rfl; exact hr.any_not_ok hw hv n _ _ (show (tie Oracle.exec w n).ev (nextAt s t) ρ _ = .ok SV from he)
        obtain ⟨hx, hR, cS, cb⟩ : x ∉ reserved ∧ x ∉ R ∧ SetE θ O R S ∧ Core θ O R body := by
          cases ce with
          | bind _ _ hx hR cS cb => exact ⟨hx, hR, .core cS, cb⟩
          | quant _ hx hR cS cb => exact ⟨hx, hR, cS, cb⟩
          | unbound => exact absurd rfl hSne
          | unread => exact absurd rfl hSne
        rw [he] at hg
        simp only [bind, Except.bind] at hg
        cases hset : asSet SV with
        | error => rw [hset] at hg; cases hg
        | ok vs =>
          rw [hset] at hg
          have rS := ev_set_sound h hι hw hv hE hst hr (by omega) cS
            (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok SV from he)
          rw [asSet_ok hset] at rS
          have hna : S ≠ .name "$any" := fun e => by have := SetE.not_any cS; subst e; simp at this
          refine byHolds ?_ fun hh => ?_
          · rw [den]
            all_goals first | exact hna | skip
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact isBool_Ex
          rw [den] at hh
          all_goals first | exact hna | skip
          simp only [Bool.false_eq_true, ↓reduceIte] at hh
          obtain ⟨u, hu, hB⟩ := holds_bEx.1 hh
          obtain ⟨v, hv', rv⟩ := rep_elem h rS.rep_of_set hu
          obtain ⟨r', hr', hsub⟩ := flatMapM_ok hg v hv'
          obtain ⟨u', hu', h'⟩ := ihM t _ body r' (by omega) (.val hx hR rv hr) cb ho hp hr' hB
          exact ⟨u', hsub u' hu', h'⟩
    next arms other =>
      obtain ⟨cp, ce', co⟩ : (∀ a ∈ arms, Core θ O R a.1) ∧ (∀ a ∈ arms, Core θ O R a.2) ∧ (∀ o ∈ other, Core θ O R o) := by
        cases ce with
        | case hp he ho => exact ⟨hp, he, ho⟩
      cases hgd : arms.mapM (fun (p, _) => (Gen.mk (tie Oracle.exec w n) s).cond t ρ p) with
      | error => rw [hgd] at hg; cases hg
      | ok gens =>
        rw [hgd] at hg
        obtain ⟨f, r, hf, hrr, rfl⟩ := append_ok hg
        obtain ⟨hlen, hget⟩ := mapM_ok_get hgd
        have agree : ∀ i (hi : i < arms.length), ∀ b, gens[i]'(hlen ▸ hi) = some b →
            (M.holds (M.den ρ' arms[i].1 (mom M cr s m)) ↔ b = true) := fun i hi b e =>
          cond_M (n := n) h hι hw hv hE hst (by omega) hr (cp _ (List.getElem_mem hi)) (by rw [← e]; exact hget i hi)
        -- an arm true of the model: ref takes it
        have arm : ∀ j (hj : j < arms.length), M.holds (M.den ρ' arms[j].1 (mom M cr s m)) →
            M.den ρ' arms[j].2 (mom M cr s m) = M.FALSE := by
          intro j hj hpj
          have hnf : (gens[j]'(hlen ▸ hj) == some false) = false := by
            cases e : gens[j]'(hlen ▸ hj) with
            | none => rfl
            | some b =>
              cases b
              · exact absurd ((agree j hj false e).1 hpj) (by simp)
              · rfl
          have hmem : arms[j].2 ∈ (arms.zip gens).filterMap fun ((_, a), b) =>
              if b == some false then none else some a := by
            refine List.mem_filterMap.2 ⟨(arms[j], gens[j]'(hlen ▸ hj)), ?_, by simp [hnf]⟩
            have hz : j < (arms.zip gens).length := by simp [hlen, hj]
            have := List.getElem_mem hz
            rwa [List.getElem_zip] at this
          obtain ⟨r', hr', hsub⟩ := flatMapM_ok hf _ hmem
          exact states_none n s hs m fuel t ρ _ r' (by omega) hr (ce' _ (List.getElem_mem hj)) ho hp hr'
            fun ⟨u, hu, h'⟩ => hno ⟨u, List.mem_append_left _ (hsub u hu), h'⟩
        have hlen' : (arms.map fun a => M.den ρ' a.1 (mom M cr s m)).length =
            (arms.map fun a => M.den ρ' a.2 (mom M cr s m)).length := by simp
        -- no arm true of the model: no guard ref finds TRUE
        have none_true : (∀ i (hi : i < arms.length), ¬ M.holds (M.den ρ' arms[i].1 (mom M cr s m))) →
            gens.contains (some true) = false := by
          intro hn
          cases hc : gens.contains (some true)
          · rfl
          · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.contains_iff_mem.1 hc)
            exact absurd ((agree i (hlen ▸ hi) true e).2 rfl) (hn i _)
        cases other with
        | none =>
          by_cases ht : ∃ i, ∃ hi : i < arms.length, M.holds (M.den ρ' arms[i].1 (mom M cr s m))
          · rw [den]
            simp only [denArms_eq, List.map_map, Function.comp_def]
            obtain ⟨j, hj, hpj, e⟩ := Case_arm h hlen' (by simpa using ht)
            rw [e]
            simp only [List.length_map] at hj
            simp only [List.getElem_map] at hpj ⊢
            exact arm j hj hpj
          · simp only [none_true (fun i hi hp => ht ⟨i, hi, hp⟩), Bool.false_eq_true, ite_false] at hrr
            exact guardF hrr fun _ hu => List.mem_append_right _ hu
        | some o =>
          rw [den]
          simp only [denArms_eq, List.map_map, Function.comp_def]
          by_cases ht : ∃ i, ∃ hi : i < arms.length, M.holds (M.den ρ' arms[i].1 (mom M cr s m))
          · obtain ⟨j, hj, hpj, e⟩ := CaseOther_arm h hlen' (by simpa using ht)
            rw [e]
            simp only [List.length_map] at hj
            simp only [List.getElem_map] at hpj ⊢
            exact arm j hj hpj
          · rw [CaseOther_none h hlen' (by simpa using fun i hi hp => ht ⟨i, hi, hp⟩)]
            simp only [none_true (fun i hi hp => ht ⟨i, hi, hp⟩), Bool.false_eq_true, ite_false] at hrr
            exact states_none n s hs m fuel t ρ o r (by omega) hr (co o rfl) ho hp hrr
              fun ⟨u, hu, h'⟩ => hno ⟨u, List.mem_append_right _ hu, h'⟩
    next x ps d body =>
      obtain ⟨O', R', ρ'', hr', cb, e⟩ := letIn_env hr ce
      rw [e]
      exact states_none n s hs m fuel t _ body ts (by omega) hr' cb ho hp hg hno
    next y =>
      split at hg
      · rename_i d ρ₀ hl
        obtain ⟨O₀, R₀, ρ₀', r0, cd, e⟩ := name_expr hw hr ce hl
        rw [e]
        exact states_none n s hs m fuel t ρ₀ d ts (by omega) r0 cd ho hp hg hno
      · rename_i d ρ₀ hl; exact (name_op_nil hw hr ce hl).elim
      · exact guardF hg fun _ hu => hu
    all_goals exact guardF hg fun _ hu => hu


/-- Every state the model allows extending `t`, ref lists one of: of
values whose meanings are the state's, extending `t`. -/
theorem states_M {cr : _root_.String → U} (n : _root_.Nat) (s : Option State) (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    (m : _root_.String → U) :
    ∀ fuel t ρ e ts {N O R} {ρ' : Scope U}, n + fuel ≤ N → EnvRep M ι θ Δ w N O R ρ ρ' → Core θ O R e →
    State.Ordered w.vars t → Part M ι t m → (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ e = .ok ts →
    M.holds (M.den ρ' e (mom M cr s m)) → ∃ u ∈ ts, Part M ι u m ∧ State.Sub t u ∧ State.Ordered w.vars u :=
  fun fuel t ρ e ts _ _ _ _ hN hr ce ho hp hg hh => Classical.byContradiction fun hn => by
    rw [states_none h hι hw hv hE n s hs m fuel t ρ e ts hN hr ce ho hp hg hn] at hh
    exact not_holds_false hh

/-- Every state the model allows, `e` an expression of the fragment, is
one `genStates` gives, of the variables: of ref's values, the model's
state its meaning. -/
theorem genStates_vars {cr : _root_.String → U} {n} {s : Option State} (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    {m : _root_.String → U} {N O R} {ρ : Env} {ρ' : Scope U} (hN : n + 1000 ≤ N)
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') {e : Expr} (ce : Core θ O R e) (hh : M.holds (M.den ρ' e (mom M cr s m)))
    {us} (hg : genStates (tie Oracle.exec w n) s ρ e = .ok us) :
    ∃ u ∈ us, StateOk M ι w.vars u ∧ ∀ x ∈ w.vars, m x = ((u.lookup x).map (M.ofVal ι)).getD M.default := by
  unfold genStates at hg
  cases hts : (Gen.mk (tie Oracle.exec w n) s).states 1000 [] ρ e with
  | error => rw [hts] at hg; cases hg
  | ok ts =>
    rw [hts] at hg
    obtain ⟨u, hu, hpu, -, hou⟩ :=
      states_M h hι hw hv hE n s hs m 1000 [] ρ e ts hN hr ce ordered_nil (fun _ _ e => by cases e) hts hh
    obtain ⟨hlen, hi⟩ := mapM_ok_get hg
    obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.1 hu
    have hr' := hi i hi'
    unfold fillState at hr'
    rw [tie_w] at hr'
    obtain ⟨hr1, hr2⟩ := mapM_lookup (u := ts[i]) (fun x y hf => by
      split at hf
      · cases hf; exact ⟨by assumption, rfl⟩
      · simp at hf
      · cases hf) hr'
    have hus : us[i]'(by omega) = ts[i] := by rw [hr1]; exact hou.symm
    refine ⟨ts[i], hus ▸ List.getElem_mem _, fun p hp => ?_, fun x hx => ?_⟩
    · have hp' := hp
      rw [hou] at hp'
      obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hp'
      cases hl : ts[i].lookup y with
      | none => rw [hl] at e; cases e
      | some v =>
        rw [hl] at e
        cases e
        exact ⟨hy, (hpu y v hl).1, (hpu y v hl).2.1⟩
    · obtain ⟨v, hl⟩ := Option.isSome_iff_exists.1 (hr2 x hx)
      rw [hl]
      exact (hpu x v hl).2.2

/-- Every state the model allows, `e` an expression of the fragment, is
one `genStates` gives: of ref's values, the model's state its meaning. -/
theorem genStates_M {cr : _root_.String → U} {n} {s : Option State} (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    {m : _root_.String → U} (hm : ∀ x ∉ w.vars, m x = M.default) {N O R} {ρ : Env} {ρ' : Scope U}
    (hN : n + 1000 ≤ N) (hr : EnvRep M ι θ Δ w N O R ρ ρ') {e : Expr} (ce : Core θ O R e) (hh : M.holds (M.den ρ' e (mom M cr s m)))
    {us} (hg : genStates (tie Oracle.exec w n) s ρ e = .ok us) :
    ∃ u ∈ us, StateOk M ι w.vars u ∧ m = fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default := by
  obtain ⟨u, hu, hok, hx⟩ := genStates_vars h hι hw hv hE hs hN hr ce hh hg
  refine ⟨u, hu, hok, funext fun x => ?_⟩
  by_cases hxv : x ∈ w.vars
  · exact hx x hxv
  · rw [hm x hxv, stateOk_none hok hxv]; rfl

end

/-! ## The states ref finds, in every model

Each state ref enumerates, an initial predicate or an action of the
fragment allows from a state whose values every model has (`StateOk`), has
values every model has too (`genStates_ok`): nothing kept unevaluated, and
no function that maps one element of a model twice (`Wf`). A value ref
gives a variable is the value of an expression of the fragment
(`ev_sound`), an element or subset of one, or the current state's. -/

/-- The variables `t` gives, each a value every model has. -/
def PartOk (M : Model U) (ι : _root_.String → U) (t : State) : Prop :=
  ∀ x v, t.lookup x = some v → Ground v ∧ M.Wf ι v

/-- The model's state of `t`'s values. -/
noncomputable def stateOf (M : Model U) (ι : _root_.String → U) (t : State) : _root_.String → U :=
  fun x => ((t.lookup x).map (M.ofVal ι)).getD M.default

theorem PartOk.part {ι : _root_.String → U} {t : State} (hp : PartOk M ι t) : Part M ι t (stateOf M ι t) :=
  fun x v e => ⟨(hp x v e).1, (hp x v e).2, by simp [stateOf, e]⟩

theorem PartOk.put {ι : _root_.String → U} {t : State} (hp : PartOk M ι t) (g : Gen) {x v}
    (gv : Ground v) (wv : M.Wf ι v) : PartOk M ι (g.put t x v) := by
  intro y u e
  rw [g.put_lookup] at e
  split at e
  · split at e
    · cases e; exact ⟨gv, wv⟩
    · exact hp y u e
  · cases e

theorem mem_sublists : ∀ {l sub : List Val}, sub ∈ sublists l → ∀ a ∈ sub, a ∈ l
  | [], sub, h, a, ha => by simp [sublists] at h; subst h; cases ha
  | v :: l, sub, h, a, ha => by
    have hs : sublists (v :: l) = sublists l ++ (sublists l).map (v :: ·) := by simp [sublists]
    rw [hs, List.mem_append] at h
    rcases h with h | h
    · exact .tail _ (mem_sublists h a ha)
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact .head _
      · exact .tail _ (mem_sublists hs' a ha)

section
variable (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {Δ' : Scope U}
  {w : World} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars)
  (hE : EnabledOk M ι θ Δ w)
include h hι hw hv hE

omit hι hw hv hE in
theorem keep_ok {cr : _root_.String → U} {g : Gen} {s0 t t1 : State} (hs0 : CurRep M ι cr s0) :
    ∀ {xs : List _root_.String}, g.keep s0 t xs = some t1 → PartOk M ι t → PartOk M ι t1
  | [], e, hp => by cases e; exact hp
  | x :: xs, e, hp => by
    unfold Gen.keep at e
    rw [List.foldlM_cons] at e
    by_cases hx : (t.lookup x).isSome
    · simp only [hx, ite_true] at e
      exact keep_ok hs0 (xs := xs) (by unfold Gen.keep; exact e) hp
    · simp only [hx, Bool.false_eq_true, ite_false] at e
      cases hu : s0.lookup x with
      | none => rw [hu] at e; cases e
      | some u =>
        rw [hu] at e
        simp only [Option.bind_some] at e
        split at e
        · have r := rep_canon h (hs0 _ _ hu)
          exact keep_ok hs0 (xs := xs) (by unfold Gen.keep; exact e) (hp.put g r.1 r.2.1)
        · cases e

omit h hι hw hv hE in
theorem guard_ok {c : Ref.M (Option Bool)} {t : State} {ts}
    (hts : (do pure (if (← c) == some false then [] else [t]) : Ref.M (List State)) = .ok ts)
    (hp : PartOk M ι t) : ∀ u ∈ ts, PartOk M ι u := by
  cases hc : c with
  | error => rw [hc] at hts; cases hts
  | ok b =>
    rw [hc] at hts; cases hts
    intro u hu
    split at hu
    · cases hu
    · rw [List.mem_singleton.1 hu]; exact hp

/-- Each state ref lists extending `t`, of values every model has, has
values every model has. -/
theorem states_ok {cr : _root_.String → U} (n : _root_.Nat) (s : Option State) (hs : ∀ s0, s = some s0 → CurRep M ι cr s0) :
    ∀ fuel t ρ e ts {O R} {ρ' : Scope U}, EnvRep M ι θ Δ w n O R ρ ρ' → Core θ O R e →
    PartOk M ι t → (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ e = .ok ts → ∀ u ∈ ts, PartOk M ι u
  | 0, _, _, _, _, _, _, _, _, _, _, hg => by cases hg
  | fuel + 1, t, ρ, e, ts, O, R, ρ', hr, ce, hp, hg => by
    have hst := stRep_part hs hp.part
    have guard : (do pure (if (← (Gen.mk (tie Oracle.exec w n) s).cond t ρ e) == some false then [] else [t]) :
        Ref.M (List State)) = .ok ts → ∀ u ∈ ts, PartOk M ι u := fun hts => guard_ok hts hp
    unfold Gen.states at hg
    split at hg
    next f args =>
      split at hg
      next ps body ρf hl =>
        split at hg
        next hlen =>
          have hl' := lookup_eq (O := Oracle.exec) (w := w) (n := n) ρ f
          rw [hw, hl] at hl'
          have hf := hr.op_free hl'.symm
          obtain ⟨hargs, hlam, hka, hfR, hfs, hna⟩ := ce.call_inv hf
          rcases hr.lookup hf with ⟨h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
            ⟨ps', d', ρ₀', G, h1, h2, hb, -⟩ | ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
            ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, -, -, hJ⟩ | ⟨_, _, _, _, _, _, _, h1, -⟩
          all_goals first | exact absurd hJ hfR | (rw [← hl'] at h1; cases h1)
          obtain ⟨_, _, _, cd, r1, -⟩ := hr.callBound (O' := Oracle.exec) (n := n) hw hargs hlam hka hna h2 hb
            (by simpa using hlen)
          exact states_ok n s hs fuel t _ body ts r1 (cd.core hfs) hp hg
        next => exact guard hg
      next => exact guard hg
      next hl =>
        dsimp only at hl
        split at hg
        next a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
          | error => rw [ha1] at hg; cases hg
          | ok la =>
            rw [ha1] at hg
            intro u hu
            obtain ⟨u1, hu1, lb, hlb, hu⟩ := flatMapM_mem hg u hu
            exact states_ok n s hs fuel u1 ρ b lb hr (cs b (by simp))
              (states_ok n s hs fuel t ρ a la hr (cs a (by simp)) hp ha1 u1 hu1) hlb u hu
        next a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
          | error => rw [ha1] at hg; cases hg
          | ok la =>
            cases hb1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ b with
            | error => rw [ha1, hb1] at hg; cases hg
            | ok lb =>
              rw [ha1, hb1] at hg; cases hg
              intro u hu
              rcases List.mem_append.1 hu with hu | hu
              · exact states_ok n s hs fuel t ρ a la hr (cs a (by simp)) hp ha1 u hu
              · exact states_ok n s hs fuel t ρ b lb hr (cs b (by simp)) hp hb1 u hu
        next a v =>
          dsimp only at hg
          obtain ⟨ca, cv⟩ := ce.act_inv (hr.not_op hw hl) (.inl rfl)
          obtain ⟨f, r, hf, hrr, rfl⟩ := append2_ok hg
          intro u hu
          rcases List.mem_append.1 hu with hu | hu
          · exact states_ok n s hs fuel t ρ a f hr ca hp hf u hu
          · revert hrr
            split
            next s0 xs _ =>
              intro hrr
              cases hk : (Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs with
              | none => rw [hk] at hrr; exact guard_ok hrr hp u hu
              | some t1 =>
                rw [hk] at hrr
                exact guard_ok hrr (keep_ok h (hs s0 rfl) hk hp) u hu
            next => intro hrr; exact guard_ok hrr hp u hu
        next a v =>
          dsimp only at hg
          have ca := (ce.act_inv (hr.not_op hw hl) (.inr rfl)).1
          exact states_ok n s hs fuel t ρ a ts hr ca hp hg
        next p a b =>
          dsimp only at hg
          have cs := ce.args_inv (hr.not_op hw hl) (by decide)
          have ca := cs a (by simp)
          have cb := cs b (by simp)
          cases hc : (Gen.mk (tie Oracle.exec w n) s).cond t ρ p with
          | error => rw [hc] at hg; cases hg
          | ok c =>
            rw [hc] at hg
            cases c with
            | none =>
              cases ha1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ a with
              | error => rw [ha1] at hg; cases hg
              | ok la =>
                cases hb1 : (Gen.mk (tie Oracle.exec w n) s).states fuel t ρ b with
                | error => rw [ha1, hb1] at hg; cases hg
                | ok lb =>
                  rw [ha1, hb1] at hg; cases hg
                  intro u hu
                  rcases List.mem_append.1 hu with hu | hu
                  · exact states_ok n s hs fuel t ρ a la hr ca hp ha1 u hu
                  · exact states_ok n s hs fuel t ρ b lb hr cb hp hb1 u hu
            | some c =>
              cases c
              · exact states_ok n s hs fuel t ρ b ts hr cb hp hg
              · exact states_ok n s hs fuel t ρ a ts hr ca hp hg
        next l r =>
          dsimp only at hg
          have cs0 := fun hn => ce.eq_inv (hr.not_op hw hl) (.inl rfl) hn
          split at hg
          next x hx =>
            have cs := cs0 (fun cl => cl.not_target hw hr hx)
            split at hg
            next => exact guard hg
            next hnone =>
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ r with
              | error => rw [he] at hg; cases hg
              | ok rv =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                split at hg
                next hgr =>
                  cases hg
                  have he' : (tie Oracle.exec w n).ev (nextAt s t) ρ r = .ok rv := he
                  have r1 : Rep M ι rv (M.den ρ' r (mom M cr s (stateOf M ι t))) := by
                    rcases cs with ⟨-, cr⟩ | ⟨-, cr⟩ | ⟨-, cr⟩ | ⟨-, cr⟩
                    · exact ev_sound h hι hw hv hE hst hr (Nat.le_refl _) cr he'
                    · rcases ev_set_sound h hι hw hv hE hst hr (Nat.le_refl _) cr he' with r1 | ⟨⟨L, rfl⟩, -⟩
                      · exact r1
                      · simp [Val.ground] at hgr
                    · rcases ev_fcn_sound h hι hw hv hE hst hr (Nat.le_refl _) cr he' with r1 | ⟨-, L, x, e, ρ₀, σ₀, rfl, -⟩
                      · exact r1
                      · simp [Val.ground] at hgr
                    · exact (ev_part_sound h hι hw hv hE hst hr (Nat.le_refl _) cr he').rep h (ground_of_canon rv (ev_canon he') hgr)
                  intro u hu
                  rw [List.mem_singleton.1 hu]
                  exact hp.put _ r1.1 r1.2.1
                next => cases hg
          next => exact guard hg
        next l S =>
          dsimp only at hg
          obtain ⟨cl, cS⟩ := ce.sub_inv (hr.not_op hw hl) rfl
          split at hg
          next x hx =>
            split at hg
            next => exact guard hg
            next hnone =>
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
              | error => rw [he] at hg; cases hg
              | ok SV =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                cases SV with
                | set vs =>
                  dsimp only at hg
                  split at hg
                  next =>
                    cases hg
                    have rS := (ev_set_sound h hι hw hv hE hst hr (Nat.le_refl _) cS
                      (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok (.set vs) from he)).rep_of_set
                    obtain ⟨g0, wS, -⟩ := rS
                    have gS : ∀ a ∈ vs, Ground a := by cases g0 with | set hg => exact hg
                    intro u hu
                    obtain ⟨sub, hsub, rfl⟩ := List.mem_map.1 hu
                    have r : Rep M ι (Val.set sub) (M.ofVal ι (Val.set sub)) :=
                      ⟨.set fun a ha => gS a (mem_sublists hsub a ha),
                        wf_set.2 fun a ha => wf_set.1 wS a (mem_sublists hsub a ha), rfl⟩
                    have r' := rep_canon h r
                    exact hp.put _ r'.1 r'.2.1
                  next => cases hg
                | _ => cases hg
          next => exact guard hg
        next l S =>
          dsimp only at hg
          have key := ce.set_inv (hr.not_op hw hl) rfl
          split at hg
          next x hx =>
            obtain ⟨cl, cS⟩ := key.resolve_right fun cp => cp.not_target hw hr hx
            split at hg
            next => exact guard hg
            next hnone =>
              cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
              | error => rw [he] at hg; cases hg
              | ok SV =>
                rw [he] at hg
                simp only [bind, Except.bind] at hg
                cases hset : asSet SV with
                | error => rw [hset] at hg; cases hg
                | ok vs =>
                  rw [hset] at hg
                  simp only at hg
                  split at hg
                  next =>
                    cases hg
                    have rS := ev_set_sound h hι hw hv hE hst hr (Nat.le_refl _) cS
                      (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok SV from he)
                    rw [asSet_ok hset] at rS
                    obtain ⟨g0, wS, -⟩ := rS.rep_of_set
                    have gS : ∀ a ∈ vs, Ground a := by cases g0 with | set hg => exact hg
                    intro u hu
                    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hu
                    exact hp.put _ (gS v hv') (wf_set.1 wS v hv')
                  next => cases hg
          next => exact guard hg
        next v =>
          dsimp only at hg
          revert hg
          split
          next s0 xs _ =>
            intro hg u hu
            cases hk : (Gen.mk (tie Oracle.exec w n) (some s0)).keep s0 t xs with
            | none => rw [hk] at hg; exact guard_ok hg hp u hu
            | some t1 =>
              rw [hk] at hg
              exact guard_ok hg (keep_ok h (hs s0 rfl) hk hp) u hu
          next => intro hg; exact guard hg
        next a b =>
          dsimp only at hg
          obtain ⟨-, ca, cb⟩ := ce.cdot_inv (hr.not_op hw hl) rfl
          cases s with
          | none => exact guard hg
          | some s0 =>
            unfold Gen.cdotStates at hg
            dsimp only at hg
            cases hla : (Gen.mk (tie Oracle.exec w n) (some s0)).states fuel [] ρ a with
            | error => simp only [hla, bind, Except.bind] at hg; cases hg
            | ok la =>
              cases hms : fillStates (tie Oracle.exec w n) (some s0) false la with
              | error => simp only [hla, hms, bind, Except.bind] at hg; cases hg
              | ok ms =>
                simp only [hla, hms, bind, Except.bind] at hg
                intro u hu
                obtain ⟨m1, hm1, lb, hlb, hu'⟩ := flatMapM_mem hg u hu
                obtain ⟨u1, hu1, hsub⟩ := (fillStates_lookup hms).1 m1 hm1
                have hp1 : PartOk M ι m1 := fun x v e =>
                  states_ok n (some s0) hs fuel [] ρ a la hr ca (fun _ _ e => by cases e) hla u1 hu1 x v (hsub x v e)
                exact states_ok (cr := stateOf M ι m1) n (some m1) (fun _ e => by cases e; exact hp1.part) fuel t ρ b lb hr cb hp
                  hlb u hu'
        next => exact guard hg
    next x S body =>
      cases he : (Gen.mk (tie Oracle.exec w n) s).eval t ρ S with
      | error => rw [he] at hg; cases hg
      | ok SV =>
        have hSne : S ≠ .name "$any" := by
          rintro rfl; exact hr.any_not_ok hw hv n _ _ (show (tie Oracle.exec w n).ev (nextAt s t) ρ _ = .ok SV from he)
        obtain ⟨hx, hR, cS, cb⟩ : x ∉ reserved ∧ x ∉ R ∧ SetE θ O R S ∧ Core θ O R body := by
          cases ce with
          | bind _ _ hx hR cS cb => exact ⟨hx, hR, .core cS, cb⟩
          | quant _ hx hR cS cb => exact ⟨hx, hR, cS, cb⟩
          | unbound => exact absurd rfl hSne
          | unread => exact absurd rfl hSne
        rw [he] at hg
        simp only [bind, Except.bind] at hg
        cases hset : asSet SV with
        | error => rw [hset] at hg; cases hg
        | ok vs =>
          rw [hset] at hg
          have rS := ev_set_sound h hι hw hv hE hst hr (Nat.le_refl _) cS
            (show (tie Oracle.exec w n).ev (nextAt s t) ρ S = .ok SV from he)
          rw [asSet_ok hset] at rS
          obtain ⟨g0, wS, -⟩ := rS.rep_of_set
          have gS : ∀ a ∈ vs, Ground a := by cases g0 with | set hg => exact hg
          intro u hu
          obtain ⟨v, hv', r', hr', hu⟩ := flatMapM_mem hg u hu
          exact states_ok n s hs fuel t _ body r' (.val hx hR ⟨gS v hv', wf_set.1 wS v hv', rfl⟩ hr) cb hp hr' u hu
    next arms other =>
      obtain ⟨cp, ce', co⟩ : (∀ a ∈ arms, Core θ O R a.1) ∧ (∀ a ∈ arms, Core θ O R a.2) ∧ (∀ o ∈ other, Core θ O R o) := by
        cases ce with
        | case hp he ho => exact ⟨hp, he, ho⟩
      cases hgd : arms.mapM (fun (p, _) => (Gen.mk (tie Oracle.exec w n) s).cond t ρ p) with
      | error => rw [hgd] at hg; cases hg
      | ok gens =>
        rw [hgd] at hg
        obtain ⟨f, r, hf, hrr, rfl⟩ := append_ok hg
        intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, ha, r', hr', hu⟩ := flatMapM_mem hf u hu
          obtain ⟨⟨⟨p, a'⟩, b⟩, hz, e⟩ := List.mem_filterMap.1 ha
          have ha' : (p, a') ∈ arms := (List.of_mem_zip hz).1
          have : a' = a := by dsimp only at e; split at e <;> cases e; rfl
          subst this
          exact states_ok n s hs fuel t ρ a' r' hr (ce' _ ha') hp hr' u hu
        · revert hrr
          split
          · intro hrr; cases hrr; cases hu
          · split
            · rename_i o
              intro hrr
              exact states_ok n s hs fuel t ρ o r hr (co o rfl) hp hrr u hu
            · intro hrr; exact guard_ok hrr hp u hu
    next x ps d body =>
      obtain ⟨O', R', ρ'', hr', cb, -⟩ := letIn_env hr ce
      exact states_ok n s hs fuel t _ body ts hr' cb hp hg
    next y =>
      split at hg
      · rename_i d ρ₀ hl
        obtain ⟨O₀, R₀, ρ₀', r0, cd, -⟩ := name_expr hw hr ce hl
        exact states_ok n s hs fuel t ρ₀ d ts r0 cd hp hg
      · rename_i d ρ₀ hl; exact (name_op_nil hw hr ce hl).elim
      · exact guard hg
    all_goals exact guard hg


/-- Each state `genStates` gives, of an expression of the fragment from a
state whose values every model has, has values every model has. -/
theorem genStates_ok {cr : _root_.String → U} {n O R} {s : Option State} (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w n O R ρ ρ') {e : Expr} (ce : Core θ O R e) {any us}
    (hg : genStates (tie Oracle.exec w n) s ρ e any = .ok us) : ∀ u ∈ us, StateOk M ι w.vars u := by
  unfold genStates at hg
  cases hts : (Gen.mk (tie Oracle.exec w n) s).states 1000 [] ρ e with
  | error => rw [hts] at hg; cases hg
  | ok ts =>
    rw [hts] at hg
    have pt := states_ok h hι hw hv hE n s hs 1000 [] ρ e ts hr ce (fun _ _ e => by cases e) hts
    intro u hu
    obtain ⟨t, ht, hu⟩ := mapM_mem hg u hu
    unfold fillState at hu
    rw [tie_w] at hu
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mapM_mem hu p hp
    split at hpx
    · rename_i v hl
      cases hpx; exact ⟨hx, pt t ht x v hl⟩
    · rename_i v _ hl
      split at hpx
      · cases hpx
        cases s with
        | none => cases hl
        | some s0 =>
          have := hs s0 rfl _ _ (by simpa using hl)
          exact ⟨hx, this.1, this.2.1⟩
      · cases hpx
    · cases hpx


/-- So does each state `ref model` lists as one the action or initial
predicate may give. -/
theorem candidates_ok {cr : _root_.String → U} {md : Ref.Model} {n O R} (hc : md.c = tie Oracle.exec w n) (hu : md.univ = none)
    {s : Option State} (hs : ∀ s0, s = some s0 → CurRep M ι cr s0)
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w n O R ρ ρ') {e : Expr} (ce : Core θ O R e) {cs}
    (hcs : md.candidates s (e, ρ) = .ok cs) : ∀ t ∈ cs, StateOk M ι w.vars t := by
  unfold Model.candidates at hcs
  rw [hu] at hcs
  simp only [bind, Except.bind] at hcs
  cases hg : genStates md.c s ρ e with
  | error e => rw [hg] at hcs; cases e <;> cases hcs
  | ok gs =>
    rw [hg] at hcs
    rw [hc] at hg
    by_cases hp : (!gs.all (State.plain md.c.w.vars)) = true
    · simp [hp, unknown] at hcs
    · simp [hp, pure, Except.pure] at hcs
      subst hcs
      exact genStates_ok h hι hw hv hE hs hr ce hg

end

theorem mapM_ok_of {α β} {f g : α → Ref.M β} (hfg : ∀ a b, f a = .ok b → g a = .ok b) :
    ∀ {l : List α} {r}, l.mapM f = .ok r → l.mapM g = .ok r
  | [], _, h => h
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h ⊢
    cases hf : f a with
    | error => rw [hf] at h; cases h
    | ok b =>
      rw [hf] at h; rw [hfg a b hf]
      cases hl : l.mapM f with
      | error => rw [hl] at h; cases h
      | ok bs => rw [hl] at h; simp only [mapM_ok_of hfg hl]; exact h

/-- Where each state `e` enumerates gives each variable, leaving none
open as in the current state gives the same states. -/
theorem genStates_any {c : Ctx} {s ρ e us} (h : genStates c s ρ e = .ok us) :
    genStates c s ρ e (any := true) = .ok us := by
  unfold genStates at h ⊢
  simp only [bind, Except.bind] at h ⊢
  cases hts : (Gen.mk c s).states 1000 [] ρ e with
  | error => simp only [hts] at h; cases h
  | ok ts =>
    simp only [hts] at h ⊢
    exact mapM_ok_of (fun t r ht => mapM_ok_of (fun x p hx => by
      revert hx; split <;> simp [unknown, throw, throwThe, MonadExceptOf.throw]) ht) h

/-! ## `ENABLED`'s oracle, transferred

`ENABLED A` is answered by the world's `enabled` (`w.enabled`), which `mkModel` sets to `enabledAt (tie Oracle.exec w₀ k)`:
the search in a different world, `w₀`, the oracle removed (`World.Blind`), at a constant depth `k`. `eval_rep`'s induction
on depth is in the one world `w`. Here is what carries it over:

* `EnvRep.blind`: what `w` has names stand for, `w₀` has them stand for (`FcnRep`, the one part of `EnvRep` that reads
  the world, is `app`'s answers, which `app_blind_ok` carries from `w₀` to `w`).
* `enabled_rep`: where ref answers `ENABLED A` from `s` with no universe (`enabledBy`), `A` of the fragment with names
  bound as `EnvRep` has them, it answers as every model does: some next state, of any values, `A` allows from `s`.
* `enabledOk_oracle`: where `w.enabled` is `enabledAt (tie Oracle.exec w₀ k)`, `ev`'s `ENABLED A` is what `den` has
  `ENABLED A` mean (`EnabledOk`). `Kinds.flat` makes the depth of an environment immaterial (`EnvRep.raise`), so
  that the search's depth, `k + 1000`, need not be the evaluation's.
-/

/-- A function ref keeps unevaluated stands for the same function in a world with no oracle: it has fewer answers there. -/
theorem FcnRep.blind {ι : _root_.String → U} {w₀ w : World} (hb : w₀.Blind w) {N : _root_.Nat} {L : Val} {F : U}
    (hf : FcnRep M ι w N L F) : FcnRep M ι w₀ N L F :=
  fun k hk a A r ca ra e => hf k hk a A r ca ra (app_blind_ok hb e)

/-- Names bound to what they stand for in `w` are bound to it in `w₀`, the oracle removed: at the depth that `w`'s answer to
`ENABLED` shifts them to (`Kinds.shift`), which `w₀`, with no answer, does not. -/
theorem EnvRep.blind {ι : _root_.String → U} {Δ : Env} {w₀ w : World} (hb : w₀.Blind w) {N : _root_.Nat}
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    EnvRep M ι θ Δ w₀ (N + θ.shift w) O R ρ ρ' := by
  have h0 : θ.shift w₀ = 0 := Kinds.shift_blind hb.enabled
  induction hr with
  | nil hD hc => exact .nil (by rw [h0]; exact hD) hc
  | val hx hR r _ ih => exact .val hx hR r ih
  | expr hx hR cd _ _ hcd ih0 ih => exact .expr hx hR cd ih0 ih hcd
  | op hx hps hp hpR hks hfo hsl hG cd _ _ hcd ih0 ih => exact .op hx hps hp hpR hks hfo hsl (by rw [h0]; exact hG) cd ih0 ih hcd
  | setExpr hx hR cd _ _ hcd ih0 ih => exact .setExpr hx hR cd ih0 ih hcd
  | self _ ih => exact .self ih
  | fcn hf hfc hfl hL hc hF hx hxR cb hs hLe hFix _ _ hcd ihc ih =>
    rw [Kinds.shift_nonflat hfl, Nat.add_zero] at ih ihc ⊢
    exact .fcn hf hfc hfl hL hc (hF.blind hb) hx hxR cb hs hLe (fun k a A r ca ra e => hFix k a A r ca ra (app_blind_ok hb e)) ihc ih hcd
  | recNat hn _ _ hcd ih0 ih => exact .recNat hn ih0 ih hcd
  | fcnLit hf hfc hR hl _ _ hcd ih0 ih => exact .fcnLit hf hfc hR hl ih0 ih hcd
  | hide hx hO _ ih => exact .hide hx hO ih
  | hideVal hx hO _ ih => exact .hideVal hx hO ih

/-- An expression of the fragment is no instance's marked action (`markEnabled`): `$in` is no operator of it, where the
names bound are not the reserved ones. -/
theorem enabledMarks_of_env {Δ : Env} {w : World} {ι : _root_.String → U} {N : _root_.Nat} {O R : List _root_.String}
    {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') {y : Expr} (cy : Core θ O R y) :
    enabledMarks y = none := by
  have hO : ∀ x ∈ reserved, x ∉ O := fun x hx hxO => hr.ops x hxO hx
  have hin : ∀ {args}, ¬ Core θ O R (.op "$in" args) := fun ce => by
    rcases ce.op_known (hO _ (by simp [reserved])) with h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · have := List.mem_map_of_mem (f := Prod.fst) h
      simp [preOps] at this
    all_goals exact absurd h (by decide)
  rcases hy : enabledMarks y with _ | vs
  · rfl
  · unfold enabledMarks at hy
    split at hy
    next => exact absurd cy hin
    next => exact absurd (cy.act_inv (hO "<<A>>_" (by simp [reserved])) (.inr rfl)).1 hin
    next => cases hy

/-- An expression of the fragment is no instance's marked action, where no operator in scope is reserved. -/
theorem enabledMarks_of_O {O R : List _root_.String} (hO : ∀ x ∈ reserved, x ∉ O) {y : Expr} (cy : Core θ O R y) :
    enabledMarks y = none := by
  have hin : ∀ {args}, ¬ Core θ O R (.op "$in" args) := fun ce => by
    rcases ce.op_known (hO _ (by simp [reserved])) with h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · have := List.mem_map_of_mem (f := Prod.fst) h
      simp [preOps] at this
    all_goals exact absurd h (by decide)
  rcases hy : enabledMarks y with _ | vs
  · rfl
  · unfold enabledMarks at hy
    split at hy
    next => exact absurd cy hin
    next => exact absurd (cy.act_inv (hO "<<A>>_" (by simp [reserved])) (.inr rfl)).1 hin
    next => cases hy

/-- `enabledBy`, as `genStates` twice: the states once with a variable
left open as in `s`, and, where none allows `e`, once more without. -/
theorem enabledBy_twice {c : Ctx} {s : State} {ρ : Env} {e : Expr} :
    enabledBy c s ρ e = (do
      let ts ← genStates c (some s) ρ e (any := true)
      if !ts.all (State.plain c.w.vars) then unknown "a state with a value kept unevaluated"
      if ← anyOf (ts.map fun t => c.ev (.mk s (some t) false) ρ e >>= asBool) then pure true else do
      let _ ← genStates c (some s) ρ e
      pure false) := by
  unfold enabledBy
  rw [genStates_fill, genStates_fill]
  simp only [anyOfL_map]
  cases (Gen.mk c (some s)).states 1000 [] ρ e <;> rfl

/-- Where ref answers `ENABLED A` from a state `s` with no universe (`enabledBy`), `A` an action of the fragment, its
names bound as `EnvRep` has them (not only to values: definitions, operators, functions), it answers as TLAPS has it, in
every model: some next state, of any values, `A` allows from `s`, whatever the current values of other names (`cur`):
those of `s` are as `s` has them. The environment's depth `N` is at least the enumeration's, `k + 1000`. -/
theorem enabled_rep (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {w : World} (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w) {k N : _root_.Nat}
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : k + 1000 ≤ N)
    {e : Expr} (ce : Core θ O R e) {s : State} {cur : _root_.String → U} (hs : CurRep M ι cur s) {b : Bool}
    (hb : enabledBy (tie Oracle.exec w k) s ρ e = .ok b) :
    (∃ t, M.holds (M.den ρ' e { cur := cur, nxt := t })) ↔ b = true := by
  rw [enabledBy_twice] at hb
  obtain ⟨ts, hts, hb⟩ := bind_ok hb
  split at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  rename_i hpl
  obtain ⟨bb, hany, hb⟩ := bind_ok hb
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨us, hus, hb⟩ := bind_ok hb
    cases hb
    simp only [Bool.false_eq_true, iff_false, not_exists]
    intro t ht
    obtain ⟨u, hu, hok, hx⟩ := genStates_vars hM hι hw hv hE (s := some s) (m := t)
      (fun _ e => by cases e; exact hs) hN hr ce ht hus
    rw [genStates_any hus] at hts
    cases hts
    have hf := anyOf_false hany _ (List.mem_map_of_mem hu)
    obtain ⟨v, ev, eb⟩ := bind_ok hf
    cases asBool_ok eb
    have rep := ev_sound hM hι hw hv hE (n := k) (N := N) (σ := .mk s (some u) false)
      (m := { cur := cur, nxt := t })
      ⟨fun e => (by cases e), fun _ _ e => hs _ _ (by simpa using e), fun _ t' et x v e => by
        cases et; show M.Rep ι v (t x); rw [hx x (hok _ (mem_of_lookup e)).1]; exact stateOk_lookup hok e⟩
      hr (by omega) ce ev
    cases (holds_of_rep rep).1 ht
  · simp only [↓reduceIte] at hb
    cases hb
    simp only [iff_true]
    obtain ⟨q, hq, hqt⟩ := anyOf_true hany
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have hok : StateOk M ι w.vars u := genStates_ok hM hι hw hv hE (s := some s) (fun _ e => by cases e; exact hs)
      (hr.mono (by omega)) ce hts u hu
    obtain ⟨v, ev, eb⟩ := bind_ok hqt
    cases asBool_ok eb
    exact ⟨fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default, (holds_of_rep (ev_sound hM hι hw hv hE (n := k) (N := N)
      (σ := .mk s (some u) false) (m := { cur := cur, nxt := fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default })
      ⟨fun e => (by cases e), fun _ _ e => hs _ _ (by simpa using e), fun _ t' et x v e => by
        cases et; exact stateOk_lookup hok e⟩ hr (by omega) ce ev)).2 rfl⟩

/-- Where ref answers `A \cdot B` of a step from `s` to `u` with no universe (`cdotBy`), `A` and `B` actions of the
fragment, its names bound as `EnvRep` has them, it answers as TLAPS has it, in every model: some state, of any values,
is one `A` allows from `s` and `B` allows to `u`. The environment's depth `N` is at least the enumeration's, `k + 1000`. -/
theorem cdot_rep (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {Δ : Env} {w : World} (hw : w.defs = Δ)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w) {k N : _root_.Nat}
    {O R : List _root_.String} {ρ : Env} {ρ' : Scope U} (hr : EnvRep M ι θ Δ w N O R ρ ρ') (hN : k + 1000 ≤ N)
    {a b : Expr} (ca : Core θ O R a) (cb : Core θ O R b) {s u : State} {cur nxt : _root_.String → U}
    (hs : CurRep M ι cur s) (hu : ∀ x v, u.lookup x = some v → Rep M ι v (nxt x)) {bb : Bool}
    (hb : cdotBy (tie Oracle.exec w k) s u ρ a b = .ok bb) :
    (∃ t, M.holds (M.den ρ' a { cur := cur, nxt := t }) ∧ M.holds (M.den ρ' b { cur := t, nxt := nxt })) ↔ bb = true := by
  unfold cdotBy at hb
  obtain ⟨ts, hts, hb⟩ := bind_ok hb
  split at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  rename_i hpl
  simp only [anyOfL_map] at hb
  have hsA : ∀ u' ∈ ts, StateOk M ι w.vars u' := fun u' hu' =>
    genStates_ok hM hι hw hv hE (s := some s) (fun _ e => by cases e; exact hs) (hr.mono (by omega)) ca hts u' hu'
  cases bb
  · simp only [Bool.false_eq_true, iff_false, not_exists]
    intro t ⟨hA, hB⟩
    obtain ⟨u1, hu1, hok, hx⟩ := genStates_vars hM hι hw hv hE (s := some s) (m := t)
      (fun _ e => by cases e; exact hs) hN hr ca hA hts
    obtain ⟨x1, ex1, rest⟩ := bind_ok (anyOf_false hb _ (List.mem_map_of_mem hu1))
    obtain ⟨v1, ev1, eb1⟩ := bind_ok ex1
    have rA := ev_sound hM hι hw hv hE (n := k) (N := N) (σ := .mk s (some u1) false)
      (m := { cur := cur, nxt := t })
      ⟨fun e => (by cases e), fun _ _ e => hs _ _ (by simpa using e), fun _ t' et x v e => by
        cases et; show M.Rep ι v (t x); rw [hx x (hok _ (mem_of_lookup e)).1]; exact stateOk_lookup hok e⟩
      hr (by omega) ca ev1
    cases x1
    · cases asBool_ok eb1
      cases (holds_of_rep rA).1 hA
    · obtain ⟨v2, ev2, eb2⟩ := bind_ok (show (_ >>= asBool) = _ from rest)
      cases asBool_ok eb2
      have rB := ev_sound hM hι hw hv hE (n := k) (N := N) (σ := .mk u1 (some u) false)
        (m := { cur := t, nxt := nxt })
        ⟨fun e => (by cases e), fun _ _ e => by
          show M.Rep ι _ (t _); rw [hx _ (hok _ (mem_of_lookup (by simpa using e))).1]; exact stateOk_lookup hok (by simpa using e),
         fun _ t' et x v e => by cases et; exact hu x v e⟩
        hr (by omega) cb ev2
      cases (holds_of_rep rB).1 hB
  · simp only [iff_true]
    obtain ⟨q, hq, hqt⟩ := anyOf_true hb
    obtain ⟨u1, hu1, rfl⟩ := List.mem_map.1 hq
    have hok := hsA u1 hu1
    obtain ⟨x1, ex1, rest⟩ := bind_ok hqt
    obtain ⟨v1, ev1, eb1⟩ := bind_ok ex1
    cases x1
    · cases asBool_ok eb1
      revert rest; simp [pure, Except.pure]
    · cases asBool_ok eb1
      obtain ⟨v2, ev2, eb2⟩ := bind_ok (show (_ >>= asBool) = _ from rest)
      cases asBool_ok eb2
      refine ⟨stateOf M ι u1, ?_, ?_⟩
      · exact (holds_of_rep (ev_sound hM hι hw hv hE (n := k) (N := N) (σ := .mk s (some u1) false)
          (m := { cur := cur, nxt := stateOf M ι u1 })
          ⟨fun e => (by cases e), fun _ _ e => hs _ _ (by simpa using e), fun _ t' et x v e => by
            cases et; exact stateOk_lookup hok e⟩ hr (by omega) ca ev1)).2 rfl
      · exact (holds_of_rep (ev_sound hM hι hw hv hE (n := k) (N := N) (σ := .mk u1 (some u) false)
          (m := { cur := stateOf M ι u1, nxt := nxt })
          ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hok (by simpa using e),
           fun _ t' et x v e => by cases et; exact hu x v e⟩ hr (by omega) cb ev2)).2 rfl

/-- Where `w` answers `A \cdot B` with `cdotBy (tie Oracle.exec w₀ k)`, `w₀` that world with no universe and no answer of
its own, ref's answer is what `den` has `A \cdot B` mean, in every model, wherever the module has no recursive
operator (`Kinds.enab`, recursive functions carried by `EnvRep.raiseFcn`): the search in `w₀` at depth `k` is what `A \cdot B` asks of every model (`cdot_rep`). -/
theorem cdotOk_oracle (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {w w₀ : World} (hb : w₀.Blind w)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) {k : _root_.Nat}
    (hcd : w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) :
    ∀ {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U},
    StRep M ι σ m → ∀ {ρ : Env} {ρ' : Scope U} {A B : Expr} {v : Val},
    (θ.enab = true ∨ (θ.cdotU = true ∧ (∀ y, Mentions y A → θ.ag y = true) ∧ (∀ y, Mentions y B → θ.ag y = true))) →
    EnvRep M ι θ w.defs w N O R ρ ρ' → Core θ O R A →
    Core θ O R B → (tie Oracle.exec w n).eval σ ρ (.op "\\cdot" [A, B]) = .ok v →
    Rep M ι v (M.den ρ' (.op "\\cdot" [A, B]) m) := by
  intro n N O R σ m hs ρ ρ' A B v hdis hr ca cb ev
  have hl := hr.lookup_op (show "\\cdot" ∈ reserved by simp [reserved]) (by decide) (by decide)
  have hl' : (tie Oracle.exec w n).lookup ρ "\\cdot" = none := by rw [lookup_eq]; exact hl.1
  obtain ⟨ρ₁, hrk, hA', hB'⟩ : ∃ ρ₁ : Scope U, EnvRep M ι θ w.defs w₀ (k + 1000) O R ρ ρ₁ ∧ M.den ρ₁ A = M.den ρ' A ∧
      M.den ρ₁ B = M.den ρ' B := by
    rcases hdis with hfl | ⟨hcu, hA, hB⟩
    · have hr' := hr.blind hb
      rw [Kinds.shift_enab hfl, Nat.add_zero] at hr'
      exact ⟨ρ', EnvRep.raiseFcn hM (θ.recs_enab hfl)
        (fun j N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => ev_sound hM hι (w := w₀) hb.defs
          (fun x hx => by rw [hb.vars]; exact hv x hx) (enabledOk_blind hb.defs hb.states ⟨hb.enabled, hb.cdot⟩) hs hr hj' ce ev)
        hr' (k + 1000), rfl, rfl⟩
    · obtain ⟨ρ₁, e1, a1⟩ := (hr.blind hb).raise_unread hcu (k + 1000)
      exact ⟨ρ₁, e1, den_agree A fun y hy => a1 y (hA y hy), den_agree B fun y hy => a1 y (hB y hy)⟩
  have hden : M.den ρ' (.op "\\cdot" [A, B]) m = M.ofProp (∃ t, M.holds (M.den ρ' A { cur := m.cur, nxt := t }) ∧
      M.holds (M.den ρ' B { cur := t, nxt := m.nxt })) := by
    rw [den, hl.2]; rfl
  generalize hcn : tie Oracle.exec w n = c at hl' ev
  have hcw : c.w = w := by rw [← hcn, tie_w]
  simp only [Ctx.eval, Ctx.op, hl', Ctx.cdot, hcw, hcd] at ev
  obtain ⟨cur, nxt, p⟩ := σ
  cases p
  · simp only [St.primed, Bool.false_eq_true, ↓reduceIte] at ev
    unfold Ctx.whole at ev
    split at ev
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
    · cases nxt with
      | none => simp only [St.nxt] at ev; cases ev
      | some u =>
        simp only [St.nxt] at ev
        obtain ⟨bb, hbb, rfl⟩ := ok_map ev
        obtain ⟨-, hcur, hnx⟩ := hs
        have hiff := cdot_rep hM hι (w := w₀) hb.defs (fun x hx => by rw [hb.vars]; exact hv x hx)
          (enabledOk_blind hb.defs hb.states ⟨hb.enabled, hb.cdot⟩) hrk (Nat.le_refl _) ca cb
          (fun x v e => hcur x v e) (fun x v e => hnx rfl u rfl x v e) hbb
        rw [hA', hB'] at hiff
        rw [hden]
        unfold ofProp
        split <;> rename_i hP
        · cases hiff.1 hP; exact rep_bool true
        · cases bb
          · exact rep_bool false
          · exact absurd (hiff.2 rfl) hP
  · simp only [St.primed, ↓reduceIte] at ev
    cases ev

/-- Where `w` answers `ENABLED A` with `enabledAt (tie Oracle.exec w₀ k)`, `w₀` that world with no universe and no answer
of its own (`World.Blind`), ref's answer is what `den` has `ENABLED A` mean, in every model, wherever the module has no
recursive function (`Kinds.flat`), or no recursive operator (`Kinds.enab`): ref's search in `w₀` at depth `k`, where its names
are bound as in `w` (`EnvRep.blind`, at the depth `Kinds.shift` gives it, or `EnvRep.raiseFcn` gives it), is what `ENABLED`
asks of every model (`enabled_rep`). The
universe is none (`w.states`), as for the model-checker's search with no universe of states. -/
theorem enabledOk_oracle (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {w w₀ : World} (hb : w₀.Blind w)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) (hst : w.states = none) {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k)))
    (hk : k + 1000 ≤ θ.depth) :
    EnabledOk M ι θ w.defs w := by
  obtain ⟨hen, hcd⟩ := hen
  refine ⟨fun hfl n N O R σ m hs ρ ρ' A v hr ce ev => ?_, fun {_ _ _ _ _ _} => cdotOk_oracle hM hι hb hv hcd⟩
  have hl := hr.lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)
  have hl' : (tie Oracle.exec w n).lookup ρ "ENABLED" = none := by rw [lookup_eq]; exact hl.1
  -- the search runs in `w₀`, which has no oracle (`EnabledOk` of it is `enabledOk_blind`), so `ev_sound` there is the
  -- soundness `EnvRep.raiseFcn` reads: the environment, recursive functions in it too, is raised to the search's depth
  have hrk : EnvRep M ι θ w.defs w₀ (k + 1000) O R ρ ρ' := by
    by_cases he : θ.enab = true
    · have hr' := hr.blind hb
      rw [Kinds.shift_enab he, Nat.add_zero] at hr'
      exact EnvRep.raiseFcn hM (θ.recs_enab he)
        (fun j N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => ev_sound hM hι (w := w₀) hb.defs
          (fun x hx => by rw [hb.vars]; exact hv x hx) (enabledOk_blind hb.defs hb.states ⟨hb.enabled, hb.cdot⟩) hs hr hj' ce ev)
        hr' (k + 1000)
    · -- a recursive operator beside: the names already stand for the search's depth (`Kinds.shift`)
      have hf : θ.flat = true := hfl.resolve_left he
      have hsh : θ.shift w = θ.depth := by simp [Kinds.shift, hf, he, hen]
      exact (hr.blind hb).mono (by omega)
  have hden : M.den ρ' (.op "ENABLED" [A]) m = M.ofProp (∃ t, M.holds (M.den ρ' A { cur := m.cur, nxt := t })) := by
    rw [den, hl.2]; rfl
  -- the answer of the search from the state `s`, which `m.cur` stands for
  have core : ∀ {s : State}, CurRep M ι m.cur s → ∀ {b : Bool},
      enabledBy (tie Oracle.exec w₀ k) s ρ A = .ok b → M.den ρ' (.op "ENABLED" [A]) m = if b then M.TRUE else M.FALSE := by
    intro s hsS b hb'
    have hiff := enabled_rep hM hι (w := w₀) hb.defs (fun x hx => by rw [hb.vars]; exact hv x hx)
      (enabledOk_blind hb.defs hb.states ⟨hb.enabled, hb.cdot⟩) hrk (Nat.le_refl _) ce hsS hb'
    rw [hden]
    unfold ofProp
    split <;> rename_i hP
    · cases hiff.1 hP; rfl
    · cases b
      · rfl
      · exact absurd (hiff.2 rfl) hP
  generalize hcn : tie Oracle.exec w n = c at hl' ev
  have hcw : c.w = w := by rw [← hcn, tie_w]
  simp only [Ctx.eval] at ev
  cases hp : σ.primed
  · rw [op_enabled_cur c hl' hp (by rw [hcw]; exact hst), hcw, hen] at ev
    obtain ⟨b, hb', rfl⟩ := ok_map ev
    rw [enabledAt, enabledMarks_of_env hr ce] at hb'
    obtain ⟨cur, nxt, p⟩ := σ
    obtain ⟨-, hcur, -⟩ := hs
    cases hp
    rw [core (fun x v e => hcur x v e) hb']
    exact rep_bool b
  · rw [op_enabled_primed c hl' hp] at ev
    unfold Ctx.whole at ev
    split at ev
    · simp [unknown, throw, throwThe, MonadExceptOf.throw] at ev
    · obtain ⟨cur, nxt, p⟩ := σ
      obtain ⟨-, hcur, -⟩ := hs
      cases hp
      cases nxt with
      | none => simp only [St.nxt] at ev; cases ev
      | some t =>
        simp only [St.nxt] at ev
        cases n with
        | zero => simp [← hcn, tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
        | succ n =>
          subst hcn
          obtain ⟨u, eu, rfl⟩ := ok_map ev
          have hl'' : (tie Oracle.exec w n).lookup ρ "ENABLED" = none := by rw [lookup_eq]; exact hl.1
          simp only [Ctx.eval] at eu
          rw [op_enabled_cur _ hl'' rfl (by rw [tie_w]; exact hst), tie_w, hen] at eu
          obtain ⟨b, hb', rfl⟩ := ok_map eu
          rw [enabledAt, enabledMarks_of_env hr ce] at hb'
          have hcur' : ∀ x v, t.lookup x = some v → Rep M ι v (m.cur x) := fun x v e =>
            hcur x v (by simpa using e)
          rw [core hcur' hb']
          simp only [Val.canon]
          exact rep_bool b

theorem partitionM_true {α} {p : α → Ref.M Bool} : ∀ {l : List α} {y n}, partitionM p l = .ok (y, n) →
    ∀ x ∈ l, p x = .ok true → x ∈ y
  | [], _, _, _, _, hx, _ => by cases hx
  | a :: l, y, n, h, x, hx, hp => by
    simp only [partitionM, bind, Except.bind] at h
    cases hb : p a with
    | error => rw [hb] at h; cases h
    | ok b =>
      cases hl : partitionM p l with
      | error => rw [hb] at h; simp only [hl] at h; cases h
      | ok r =>
        obtain ⟨y', n'⟩ := r
        rw [hb] at h; simp only [hl, pure, Except.pure] at h
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hb] at hp; cases hp
          simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact .head _
        · have := partitionM_true hl x hx hp
          cases b
          · simp only [Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact this
          · simp only [ite_true, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact .tail _ this

theorem partitionM_total {α} {p : α → Ref.M Bool} : ∀ {l : List α} {y n}, partitionM p l = .ok (y, n) →
    ∀ x ∈ l, ∃ b, p x = .ok b
  | [], _, _, _, _, hx => by cases hx
  | a :: l, y, n, h, x, hx => by
    simp only [partitionM, bind, Except.bind] at h
    cases hb : p a with
    | error => rw [hb] at h; cases h
    | ok b =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, hb⟩
      · rw [hb] at h
        cases hl : partitionM p l with
        | error => simp only [hl] at h; cases h
        | ok r => obtain ⟨y', n'⟩ := r; exact partitionM_total hl x hx

theorem candidates_gen {md : Ref.Model} (hu : md.univ = none) {s a cs} (h : md.candidates s a = .ok cs) :
    genStates md.c s a.2 a.1 = .ok cs := by
  unfold Model.candidates at h
  rw [hu] at h
  simp only [bind, Except.bind] at h
  cases hg : genStates md.c s a.2 a.1 with
  | error e => rw [hg] at h; cases e <;> cases h
  | ok gs =>
    rw [hg] at h
    by_cases hp : (!gs.all (State.plain md.c.w.vars)) = true
    · simp [hp, unknown] at h
    · simp [hp, pure, Except.pure] at h
      subst h; rfl

/-- The initial predicate of `md` in a model, of a state any of the
model's: a value for each of the module's variables, `default` for every
other name; its conjuncts true or false as they say; in the constraints,
as TLC's model is. -/
def modelInit (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (vars : List _root_.String) (md : Ref.Model)
    (m : _root_.String → U) : Prop :=
  (∀ x ∉ vars, m x = M.default) ∧ (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
    (M.holds (M.sem (M.constScope ι Γ) defs e ⟨m, m, false⟩) ↔ pos = true)) ∧
  ∀ e ∈ md.constraints, M.holds (M.sem (M.constScope ι Γ) defs e ⟨m, m, false⟩)

/-- A step of `md` in a model, to a state any of the model's: one every
action of `md.box` allows, in the constraints and action constraints. -/
def modelStep (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (vars : List _root_.String) (md : Ref.Model)
    (m m' : _root_.String → U) : Prop :=
  (∀ x ∉ vars, m' x = M.default) ∧
    (∀ e, (e, ([] : Env)) ∈ md.box → M.holds (M.sem (M.constScope ι Γ) defs e ⟨m, m', false⟩)) ∧
    (∀ e ∈ md.constraints, M.holds (M.sem (M.constScope ι Γ) defs e ⟨m', m', false⟩)) ∧
    ∀ e ∈ md.actionConstraints, M.holds (M.sem (M.constScope ι Γ) defs e ⟨m, m', false⟩)

/-- Each value of a state `genStates` gives from `s0`, leaving a variable
open as in `s0`, is of a variable, and canonical or `s0`'s. -/
theorem genStates_open {w : World} (n : _root_.Nat) {s0 : State} {ρ e us}
    (h : genStates (tie Oracle.exec w n) (some s0) ρ e (any := true) = .ok us) :
    ∀ u ∈ us, ∀ p ∈ u, p.1 ∈ w.vars ∧ (Canon p.2 ∨ p ∈ s0) := by
  unfold genStates at h
  simp only [bind, Except.bind] at h
  cases hts : (Gen.mk (tie Oracle.exec w n) (some s0)).states 1000 [] ρ e with
  | error => simp only [hts] at h; cases h
  | ok ts =>
    simp only [hts] at h
    intro u hu p hp
    obtain ⟨t, ht, hu'⟩ := mapM_mem h u hu
    obtain ⟨x, hx, hp'⟩ := mapM_mem hu' p hp
    rw [tie_w] at hx
    have hc := states_canon n (some s0) 1000 [] ρ e ts (fun _ h => by cases h) hts t ht
    revert hp'
    split
    · rename_i v hl; intro e; cases e; exact ⟨hx, .inl (hc _ (lookup_mem hl))⟩
    · rename_i v _ hl; intro e
      simp only [Option.bind_some] at hl
      simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at e
      cases e; exact ⟨hx, .inr (lookup_mem hl)⟩
    · simp [unknown, throw, throwThe, MonadExceptOf.throw]

/-- Of `ENABLED`, TLAPS's meaning: some next state the action allows. -/
theorem sem_enabled (h : M.Axioms) {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {ι : _root_.String → U}
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2){ρ : Env} (hρ : ValsIn M ι Rs ρ)
    (a : Expr) (m : Moment U) :
    semIn M ι (M.constScope ι Γ) defs ρ (.op "ENABLED" [a]) m =
      M.ofProp (∃ t, M.holds (semIn M ι (M.constScope ι Γ) defs ρ a { cur := m.cur, nxt := t })) := by
  have hr0 : EnvRep M ι θ (modWorld Γ defs vars).defs
      (modWorld Γ defs vars) 0 (opsOf defs S) Rs [] (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
    .nil (mo.defsRep hΓw) (mo.modClean hΓw)
  unfold semIn
  rw [den, ((envRep_vals hr0 hρ).lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide)
    (by decide)).2]
  rfl

universe u in
/-- Where ref answers `ENABLED A` from a state `s` without a universe
(`enabledBy`), `A` an action of the fragment, it answers as TLAPS has
it, in every model: some
next state, of any values, `A` allows from `s`. -/
theorem enabled_iff_env {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World} {n : _root_.Nat}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {ρ : Env} {ρ' : Scope V}
    {O : List _root_.String} (hr : ∀ N, EnvRep M ι θ w.defs w N O Rs ρ ρ') {e : Expr} (ce : Core θ O Rs e)
    {b : Bool} (hb : enabledBy (tie Oracle.exec w n) s ρ e = .ok b) :
    (∃ t, M.holds (M.den ρ' e { cur := (M.moment ι s s).cur, nxt := t })) ↔
      b = true := by
  subst hwv
  rw [enabledBy_twice] at hb
  obtain ⟨ts, hts, hb⟩ := bind_ok hb
  split at hb
  · simp [unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hb
  rename_i hpl
  obtain ⟨bb, hany, hb⟩ := bind_ok hb
  cases bb
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨us, hus, hb⟩ := bind_ok hb
    cases hb
    simp only [Bool.false_eq_true, iff_false, not_exists]
    intro t ht
    have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
        (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
      (mo.envNil hΓw hwd)
    obtain ⟨u, hu, hok, hx⟩ := genStates_vars hM hι rfl mo.hv hE (s := some s) (m := t)
      (fun _ e => by cases e; exact hs.curRep) (Nat.le_refl _) (hr _) ce ht hus
    rw [genStates_any hus] at hts
    cases hts
    have hf := anyOf_false hany _ (List.mem_map_of_mem hu)
    have := (fragment_holds_env hM hι mo rfl hE (σ := .mk s (some u) false) (n := n)
      (m := { cur := (M.moment ι s s).cur, nxt := t })
      ⟨fun e => (by cases e), fun _ _ e => stateOk_lookup hs (by simpa using e), fun _ t' et x v e => by
        cases et; show M.Rep ι v (t x); rw [hx x (hok _ (mem_of_lookup e)).1]; exact stateOk_lookup hok e⟩
        (hr n) ce hf).1 ht
    cases this
  · simp only [↓reduceIte] at hb
    cases hb
    simp only [iff_true]
    obtain ⟨q, hq, hqt⟩ := anyOf_true hany
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
    have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
        (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
      (mo.envNil hΓw hwd)
    have hok : StateOk M ι w.vars u := genStates_ok hM hι rfl mo.hv hE (s := some s) (fun _ e => by cases e; exact hs.curRep)
      (hr _) ce hts u hu
    exact ⟨_, (fragment_holds_env hM hι mo rfl hE (stRep_step hs hok) (hr n) ce hqt).2 rfl⟩

theorem enabled_iff {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World} {n : _root_.Nat}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {ρ : Env} (hρ : ValsIn M ι Rs ρ) {e : Expr} (ce : Core θ (opsOf defs S) Rs e)
    {b : Bool} (hb : enabledBy (tie Oracle.exec w n) s ρ e = .ok b) :
    (∃ t, M.holds (semIn M ι (M.constScope ι Γ) defs ρ e { cur := (M.moment ι s s).cur, nxt := t })) ↔
      b = true :=
  enabled_iff_env mo hwd hwv hM hι hE hΓw hs (fun _ => envRep_vals ((mo.envNil hΓw hwd)) hρ) ce hb

/-- `ENABLED A` from a state, where the world has no universe and answers
it with `f`. -/
theorem ev_enabled {O : Oracle} {w : World} {n : _root_.Nat} {f} (hst : w.states = none) (hen : w.enabled = some f)
    {ρ : Env} (hl : (ρ.lookup "ENABLED" <|> w.defs.lookup "ENABLED") = none) {s t y v}
    (ev : ((tie O w n).ev (.mk s t false) ρ (.op "ENABLED" [y]) >>= asBool) = .ok v) : f s ρ y = .ok v := by
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ev
  | succ n =>
    obtain ⟨u, eu, ev⟩ := bind_ok ev
    obtain ⟨u', eu', rfl⟩ := ok_map eu
    have hl' : (tie O w n).lookup ρ "ENABLED" = none := by rw [lookup_eq]; exact hl
    unfold Ctx.eval Ctx.op at eu'
    simp only [hl', tie_w, hst, hen, St.primed, Bool.false_eq_true, ↓reduceIte] at eu'
    obtain ⟨b, hb, rfl⟩ := ok_map eu'
    cases asBool_ok (by simpa [Val.canon] using ev)
    exact hb

/-- An atom of a temporal formula ref decides: of the fragment, `ENABLED`
of one, or `~`, `<=>`, `/\\`, `\\/` and `=>` of such, `\\A` and `\\E`
of one over a set, or `[A]_v` and `<<A>>_v` of one. -/
inductive AtomE (θ : Kinds) (O R : List _root_.String) : Expr → Prop
  | core {e} : Core θ O R e → AtomE θ O R e
  | enabled {y} : Core θ O R y → AtomE θ O R (.op "ENABLED" [y])
  | not {a} : AtomE θ O R a → AtomE θ O R (.op "~" [a])
  | iff {a b} : AtomE θ O R a → AtomE θ O R b → AtomE θ O R (.op "<=>" [a, b])
  | conn {o a b} : (o = "/\\" ∨ o = "\\/" ∨ o = "=>") → AtomE θ O R a → AtomE θ O R b → AtomE θ O R (.op o [a, b])
  | quant {b x s body} : (b = .all ∨ b = .ex) → x ∉ reserved → x ∉ R → SetE θ O R s → AtomE θ O R body →
      AtomE θ O R (.bind b x s body)
  | act {o a v} : (o = "[A]_" ∨ o = "<<A>>_") → AtomE θ O R a →
      (Core θ O R v ∨ ∃ x ∈ ["Nat", "Int", "STRING"], v = .name x) → AtomE θ O R (.op o [a, v])

theorem AtomE.not_lambda {O R : List _root_.String} {e : Expr} (ae : AtomE θ O R e) (ps : List _root_.String) (b : Expr) :
    e ≠ .lambda ps b := by
  cases ae with
  | core ce => exact ce.not_lambda ps b
  | _ => nofun

/-- An invariant ref decides: an atom, or the name of a definition of no
parameters that is one; or a disjunction of a side ref cannot evaluate and an atom, which it decides where the
atom is TRUE, and the name of a definition of no parameters that is one; or `IF p THEN a ELSE b` of an atom `p` and an atom and such a
side, which `p` decides where the side is the branch it does not take. -/
inductive InvE (θ : Kinds) (O R : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) : Expr → Prop
  | atom {e} : AtomE θ O R e → InvE θ O R defs e
  | name {y d} : (y, [], d) ∈ defs → AtomE θ O R d → InvE θ O R defs (.name y)
  | orOpen {a b} : OpenE a → AtomE θ O R b → InvE θ O R defs (.op "\\/" [a, b])
  | nameOrOpen {y a b} : (y, [], .op "\\/" [a, b]) ∈ defs → OpenE a → AtomE θ O R b → InvE θ O R defs (.name y)
  | connOpen {o a b} : (o = "/\\" ∨ o = "\\/" ∨ o = "=>") → AtomE θ O R a → OpenR b → InvE θ O R defs (.op o [a, b])
  | nameConnOpen {y o a b} : (y, [], .op o [a, b]) ∈ defs → (o = "/\\" ∨ o = "\\/" ∨ o = "=>") → AtomE θ O R a →
      OpenR b → InvE θ O R defs (.name y)
  | ifOpen {p a b} : AtomE θ O R p → (AtomE θ O R a ∧ OpenR b ∨ OpenR a ∧ AtomE θ O R b) →
      InvE θ O R defs (.op "IF" [p, a, b])
  | nameIfOpen {y p a b} : (y, [], .op "IF" [p, a, b]) ∈ defs → AtomE θ O R p →
      (AtomE θ O R a ∧ OpenR b ∨ OpenR a ∧ AtomE θ O R b) → InvE θ O R defs (.name y)

/-- An expression of the fragment is no instance's marked action
(`markEnabled`): `$in` is no operator of it. -/
theorem enabledMarks_core {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : Expr} (cy : Core θ (opsOf defs S) Rs y) :
    enabledMarks y = none := by
  have hO : ∀ x ∈ reserved, x ∉ opsOf defs S := fun x hx h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact (mo.hr q (List.mem_filter.1 hq).1).1 hx
  have hin : ∀ {args}, ¬ Core θ (opsOf defs S) Rs (.op "$in" args) := fun ce => by
    rcases ce.op_known (hO _ (by simp [reserved])) with h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · have := List.mem_map_of_mem (f := Prod.fst) h
      simp [preOps] at this
    all_goals exact absurd h (by decide)
  rcases hy : enabledMarks y with _ | vs
  · rfl
  · unfold enabledMarks at hy
    split at hy
    next => exact absurd cy hin
    next => exact absurd (cy.act_inv (hO "<<A>>_" (by simp [reserved])) (.inr rfl)).1 hin
    next => cases hy

theorem enabledAt_core {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : Expr} (cy : Core θ (opsOf defs S) Rs y)
    {c : Ctx} {s : State} {ρ : Env} : enabledAt c s ρ y = enabledBy c s ρ y := by
  unfold enabledAt; rw [enabledMarks_core mo cy]

/-- Where ref finds an atom TRUE or FALSE at a step, with values bound,
it is in every model. -/
theorem atomE_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment U}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur) :
    ∀ {e : Expr}, AtomE θ (opsOf defs S) Rs e → ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ {n : _root_.Nat} {b : Bool},
      (tie Oracle.exec w n).ev (.mk s t false) ρ e = .ok (.bool b) →
      semIn M ι (M.constScope ι Γ) defs ρ e μ = if b then M.TRUE else M.FALSE := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hr : ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ N, EnvRep M ι θ w.defs w N (opsOf defs S) Rs ρ
      (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun hρ N =>
    envRep_vals ((mo.envNil hΓw hwd)) hρ
  -- `ev` at depth `m + 1` is `eval` at `m`: an operator applied there
  have step : ∀ {ρ n o args b}, (tie Oracle.exec w n).ev (.mk s t false) ρ (.op o args) = .ok (.bool b) →
      ∃ m, n = m + 1 ∧ ∃ v, (tie Oracle.exec w m).op (.mk s t false) ρ o args = .ok v ∧ v.canon = .bool b := by
    intro ρ n o args b ev
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v, ev, hv⟩ := map_ok ev
      exact ⟨m, rfl, v, by simpa [Ctx.eval] using ev, hv.symm⟩
  -- a side tested at depth `m`, of an atom that is TRUE or FALSE where ref answers
  have side : ∀ {ρ m} d, (∀ {n b}, (tie Oracle.exec w n).ev (.mk s t false) ρ d = .ok (.bool b) →
      semIn M ι (M.constScope ι Γ) defs ρ d μ = if b then M.TRUE else M.FALSE) →
      ∀ b', ((tie Oracle.exec w m).ev (.mk s t false) ρ d >>= asBool) = .ok b' →
      semIn M ι (M.constScope ι Γ) defs ρ d μ = if b' then M.TRUE else M.FALSE := by
    intro ρ m d ih b' eb
    rcases ed : (tie Oracle.exec w m).ev (.mk s t false) ρ d with _ | vd
    · rw [ed] at eb; cases eb
    rw [ed] at eb; simp only [bind, Except.bind] at eb
    cases asBool_ok eb
    exact ih ed
  intro e ae
  induction ae with
  | core ce =>
    intro ρ hρ n b ev
    rw [(fragment_rep_in hM hι mo hΓw hwd hwv hE hsm hρ ce ev).2.2, ofVal_bool]
  | @enabled y cy =>
    intro ρ hρ n b ev
    have hl := ((hr hρ n).lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    have ev' : ((tie Oracle.exec w n).ev (.mk s t false) ρ (.op "ENABLED" [y]) >>= asBool) = .ok b := by
      rw [ev]; rfl
    have hiff := enabled_iff mo (fun x => by rw [hd₀]; exact hwd x) (hv₀.trans hwv) hM hι hE₀ hΓw hs hρ cy
      (by rw [← enabledAt_core mo cy]; exact ev_enabled hst hen.1 hl ev')
    rw [sem_enabled hM mo hΓw hρ]
    rw [hmc]
    unfold ofProp
    split <;> rename_i hP
    · cases hiff.1 hP; rfl
    · cases b
      · rfl
      · exact absurd (hiff.2 rfl) hP
  | @not a _ ih =>
    intro ρ hρ n b ev
    have ho : "~" ∈ coreOps := by decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ "~" = none := by rw [lookup_eq, l1]
    rcases op_shape (tie Oracle.exec w m) (σ := .mk s t false) (args := [a]) hl ho with
      e1 | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
      rcases ea : operand "~" ((tie Oracle.exec w m).ev (.mk s t false) ρ a) with _ | va
      · rw [ea] at e2; cases e2
      rw [ea] at e2; cases e2
      have ea' := operand_ok_iff.1 ea
      rcases e3 with ⟨h, -⟩ | ⟨vs', e3, e4⟩
      · exact absurd h.symm (by decide)
      rcases ef : (tie Oracle.exec w m).force va with _ | va'
      · simp [ef, bind, Except.bind] at e3
      simp only [List.mapM_cons, List.mapM_nil, ef, bind, Except.bind, pure, Except.pure] at e3
      cases e3
      have e5 : (tie Oracle.exec w m).strict1 "~" va' = .ok v := e4
      rw [strict1_not] at e5
      obtain ⟨x, ex, rfl⟩ := bool_map_not_ok e5
      cases asBool_ok ex
      have hva : va = .bool x := by
        unfold Ctx.force at ef
        split at ef
        · obtain ⟨g, eg, ef⟩ := bind_ok ef
          obtain ⟨_, _, h⟩ := map_ok ef
          cases h
        · cases ef; rfl
      subst hva
      have ia := ih hρ ea'
      unfold semIn at ia ⊢
      rw [den_coreOp ho l2]
      simp only [List.map, ia]
      cases canon_bool hv
      show M.not (if x then M.TRUE else M.FALSE) = _
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; unfold Model.not; exact cond_neg not_holds_false _ _
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; unfold Model.not; exact cond_pos rfl _ _
    all_goals first | exact absurd h (by decide) | (rcases h with h | h | h <;> exact absurd h (by decide))
  | @iff a c _ _ iha ihc =>
    intro ρ hρ n b ev
    have ho : "<=>" ∈ coreOps := by decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ "<=>" = none := by rw [lookup_eq, l1]
    rcases op_shape (tie Oracle.exec w m) (σ := .mk s t false) (args := [a, c]) hl ho with
      e1 | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      obtain ⟨va, vc, ea, ec, rfl⟩ := mapM_two e2
      rcases e3 with ⟨h, -⟩ | ⟨vs', e3, e4⟩
      · exact absurd h.symm (by decide)
      obtain ⟨fa, fc, efa, efc, rfl⟩ := mapM_two e3
      have e5 : (tie Oracle.exec w m).strict2 "<=>" fa fc = .ok v := e4
      have r := (iff_rep (M := M) (ι := ι) e5).2.2
      rw [strict2_iff] at e5
      obtain ⟨x, y, rfl, rfl, -⟩ := bools_ok e5
      have forced : ∀ {u z}, (tie Oracle.exec w m).force u = .ok (.bool z) → u = .bool z := fun ef => by
        unfold Ctx.force at ef
        split at ef
        · obtain ⟨g, eg, ef⟩ := bind_ok ef
          obtain ⟨_, _, h⟩ := map_ok ef
          cases h
        · cases ef; rfl
      have ea' := operand_ok_iff.1 ea
      have ec' := operand_ok_iff.1 ec
      rw [forced efa] at ea'
      rw [forced efc] at ec'
      have ia := iha hρ ea'
      have ic := ihc hρ ec'
      unfold semIn at ia ic ⊢
      rw [den_coreOp ho l2]
      simp only [List.map, ia, ic]
      cases canon_bool hv
      simpa only [ofVal_bool] using r
    all_goals first | exact absurd h (by decide) | (rcases h with h | h | h <;> exact absurd h (by decide))
  | @conn o a c ho _ _ iha ihc =>
    intro ρ hρ n b ev
    have ho' : o ∈ coreOps := by rcases ho with rfl | rfl | rfl <;> decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho'
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, l1]
    have e1 : (tie Oracle.exec w m).op (.mk s t false) ρ o [a, c] =
        .bool <$> connective o ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool)
          ((tie Oracle.exec w m).ev (.mk s t false) ρ c >>= asBool) := by
      unfold Ctx.op; rw [hl]; rcases ho with rfl | rfl | rfl <;> rfl
    rw [e1] at ev
    obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
    cases canon_bool hv
    unfold semIn
    rw [den_coreOp ho' l2]
    exact connective_rep ho (side a (iha hρ)) (side c (ihc hρ)) ec
  | @quant q x s body hq hx hxR cs _ ih =>
    intro ρ hρ n b ev
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v, ev, hv⟩ := map_ok ev
      have hany : s ≠ .name "$any" := by rintro rfl; have := cs.not_any; simp at this
      simp only [Ctx.eval, Ctx.unbind_of_ne _ ρ q x body hany] at ev
      obtain ⟨S₁, eS, ev⟩ := bind_ok ev
      obtain ⟨S₀, es, ef⟩ := bind_ok eS
      have hcS := ev_canon es
      have rS := fragment_set_rep_in hM hι mo hΓw hwd hwv hE hsm hρ cs es
      rw [rS.force] at ef; cases ef
      rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
      · have r := rep_canon hM (quant_rep hM hq cs.not_any rS (fun l hl u hu b' e => ?_) ev)
        · rw [← hv] at r
          unfold semIn
          rw [r.2.2, ofVal_bool]
        · subst hl
          obtain ⟨r, er, eb⟩ := bind_ok e
          cases asBool_ok eb
          have hc : Canon u := by cases hcS with | set hl _ => exact hl u hu
          have hg : Ground u := by obtain ⟨gS, -, -⟩ := rS; cases gS with | set gl => exact gl u hu
          show M.holds (semIn M ι (M.constScope ι Γ) defs ((x, .val u) :: ρ) body μ) ↔ _
          rw [ih ⟨fun p hp => ?_, fun p hp v' e' => ?_⟩ er]
          · cases b'
            · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
            · simp only [↓reduceIte, iff_true]; rfl
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hx, hxR, u, rfl, hg, hc⟩
            · exact hρ.1 p hp
          · rcases List.mem_cons.1 hp with rfl | hp
            · cases e'; exact wf_set.1 rS.2.1 _ hu
            · exact hρ.2 p hp v' e'
      · rcases hq with rfl | rfl <;> cases L <;>
          simp [Ctx.binder, Ctx.all, Ctx.any, boolean, unknown, undef, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind, tie_O, Oracle.exec] at ev
  | @act o a v ho _ cv iha =>
    intro ρ hρ n b ev
    obtain ⟨m, rfl, r, ev, hv⟩ := step ev
    have hU : ∀ {b'}, (tie Oracle.exec w m).unchanged (.mk s t false) ρ v = .ok b' →
        M.eq (M.prime (semIn M ι (M.constScope ι Γ) defs ρ v) μ) (semIn M ι (M.constScope ι Γ) defs ρ v μ) =
          if b' then M.TRUE else M.FALSE :=
      unchanged_sub hM hι (w := w) rfl (by rw [hwv]; exact mo.hv) hE hsm (hr hρ m) (Nat.le_refl _) cv
    rcases ho with rfl | rfl
    · obtain ⟨l1, l2⟩ := (hr hρ m).lookup_op (show "[A]_" ∈ reserved by simp [reserved]) (by decide) (by decide)
      have hl : (tie Oracle.exec w m).lookup ρ "[A]_" = none := by rw [lookup_eq, l1]
      rw [op_boxAct _ hl] at ev
      obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
      cases canon_bool hv
      unfold semIn
      rw [den, l2]
      exact connective_rep (o := "\\/") (.inr (.inl rfl)) (side a (iha hρ)) (fun _ eu => hU eu) ec
    · obtain ⟨l1, l2⟩ := (hr hρ m).lookup_op (show "<<A>>_" ∈ reserved by simp [reserved]) (by decide) (by decide)
      have hl : (tie Oracle.exec w m).lookup ρ "<<A>>_" = none := by rw [lookup_eq, l1]
      rw [op_angleAct _ hl] at ev
      obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
      cases canon_bool hv
      unfold semIn
      rw [den, l2]
      refine connective_rep (o := "/\\") (.inl rfl) (side a (iha hρ)) (fun b' eb' => ?_) ec
      rcases eu : (tie Oracle.exec w m).unchanged (.mk s t false) ρ v with _ | b0
      · rw [eu] at eb'; cases eb'
      rw [eu] at eb'; cases eb'
      show M.cond (M.eq (M.prime (semIn M ι (M.constScope ι Γ) defs ρ v) μ) (semIn M ι (M.constScope ι Γ) defs ρ v μ))
        M.FALSE M.TRUE = _
      rw [hU eu]
      cases b0
      · show M.cond M.FALSE M.FALSE M.TRUE = _; rw [cond_neg not_holds_false]; rfl
      · show M.cond M.TRUE M.FALSE M.TRUE = _; rw [cond_pos rfl]; rfl

universe u in
/-- Where ref finds an atom of a temporal formula TRUE or FALSE at a step,
every model does. -/
theorem atom_holds {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) {a : Expr × Env}
    (ha : ValsIn M ι Rs a.2 ∧ AtomE θ (opsOf defs S) Rs a.1)
    {v : Bool} (ev : md.atom a s t = .ok v) :
    M.holds (semIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι s t)) ↔ v = true := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  unfold Model.atom Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  rw [atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs (stRep_step hs ht) rfl ha.2 ha.1 ea]
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
  · simp only [↓reduceIte, iff_true]; rfl

/-- What the fragment asks of the actions under `[]` of what `ref model` checks: each an atom of `AtomE`
(`ENABLED` of an action of the fragment too), the first, which ref's search enumerates next states
from, of `Core`; and the world's `ENABLED` oracle is the one of `atom_holds`. -/
structure BoxOk (θ : Kinds) (O R : List _root_.String) (md : Ref.Model) (w : World) : Prop where
  atoms : ∀ a ∈ md.box, a.2 = [] ∧ AtomE θ O R a.1
  head : ∀ a rest, md.box = a :: rest → Core θ O R a.1
  states : w.states = none
  enabled : ∃ (w₀ : World) (k : _root_.Nat),
    (w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) ∧ k + 1000 ≤ θ.depth ∧
    w₀.defs = w.defs ∧ w₀.vars = w.vars ∧ w₀.states = none ∧ (w₀.enabled = none ∧ w₀.cdot = none)

/-- The world's `ENABLED` answer is `EnabledOk`'s, in every model. -/
theorem BoxOk.enabledOk {θ : Kinds} {O R : List _root_.String} {md : Ref.Model} {w : World} (hb : BoxOk θ O R md w)
    {V : Type _} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ w.vars) : EnabledOk M ι θ w.defs w := by
  obtain ⟨w₀, k, hen, hk₀, hd₀, hv₀, hst₀, hen₀⟩ := hb.enabled
  exact enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ hv hb.states hen hk₀

theorem lookup_isSome_of_fst : ∀ {t : State} {y : _root_.String}, y ∈ t.map (·.1) → (t.lookup y).isSome = true
  | [], _, h => by simp at h
  | (x, v) :: t, y, h => by
    by_cases hxy : y = x
    · subst hxy; simp [List.lookup]
    · have : y ∈ t.map (·.1) := by simpa [hxy] using h
      simpa [List.lookup, show (y == x) = false from beq_false_of_ne hxy] using lookup_isSome_of_fst this

/-- Where `w` answers `A \cdot B` with `cdotBy (tie Oracle.exec w₀ k)`, `w₀` that world with no oracles, a step
it answers `TRUE` goes through a state of every variable, in order, canonical, which `A` allows from the first and `B`
allows to the last. -/
theorem cdotOk_world {w₀ w : World} (hb : w₀.Blind w) {k : _root_.Nat}
    (hcd : w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) : CdotOk Oracle.exec w := by
  intro f hf s u ρ a b h
  rw [hcd] at hf
  cases hf
  unfold cdotBy at h
  obtain ⟨ts, hts, h⟩ := bind_ok h
  split at h
  · simp [unknown, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i hpl
  simp only [anyOfL_map] at h
  obtain ⟨q, hq, hqt⟩ := anyOf_true h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  obtain ⟨x1, ex1, rest⟩ := bind_ok hqt
  obtain ⟨v1, ev1, eb1⟩ := bind_ok ex1
  cases x1
  · cases asBool_ok eb1
    revert rest; simp [pure, Except.pure]
  · cases asBool_ok eb1
    obtain ⟨v2, ev2, eb2⟩ := bind_ok (show (_ >>= asBool) = _ from rest)
    cases asBool_ok eb2
    obtain ⟨hord, hcan⟩ := genStates_canon (O := Oracle.exec) k (some s) hts t ht
    simp only [tie_w, Bool.not_eq_true', Bool.not_eq_false] at hpl
    have hplain := List.all_eq_true.1 hpl t ht
    simp only [State.plain, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hplain
    refine ⟨t, hb.vars ▸ hord, fun y hy => lookup_isSome_of_fst (by rw [hplain.1, hb.vars]; exact hy), hplain.2, hcan,
      ⟨k, sem_blind_ok hb (show Ref.sem Oracle.exec w₀ k (.mk s (some t) false) ρ a = .ok (.bool true) from ev1)⟩,
      ⟨k, sem_blind_ok hb (show Ref.sem Oracle.exec w₀ k (.mk t (some u) false) ρ b = .ok (.bool true) from ev2)⟩⟩

theorem BoxOk.cdotOk {θ : Kinds} {O R : List _root_.String} {md : Ref.Model} {w : World} (hb : BoxOk θ O R md w) :
    CdotOk Oracle.exec w := by
  obtain ⟨w₀, k, hen, hk₀, hd₀, hv₀, hst₀, hen₀⟩ := hb.enabled
  exact cdotOk_world ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ hen.2

universe u in
/-- A run of states ref finds initial and steps, of a module, specification
and actions of the fragment, is a run of the specification in every
model where the constants and the run's states are as ref has them. -/
theorem run_sound {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {is} (his : md.initStates = .ok is) {k : _root_.Nat} {p : _root_.Nat → State} (h0 : p 0 ∈ is)
    (hs : ∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → (∀ i ≤ k, ∀ q ∈ p i, M.Wf ι q.2) →
      (∀ i ≤ k, StateOk M ι vars (p i)) ∧ (specSys M ι Γ defs md).init (p 0) ∧
      ∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1)) := by
  subst hwv
  have good : ∀ i ≤ k, State.Ordered w.vars (p i) ∧ (∀ q ∈ p i, q.2.ground) ∧ (∀ q ∈ p i, Canon q.2) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨a, b, c, -⟩ := (Model.initStates_iff mono_exec apart_exec hb.cdotOk hc hu his (p 0)).1 h0
      exact ⟨a, b, c⟩
    | succ i ih =>
      intro hik
      obtain ⟨ss, hss, hm⟩ := hs i (by omega)
      obtain ⟨a, b, c, -⟩ := (Model.steps_iff mono_exec apart_exec hb.cdotOk hc hu (ih (by omega)).2.1 hss _).1 hm
      exact ⟨a, b, c⟩
  intro V M hM ι hι hΓw hpw
  have hE := hb.enabledOk hM hι mo.hv
  have ok : ∀ i ≤ k, StateOk M ι w.vars (p i) := fun i hik q hq =>
    ⟨ordered_mem (good i hik).1 hq, ground_of_canon _ ((good i hik).2.2 q hq) ((good i hik).2.1 q hq), hpw i hik q hq⟩
  refine ⟨ok, fun e' pos hat => ?_, fun i hik e' hbe => ?_⟩
  · obtain ⟨-, -, -, hall⟩ := (Model.initStates_iff mono_exec apart_exec hb.cdotOk hc hu his (p 0)).1 h0
    have h1 := allM_true hall _ hat
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨b, eb, hpos⟩ := bind_ok h1
    obtain ⟨e₀, pos₀, hf₀, ce⟩ := hi _ hat
    cases hf₀
    have hbp : b = pos := by simpa [pure, Except.pure] using hpos
    subst hbp
    exact fragment_holds hM hι mo hΓw hwd rfl hE (stRep_init (ok 0 (Nat.zero_le _)) rfl) ce eb
  · obtain ⟨ss, hss, hm⟩ := hs i hik
    obtain ⟨-, -, -, hst⟩ := (Model.steps_iff mono_exec apart_exec hb.cdotOk hc hu (good i (by omega)).2.1 hss _).1 hm
    have h1 := allM_true hst _ hbe
    obtain ⟨w₀, k₀, hen, hk₀, hd₀, hv₀, hst₀, hen₀⟩ := hb.enabled
    have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
    exact (atom_holds mo hc hwd rfl hb.states hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i (by omega)) (ok (i + 1) (by omega))
      (a := (e', [])) ⟨⟨nofun, nofun⟩, (hb.atoms _ hbe).2⟩ (v := true) h1).2 rfl


/-- A state `ref` checks, as it checks a counterexample's (`violatedIn`):
of the variables, each value whole and in canonical form, its functions'
arguments apart. Every model has such a state. -/
theorem stateOk_of_check (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {vars : List _root_.String}
    {s : State} (hp : (s.plain vars && s.canonical && s.apart) = true) : StateOk M ι vars s := by
  intro q hq
  simp only [State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := hp
  have g := hg q hq
  have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
  have gq := ground_of_canon _ cn g
  exact ⟨hk ▸ List.mem_map_of_mem hq, gq, wf_of_apart hM hι gq (ha q hq)⟩

/-- What `firstWrong` asks of state `k` of a trace `s0 :: rest`. -/
theorem firstWrong_bad {md : Ref.Model} {s0 : State} {rest : List State} {k : _root_.Nat} {b : Bool}
    (h : (fun k => if k == 1 then (! ·) <$> md.init.allM (·.holdsInit md.c s0)
      else match ((s0 :: rest).zip (s0 :: rest).tail).toArray[k - 2]? with
        | some (s, t) => (! ·) <$> md.step s t
        | none => pure false) k = .ok b) :
    (k = 1 → ∃ a, md.init.allM (·.holdsInit md.c s0) = .ok a ∧ b = !a) ∧
    ∀ i (hi : i + 1 < (s0 :: rest).length), k = i + 2 →
      ∃ a, md.step (s0 :: rest)[i] (s0 :: rest)[i + 1] = .ok a ∧ b = !a := by
  refine ⟨fun hk => ?_, fun i hi hk => ?_⟩
  · subst hk
    obtain ⟨a, ha, rfl⟩ := map_ok h
    exact ⟨a, ha, rfl⟩
  · subst hk
    have hz : ((s0 :: rest).zip (s0 :: rest).tail).toArray[i + 2 - 2]? =
        some ((s0 :: rest)[i], (s0 :: rest)[i + 1]) := by
      simp only [Nat.add_sub_cancel, List.getElem?_toArray, List.tail_cons]
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem _, by simpa using List.getElem?_eq_getElem (by simpa using hi)⟩
    simp only [show (i + 2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, hz] at h
    obtain ⟨a, ha, rfl⟩ := map_ok h
    exact ⟨a, ha, rfl⟩

section
variable {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
  {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
  (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
  (hwv : w.vars = vars)
  (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
  (hb : BoxOk θ (opsOf defs S) Rs md w)
  {V : Type _} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
  (hE : EnabledOk M ι θ w.defs w) (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
include mo hc hwd hwv hi hM hι hE hΓw

/-- Where ref finds each conjunct of the initial predicate as it is of
`s` (`holdsInit`), `s` is initial in every model, and where it finds one
not so, in none. -/
theorem init_iff {s : State} (hs : StateOk M ι vars s) {b : Bool}
    (h : md.init.allM (·.holdsInit md.c s) = .ok b) : (specSys M ι Γ defs md).init s ↔ b = true := by
  subst hwv
  have den : ∀ f ∈ md.init, ∀ b', f.holdsInit md.c s = .ok b' → ∃ e pos, f = .atom (e, []) pos ∧
      ((M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ pos = true) ↔ b' = true) := by
    intro f hf b' h1
    obtain ⟨e, pos, rfl, ce⟩ := hi f hf
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨b'', eb, hpos⟩ := bind_ok h1
    have hd := fragment_holds hM hι mo hΓw hwd rfl hE (stRep_init hs rfl) ce eb
    simp only [pure, Except.pure, Except.ok.injEq] at hpos
    subst hpos
    refine ⟨e, pos, rfl, ?_⟩
    rw [hd]; cases b'' <;> cases pos <;> simp
  have := allM_ok h
  cases b
  · obtain ⟨f, hf, hfb⟩ := this
    obtain ⟨e, pos, rfl, hd⟩ := den f hf false hfb
    simp only [Bool.false_eq_true, iff_false] at hd ⊢
    exact fun hinit => hd (hinit e pos hf)
  · simp only [iff_true]
    intro e pos hat
    obtain ⟨e', pos', he, hd⟩ := den _ hat true (this _ hat)
    cases he
    exact hd.2 rfl

include hb in
/-- Where ref finds each action under `[]` TRUE of a step (`Model.step`),
the specification allows the step in every model, and where it finds one
FALSE, in none. -/
theorem step_iff {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) {b : Bool}
    (h : md.step s t = .ok b) : (specSys M ι Γ defs md).step s t ↔ b = true := by
  subst hwv
  have den : ∀ a ∈ md.box, ∀ b', Ref.holds md.c s (some t) a.2 a.1 = .ok b' →
      (M.holds (M.sem (M.constScope ι Γ) defs a.1 (M.moment ι s t)) ↔ b' = true) := by
    intro a ha b' h1
    obtain ⟨h2, ca⟩ := hb.atoms a ha
    rw [h2] at h1
    obtain ⟨w₀, k₀, hen, hk₀, hd₀, hv₀, hst₀, hen₀⟩ := hb.enabled
    have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
    exact atom_holds mo hc hwd rfl hb.states hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs ht (a := (a.1, [])) ⟨⟨nofun, nofun⟩, ca⟩
      (v := b') h1
  unfold Model.step at h
  have := allM_ok h
  cases b
  · obtain ⟨a, ha, hab⟩ := this
    simp only [Bool.false_eq_true, iff_false]
    intro hstep
    have := (den a ha false hab).1 (hstep a.1 (by have := (hb.atoms a ha).1; rw [← this]; exact ha))
    cases this
  · simp only [iff_true]
    intro e he
    exact (den _ he true (this _ he)).2 rfl

include hb in
/-- Where `ref trace` says a trace is a behavior (`firstWrong`), its
first state is initial and each step one the specification allows, in
every model. The trace's states are as `ref` checks them. -/
theorem trace_behaves {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) :
    ∃ s0, trace.head? = some s0 ∧ (specSys M ι Γ defs md).init s0 ∧
      ∀ i (hi : i + 1 < trace.length), (specSys M ι Γ defs md).step trace[i] trace[i + 1] := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  unfold Model.firstWrong at h
  cases trace with
  | nil => simp [pure, Except.pure] at h
  | cons s0 rest =>
  simp only [List.head?_cons] at h
  have hn := firstAt_none h
  refine ⟨s0, rfl, ?_, fun i hl => ?_⟩
  · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hn 1 (Nat.le_refl _) (by simp))).1 rfl
    cases a <;> simp at hab
    exact (init_iff mo hc hwd hwv hi hM hι hE hΓw (ok s0 (.head _)) ha).2 rfl
  · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hn (i + 2) (by omega) (by simp at hl ⊢; omega))).2 i hl rfl
    cases a <;> simp at hab
    exact (step_iff mo hc hwd hwv hi hb hM hι hE hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) ha).2 rfl

include hb in
/-- Where `ref trace` says state `k` of a trace is the first that is
not of a behavior (`firstWrong`), in every model: the trace is empty, or
its first state is not initial (`k = 1`), or it is and each step before
state `k` is one the specification allows and the step to state `k` is
not. -/
theorem trace_wrong {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true) {k : _root_.Nat}
    (h : md.firstWrong trace = .ok (some k)) :
    trace = [] ∨ ∃ s0 rest, trace = s0 :: rest ∧ (k = 1 → ¬ (specSys M ι Γ defs md).init s0) ∧
      ((h2 : 2 ≤ k) → (specSys M ι Γ defs md).init s0 ∧ ∃ hk : k ≤ trace.length,
        (∀ i (hi : i + 2 < k), (specSys M ι Γ defs md).step trace[i] trace[i + 1]) ∧
        ¬ (specSys M ι Γ defs md).step trace[k - 2] trace[k - 1]) := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  unfold Model.firstWrong at h
  cases trace with
  | nil => exact .inl rfl
  | cons s0 rest =>
  right
  simp only [List.head?_cons] at h
  obtain ⟨h1, hkn, hk, hbefore⟩ := firstAt_some h
  have hstep : ∀ i (hl : i + 1 < (s0 :: rest).length) b, md.step (s0 :: rest)[i] (s0 :: rest)[i + 1] = .ok b →
      ((specSys M ι Γ defs md).step (s0 :: rest)[i] (s0 :: rest)[i + 1] ↔ b = true) := fun i hl b hsb =>
    step_iff mo hc hwd hwv hi hb hM hι hE hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) hsb
  have hinit : ∀ b, md.init.allM (·.holdsInit md.c s0) = .ok b → ((specSys M ι Γ defs md).init s0 ↔ b = true) :=
    fun b hb => init_iff mo hc hwd hwv hi hM hι hE hΓw (ok s0 (.head _)) hb
  refine ⟨s0, rest, rfl, fun hk1 => ?_, fun hk2 => ?_⟩
  · subst hk1
    obtain ⟨a, ha, hab⟩ := (firstWrong_bad hk).1 rfl
    cases a <;> simp at hab
    simp [hinit _ ha]
  · refine ⟨?_, hkn, fun i hi => ?_, ?_⟩
    · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hbefore 1 (Nat.le_refl _) (by omega))).1 rfl
      cases a <;> simp at hab
      exact (hinit _ ha).2 rfl
    · obtain ⟨a, ha, hab⟩ := (firstWrong_bad (hbefore (i + 2) (by omega) hi)).2 i (by omega) rfl
      cases a <;> simp at hab
      exact (hstep i (by omega) _ ha).2 rfl
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      obtain ⟨a, ha, hab⟩ := (firstWrong_bad hk).2 j (by omega) rfl
      cases a <;> simp at hab
      have h' := hstep j (by omega) _ ha
      intro hs
      have e1 : (s0 :: rest)[j + 2 - 2]'(by omega) = (s0 :: rest)[j]'(by omega) := by simp
      have e2 : (s0 :: rest)[j + 2 - 1]'(by omega) = (s0 :: rest)[j + 1]'(by omega) := by simp
      rw [e1, e2] at hs
      exact absurd (h'.1 hs) (by simp)


include hb in
/-- Where `ref trace` says a trace is a behavior (`firstWrong`) and
its last state steps back to state `j` (`md.step`, `loop`) or not (`not
a lasso`): in every model, the lasso it draws starts in an initial state,
and each of its steps is one the specification allows exactly where ref
says the step back is. The trace's states are as `ref` checks them. -/
theorem trace_lasso {trace : List State}
    (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    (h : md.firstWrong trace = .ok none) {j : _root_.Nat} (hj : j < trace.length) {b : Bool}
    (hl : md.step (trace[trace.length - 1]'(by omega)) trace[j] = .ok b) :
    (specSys M ι Γ defs md).init (lasso trace j hj 0) ∧
      ((∀ i, (specSys M ι Γ defs md).step (lasso trace j hj i) (lasso trace j hj (i + 1))) ↔ b = true) := by
  have ok : ∀ s ∈ trace, StateOk M ι vars s := fun s hs => stateOk_of_check hM hι (hok s hs)
  obtain ⟨s0, hs0, hinit, hsteps⟩ := trace_behaves mo hc hwd hwv hi hb hM hι hE hΓw hok h
  have get : ∀ a c (ha : a < trace.length) (hc : c < trace.length), a = c → trace[a] = trace[c] := by
    intro a c _ _ e; subst e; rfl
  have back := step_iff mo hc hwd hwv hi hb hM hι hE hΓw (ok _ (List.getElem_mem _)) (ok _ (List.getElem_mem _)) hl
  refine ⟨?_, ⟨fun hall => ?_, fun hbt => fun i => ?_⟩⟩
  · have e0 : lasso trace j hj 0 = trace[0]'(by omega) := get _ _ _ _ (lassoAt_of_lt (by omega))
    have : trace[0]'(by omega) = s0 := by
      cases trace with
      | nil => simp at hj
      | cons a l => simpa using hs0
    rw [e0, this]; exact hinit
  · have e1 : lasso trace j hj (trace.length - 1) = trace[trace.length - 1]'(by omega) :=
      get _ _ _ _ (lassoAt_of_lt (by omega))
    have e2 : lasso trace j hj (trace.length - 1 + 1) = trace[j] := get _ _ _ _ (by
      unfold lassoAt
      rw [show trace.length - 1 + 1 = trace.length by omega]
      simp [show ¬ trace.length < j by omega])
    have := hall (trace.length - 1)
    rw [e1, e2] at this
    exact back.1 this
  · have hl' := lassoAt_lt hj i
    rcases lassoAt_succ hj i with e | ⟨e1, e2⟩
    · have hp : lassoAt trace.length j i + 1 < trace.length := by have := lassoAt_lt hj (i + 1); omega
      have := hsteps _ hp
      have e' : lasso trace j hj (i + 1) = trace[lassoAt trace.length j i + 1] := get _ _ _ _ e
      rw [e']; exact this
    · have a1 : lasso trace j hj i = trace[trace.length - 1]'(by omega) := get _ _ _ _ e1
      have a2 : lasso trace j hj (i + 1) = trace[j] := get _ _ _ _ e2
      rw [a1, a2]; exact back.2 hbt

end

universe u in
/-- A model's states of a behavior of the specification, of a module and
specification of the fragment, its constraints too, are ref's: an initial
one is a state ref finds initial, and a step from a state ref reaches is
a step of ref's search, each to a state of ref's values. -/
theorem reached {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {init outside : List State} (hin : md.initial = .ok (init, outside))
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    (hkM : ∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t)))
    (hakM : ∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t))) :
    (∀ m, modelInit M ι Γ defs vars md m → ∃ u ∈ init, StateOk M ι vars u ∧
      m = fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default) ∧
    (∀ s ts out, md.successors s = .ok (ts, out) → StateOk M ι vars s →
      ∀ m', modelStep M ι Γ defs vars md (fun x => ((s.lookup x).map (M.ofVal ι)).getD M.default) m' →
      ∃ u ∈ ts, StateOk M ι vars u ∧ m' = fun x => ((u.lookup x).map (M.ofVal ι)).getD M.default) := by
  subst hwv
  have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
    (mo.envNil hΓw hwd)
  -- a state the model's constraints allow, ref's allow
  have inM : ∀ {s0 : Option State} {t : State} {b}, StateOk M ι w.vars t →
      (∀ e ∈ md.constraints, M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t))) →
      (∀ s1, s0 = some s1 → StateOk M ι w.vars s1 ∧
        ∀ e ∈ md.actionConstraints, M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s1 t))) →
      md.inModel s0 t = .ok b → b = true := by
    intro s0 t b ht hK hA h
    unfold Model.inModel at h
    obtain ⟨b1, h1, h⟩ := bind_ok h
    have e1 : b1 = true := by
      cases b1
      · obtain ⟨e, he, hf⟩ := by simpa using allM_ok h1
        exact absurd (hK e he) (hkM e he t ht hf)
      · rfl
    subst e1
    cases s0 with
    | none => have : Except.ok (ε := Err) true = .ok b := h; cases this; rfl
    | some s1 =>
      obtain ⟨hs1, hA⟩ := hA s1 rfl
      obtain ⟨b2, h2, h⟩ := bind_ok h
      have e2 : b2 = true := by
        cases b2
        · obtain ⟨e, he, hf⟩ := by simpa using allM_ok h2
          exact absurd (hA e he) (hakM e he s1 t hs1 ht hf)
        · rfl
      subst e2
      have : Except.ok (ε := Err) true = .ok b := h; cases this; rfl
  refine ⟨fun m hb0 => ?_, fun s ts out hsucc hok m' hst => ?_⟩
  obtain ⟨hm, hI, hK⟩ := hb0
  unfold Model.initial at hin
  obtain ⟨is, his, hpart⟩ := bind_ok hin
  unfold Model.initStates at his
  obtain ⟨cs, hcs, hf⟩ := bind_ok his
  have hg := candidates_gen hu hcs
  rw [hc] at hg
  obtain ⟨hA2, cA, hhA⟩ : md.initAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.initAtom.1 ∧
      M.holds (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) md.initAtom.1 (mom M m none m)) := by
    unfold Model.initAtom
    split
    next a hfd =>
      have hmem := List.mem_of_find?_eq_some hfd
      obtain ⟨e', pos, he', ce'⟩ := hi _ hmem
      cases he'
      exact ⟨rfl, ce', (hI e' true hmem).2 rfl⟩
    next => exact ⟨rfl, .bool true, (holds_of_rep (ι := ι) (rep_bool true)).2 rfl⟩
  rw [hA2] at hg
  obtain ⟨u, hu', hok, hbu⟩ :=
    genStates_M hM hι rfl mo.hv hE (s := none) (fun _ e => by cases e) hm (Nat.le_refl _)
      ((mo.envNil hΓw hwd)) cA hhA hg
  obtain ⟨bb, hbb⟩ := filterM_total hf u hu'
  have hbt : bb = true := by
    have ha := allM_ok hbb
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨f, hfm, hff⟩ := ha
      obtain ⟨e', pos, rfl, ce'⟩ := hi f hfm
      simp only [Ltl.holdsInit, hc] at hff
      obtain ⟨b', eb, hpos⟩ := bind_ok hff
      have h1 := fragment_holds hM hι mo hΓw hwd rfl hE (stRep_init hok rfl) ce' eb
      have h2 : M.holds (M.sem (M.constScope ι Γ) defs e' (M.moment ι u u)) ↔ pos = true := by
        have := hI e' pos hfm; rw [hbu] at this; exact this
      have hbp : b' = pos := Bool.eq_iff_iff.2 (h1.symm.trans h2)
      subst hbp
      simp [pure, Except.pure] at hpos
    · rfl
  subst hbt
  have hui := (filterM_ok hf u).2 ⟨hu', hbb⟩
  obtain ⟨bi, hbi⟩ := partitionM_total hpart u hui
  have hbi' := inM hok (fun e he => by have := hK e he; rw [hbu] at this; exact this) (fun _ e => by cases e) hbi
  subst hbi'
  exact ⟨u, partitionM_true hpart u hui hbi, hok, hbu⟩
  obtain ⟨hm, hB, hK, hA⟩ := hst
  have hsucc0 := hsucc
  unfold Model.successors at hsucc
  obtain ⟨ss, hss, hpart⟩ := bind_ok hsucc
  unfold Model.steps at hss
  obtain ⟨cs, hcs, hf⟩ := bind_ok hss
  have hg := candidates_gen hu hcs
  rw [hc] at hg
  obtain ⟨hA2, cA, hhA⟩ : md.stepAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.stepAtom.1 ∧
      M.holds (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) md.stepAtom.1
        (mom M (M.moment ι s s).cur (some s) m')) := by
    unfold Model.stepAtom
    cases hbx : md.box with
    | nil => exact ⟨rfl, .bool true, (holds_of_rep (ι := ι) (rep_bool true)).2 rfl⟩
    | cons a rest =>
      have hmem : a ∈ md.box := hbx ▸ .head _
      have ha2 := (hb.atoms a hmem).1
      have ca := hb.head a rest hbx
      refine ⟨ha2, ca, ?_⟩
      obtain ⟨a1, a2⟩ := a
      simp only at ha2
      subst ha2
      exact hB a1 hmem
  rw [hA2] at hg
  obtain ⟨u, hu', hok', hbu⟩ :=
    genStates_M hM hι rfl mo.hv hE (s := some s) (fun _ e => by cases e; exact hok.curRep) hm (Nat.le_refl _)
      ((mo.envNil hΓw hwd)) cA hhA hg
  obtain ⟨bb, hbb⟩ := filterM_total hf u hu'
  have hbt : bb = true := by
    have hbb' := hbb
    unfold Model.step at hbb'
    have ha := allM_ok hbb'
    cases bb
    · simp only [Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨⟨e', ρa⟩, ham, haf⟩ := ha
      obtain ⟨ha2, ca⟩ := hb.atoms _ ham
      simp only at ha2
      subst ha2
      obtain ⟨w₀, k₀, hen, hk₀, hd₀, hv₀, hst₀, hen₀⟩ := hb.enabled
      have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
      have h1 := atom_holds mo hc hwd rfl hb.states hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hok hok' (a := (e', [])) ⟨⟨nofun, nofun⟩, ca⟩
        (v := false) haf
      have h2 := hB e' ham
      rw [hbu] at h2
      exact absurd (h1.1 h2) (by simp)
    · rfl
  subst hbt
  have hui := (filterM_ok hf u).2 ⟨hu', hbb⟩
  obtain ⟨bi, hbi⟩ := partitionM_total hpart u hui
  have hin2 : u ∈ ts := partitionM_true hpart u hui (by
    obtain ⟨bm, hbm, -⟩ := bind_ok hbi
    have := inM hok' (fun e he => by have := hK e he; rw [hbu] at this; exact this)
      (fun s1 e => by cases e; exact ⟨hok, fun e he => by have := hA e he; rw [hbu] at this; exact this⟩) hbm
    subst this
    simp [hbm, pure, Except.pure, bind, Except.bind])
  exact ⟨u, hin2, hok', hbu⟩

universe u in
/-- Each state of each behavior of the specification in a model, of a
module and specification of the fragment, its constraints too, is one
ref's search reaches, of ref's values. -/
theorem behavior_reached {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {init outside : List State} (hin : md.initial = .ok (init, outside))
    (hall : ∀ s, (searched md.successors init).Reachable s → ∃ r, md.successors s = .ok r)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    (hkM : ∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t)))
    (hakM : ∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t)))
    {b : _root_.Nat → _root_.String → V} (hb0 : modelInit M ι Γ defs vars md (b 0))
    (hbs : ∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) :
    ∀ k, ∃ s, (searched md.successors init).Reachable s ∧ StateOk M ι vars s ∧
      b k = fun x => ((s.lookup x).map (M.ofVal ι)).getD M.default := by
  obtain ⟨hI0, hS⟩ := reached mo hc hwd hwv hu hi hb hin hM hι hE hΓw hkM hakM
  intro k
  induction k with
  | zero =>
    obtain ⟨u, hu', hok, hbu⟩ := hI0 _ hb0
    exact ⟨u, ⟨0, .init hu'⟩, hok, hbu⟩
  | succ k ih =>
    obtain ⟨s, hrs, hok, hbk⟩ := ih
    rcases hbs k with hst | hst
    · exact ⟨s, hrs, hok, hst ▸ hbk⟩
    · rw [hbk] at hst
      obtain ⟨⟨ts, out⟩, hsucc⟩ := hall s hrs
      obtain ⟨u, hu', hok', hbu⟩ := hS s ts out hsucc hok _ hst
      have hsu : (searched md.successors init).step s u := ⟨ts, out, hsucc, hu'⟩
      obtain ⟨j, hj⟩ := hrs
      exact ⟨u, ⟨j + 1, .step hj hsu⟩, hok', hbu⟩

universe u in
/-- Each behavior of the specification in a model, its every step one the
specification allows, of a module and specification of the fragment, its
constraints too, is a run of ref's search, of ref's values: from a state
ref finds initial, step by step. -/
theorem behavior_run {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {init outside : List State} (hin : md.initial = .ok (init, outside))
    (hall : ∀ s, (searched md.successors init).Reachable s → ∃ r, md.successors s = .ok r)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    (hkM : ∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t)))
    (hakM : ∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t)))
    {b : _root_.Nat → _root_.String → V} (hb0 : modelInit M ι Γ defs vars md (b 0))
    (hbs : ∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) :
    ∃ r : _root_.Nat → State, r 0 ∈ init ∧ (∀ k, (searched md.successors init).step (r k) (r (k + 1))) ∧
      ∀ k, StateOk M ι vars (r k) ∧ b k = fun x => ((r k).lookup x).map (M.ofVal ι) |>.getD M.default := by
  obtain ⟨hI0, hS⟩ := reached mo hc hwd hwv hu hi hb hin hM hι hE hΓw hkM hakM
  let P (k : _root_.Nat) (s : State) : Prop := (searched md.successors init).Reachable s ∧ StateOk M ι vars s ∧
    b k = fun x => ((s.lookup x).map (M.ofVal ι)).getD M.default
  have h0 : ∃ s, s ∈ init ∧ P 0 s := by
    obtain ⟨u, hu', hok, hbu⟩ := hI0 _ hb0
    exact ⟨u, hu', ⟨0, .init hu'⟩, hok, hbu⟩
  have hn : ∀ k (s : {s // P k s}), ∃ u : {u // P (k + 1) u}, (searched md.successors init).step s.1 u.1 := by
    rintro k ⟨s, hrs, hok, hbk⟩
    have hst := hbs k
    rw [hbk] at hst
    obtain ⟨⟨ts, out⟩, hsucc⟩ := hall s hrs
    obtain ⟨u, hu', hok', hbu⟩ := hS s ts out hsucc hok _ hst
    have hsu : (searched md.successors init).step s u := ⟨ts, out, hsucc, hu'⟩
    obtain ⟨j, hj⟩ := hrs
    exact ⟨⟨u, ⟨j + 1, .step hj hsu⟩, hok', hbu⟩, hsu⟩
  let r' : (k : _root_.Nat) → {s // P k s} := fun k => Nat.rec ⟨h0.choose, h0.choose_spec.2⟩
    (fun k ih => (hn k ih).choose) k
  refine ⟨fun k => (r' k).1, h0.choose_spec.1, fun k => (hn k (r' k)).choose_spec, fun k => ⟨(r' k).2.2.1, (r' k).2.2.2⟩⟩

/-- A formula means the same of two behaviors where each of its atoms
does at each of their steps. -/
theorem Ltl.sat_congr {α σ τ : Type _} {I : α → σ → σ → Bool → Prop} {J : α → τ → τ → Bool → Prop} :
    ∀ (f : Ltl α) {r : _root_.Nat → σ} {b : _root_.Nat → τ},
      f.All (fun a => ∀ k pos, I a (r k) (r (k + 1)) pos ↔ J a (b k) (b (k + 1)) pos) → (f.Sat I r ↔ f.Sat J b)
  | .atom _ _, _, _, h => h 0 _
  | .tt, _, _, _ | .ff, _, _, _ => Iff.rfl
  | .and f g, _, _, h => and_congr (Ltl.sat_congr f h.1) (Ltl.sat_congr g h.2)
  | .or f g, _, _, h => or_congr (Ltl.sat_congr f h.1) (Ltl.sat_congr g h.2)
  | .always f, _, _, h => forall_congr' fun i => Ltl.sat_congr f (h.imp fun _ ha k => ha (i + k))
  | .eventually f, _, _, h => exists_congr fun i => Ltl.sat_congr f (h.imp fun _ ha k => ha (i + k))

theorem Ltl.All.and {α : Type _} {P Q : α → Prop} : ∀ {f : Ltl α}, f.All P → f.All Q → f.All fun a => P a ∧ Q a
  | .atom _ _, hp, hq => ⟨hp, hq⟩
  | .tt, _, _ | .ff, _, _ => trivial
  | .and f g, hp, hq | .or f g, hp, hq =>
    ⟨Ltl.All.and (f := f) hp.1 hq.1, Ltl.All.and (f := g) hp.2 hq.2⟩
  | .always f, hp, hq | .eventually f, hp, hq => Ltl.All.and (f := f) hp hq

universe u in
/-- The states of a run ref's search finds, of a module and specification
of the fragment, have values every model has. -/
theorem run_ok {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {is} (his : md.initStates = .ok is) {k : _root_.Nat} {p : _root_.Nat → State} (h0 : p 0 ∈ is)
    (hs : ∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2):
    ∀ i ≤ k, StateOk M ι vars (p i) := by
  subst hwv
  have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
    (mo.envNil hΓw hwd)
  intro i
  induction i with
  | zero =>
    intro _
    unfold Model.initStates at his
    obtain ⟨cs, hcs, hf⟩ := bind_ok his
    have hin := ((filterM_ok hf (p 0)).1 h0).1
    obtain ⟨hA2, cA⟩ : md.initAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.initAtom.1 := by
      unfold Model.initAtom
      split
      next a hfd =>
        obtain ⟨e', pos, he', ce'⟩ := hi _ (List.mem_of_find?_eq_some hfd)
        cases he'
        exact ⟨rfl, ce'⟩
      next => exact ⟨rfl, .bool true⟩
    have hcs' : md.candidates none (md.initAtom.1, []) = .ok cs := by rw [← hA2]; exact hcs
    exact candidates_ok (cr := fun _ => M.default) hM hι rfl mo.hv hE hc hu (fun _ e => by cases e) hr0 cA hcs' _ hin
  | succ i ih =>
    intro hik
    obtain ⟨ss, hss, hm⟩ := hs i (by omega)
    unfold Model.steps at hss
    obtain ⟨cs, hcs, hf⟩ := bind_ok hss
    have hin := ((filterM_ok hf _).1 hm).1
    obtain ⟨hA2, cA⟩ : md.stepAtom.2 = [] ∧ Core θ (opsOf defs S) Rs md.stepAtom.1 := by
      unfold Model.stepAtom
      cases hbx : md.box with
      | nil => exact ⟨rfl, .bool true⟩
      | cons a rest => exact ⟨(hb.atoms a (hbx ▸ .head _)).1, hb.head a rest hbx⟩
    have hcs' : md.candidates (some (p i)) (md.stepAtom.1, []) = .ok cs := by rw [← hA2]; exact hcs
    exact candidates_ok hM hι rfl mo.hv hE hc hu (fun _ e => by cases e; exact (ih (by omega)).curRep) hr0 cA hcs' _ hin

universe u in
/-- Where `ref model` reports a deadlock, by the whole search or one cut
short, a run of the specification ends
at a state from which the next-state action allows no step, to any state
of the model's, in every model where the constants and the run's states
are as ref has them. The module, its initial predicate's conjuncts, its
actions and the next-state action are of the fragment. -/
theorem deadlock_reached {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    (hn : ∀ a, md.next = some a → a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1)
    {d} (h : md.ReportsDeadlock d) :
    ∃ a, md.next = some a ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) → 
      (specSys M ι Γ defs md).init (p 0) ∧ (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1))) ∧
      ∀ m' : _root_.String → V, (∀ x ∉ vars, m' x = M.default) →
        ¬ M.holds (M.sem (M.constScope ι Γ) defs a.1 ⟨(M.moment ι (p k) (p k)).cur, m', false⟩) := by
  obtain ⟨init, outside, nx, ρ, hin, hnx, k, s, -, hk, hmv⟩ := Model.reports_deadlock h
  obtain ⟨is, his, p, h0, hs, hpk⟩ := reach_run hin hk
  refine ⟨(nx, ρ), hnx, k, p, fun V M hM ι hι hΓw => ?_⟩
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw
    fun i hik q hq => (run_ok mo hc hwd hwv hu hi hb his h0 hs hM hι hE hΓw i hik q hq).2.2
  refine ⟨hinit, hstep, fun m' hm' hh => ?_⟩
  subst hwv
  obtain ⟨hρ, cn⟩ := hn _ hnx
  simp only at hρ cn
  subst hρ
  have hr0 : EnvRep M ι θ w.defs w n (opsOf defs S) Rs []
      (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
    (mo.envNil hΓw hwd)
  rw [← hpk] at hmv
  unfold Model.moves at hmv
  obtain ⟨cs, hcs, hany⟩ := bind_ok hmv
  have hg := candidates_gen hu hcs
  rw [hc] at hg
  obtain ⟨u, hu', hoku, hbu⟩ :=
    genStates_M hM hι rfl mo.hv hE (s := some (p k)) (fun _ e => by cases e; exact (ok k (Nat.le_refl _)).curRep) hm'
      (Nat.le_refl _) ((mo.envNil hΓw hwd)) cn hh hg
  have ha := anyM_ok hany
  simp only [Bool.false_eq_true, ↓reduceIte] at ha
  have hf := ha u hu'
  cases hq : Ref.holds md.c (p k) (some u) [] nx with
  | error => simp [hq, bind, Except.bind] at hf
  | ok b =>
    have hb0 : b = false := by
      cases b
      · rfl
      · simp [hq, bind, Except.bind, pure, Except.pure] at hf
    subst hb0
    simp only [Ref.holds, hc] at hq
    have h1 := fragment_holds hM hι mo hΓw hwd rfl hE (stRep_step (ok k (Nat.le_refl _)) hoku) cn hq
    rw [hbu] at hh
    exact absurd (h1.1 hh) (by simp)


/-- A property's atom ref decides, evaluated with `ρ`: of `AtomE`, or
`ENABLED` of an action an instance marks (`atomIn`), its twin of the
fragment and each variable of the instance a name of no variable of the
module, valued a name of the fragment; or the name of a definition with
no parameters, of `AtomE`, that `ρ` does not bind. -/
inductive PropAtom (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) : Expr → Prop
  | atom {e} : AtomE θ O R e → PropAtom θ O R vars defs ρ e
  | marked {y xs t} : enabledMarks y = some (xs, t) → Core θ O R t →
      (∀ p ∈ xs, Core θ O R (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"]) →
      PropAtom θ O R vars defs ρ (.op "ENABLED" [y])
  | name {y d} : ρ.lookup y = none → (y, [], d) ∈ defs → AtomE θ O R d → PropAtom θ O R vars defs ρ (.name y)

/-- Of an atom of `AtomE`, `atomIn` is `semIn`. -/
theorem atomIn_atomE {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {ι : _root_.String → U} {κ : Scope U}
    {ρ : Env} {e : Expr} (ae : AtomE θ (opsOf defs S) Rs e) :
    atomIn M ι κ defs ρ e = semIn M ι κ defs ρ e := by
  refine atomIn_of_none fun y he => ?_
  cases ae with
  | core ce =>
    subst he
    have hO : "ENABLED" ∉ opsOf defs S := fun h => by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      exact (mo.hr q (List.mem_filter.1 hq).1).1 (by rw [e]; simp [reserved])
    rcases ce.op_known hO with h | h | h | h | h | h | h
    · exact absurd h (by decide)
    · have := List.mem_map_of_mem (f := Prod.fst) h
      simp [preOps] at this
    all_goals first | exact absurd h (by decide) | exact enabledMarks_core mo (ce.args_inv hO (by decide) _ (by simp))
  | enabled cy =>
    simp only [Expr.op.injEq, List.cons.injEq, and_true, true_and] at he
    subst he; exact enabledMarks_core mo cy
  | not => exact absurd (Expr.op.inj he).1 (by decide)
  | iff => exact absurd (Expr.op.inj he).1 (by decide)
  | conn ho => rcases ho with rfl | rfl | rfl <;> exact absurd (Expr.op.inj he).1 (by decide)
  | quant => cases he
  | act ho => rcases ho with rfl | rfl <;> exact absurd (Expr.op.inj he).1 (by decide)

/-- What `xs.mapM` gives, each name with the value `f` gives its pair's
other: a name's first value is its first pair's. -/
theorem mapM_pairs_lookup {f : _root_.String → Ref.M Val} :
    ∀ {xs : List (_root_.String × _root_.String)} {own : State},
    xs.mapM (fun p => do pure (p.1, ← f p.2)) = .ok own → ∀ x,
      (xs.lookup x = none ∧ own.lookup x = none) ∨
      ∃ z v, xs.lookup x = some z ∧ own.lookup x = some v ∧ f z = .ok v
  | [], own, h, x => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact .inl ⟨rfl, rfl⟩
  | (a, z) :: xs, own, h, x => by
    rw [List.mapM_cons] at h
    obtain ⟨p, hp, h⟩ := bind_ok h
    obtain ⟨v, hv, hp⟩ := bind_ok hp
    cases hp
    obtain ⟨own', hown, h⟩ := bind_ok h
    cases h
    by_cases hx : x = a
    · subst hx; exact .inr ⟨z, v, by simp [List.lookup], by simp [List.lookup], hv⟩
    · have hb : (x == a) = false := by simp [hx]
      simp only [List.lookup, hb]
      exact mapM_pairs_lookup hown x

/-- What `xs.mapM` gives, each a pair's name with the value `f` gives
its other. -/
theorem mapM_pairs_mem {f : _root_.String → Ref.M Val} :
    ∀ {xs : List (_root_.String × _root_.String)} {own : State},
    xs.mapM (fun p => do pure (p.1, ← f p.2)) = .ok own → ∀ p ∈ own, ∃ z, (p.1, z) ∈ xs ∧ f z = .ok p.2
  | [], own, h, p, hp => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hp
  | (a, z) :: xs, own, h, p, hp => by
    rw [List.mapM_cons] at h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨v, hv, hq⟩ := bind_ok hq
    cases hq
    obtain ⟨own', hown, h⟩ := bind_ok h
    cases h
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨z, .head _, hv⟩
    · obtain ⟨z', hz, hf⟩ := mapM_pairs_mem hown p hp
      exact ⟨z', .tail _ hz, hf⟩

/-- The current values the twin of an instance's marked `ENABLED` reads: `f z` of each variable that stands for `z`, else `c`. -/
def twinCur {U : Type _} (xs : List (_root_.String × _root_.String)) (f : _root_.String → U) (c : _root_.String → U) :
    _root_.String → U := fun x => match xs.lookup x with
  | some z => f z
  | none => c x

universe u in
/-- Where ref answers `ENABLED A` of an action an instance marks
(`enabledAt`), it answers as `atomIn` has it, in every model. -/
theorem enabledAt_marked_env {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World} {n : _root_.Nat}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hst : w.states = none) (hen : w.enabled = none ∧ w.cdot = none)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment V}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur) {ρ : Env} {ρ' : Scope V} {O : List _root_.String} (hr : ∀ w₁ : World, w₁.defs = w.defs → ∀ N : _root_.Nat, EnvRep M ι θ w.defs w₁ N O Rs ρ ρ')
    {y : Expr} {xs : List (_root_.String × _root_.String)} {T : Expr} (hm : enabledMarks y = some (xs, T))
    (cT : Core θ O Rs T)
    (hxs : ∀ p ∈ xs, Core θ (opsOf defs S) Rs (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"])
    {b : Bool} (hb : enabledAt (tie Oracle.exec w n) s ρ y = .ok b) :
    (∃ t', M.holds (M.den ρ' T { cur := twinCur xs (fun z => semIn M ι (M.constScope ι Γ) defs [] (.name z) μ) μ.cur, nxt := t' })) ↔ b = true := by
  have hE : EnabledOk M ι θ w.defs w := enabledOk_blind rfl hst hen
  unfold enabledAt at hb
  rw [hm] at hb
  obtain ⟨own, hown, hb⟩ := bind_ok hb
  rw [tie_w] at hb
  replace hown : xs.mapM (fun p => do pure (p.1, ← (tie Oracle.exec w n).ev (.mk s none false) [] (.name p.2))) = .ok own := by
    rw [← hown]
  -- each value `own` gives a variable of the instance is the model's
  have hsn : StRep M ι (.mk s none false) μ :=
    ⟨hsm.1, hsm.2.1, fun _ _ e => by cases e⟩
  have hval : ∀ {z v}, Core θ (opsOf defs S) Rs (.name z) →
      (tie Oracle.exec w n).ev (.mk s none false) [] (.name z) = .ok v →
      Rep M ι v (semIn M ι (M.constScope ι Γ) defs [] (.name z) μ) := fun cz ev =>
    fragment_rep_in hM hι mo hΓw hwd hwv hE hsn ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ cz ev
  have hok : StateOk M ι (vars ++ xs.map (·.1)) (s ++ own) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact ⟨List.mem_append_left _ (hs p hp).1, (hs p hp).2⟩
    · obtain ⟨z, hz, ev⟩ := mapM_pairs_mem (f := fun y => (tie Oracle.exec w n).ev (.mk s none false) [] (.name y)) hown p hp
      have r := hval (hxs _ hz).1 ev
      exact ⟨List.mem_append_right _ (List.mem_map_of_mem (f := Prod.fst) hz), r.1, r.2.1⟩
  have mo' : ModOk θ Γ defs (vars ++ xs.map (·.1)) S Rs :=
    { mo with hv := (fun x hx h => by
        rcases List.mem_append.1 h with h | h
        · exact mo.hv x hx h
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (hxs p hp).2.2 hx) }
  have hiff := enabled_iff_env mo' (w := { w with vars := w.vars ++ xs.map (·.1) }) (fun x => hwd x)
    (by simp only [hwv]) hM hι (enabledOk_blind (w := { w with vars := w.vars ++ xs.map (·.1) }) rfl hst hen) hΓw hok (fun N => hr { w with vars := w.vars ++ xs.map (·.1) } rfl N) cT hb
  refine Iff.trans (exists_congr fun t' => iff_of_eq (congrArg (fun c => M.holds
    (M.den ρ' T { cur := c, nxt := t' })) ?_)) hiff
  funext x
  unfold twinCur
  show _ = (((s ++ own).lookup x).map (M.ofVal ι)).getD M.default
  rw [List.lookup_append]
  rcases mapM_pairs_lookup (f := fun y => (tie Oracle.exec w n).ev (.mk s none false) [] (.name y)) hown x with ⟨hx, ho⟩ | ⟨z, v, hx, ho, ev⟩
  · simp only [hx, ho, hmc, Option.or_none]; rfl
  · have hz := mem_of_lookup hx
    simp only [hx, ho, stateOk_none hs (hxs _ hz).2.1, Option.none_or]
    exact (hval (hxs _ hz).1 ev).2.2

universe u in
/-- Where ref answers `ENABLED A` of an action an instance marks
(`enabledAt`), it answers as `atomIn` has it, in every model. -/
theorem enabledAt_marked {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World} {n : _root_.Nat}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hst : w.states = none) (hen : w.enabled = none ∧ w.cdot = none)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment V}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur) {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {y : Expr} {xs : List (_root_.String × _root_.String)} {T : Expr} (hm : enabledMarks y = some (xs, T))
    (cT : Core θ (opsOf defs S) Rs T)
    (hxs : ∀ p ∈ xs, Core θ (opsOf defs S) Rs (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"])
    {b : Bool} (hb : enabledAt (tie Oracle.exec w n) s ρ y = .ok b) :
    M.holds (atomIn M ι (M.constScope ι Γ) defs ρ (.op "ENABLED" [y]) μ) ↔ b = true := by
  have hiff := enabledAt_marked_env mo hwd hwv hM hι hst hen hΓw hs hsm hmc (ρ' := M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs)
    (fun _ _ _ => envRep_vals ((mo.envNil hΓw hwd)) hρ) hm cT hxs hb
  unfold atomIn
  simp only [hm]
  rw [holds_ofProp]
  exact hiff

/-- A name `ρ` does not bind is none of the values it binds. -/
theorem vals_not_mem {y : _root_.String} : ∀ {ρ : Env}, ρ.lookup y = none → y ∉ (vals ρ).map (·.1)
  | [], _ => by simp [vals]
  | (x, b) :: ρ, h => by
    have hxy : (y == x) = false := by
      cases e : y == x
      · rfl
      · simp [List.lookup, e] at h
    have hρ : ρ.lookup y = none := by simpa [List.lookup, hxy] using h
    have hne : y ≠ x := by simpa using hxy
    cases b <;> simp [vals, hne, vals_not_mem hρ]

universe u in
/-- Where ref finds a property's atom TRUE or FALSE at a step, every
model has it so, as
`atomIn` reads it. -/
theorem propAtom_holds {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) {a : Expr × Env}
    (ha : ValsIn M ι Rs a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1)
    {v : Bool} (ev : md.atom a s t = .ok v) :
    M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι s t)) ↔ v = true := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  obtain ⟨e, ρ⟩ := a
  obtain ⟨hρ, pa⟩ := ha
  dsimp only at hρ pa ⊢
  cases pa with
  | atom ae =>
    rw [atomIn_atomE mo ae]
    exact atom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs ht ⟨hρ, ae⟩ ev
  | @marked y xs T hm cT hxs =>
    unfold Model.atom Ref.holds at ev
    rw [hc] at ev
    have hl := ((envRep_vals (w := w) ((mo.envNil hΓw hwd)) hρ (N := n)).lookup_op
      (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    exact enabledAt_marked mo (fun x => by rw [hd₀]; exact hwd x) (hv₀.trans hwv) hM hι hst₀ hen₀ hΓw hs
      (stRep_step hs ht) rfl hρ hm cT hxs (ev_enabled hst hen.1 hl ev)
  | @name y d hρy hq ae =>
    rw [atomIn_of_none fun _ h => by cases h]
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def hq (M.constScope ι Γ ++ M.preludeScope)
    unfold Model.atom Ref.holds at ev
    rw [hc] at ev
    obtain ⟨va, ea, eb⟩ := bind_ok ev
    cases asBool_ok eb
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
    | succ m =>
      rw [tie_ev] at ea
      obtain ⟨v', ev', hv⟩ := map_ok ea
      have hlk : (tie Oracle.exec w m).lookup ρ y = some (.expr d []) := by
        rw [lookup_eq]; simp [hρy, hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s (some t) false) [] d = .ok v' := by
        simpa [Ctx.eval, hlk] using ev'
      cases canon_bool hv.symm
      have hd := atom_holds (md := { md with c := tie Oracle.exec w m, stateOnly := tie_stateOnly, guide := .top w m }) mo rfl hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw
        hs ht (a := (d, [])) ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, ae⟩
        (show Ref.holds (tie Oracle.exec w m) s (some t) [] d = .ok v by simp [Ref.holds, ev'', asBool, pure, Except.pure, bind, Except.bind])
      rw [← hd]
      have hn : (M.constScope ι (vals ρ)).lookup y = none := lookup_of_not_mem fun h => by
        simp only [constScope, List.map_map, Function.comp_def] at h
        exact vals_not_mem hρy h
      unfold semIn
      rw [den, List.lookup_append, hn, Option.none_or, hl']
      exact Iff.of_eq (congrArg M.holds (by rw [den_agree _ ag]; rfl))

/-- The body of a definition of no parameters that an expression of the fragment names is of the fragment. -/
theorem core_def_body {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} (hxO : y ∉ opsOf defs S)
    (hxR : y ∉ Rs) {d : Expr} (hl : defs.lookup y = some ([], d)) : Core θ (opsOf defs S) Rs d := by
  have hq := mem_of_lookup hl
  rcases mo.hc _ hq with ⟨h1 | ⟨h1, -⟩, -, -⟩ | ⟨-, hS, -⟩ | ⟨-, hS, -⟩ | ⟨hR, -⟩ | ⟨-, hS, -⟩
  · simpa [opsIn] using h1
  · exact absurd rfl h1
  all_goals first
    | exact absurd hR hxR
    | exact absurd (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩) hxO

theorem opsIn_subset : ∀ (ps : List _root_.String) (ks : List Bool), ∀ x ∈ opsIn ps ks, x ∈ ps
  | p :: ps, k :: ks, x, hx => by
    unfold opsIn at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact .head _
      · exact .tail _ (opsIn_subset ps ks x hx)
    · exact .tail _ (opsIn_subset ps ks x hx)
  | [], _, x, hx => by simp [opsIn] at hx
  | _ :: _, [], x, hx => by simp [opsIn] at hx

/-- A call of the fragment is of no definition of parameters whose body is an instance's marked `ENABLED`
(`markedCall`). -/
theorem markedCall_core {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (ρ : Env) {o : _root_.String} {args : List Expr}
    (ce : Core θ (opsOf defs S) Rs (.op o args)) : markedCall defs ρ o args.length = none := by
  rcases hm : markedCall defs ρ o args.length with _ | ⟨ps, xs, t⟩
  · rfl
  exfalso
  obtain ⟨-, y, hl, hy, hps, -⟩ := markedCall_some hm
  have hq := mem_of_lookup hl
  have hres := (mo.hr _ hq).1
  have hoO : o ∈ opsOf defs S := List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hps]⟩, rfl⟩
  obtain ⟨-, -, -, hR, hs⟩ := ce.call_inv hres
  have hP : ∀ x ∈ reserved, x ∉ opsIn ps (θ o) ++ opsOf defs S := fun x hx h => by
    rcases List.mem_append.1 h with h | h
    · exact ((mo.hr _ hq).2 x (opsIn_subset _ _ _ h)).1 hx
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 h
      exact (mo.hr q (List.mem_filter.1 hq').1).1 hx
  rcases mo.hc _ hq with ⟨h1 | ⟨-, hS, -⟩, -, -, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨hR', -⟩ | ⟨h, -⟩
  · have := enabledMarks_of_O hP (h1.args_inv (hP "ENABLED" (by simp [reserved])) (by decide) y (by simp))
    rw [hy] at this; cases this
  · simp [hs] at hS
  · exact hps h
  · exact hps h
  · exact hR hR'
  · exact hps h

/-- An expression of the fragment reads no instance's marked `ENABLED` as `atomIn` does, whatever each name of the
fragment (the names `hname` says) is: its connectives have arguments of the fragment. -/
theorem markedBelow_core_of {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (k : _root_.Nat)
    (hname : ∀ (ρ : Env) x, x ∉ opsOf defs S → x ∉ Rs → markedBelow defs k ρ (.name x) = false) :
    ∀ (ρ : Env) (n : _root_.Nat) (e : Expr), sizeOf e ≤ n → Core θ (opsOf defs S) Rs e → markedBelow defs k ρ e = false := by
  have hO : ∀ x ∈ reserved, x ∉ opsOf defs S := fun x hx h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    exact (mo.hr q (List.mem_filter.1 hq).1).1 hx
  intro ρ n
  induction n generalizing ρ with
  | zero => intro e he; cases e <;> simp at he
  | succ n ih =>
    intro e he ce
    cases e with
    | name x =>
      cases ce with
      | name hx _ hxO hxR => exact hname ρ x hxO hxR
    | op o args =>
      by_cases hE : ∃ y, o = "ENABLED" ∧ args = [y]
      · obtain ⟨y, rfl, rfl⟩ := hE
        have := enabledMarks_core mo (ce.args_inv (hO _ (by simp [reserved])) (by decide) y (by simp))
        simp [markedBelow, this]
      by_cases ho : o ∈ ["~", "/\\", "\\/", "=>", "<=>"]
      · have hc : o ∈ coreOps := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
        have hargs := ce.args_inv (hO o (reserved_of_core hc)) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)
        rw [markedBelow.eq_4 _ _ _ _ _ (fun y h1 h2 => hE ⟨y, h1, h2⟩), markedCall_core mo ρ ce, Option.isSome_none,
          Bool.false_or, Bool.and_eq_false_iff]; right
        rw [List.any_eq_false]
        intro ⟨a, ha⟩ _
        have := ih ρ a (by have := List.sizeOf_lt_of_mem ha; simp at he; omega) (hargs a ha)
        simpa using this
      · rw [markedBelow.eq_4 _ _ _ _ _ (fun y h1 h2 => hE ⟨y, h1, h2⟩), markedCall_core mo ρ ce]
        simp [ho]
    | bind b x s body =>
      have hb : sizeOf body ≤ n := by simp at he; omega
      cases ce with
      | bind _ _ _ _ _ cb => rw [markedBelow.eq_5]; simp [ih _ body hb cb]
      | select _ _ _ cb => rw [markedBelow.eq_5]; simp [ih _ body hb cb]
      | quant _ _ _ _ cb => rw [markedBelow.eq_5]; simp [ih _ body hb cb]
      | unbound _ _ _ _ _ _ _ _ => rw [markedBelow.eq_5]; cases b <;> simp [quantOver]
      | unread _ _ _ _ _ => rw [markedBelow.eq_5]; cases b <;> simp [quantOver]
      | fcnX _ _ _ cb => simp [markedBelow.eq_5, quantOver]
      | recfcn => simp [markedBelow.eq_5, quantOver]
      | recfcnSet => simp [markedBelow.eq_5, quantOver]
    | _ => simp [markedBelow]

/-- An expression of the fragment reads no instance's marked `ENABLED` as `atomIn` does: its connectives have
arguments of the fragment, and a name of the fragment is a definition's only where that is of the fragment. -/
theorem markedBelow_core {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) :
    ∀ (k : _root_.Nat) (ρ : Env) (n : _root_.Nat) (e : Expr), sizeOf e ≤ n → Core θ (opsOf defs S) Rs e →
      markedBelow defs k ρ e = false := by
  intro k
  induction k with
  | zero =>
    intro ρ n e he ce
    exact markedBelow_core_of mo 0 (fun ρ x _ _ => by simp [markedBelow]) ρ n e he ce
  | succ k ih =>
    intro ρ n e he ce
    refine markedBelow_core_of mo (k + 1) (fun ρ x hxO hxR => ?_) ρ n e he ce
    rcases hl : defs.lookup x with _ | ⟨ps, d⟩
    · rw [markedBelow.eq_3 _ _ _ _ (fun _ _ _ h => by simp [hl] at h)]; simp
    cases ps with
    | cons p ps => rw [markedBelow.eq_3 _ _ _ _ (fun _ _ _ h => by simp [hl] at h)]; simp
    | nil =>
      rw [markedBelow.eq_2 _ _ _ _ _ hl, ih [] _ d (Nat.le_refl _) (core_def_body mo hxO hxR hl)]
      simp

/-- An atom of `AtomE` reads no instance's marked `ENABLED` as `atomIn` does. -/
theorem markedBelow_atomE {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {k : _root_.Nat} {ρ : Env} {e : Expr}
    (ae : AtomE θ (opsOf defs S) Rs e) : markedBelow defs k ρ e = false := by
  revert ρ
  induction ae with
  | core ce => intro ρ; exact markedBelow_core mo _ _ _ _ (Nat.le_refl _) ce
  | enabled cy => intro ρ; simp [markedBelow, enabledMarks_core mo cy]
  | not _ ih => intro ρ; simp [markedBelow, ih, markedCall_reserved (show "~" ∈ reserved by simp [reserved, coreOps])]
  | iff _ _ iha ihb => intro ρ; simp [markedBelow, iha, ihb, markedCall_reserved (show "<=>" ∈ reserved by simp [reserved, coreOps])]
  | conn ho _ _ iha ihb =>
    intro ρ
    rcases ho with rfl | rfl | rfl
    · simp [markedBelow, iha, ihb, markedCall_connective (defs := defs) (ρ := ρ) (o := "/\\") (by simp)]
    · simp [markedBelow, iha, ihb, markedCall_connective (defs := defs) (ρ := ρ) (o := "\\/") (by simp)]
    · simp [markedBelow, iha, ihb, markedCall_connective (defs := defs) (ρ := ρ) (o := "=>") (by simp)]
  | quant _ _ _ _ _ ih => intro ρ; rw [markedBelow.eq_5]; simp [ih]
  | act ho =>
    intro ρ
    rcases ho with rfl | rfl
    · simp [markedBelow, markedCall_reserved (defs := defs) (ρ := ρ) (o := "[A]_") (by simp [reserved])]
    · simp [markedBelow, markedCall_reserved (defs := defs) (ρ := ρ) (o := "<<A>>_") (by simp [reserved])]

/-- The name of a definition whose body is an atom of `AtomE` is no instance's marked `ENABLED`. -/
theorem markedBelow_name_atomE {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} {d : Expr}
    (hlk : defs.lookup y = some ([], d)) (ae : AtomE θ (opsOf defs S) Rs d) (k : _root_.Nat) (ρ : Env) :
    markedBelow defs k ρ (.name y) = false := by
  cases k with
  | zero => simp [markedBelow]
  | succ k => rw [markedBelow.eq_2 _ _ _ _ _ hlk, markedBelow_atomE mo ae]; simp

/-- `\\A` and `\\E` over a set with nothing kept unevaluated, an instance's marked `ENABLED` below, where ref tests its
body at each member as `atomK` reads it. -/
theorem quantM_rep (h : M.Axioms) {ι : _root_.String → U} {κ : Scope U}
    {defs : List (_root_.String × List _root_.String × Expr)} {w : World} {n : _root_.Nat} {σ : St} {m : Moment U}
    {k : _root_.Nat} {ρ : Env} {b : Binder} {x : _root_.String} {s body : Expr} {S₀ v : Val} (hb : b = .all ∨ b = .ex)
    (hmb : markedBelow defs k ρ (.bind b x s body) = true) (rS : Rep M ι S₀ (semIn M ι κ defs ρ s m))
    (hT : ∀ l, S₀ = .set l → ∀ u ∈ l, ∀ r, ((tie Oracle.exec w n).ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok r →
      (M.holds (atomK M ι κ defs k ((x, .val u) :: ρ) body m) ↔ r = true))
    (ev : (tie Oracle.exec w n).binder σ ρ b x S₀ body = .ok v) :
    Rep M ι v (atomK M ι κ defs k ρ (.bind b x s body) m) := by
  obtain ⟨gS, wS, eS⟩ := rS
  rw [atomK.eq_5, if_pos hmb]
  cases gS with
  | @set l gl =>
    have hB : ∀ u ∈ l, ∀ r, ((tie Oracle.exec w n).ev σ ((x, .val u) :: ρ) body >>= asBool) = .ok r →
        (M.holds (M.ofProp (∃ u', M.ofVal ι u = M.ofVal ι u' ∧
          M.holds (atomK M ι κ defs k ((x, .val u') :: ρ) body m))) ↔ r = true) := fun u hu r er => by
      rw [← hT l rfl u hu r er, holds_ofProp]
      constructor
      · rintro ⟨u', hu', h'⟩
        have hc : M.constScope ι (vals ((x, .val u') :: ρ)) = M.constScope ι (vals ((x, .val u) :: ρ)) := by
          simp only [vals, Model.constScope, List.map_cons, hu']
        rwa [atomK_congr _ _ _ _ hc (isNone_lookup_cons (fun _ => rfl) _ _ _)] at h'
      · exact fun h' => ⟨u, rfl, h'⟩
    unfold Ctx.binder at ev
    rcases hb with rfl | rfl <;> simp only at ev ⊢
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_All (all_holds h hB (boolean_ok er))
    · obtain ⟨r, er, rfl⟩ := bool_map_ok ev
      rw [eS, ofVal_set]
      exact rep_of_holds isBool_Ex (ex_holds h hB (boolean_ok er))
  | _ =>
    rcases hb with rfl | rfl <;> simp [Ctx.binder, Ctx.all, Ctx.any, boolean, unknown, undef, throw, throwThe,
      MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind] at ev

/-- An operator of the module with parameters is, as ref reads it, its parameters and body, in no scope. -/
theorem ModOk.world_op {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} {ps : List _root_.String} {d : Expr}
    (hq : (y, ps, d) ∈ defs) (hps : ps ≠ []) : (modWorld Γ defs vars).defs.lookup y = some (.op ps d []) := by
  have hg : Γ.lookup y = none := lookup_of_not_mem fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).2.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hq)
  rw [modWorld, List.lookup_append, constEnv, lookup_map_snd _ y Γ, hg, defsEnv_some mo.hn hq]
  cases ps with
  | nil => exact absurd rfl hps
  | cons => rfl

theorem Core.opArgLike_false {O R : List _root_.String} {a : Expr} (ce : Core θ O R a) : opArgLike O a = false := by
  cases a with
  | lambda ps b => exact absurd rfl (ce.not_lambda ps b)
  | name g => cases ce with | name _ _ hO _ => simp [opArgLike, hO]
  | _ => rfl

/-- Parameters bound to arguments of the fragment as `den` binds them are bound to each one's meaning. -/
theorem bindParams_denArgs {Δ : Env} {w : World} {N : _root_.Nat} {O R : List _root_.String} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') :
    ∀ (ps : List _root_.String) (args : List Expr), ps.length = args.length → (∀ a ∈ args, Core θ O R a) →
      M.bindParams ps (M.denArgs ρ' args) = ps.zip (args.map fun a => Meaning.exp (M.den ρ' a))
  | [], [], _, _ => by simp [bindParams]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | p :: ps, a :: args, hl, ca => by
    have ha := ca a (.head _)
    rw [denArgs_cons' hr (fun _ _ _ => ha) ha.opArgLike_false, bindParams_cons_exp]
    simp only [List.map_cons, List.zip_cons_cons]
    rw [bindParams_denArgs hr ps args (by simpa using hl) (fun b hb => ca b (.tail _ hb))]

/-- What a call of a marked `ENABLED`'s operator passes: an expression of the fragment, or a `LAMBDA` whose body is. -/
def ArgOk (θ : Kinds) (O R : List _root_.String) (a : Expr) : Prop :=
  Core θ O R a ∨ ∃ qs b, a = .lambda qs b ∧ Core θ O R b ∧ qs ≠ [] ∧ ∀ q ∈ qs, q ∉ reserved ∧ q ∉ R

/-- What ref passes for an argument read with `ρ`: a `LAMBDA` as the operator it is, else the expression. -/
def argDef (ρ : Env) : Expr → Def
  | .lambda qs b => .op qs b ρ
  | a => .expr a ρ

/-- The argument ref passes a call is `argDef`, in every world with the module's definitions. -/
theorem arg_argDef {O' w n N O R} {ρ : Env} {ρ' : Scope U} (hw : w.defs = Δ) (hr : EnvRep M ι θ Δ w N O R ρ ρ')
    {a : Expr} (ha : ArgOk θ O R a) : (tie O' w n).arg ρ a = argDef ρ a := by
  rcases ha with ca | ⟨qs, b, rfl, -⟩
  · rw [arg_expr hw hr ca]
    cases a with
    | lambda qs b => exact absurd rfl (ca.not_lambda qs b)
    | _ => rfl
  · exact arg_lambda ρ qs b

/-- A property's atom ref decides, evaluated with `ρ`, as `atomK` reads it, through `k` names of definitions: of
`PropAtom`; or the name of a definition with no parameters that `ρ` does not bind and whose body is one (read with no
value bound), or a call of a definition of parameters whose body is an instance's marked `ENABLED`; or `~`, `<=>`,
`/\\`, `\\/` and `=>` of such, or `\\A` or `\\E` of one over a set that has an instance's marked `ENABLED` below. -/
inductive PropAtomK (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) : _root_.Nat → Env → Expr → Prop
  | atom {k ρ e} : AtomE θ O R e → PropAtomK θ O R vars defs k ρ e
  | marked {k ρ y xs t} : enabledMarks y = some (xs, t) → Core θ O R t →
      (∀ p ∈ xs, Core θ O R (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"]) →
      PropAtomK θ O R vars defs k ρ (.op "ENABLED" [y])
  | name {k ρ y d} : ρ.lookup y = none → (y, [], d) ∈ defs → AtomE θ O R d → PropAtomK θ O R vars defs k ρ (.name y)
  | defName {k ρ y d} : ρ.lookup y = none → (y, [], d) ∈ defs → PropAtomK θ O R vars defs k [] d →
      PropAtomK θ O R vars defs (k + 1) ρ (.name y)
  | call {k ρ o ps args y xs t} : ρ.lookup o = none → (o, ps, .op "ENABLED" [y]) ∈ defs → enabledMarks y = some (xs, t) →
      ps ≠ [] → ps.length = args.length → (∀ a ∈ args, ArgOk θ O R a) →
      (∀ j qs b, args[j]? = some (.lambda qs b) → kindAt θ o j = true) → (∀ j, j < ps.length → setAt θ o j = false) →
      (∀ p ∈ ps, p ∉ reserved ∧ p ∉ R) → (∀ p ∈ opsIn ps (θ o), ∀ j, kindAt θ p j = false) →
      Core θ (opsIn ps (θ o) ++ O) R t →
      (∀ p ∈ xs, Core θ O R (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"]) →
      (θ.cdotU = true → ∀ a ∈ args, opArgLike O a = false) → PropAtomK θ O R vars defs k ρ (.op o args)
  | not {k ρ a} : PropAtomK θ O R vars defs k ρ a → PropAtomK θ O R vars defs k ρ (.op "~" [a])
  | iff {k ρ a b} : PropAtomK θ O R vars defs k ρ a → PropAtomK θ O R vars defs k ρ b →
      PropAtomK θ O R vars defs k ρ (.op "<=>" [a, b])
  | conn {k ρ o a b} : (o = "/\\" ∨ o = "\\/" ∨ o = "=>") → PropAtomK θ O R vars defs k ρ a →
      PropAtomK θ O R vars defs k ρ b → PropAtomK θ O R vars defs k ρ (.op o [a, b])
  | quant {k ρ b x s body} : (b = .all ∨ b = .ex) → x ∉ reserved → x ∉ R → SetE θ O R s →
      markedBelow defs k ρ (.bind b x s body) = true →
      (∀ u, PropAtomK θ O R vars defs k ((x, .val u) :: ρ) body) → PropAtomK θ O R vars defs k ρ (.bind b x s body)

/-- A property's atom ref decides, evaluated with `ρ`, as `atomM` reads it: through as many names of definitions as
the module has. -/
abbrev PropAtomM (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (ρ : Env) (e : Expr) : Prop :=
  PropAtomK θ O R vars defs defs.length ρ e

/-- An atom of `PropAtom` is one of `PropAtomK`, read as `atomIn` reads it. -/
theorem PropAtom.toM {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)} {ρ : Env}
    {k : _root_.Nat} {e : Expr} (h : PropAtom θ O R vars defs ρ e) : PropAtomK θ O R vars defs k ρ e := by
  cases h with
  | atom ae => exact .atom ae
  | marked hm cT hxs => exact .marked hm cT hxs
  | name hρ hq ae => exact .name hρ hq ae

/-- An atom of `PropAtomK` is one in every environment that binds the same names, whatever the values. -/
theorem PropAtomK.congr {O R vars : List _root_.String} {defs : List (_root_.String × List _root_.String × Expr)}
    {k : _root_.Nat} {ρ : Env} {e : Expr} (h : PropAtomK θ O R vars defs k ρ e) :
    ∀ ρ₂ : Env, (∀ y, (ρ.lookup y).isNone = (ρ₂.lookup y).isNone) → PropAtomK θ O R vars defs k ρ₂ e := by
  induction h with
  | atom ae => intro ρ₂ _; exact .atom ae
  | marked hm cT hxs => intro ρ₂ _; exact .marked hm cT hxs
  | @name k ρ y d hρ hq ae =>
    intro ρ₂ hl
    exact .name (by simpa [hρ] using (hl y).symm) hq ae
  | @defName k ρ y d hρ hq _ _ =>
    intro ρ₂ hl
    exact .defName (by simpa [hρ] using (hl y).symm) hq ‹_›
  | @call k ρ o ps args y xs t hρ hq hm hps hlen ca hk hs hp ho cT hxs hna =>
    intro ρ₂ hl
    exact .call (by simpa [hρ] using (hl o).symm) hq hm hps hlen ca hk hs hp ho cT hxs hna
  | not _ ih => intro ρ₂ hl; exact .not (ih ρ₂ hl)
  | iff _ _ iha ihb => intro ρ₂ hl; exact .iff (iha ρ₂ hl) (ihb ρ₂ hl)
  | conn ho _ _ iha ihb => intro ρ₂ hl; exact .conn ho (iha ρ₂ hl) (ihb ρ₂ hl)
  | @quant k ρ b x s body hq hx hxR cs hmb _ ih =>
    intro ρ₂ hl
    exact .quant hq hx hxR cs (by rw [← markedBelow_congr k ρ _ ρ₂ hl]; exact hmb)
      fun u => ih u ((x, .val u) :: ρ₂) (isNone_lookup_cons hl _ _ _)

universe u in
/-- Where ref finds a property's atom TRUE or FALSE at a step or a state, every
model has it so, as `atomK` reads it. -/
theorem propAtomK_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment U}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur) :
    ∀ {k : _root_.Nat} {ρ : Env} {e : Expr}, PropAtomK θ (opsOf defs S) Rs vars defs k ρ e → ValsIn M ι Rs ρ →
      ∀ {n : _root_.Nat} {b : Bool},
      (tie Oracle.exec w n).ev (.mk s t false) ρ e = .ok (.bool b) →
      atomK M ι (M.constScope ι Γ) defs k ρ e μ = if b then M.TRUE else M.FALSE := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hr : ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ N, EnvRep M ι θ w.defs w N (opsOf defs S) Rs ρ
      (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun hρ N =>
    envRep_vals ((mo.envNil hΓw hwd)) hρ
  have step : ∀ {ρ n o args b}, (tie Oracle.exec w n).ev (.mk s t false) ρ (.op o args) = .ok (.bool b) →
      ∃ m, n = m + 1 ∧ ∃ v, (tie Oracle.exec w m).op (.mk s t false) ρ o args = .ok v ∧ v.canon = .bool b := by
    intro ρ n o args b ev
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v, ev, hv⟩ := map_ok ev
      exact ⟨m, rfl, v, by simpa [Ctx.eval] using ev, hv.symm⟩
  have side : ∀ {k ρ m} d, (∀ {n b}, (tie Oracle.exec w n).ev (.mk s t false) ρ d = .ok (.bool b) →
      atomK M ι (M.constScope ι Γ) defs k ρ d μ = if b then M.TRUE else M.FALSE) →
      ∀ b', ((tie Oracle.exec w m).ev (.mk s t false) ρ d >>= asBool) = .ok b' →
      atomK M ι (M.constScope ι Γ) defs k ρ d μ = if b' then M.TRUE else M.FALSE := by
    intro k ρ m d ih b' eb
    rcases ed : (tie Oracle.exec w m).ev (.mk s t false) ρ d with _ | vd
    · rw [ed] at eb; cases eb
    rw [ed] at eb; simp only [bind, Except.bind] at eb
    cases asBool_ok eb
    exact ih ed
  -- `ENABLED A` of an action an instance marks, as ref answers it at a depth, is `markedAtom`'s
  have marked : ∀ {ρ : Env} {y : Expr} {xs : List (_root_.String × _root_.String)} {T : Expr}, ValsIn M ι Rs ρ →
      enabledMarks y = some (xs, T) → Core θ (opsOf defs S) Rs T →
      (∀ p ∈ xs, Core θ (opsOf defs S) Rs (.name p.2) ∧ p.1 ∉ vars ∧ p.1 ∉ ["BOOLEAN", "Nat", "Int", "STRING", "$any"]) →
      ∀ {n b}, (tie Oracle.exec w n).ev (.mk s t false) ρ (.op "ENABLED" [y]) = .ok (.bool b) →
      markedAtom M ι (M.constScope ι Γ) defs ρ xs T μ = if b then M.TRUE else M.FALSE := by
    intro ρ y xs T hρ hm cT hxs n b ev
    have hl := ((hr hρ n).lookup_op
      (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    have ev' : ((tie Oracle.exec w n).ev (.mk s t false) ρ (.op "ENABLED" [y]) >>= asBool) = .ok b := by
      rw [ev]; rfl
    have hiff := enabledAt_marked mo (fun x => by rw [hd₀]; exact hwd x) (hv₀.trans hwv) hM hι hst₀ hen₀ hΓw hs
      hsm hmc hρ hm cT hxs (ev_enabled hst hen.1 hl ev')
    rw [atomIn_marked_eq hm] at hiff
    unfold markedAtom at hiff ⊢
    rw [holds_ofProp] at hiff
    unfold ofProp
    split <;> rename_i hP
    · cases hiff.1 hP; rfl
    · cases b
      · rfl
      · exact absurd (hiff.2 rfl) hP
  intro k ρ e pa
  induction pa with
  | @atom k ρ e ae =>
    intro hρ n b ev
    rw [atomK_of_clean (markedBelow_atomE mo ae), atomIn_atomE mo ae]
    exact atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ae hρ ev
  | @marked k ρ y xs T hm cT hxs =>
    intro hρ n b ev
    rw [atomK.eq_1, atomIn_marked_eq hm]
    exact marked hρ hm cT hxs ev
  | @name k ρ y d hρy hq ae =>
    intro hρ n b ev
    have hlk := defs_lookup_of_mem mo.hn hq
    have hcl : markedBelow defs k ρ (.name y) = false := markedBelow_name_atomE mo hlk ae k ρ
    rw [atomK_of_clean hcl, atomIn_of_clean hcl]
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def hq (M.constScope ι Γ ++ M.preludeScope)
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v', ev', hv⟩ := map_ok ev
      have hlk' : (tie Oracle.exec w m).lookup ρ y = some (.expr d []) := by
        rw [lookup_eq]; simp [hρy, hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] d = .ok v' := by
        simpa [Ctx.eval, hlk'] using ev'
      cases canon_bool hv.symm
      have hd := atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ae (ρ := [])
        ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ev''
      rw [← hd]
      have hn : (M.constScope ι (vals ρ)).lookup y = none := lookup_of_not_mem fun h => by
        simp only [constScope, List.map_map, Function.comp_def] at h
        exact vals_not_mem hρy h
      unfold semIn
      rw [den, List.lookup_append, hn, Option.none_or, hl']
      show M.den Δ₀ d μ = _
      rw [den_agree _ ag]; rfl
  | @call k ρ o ps args y xs T hρo hq hm hps hlen cargs hkl hsl hpr hfo cT hxs hna =>
    intro hρ n b ev
    obtain ⟨m, rfl, v, evop, hv⟩ := step ev
    have hlk := defs_lookup_of_mem mo.hn hq
    have hres : o ∉ reserved := (mo.hr _ hq).1
    have hwd₀ : ∀ x, w₀.defs.lookup x = (modWorld Γ defs vars).defs.lookup x := fun x => by rw [hd₀]; exact hwd x
    have hr0 : ∀ (w₁ : World) (N : _root_.Nat), EnvRep M ι θ w₀.defs w₁ N (opsOf defs S) Rs []
        (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun _ _ =>
      (mo.envNil hΓw hwd₀)
    have hrC : ∀ (w₁ : World) (N : _root_.Nat), EnvRep M ι θ w₀.defs w₁ N (opsOf defs S) Rs ρ
        (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun _ _ =>
      envRep_vals ((mo.envNil hΓw hwd₀)) hρ
    have hmc' : markedCall defs ρ o args.length = some (ps, xs, T) := by
      unfold markedCall
      rw [if_pos (by simpa [hρo] using hres), hlk]
      simp [hm, hps, hlen]
    have hat : atomK M ι (M.constScope ι Γ) defs k ρ (.op o args) = callAtom M ι (M.constScope ι Γ) defs ρ ps xs T args := by
      rw [atomK.eq_4 _ _ _ _ _ _ _ _ (fun y' h _ => hres (by subst h; simp [reserved])), hmc']
    rw [hat]
    -- ref's call: the body, where the parameters are the arguments as `den` binds them
    have hlkup : (tie Oracle.exec w m).lookup ρ o = some (.op ps (.op "ENABLED" [y]) []) := by
      rw [lookup_eq]; simp [hρo, hwd o, mo.world_op hq hps]
    -- the arguments, whichever world ref reads them in
    have hargs : ∀ (w₁ : World), w₁.defs = w₀.defs → ∀ n', args.map ((tie Oracle.exec w₁ n').arg ρ) = args.map (argDef ρ) :=
      fun w₁ hw1 n' => List.map_congr_left fun a ha =>
        arg_argDef hw1 (hrC w₁ 0) (cargs a ha)
    have evop' : (tie Oracle.exec w m).ev (.mk s t false) (ps.zip (args.map (argDef ρ)) ++ [])
        (.op "ENABLED" [y]) = .ok v := by
      unfold Ctx.op at evop
      rw [hlkup] at evop
      rw [hargs w hd₀.symm m] at evop; simpa [hlen] using evop
    have hvb : v = .bool b := (tie_ev_canon evop').symm.trans hv
    subst hvb
    have hksl : ∀ j, j < args.length → setAt θ o j = false := fun j hj => hsl j (by omega)
    have hr1 : ∀ (w₁ : World), w₁.defs = w₀.defs → ∀ N : _root_.Nat, EnvRep M ι θ w₀.defs w₁ N (opsIn ps (θ o) ++ opsOf defs S) Rs
        (ps.zip (args.map (argDef ρ)) ++ [])
        (M.bindParams ps (M.denArgs (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) args) ++
          M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun w₁ hw1 N => by
      rw [← hargs w₁ hw1 0]
      refine EnvRep.zipCall (O' := Oracle.exec) (n := 0) hw1 (hrC w₁ N) (hr0 w₁ N) ps (θ o) args (setAt θ o)
        hlen (fun p hp => (hpr p hp).1) (fun p hp => (hpr p hp).2) hfo ?_ ?_ ?_ ?_ ?_ (fun j p _ h' => ?_) ?_ (mo.param_free hq) hna
      · intro j a hj hl _
        rcases cargs a (List.mem_of_getElem? hj) with ca | ⟨qs, b, rfl, -⟩
        · exact ca
        · simp [opArgLike] at hl
      · intro j a hj hl _
        rcases cargs a (List.mem_of_getElem? hj) with ca | ⟨qs, b, rfl, -⟩
        · exact .core ca
        · simp [opArgLike] at hl
      · intro a ha g e hl _
        rcases cargs a ha with ca | ⟨qs, b, rfl, -⟩
        · exact e ▸ ca
        · cases e
      · intro j qs b hj _
        rcases cargs _ (List.mem_of_getElem? hj) with ca | ⟨qs', b', e, cb, -⟩
        · exact absurd rfl (ca.not_lambda qs b)
        · cases e; exact cb
      · intro j qs b hj h'
        exact absurd h' (by rw [hksl j (List.getElem?_eq_some_iff.1 hj).1]; simp)
      · exact absurd h' (by rw [hsl j (List.getElem?_eq_some_iff.1 ‹_›).1]; simp)
      · intro j a hj hl
        rcases cargs a (List.mem_of_getElem? hj) with ca | ⟨qs, b, rfl, -, hq0, hqs⟩
        · rw [ca.opArgLike_false] at hl; cases hl
        · exact ⟨hkl j qs b hj, hq0, hqs⟩
    have hl : ((ps.zip (args.map (argDef ρ)) ++ []).lookup "ENABLED" <|> w.defs.lookup "ENABLED") = none := by
      have := ((hr1 w hd₀.symm m).lookup_op (show "ENABLED" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
      rwa [hd₀] at this
    have ev' : ((tie Oracle.exec w m).ev (.mk s t false) (ps.zip (args.map (argDef ρ)) ++ [])
        (.op "ENABLED" [y]) >>= asBool) = .ok b := by
      rw [evop']; rfl
    have hiff := enabledAt_marked_env mo hwd₀ (hv₀.trans hwv) hM hι hst₀ hen₀ hΓw hs hsm hmc (hr1 · · ·) hm cT hxs
      (ev_enabled hst hen.1 hl ev')
    unfold callAtom ofProp
    split <;> rename_i hP
    · cases hiff.1 hP; rfl
    · cases b
      · rfl
      · exact absurd (hiff.2 rfl) hP
  | @defName k ρ y d hρy hq _ ih =>
    intro hρ n b ev
    have hlk := defs_lookup_of_mem mo.hn hq
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def hq (M.constScope ι Γ ++ M.preludeScope)
    have hρ0 : ValsIn M ι Rs ([] : Env) := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v', ev', hv⟩ := map_ok ev
      have hlk' : (tie Oracle.exec w m).lookup ρ y = some (.expr d []) := by
        rw [lookup_eq]; simp [hρy, hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] d = .ok v' := by
        simpa [Ctx.eval, hlk'] using ev'
      cases canon_bool hv.symm
      rw [atomK.eq_2 _ _ _ _ _ _ _ _ hρy hlk]
      have hd := ih hρ0 ev''
      split
      · exact hd
      · rename_i hm
        have hm' : markedBelow defs k [] d = false := by simpa using hm
        rw [atomK_of_clean hm'] at hd
        rw [← hd, atomIn_of_clean hm', atomIn_of_none fun _ h => by cases h]
        have hn : (M.constScope ι (vals ρ)).lookup y = none := lookup_of_not_mem fun h => by
          simp only [constScope, List.map_map, Function.comp_def] at h
          exact vals_not_mem hρy h
        unfold semIn
        rw [den, List.lookup_append, hn, Option.none_or, hl']
        show M.den Δ₀ d μ = _
        rw [den_agree _ ag]; rfl
  | @not k ρ a _ ih =>
    intro hρ n b ev
    have ho : "~" ∈ coreOps := by decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ "~" = none := by rw [lookup_eq, l1]
    rcases op_shape (tie Oracle.exec w m) (σ := .mk s t false) (args := [a]) hl ho with
      e1 | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at e2
      rcases ea : operand "~" ((tie Oracle.exec w m).ev (.mk s t false) ρ a) with _ | va
      · rw [ea] at e2; cases e2
      rw [ea] at e2; cases e2
      have ea' := operand_ok_iff.1 ea
      rcases e3 with ⟨h, -⟩ | ⟨vs', e3, e4⟩
      · exact absurd h.symm (by decide)
      rcases ef : (tie Oracle.exec w m).force va with _ | va'
      · simp [ef, bind, Except.bind] at e3
      simp only [List.mapM_cons, List.mapM_nil, ef, bind, Except.bind, pure, Except.pure] at e3
      cases e3
      have e5 : (tie Oracle.exec w m).strict1 "~" va' = .ok v := e4
      rw [strict1_not] at e5
      obtain ⟨x, ex, rfl⟩ := bool_map_not_ok e5
      cases asBool_ok ex
      have hva : va = .bool x := by
        unfold Ctx.force at ef
        split at ef
        · obtain ⟨g, eg, ef⟩ := bind_ok ef
          obtain ⟨_, _, h⟩ := map_ok ef
          cases h
        · cases ef; rfl
      subst hva
      have ia := ih hρ ea'
      rw [atomK_op (by simp) l2]
      simp only [List.map, ia]
      cases canon_bool hv
      show M.not (if x then M.TRUE else M.FALSE) = _
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; unfold Model.not; exact cond_neg not_holds_false _ _
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; unfold Model.not; exact cond_pos rfl _ _
    all_goals first | exact absurd h (by decide) | (rcases h with h | h | h <;> exact absurd h (by decide))
  | @iff k ρ a c _ _ iha ihc =>
    intro hρ n b ev
    have ho : "<=>" ∈ coreOps := by decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ "<=>" = none := by rw [lookup_eq, l1]
    rcases op_shape (tie Oracle.exec w m) (σ := .mk s t false) (args := [a, c]) hl ho with
      e1 | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩
    · rw [e1] at ev
      obtain ⟨vs, e2, e3⟩ := strictOp_ok ev
      obtain ⟨va, vc, ea, ec, rfl⟩ := mapM_two e2
      rcases e3 with ⟨h, -⟩ | ⟨vs', e3, e4⟩
      · exact absurd h.symm (by decide)
      obtain ⟨fa, fc, efa, efc, rfl⟩ := mapM_two e3
      have e5 : (tie Oracle.exec w m).strict2 "<=>" fa fc = .ok v := e4
      have r := (iff_rep (M := M) (ι := ι) e5).2.2
      rw [strict2_iff] at e5
      obtain ⟨x, y, rfl, rfl, -⟩ := bools_ok e5
      have forced : ∀ {u z}, (tie Oracle.exec w m).force u = .ok (.bool z) → u = .bool z := fun ef => by
        unfold Ctx.force at ef
        split at ef
        · obtain ⟨g, eg, ef⟩ := bind_ok ef
          obtain ⟨_, _, h⟩ := map_ok ef
          cases h
        · cases ef; rfl
      have ea' := operand_ok_iff.1 ea
      have ec' := operand_ok_iff.1 ec
      rw [forced efa] at ea'
      rw [forced efc] at ec'
      have ia := iha hρ ea'
      have ic := ihc hρ ec'
      rw [atomK_op (by simp) l2]
      simp only [List.map, ia, ic]
      cases canon_bool hv
      simpa only [ofVal_bool] using r
    all_goals first | exact absurd h (by decide) | (rcases h with h | h | h <;> exact absurd h (by decide))
  | @conn k ρ o a c ho _ _ iha ihc =>
    intro hρ n b ev
    have ho' : o ∈ coreOps := by rcases ho with rfl | rfl | rfl <;> decide
    have ⟨l1, l2⟩ := (hr hρ n).lookup_core ho'
    obtain ⟨m, rfl, v, ev, hv⟩ := step ev
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, l1]
    have e1 : (tie Oracle.exec w m).op (.mk s t false) ρ o [a, c] =
        .bool <$> connective o ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool)
          ((tie Oracle.exec w m).ev (.mk s t false) ρ c >>= asBool) := by
      unfold Ctx.op; rw [hl]; rcases ho with rfl | rfl | rfl <;> rfl
    rw [e1] at ev
    obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
    cases canon_bool hv
    rw [atomK_op (by rcases ho with rfl | rfl | rfl <;> simp) l2]
    exact connective_rep ho (side a (iha hρ)) (side c (ihc hρ)) ec
  | @quant k ρ q x s body hq hx hxR cs hmb _ ih =>
    intro hρ n b ev
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
    | succ m =>
      rw [tie_ev] at ev
      obtain ⟨v, ev, hv⟩ := map_ok ev
      have hany : s ≠ .name "$any" := by rintro rfl; have := cs.not_any; simp at this
      simp only [Ctx.eval, Ctx.unbind_of_ne _ ρ q x body hany] at ev
      obtain ⟨S₁, eS, ev⟩ := bind_ok ev
      obtain ⟨S₀, es, ef⟩ := bind_ok eS
      have hcS := ev_canon es
      have rS := fragment_set_rep_in hM hι mo hΓw hwd hwv hE hsm hρ cs es
      rw [rS.force] at ef; cases ef
      rcases rS with rS | ⟨⟨L, rfl⟩, -, -⟩
      · have r := rep_canon hM (quantM_rep hM hq hmb rS (fun l hl u hu b' e => ?_) ev)
        · rw [← hv] at r
          rw [r.2.2, ofVal_bool]
        · subst hl
          obtain ⟨r, er, eb⟩ := bind_ok e
          cases asBool_ok eb
          have hc : Canon u := by cases hcS with | set hl _ => exact hl u hu
          have hg : Ground u := by obtain ⟨gS, -, -⟩ := rS; cases gS with | set gl => exact gl u hu
          rw [ih u ⟨fun p hp => ?_, fun p hp v' e' => ?_⟩ er]
          · cases b'
            · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
            · simp only [↓reduceIte, iff_true]; rfl
          · rcases List.mem_cons.1 hp with rfl | hp
            · exact ⟨hx, hxR, u, rfl, hg, hc⟩
            · exact hρ.1 p hp
          · rcases List.mem_cons.1 hp with rfl | hp
            · cases e'; exact wf_set.1 rS.2.1 _ hu
            · exact hρ.2 p hp v' e'
      · rcases hq with rfl | rfl <;> cases L <;>
          simp [Ctx.binder, Ctx.all, Ctx.any, boolean, unknown, undef, throw, throwThe,
            MonadExceptOf.throw, Functor.map, Except.map, bind, Except.bind, tie_O, Oracle.exec] at ev

universe u in
/-- Where ref finds a property's atom TRUE or FALSE at a step, every
model has it so, as
`atomM` reads it. -/
theorem propAtomM_holds {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s t : State} (hs : StateOk M ι vars s) (ht : StateOk M ι vars t) {a : Expr × Env}
    (ha : ValsIn M ι Rs a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1)
    {v : Bool} (ev : md.atom a s t = .ok v) :
    M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι s t)) ↔ v = true := by
  obtain ⟨e, ρ⟩ := a
  obtain ⟨hρ, pa⟩ := ha
  unfold Model.atom Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have h := propAtomK_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs (stRep_step hs ht) rfl pa hρ ea
  dsimp only at h ⊢
  unfold atomM
  rw [h]
  cases v
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
  · simp only [↓reduceIte, iff_true]; rfl

/-- Where ref finds `a \/ b` TRUE or FALSE at a step, with `a` a side ref cannot evaluate and `b` an atom, it is
in every model. -/
theorem orOpen_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment U}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur)
    {a c : Expr} (oa : OpenE a) (ac : AtomE θ (opsOf defs S) Rs c) {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {n : _root_.Nat} {b : Bool}
    (ev : (tie Oracle.exec w n).ev (.mk s t false) ρ (.op "\\/" [a, c]) = .ok (.bool b)) :
    semIn M ι (M.constScope ι Γ) defs ρ (.op "\\/" [a, c]) μ = if b then M.TRUE else M.FALSE := by
  have hr : ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ N, EnvRep M ι θ w.defs w N (opsOf defs S) Rs ρ
      (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun hρ N =>
    envRep_vals ((mo.envNil hΓw hwd)) hρ
  have ho' : "\\/" ∈ coreOps := by decide
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ m =>
    rw [tie_ev] at ev
    obtain ⟨v, ev, hv⟩ := map_ok ev
    have ⟨l1, l2⟩ := (hr hρ m).lookup_core ho'
    have hl : (tie Oracle.exec w m).lookup ρ "\\/" = none := by rw [lookup_eq, l1]
    have e1 : (tie Oracle.exec w m).op (.mk s t false) ρ "\\/" [a, c] =
        .bool <$> connective "\\/" ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool)
          ((tie Oracle.exec w m).ev (.mk s t false) ρ c >>= asBool) := by
      unfold Ctx.op; rw [hl]; rfl
    simp only [Ctx.eval] at ev
    rw [e1] at ev
    obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
    cases canon_bool hv.symm
    have hany := lookup_none_split ((hr hρ m).lookup_op (show "$any" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    have hvs : w.vars.contains "$any" = false := by
      have := mo.hv "$any" (by simp)
      rw [hwv]; simpa using this
    have hlo : ∀ o, (o = "\\in" ∨ o = "\\notin") → ρ.lookup o = none ∧ w.defs.lookup o = none := fun o ho =>
      lookup_none_split ((hr hρ m).lookup_core (show o ∈ coreOps by rcases ho with rfl | rfl <;> decide)).1
    have hxa : ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool) ≠ .ok true ∧
        ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool) ≠ .ok false := by
      have hne := fun {v} => ev_open (n := m) (σ := .mk s t false) hany.1 hany.2 hvs oa hlo (v := v)
      constructor <;> intro hh <;> obtain ⟨va, ea, -⟩ := bind_ok hh <;> exact hne ea
    unfold semIn
    rw [den_coreOp ho' l2]
    refine connective_rep (.inr (.inl rfl)) (fun b' hb' => absurd hb' ?_) ?_ ec
    · cases b' <;> simp [hxa.1, hxa.2]
    · intro b' hb'
      obtain ⟨vc, ecv, hvc⟩ := bind_ok hb'
      cases asBool_ok hvc
      have := atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ac hρ ecv
      exact this

/-- Where ref finds `a /\ b`, `a \/ b` or `a => b` TRUE or FALSE at a step, with `a` an atom and `b` a side ref cannot
evaluate, it is in every model. -/
theorem connOpen_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment U}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur)
    {o : _root_.String} (ho : o = "/\\" ∨ o = "\\/" ∨ o = "=>")
    {c a : Expr} (ac : AtomE θ (opsOf defs S) Rs c) (oa : OpenR a) {ρ : Env} (hρ : ValsIn M ι Rs ρ)
    {n : _root_.Nat} {b : Bool}
    (ev : (tie Oracle.exec w n).ev (.mk s t false) ρ (.op o [c, a]) = .ok (.bool b)) :
    semIn M ι (M.constScope ι Γ) defs ρ (.op o [c, a]) μ = if b then M.TRUE else M.FALSE := by
  have hr : ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ N, EnvRep M ι θ w.defs w N (opsOf defs S) Rs ρ
      (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun hρ N =>
    envRep_vals ((mo.envNil hΓw hwd)) hρ
  have ho' : o ∈ coreOps := by rcases ho with rfl | rfl | rfl <;> decide
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ m =>
    rw [tie_ev] at ev
    obtain ⟨v, ev, hv⟩ := map_ok ev
    have ⟨l1, l2⟩ := (hr hρ m).lookup_core ho'
    have hl : (tie Oracle.exec w m).lookup ρ o = none := by rw [lookup_eq, l1]
    have e1 : (tie Oracle.exec w m).op (.mk s t false) ρ o [c, a] =
        .bool <$> connective o ((tie Oracle.exec w m).ev (.mk s t false) ρ c >>= asBool)
          ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool) := by
      rcases ho with rfl | rfl | rfl <;> (unfold Ctx.op; rw [hl]; rfl)
    simp only [Ctx.eval] at ev
    rw [e1] at ev
    obtain ⟨r, ec, rfl⟩ := bool_map_ok ev
    cases canon_bool hv.symm
    have hany := lookup_none_split ((hr hρ m).lookup_op (show "$any" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    have hvs : w.vars.contains "$any" = false := by
      have := mo.hv "$any" (by simp)
      rw [hwv]; simpa using this
    have hlo : ∀ o, (o = "\\in" ∨ o = "\\notin" ∨ o = "=" ∨ o = "#" ∨ o = "~") → ρ.lookup o = none ∧ w.defs.lookup o = none :=
      fun o ho => lookup_none_split ((hr hρ m).lookup_core (show o ∈ coreOps by rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)).1
    have hxa : ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool) ≠ .ok true ∧
        ((tie Oracle.exec w m).ev (.mk s t false) ρ a >>= asBool) ≠ .ok false := by
      have hne := fun {v} => ev_openR (n := m) (σ := .mk s t false) hany.1 hany.2 hvs oa hlo (v := v)
      constructor <;> intro hh <;> obtain ⟨va, ea, -⟩ := bind_ok hh <;> exact hne ea
    unfold semIn
    rw [den_coreOp ho' l2]
    refine connective_rep ho ?_ (fun b' hb' => absurd hb' ?_) ec
    · intro b' hb'
      obtain ⟨vc, ecv, hvc⟩ := bind_ok hb'
      cases asBool_ok hvc
      exact atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ac hρ ecv
    · cases b' <;> simp [hxa.1, hxa.2]

/-- Where ref finds `IF p THEN a ELSE b` TRUE or FALSE at a step, with `p` an atom, and of `a` and `b` an atom and a
side ref cannot evaluate, it is in every model. -/
theorem ifOpen_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {w : World}
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} {μ : Moment U}
    (hsm : StRep M ι (.mk s t false) μ) (hmc : μ.cur = (M.moment ι s s).cur)
    {p a c : Expr} (ap : AtomE θ (opsOf defs S) Rs p)
    (hac : AtomE θ (opsOf defs S) Rs a ∧ OpenR c ∨ OpenR a ∧ AtomE θ (opsOf defs S) Rs c) {ρ : Env}
    (hρ : ValsIn M ι Rs ρ) {n : _root_.Nat} {b : Bool}
    (ev : (tie Oracle.exec w n).ev (.mk s t false) ρ (.op "IF" [p, a, c]) = .ok (.bool b)) :
    semIn M ι (M.constScope ι Γ) defs ρ (.op "IF" [p, a, c]) μ = if b then M.TRUE else M.FALSE := by
  have hr : ∀ {ρ : Env}, ValsIn M ι Rs ρ → ∀ N, EnvRep M ι θ w.defs w N (opsOf defs S) Rs ρ
      (M.constScope ι (vals ρ) ++ M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) := fun hρ N =>
    envRep_vals ((mo.envNil hΓw hwd)) hρ
  have ho' : "IF" ∈ coreOps := by decide
  cases n with
  | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ev
  | succ m =>
    rw [tie_ev] at ev
    obtain ⟨v, ev, hv⟩ := map_ok ev
    have ⟨l1, l2⟩ := (hr hρ m).lookup_core ho'
    have hl : (tie Oracle.exec w m).lookup ρ "IF" = none := by rw [lookup_eq, l1]
    simp only [Ctx.eval] at ev
    rw [op_if _ hl] at ev
    obtain ⟨g, eg, ev2⟩ := bind_ok ev
    obtain ⟨vp, ep, hvp⟩ := bind_ok (soft_ok eg)
    cases asBool_ok hvp
    cases canon_bool hv.symm
    have hany := lookup_none_split ((hr hρ m).lookup_op (show "$any" ∈ reserved by simp [reserved]) (by decide) (by decide)).1
    have hvs : w.vars.contains "$any" = false := by
      have := mo.hv "$any" (by simp)
      rw [hwv]; simpa using this
    have hlo : ∀ o, (o = "\\in" ∨ o = "\\notin" ∨ o = "=" ∨ o = "#" ∨ o = "~") → ρ.lookup o = none ∧ w.defs.lookup o = none :=
      fun o ho => lookup_none_split ((hr hρ m).lookup_core (show o ∈ coreOps by rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)).1
    have hp := atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ap hρ ep
    have hatom : ∀ {d : Expr}, AtomE θ (opsOf defs S) Rs d →
        (tie Oracle.exec w m).ev (.mk s t false) ρ d = .ok (.bool b) →
        semIn M ι (M.constScope ι Γ) defs ρ d μ = if b then M.TRUE else M.FALSE := fun ad ed =>
      atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm hmc ad hρ ed
    have hopen : ∀ {d : Expr}, OpenR d → (tie Oracle.exec w m).ev (.mk s t false) ρ d = .ok (.bool b) → False :=
      fun od ed => ev_openR (σ := .mk s t false) hany.1 hany.2 hvs od hlo _ ed
    unfold semIn at hp ⊢
    rw [den_coreOp ho' l2]
    show M.cond _ _ _ = _
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte] at ev2
      simp only [Bool.false_eq_true, ↓reduceIte] at hp
      rw [cond_neg (by simp only [List.map_cons, List.map_nil]; rw [hp]; exact not_holds_false)]
      rcases hac with ⟨-, oc⟩ | ⟨-, ac⟩
      · exact (hopen oc ev2).elim
      · exact hatom ac ev2
    · simp only [↓reduceIte] at ev2
      simp only [↓reduceIte] at hp
      rw [cond_pos (by simp only [List.map_cons, List.map_nil]; rw [hp]; rfl)]
      rcases hac with ⟨aa, -⟩ | ⟨oa, -⟩
      · exact hatom aa ev2
      · exact (hopen oa ev2).elim

universe u in
/-- Where ref finds a formula of `InvE` TRUE or FALSE at a
step, every model does; where it has `ENABLED`, every model. -/
theorem invE_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {t : Option State} (ht : ∀ u, t = some u → StateOk M ι vars u)
    {e : Expr} (ie : InvE θ (opsOf defs S) Rs defs e)
    {b : Bool} (ev : Ref.holds md.c s t [] e = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s (t.getD s))) ↔ b = true := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  unfold Ref.holds at ev
  rw [hc] at ev
  have hsm : StRep M ι (.mk s t false) (M.moment ι s (t.getD s)) := by
    cases t with
    | none => exact stRep_state hs
    | some u => exact stRep_step hs (ht u rfl)
  by_cases ce : Core θ (opsOf defs S) Rs e
  · subst hwv
    exact fragment_holds hM hι mo hΓw hwd rfl hE hsm ce ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have hden : ∀ {d n b}, AtomE θ (opsOf defs S) Rs d →
      (tie Oracle.exec w n).ev (.mk s t false) [] d = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs d (M.moment ι s (t.getD s)) = if b then M.TRUE else M.FALSE := fun ae ev =>
    atomE_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm rfl ae ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ev
  have hord : ∀ {a c n b}, OpenE a → AtomE θ (opsOf defs S) Rs c →
      (tie Oracle.exec w n).ev (.mk s t false) [] (.op "\\/" [a, c]) = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs (.op "\\/" [a, c]) (M.moment ι s (t.getD s)) = if b then M.TRUE else M.FALSE :=
    fun oa ac ev =>
    orOpen_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm rfl oa ac ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ev
  have hcor : ∀ {o c a n b}, (o = "/\\" ∨ o = "\\/" ∨ o = "=>") → AtomE θ (opsOf defs S) Rs c → OpenR a →
      (tie Oracle.exec w n).ev (.mk s t false) [] (.op o [c, a]) = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs (.op o [c, a]) (M.moment ι s (t.getD s)) = if b then M.TRUE else M.FALSE :=
    fun ho ac oa ev =>
    connOpen_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm rfl ho ac oa ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ev
  have hif : ∀ {p a c n b}, AtomE θ (opsOf defs S) Rs p →
      (AtomE θ (opsOf defs S) Rs a ∧ OpenR c ∨ OpenR a ∧ AtomE θ (opsOf defs S) Rs c) →
      (tie Oracle.exec w n).ev (.mk s t false) [] (.op "IF" [p, a, c]) = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs (.op "IF" [p, a, c]) (M.moment ι s (t.getD s)) = if b then M.TRUE else M.FALSE :=
    fun ap hac ev =>
    ifOpen_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs hsm rfl ap hac ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ev
  suffices h : M.sem (M.constScope ι Γ) defs e (M.moment ι s (t.getD s)) = if b then M.TRUE else M.FALSE by
    rw [h]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
    · simp only [↓reduceIte, iff_true]; rfl
  cases ie with
  | atom ae => exact hden ae ea
  | @name y d hq ae =>
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hq (M.constScope ι Γ ++ M.preludeScope)
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
    | succ m =>
      rw [tie_ev] at ea
      obtain ⟨v, ev', hv⟩ := map_ok ea
      have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr d []) := by
        rw [lookup_eq]; simp [hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] d = .ok v := by
        simpa [Ctx.eval, hlk] using ev'
      cases canon_bool hv.symm
      unfold Model.sem
      rw [den, hl', den_agree _ ag]
      exact hden ae ev''
  | @orOpen a c oa ac => exact hord oa ac ea
  | @connOpen o c a ho ac oa => exact hcor ho ac oa ea
  | @ifOpen p a c ap hac => exact hif ap hac ea
  | @nameIfOpen y p a c hq ap hac =>
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hq (M.constScope ι Γ ++ M.preludeScope)
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
    | succ m =>
      rw [tie_ev] at ea
      obtain ⟨v, ev', hv⟩ := map_ok ea
      have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr (.op "IF" [p, a, c]) []) := by
        rw [lookup_eq]; simp [hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] (.op "IF" [p, a, c]) = .ok v := by
        simpa [Ctx.eval, hlk] using ev'
      cases canon_bool hv.symm
      unfold Model.sem
      rw [den, hl', den_agree _ ag]
      exact hif ap hac ev''
  | @nameConnOpen y o c a hq ho ac oa =>
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hq (M.constScope ι Γ ++ M.preludeScope)
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
    | succ m =>
      rw [tie_ev] at ea
      obtain ⟨v, ev', hv⟩ := map_ok ea
      have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr (.op o [c, a]) []) := by
        rw [lookup_eq]; simp [hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] (.op o [c, a]) = .ok v := by
        simpa [Ctx.eval, hlk] using ev'
      cases canon_bool hv.symm
      unfold Model.sem
      rw [den, hl', den_agree _ ag]
      exact hcor ho ac oa ev''
  | @nameOrOpen y a c hq oa ac =>
    obtain ⟨hl, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hq (M.constScope ι Γ ++ M.preludeScope)
    cases n with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
    | succ m =>
      rw [tie_ev] at ea
      obtain ⟨v, ev', hv⟩ := map_ok ea
      have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr (.op "\\/" [a, c]) []) := by
        rw [lookup_eq]; simp [hwd y, hl]
      have ev'' : (tie Oracle.exec w m).ev (.mk s t false) [] (.op "\\/" [a, c]) = .ok v := by
        simpa [Ctx.eval, hlk] using ev'
      cases canon_bool hv.symm
      unfold Model.sem
      rw [den, hl', den_agree _ ag]
      exact hord oa ac ev''

universe u in
/-- Where ref finds an invariant, of the fragment or of `ENABLED`, TRUE or
FALSE at a state, every model does; where it has `ENABLED`, every model
that tells apart the values ref tells apart. -/
theorem invariant_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {e : Expr} (ie : InvE θ (opsOf defs S) Rs defs e)
    {b : Bool} (ev : Ref.holds md.c s none [] e = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ b = true :=
  invE_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs (fun _ h => by cases h) ie ev

/-- Where `ref trace` says state `k` of a trace is the first the
invariant is false of (`firstViolation`), it is false there in every
model and true at each state before; where it says none, it is true at
each. The trace's states are as `ref` checks them. -/

theorem first_violation {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {trace : List State} (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    {e : Expr} (ie : InvE θ (opsOf defs S) Rs defs e) {r : Option _root_.Nat} (h : md.firstViolation trace e = .ok r) :
    ∀ i (hi : i < trace.length), (∀ k, r = some k → i + 1 ≤ k) →
      (M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι trace[i] trace[i])) ↔ r ≠ some (i + 1)) := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have den : ∀ i (hi : i < trace.length) b, Ref.holds md.c trace[i] none [] e = .ok b →
      (M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι trace[i] trace[i])) ↔ b = true) :=
    fun i hi b hb => invariant_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw
      (stateOk_of_check hM hι (hok _ (List.getElem_mem _))) ie hb
  have bad : ∀ k b, (fun k => match trace[k - 1]? with
      | some s => (! ·) <$> Ref.holds md.c s none [] e
      | none => pure false) k = .ok b → ∀ i (hi : i < trace.length), k = i + 1 →
        ∃ a, Ref.holds md.c trace[i] none [] e = .ok a ∧ b = !a := by
    intro k b hk i hi hki
    subst hki
    simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi] at hk
    obtain ⟨a, ha, rfl⟩ := map_ok hk
    exact ⟨a, ha, rfl⟩
  intro i hi hle
  unfold Model.firstViolation at h
  cases r with
  | none =>
    obtain ⟨a, ha, hab⟩ := bad _ _ (firstAt_none h (i + 1) (by omega) (by omega)) i hi rfl
    cases a <;> simp at hab
    simpa using den i hi _ ha
  | some k =>
    obtain ⟨h1, hkn, hk, hbefore⟩ := firstAt_some h
    rcases Nat.eq_or_lt_of_le (hle k rfl) with heq | hlt
    · subst heq
      obtain ⟨a, ha, hab⟩ := bad _ _ hk i hi rfl
      cases a <;> simp at hab
      simpa using den i hi _ ha
    · obtain ⟨a, ha, hab⟩ := bad _ _ (hbefore (i + 1) (by omega) hlt) i hi rfl
      cases a <;> simp at hab
      simpa [show k ≠ i + 1 by omega] using den i hi _ ha

universe u in
/-- Where ref finds a constraint of `InvE` FALSE at a state, or an action
constraint at a step, no model has it TRUE there; where it has
`ENABLED`, no model. -/
theorem constraints_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e)
    (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2):
    (∀ e ∈ md.constraints, ∀ t, StateOk M ι vars t → Ref.holds md.c t none [] e = .ok false →
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι t t))) ∧
    (∀ e ∈ md.actionConstraints, ∀ s t, StateOk M ι vars s → StateOk M ι vars t →
      Ref.holds md.c s (some t) [] e = .ok false → ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s t))) :=
  ⟨fun e he _ ht hf hh => absurd ((invariant_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw ht (hk e he)
      hf).1 hh) Bool.false_ne_true,
   fun e he _ _ hs ht hf hh => absurd ((invE_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs
      (fun _ h => by cases h; exact ht) (hak e he) hf).1 hh) Bool.false_ne_true⟩

universe u in
/-- Where `ref model` checks deadlock and reports none, of a module and
specification of the fragment, its constraints too, the next-state
action allows a step from each state of each behavior of the
specification, in every model where the constants, and the states ref
enumerates as the action's steps, are as ref has them. -/

theorem deadlock_free {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    (hn : ∀ a, md.next = some a → a.2 = [] ∧ Core θ (opsOf defs S) Rs a.1) (hdl : md.deadlock = true)
    {r} (h : md.check = .ok r) (hd : r.deadlock = none) {a} (hna : md.next = some a) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, ∃ m' : _root_.String → V, (∀ x ∉ vars, m' x = M.default) ∧
        M.holds (M.sem (M.constScope ι Γ) defs a.1 ⟨b k, m', false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_no_deadlock h hd hdl hna
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2)
    hM hι hE hΓw hkM hakM hb0 hbs k
  subst hwv
  obtain ⟨nx, ρ⟩ := a
  obtain ⟨hρ, cn⟩ := hn _ hna
  simp only at hρ cn
  subst hρ
  have hmv := (hall s hrs).1
  unfold Model.moves at hmv
  obtain ⟨cs, hcs, hany⟩ := bind_ok hmv
  have ha := anyM_ok hany
  simp only [↓reduceIte] at ha
  obtain ⟨t, ht, hf⟩ := ha
  cases hq : Ref.holds md.c s (some t) [] nx with
  | error => simp [hq, bind, Except.bind] at hf
  | ok bb =>
    have hbt : bb = true := by
      cases bb
      · simp [hq, bind, Except.bind, pure, Except.pure] at hf
      · rfl
    subst hbt
    have hokt : StateOk M ι w.vars t := candidates_ok hM hι rfl mo.hv hE hc hu (fun _ e => by cases e; exact hok.curRep)
      ((mo.envNil hΓw hwd)) cn hcs t ht
    simp only [Ref.holds, hc] at hq
    have h1 := fragment_holds hM hι mo hΓw hwd rfl hE (stRep_step hok hokt) cn hq
    refine ⟨fun x => ((t.lookup x).map (M.ofVal ι)).getD M.default, fun x hx => ?_, ?_⟩
    · show ((t.lookup x).map (M.ofVal ι)).getD M.default = M.default
      rw [stateOk_none hokt hx]; rfl
    · rw [hbk]; exact h1.2 rfl

universe u in
/-- Where `ref model` reports an invariant not violated, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the module's constants are as ref has
them, whatever values the model has: each such state is one ref
reached. The module, its initial predicate's conjuncts, its actions and
the invariants and constraints are of the fragment. -/
theorem invariant_holds {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants) (he : InvE θ (opsOf defs S) Rs defs e)
    (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b k, b k, false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_invariant_holds h hxe hx
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2)
    hM hι hE hΓw hkM hakM hb0 hbs k
  rw [hbk]
  exact (invariant_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hok he (hall s hrs).1).2 rfl

universe u in
/-- Where `ref model` reports an invariant violated, by the whole search
or one cut short, a run of the specification ends at a state the invariant is false of, in every model
where the module's constants and the run's states are as ref has them.
The module, its initial predicate's conjuncts, its actions and the
invariants are of the fragment. -/
theorem invariant_violated {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {x d} (h : md.ReportsInvariant x d) (he : ∀ e, (x, e) ∈ md.invariants → InvE θ (opsOf defs S) Rs defs e) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) → 
      (specSys M ι Γ defs md).init (p 0) ∧ (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, init, outside, hxe, hin, hw⟩ := Model.reports_invariant h
  have run : ∃ is, md.initStates = .ok is ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), p 0 ∈ is ∧
      (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ Ref.holds md.c (p k) none [] e = .ok false := by
    rcases hw with ⟨k, s, -, hr, hf⟩ | ⟨-, t, is, his, ht, -, hf⟩ | ⟨k, s, ss, t, -, hr, hss, hts, -, -, hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      exact ⟨is, his, k, p, h0, hs, hk ▸ hf⟩
    · exact ⟨is, his, 0, fun _ => t, ht, fun _ h => absurd h (Nat.not_lt_zero _), hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      refine ⟨is, his, k + 1, fun i => if i ≤ k then p i else t, by simpa using h0, fun i hi => ?_,
        show Ref.holds md.c (if k + 1 ≤ k then p (k + 1) else t) none [] e = .ok false by rw [if_neg (by omega)]; exact hf⟩
      by_cases e' : i + 1 ≤ k
      · simp only [Nat.le_of_succ_le e', e', ↓reduceIte]; exact hs i (by omega)
      · have : i = k := by omega
        subst this
        simp only [Nat.le_refl, ↓reduceIte, e', hk]
        exact ⟨ss, hss, hts⟩
  obtain ⟨is, his, k, p, h0, hs, hf⟩ := run
  refine ⟨e, hxe, k, p, fun V M hM ι hι hΓw => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw
    fun i hik q hq => (run_ok mo hc hwd hwv hu hi hb his h0 hs hM hι hE hΓw i hik q hq).2.2
  refine ⟨hinit, hstep, ?_⟩
  intro hh
  exact absurd ((invariant_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok k (Nat.le_refl _)) (he _ hxe)
    hf).1 hh) Bool.false_ne_true

/-- An invariant ref decides, as `atomM` reads it: an atom of `PropAtomM`, no value bound. -/
abbrev InvM (θ : Kinds) (O R vars : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Prop :=
  PropAtomM θ O R vars defs [] e

universe u in
/-- Where ref finds a formula of `InvM` TRUE or FALSE at a state, every model has it as `atomM` reads it. -/
theorem invariantM_den {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {e : Expr} (ie : InvM θ (opsOf defs S) Rs vars defs e)
    {b : Bool} (ev : Ref.holds md.c s none [] e = .ok b) :
    M.holds (atomM M ι (M.constScope ι Γ) defs [] e (M.moment ι s s)) ↔ b = true := by
  unfold Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have h := propAtomK_den mo hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hs (stRep_state hs) rfl
    ie ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ ea
  unfold atomM
  rw [h]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
  · simp only [↓reduceIte, iff_true]; rfl

universe u in
/-- Where `ref model` reports an invariant not violated, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the module's constants are as ref has
them, whatever values the model has: each such state is one ref
reached. The module, its initial predicate's conjuncts, its actions and
the invariants and constraints are of the fragment. -/
theorem invariantM_holds {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants) (he : InvM θ (opsOf defs S) Rs vars defs e)
    (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (atomM M ι (M.constScope ι Γ) defs [] e ⟨b k, b k, false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_invariant_holds h hxe hx
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2)
    hM hι hE hΓw hkM hakM hb0 hbs k
  rw [hbk]
  exact (invariantM_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw hok he (hall s hrs).1).2 rfl

universe u in
/-- Where `ref model` reports an invariant violated, by the whole search
or one cut short, a run of the specification ends at a state the invariant is false of, in every model
where the module's constants and the run's states are as ref has them.
The module, its initial predicate's conjuncts, its actions and the
invariants are of the fragment. -/
theorem invariantM_violated {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {x d} (h : md.ReportsInvariant x d) (he : ∀ e, (x, e) ∈ md.invariants → InvM θ (opsOf defs S) Rs vars defs e) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι → (∀ q ∈ Γ, M.Wf ι q.2) → 
      (specSys M ι Γ defs md).init (p 0) ∧ (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (atomM M ι (M.constScope ι Γ) defs [] e (M.moment ι (p k) (p k))) := by
  obtain ⟨e, init, outside, hxe, hin, hw⟩ := Model.reports_invariant h
  have run : ∃ is, md.initStates = .ok is ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), p 0 ∈ is ∧
      (∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss) ∧ Ref.holds md.c (p k) none [] e = .ok false := by
    rcases hw with ⟨k, s, -, hr, hf⟩ | ⟨-, t, is, his, ht, -, hf⟩ | ⟨k, s, ss, t, -, hr, hss, hts, -, -, hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      exact ⟨is, his, k, p, h0, hs, hk ▸ hf⟩
    · exact ⟨is, his, 0, fun _ => t, ht, fun _ h => absurd h (Nat.not_lt_zero _), hf⟩
    · obtain ⟨is, his, p, h0, hs, hk⟩ := reach_run hin hr
      refine ⟨is, his, k + 1, fun i => if i ≤ k then p i else t, by simpa using h0, fun i hi => ?_,
        show Ref.holds md.c (if k + 1 ≤ k then p (k + 1) else t) none [] e = .ok false by rw [if_neg (by omega)]; exact hf⟩
      by_cases e' : i + 1 ≤ k
      · simp only [Nat.le_of_succ_le e', e', ↓reduceIte]; exact hs i (by omega)
      · have : i = k := by omega
        subst this
        simp only [Nat.le_refl, ↓reduceIte, e', hk]
        exact ⟨ss, hss, hts⟩
  obtain ⟨is, his, k, p, h0, hs, hf⟩ := run
  refine ⟨e, hxe, k, p, fun V M hM ι hι hΓw => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw
    fun i hik q hq => (run_ok mo hc hwd hwv hu hi hb his h0 hs hM hι hE hΓw i hik q hq).2.2
  refine ⟨hinit, hstep, ?_⟩
  intro hh
  exact absurd ((invariantM_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok k (Nat.le_refl _)) (he _ hxe)
    hf).1 hh) Bool.false_ne_true

/-- An atom `(e, ρ)` is `pos` of the step from `s` to `t` in a model: as
`atomIn` reads it. -/
abbrev AtomSat {U : Type _} (M : Model U) (ι : _root_.String → U) (κ : Scope U)
    (defs : List (_root_.String × List _root_.String × Expr)) (a : Expr × Env) (s t : _root_.String → U) (pos : Bool) :
    Prop :=
  M.holds (atomIn M ι κ defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true

/-- What a property's atom is of, for ref's value of it to be the model's
(`propAtom_holds`). -/
def AtomOkP (θ : Kinds) (O Rs vars : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (a : Expr × Env) : Prop :=
  ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ O Rs vars defs a.2 a.1

/-- Of a behavior, the guards of each `CASE` that `Z` says leave no value open leave
none at any moment of it, the guards' atoms of `P`, read as the model reads them. -/
def CalmIn {U : Type _} (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (c : Ctx) (P : Expr × Env → Prop) (Z : Calm)
    (b : _root_.Nat → _root_.String → U) : Prop :=
  ∀ (ρ : Env) (arms : List (Expr × Expr)) (other : Bool), Z ρ arms other = .ok true →
    (∀ q ∈ arms, (leaf c ρ true q.1).All P) →
    ∀ k, (settledF c ρ other true arms).Sat (AtomSat M ι (M.constScope ι Γ) defs) (fun i => b (k + i))

theorem CalmIn.shift {U : Type _} {M : Model U} {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {c : Ctx} {P : Expr × Env → Prop} {Z : Calm}
    {b : _root_.Nat → _root_.String → U} (h : CalmIn M ι Γ defs c P Z b) (j : _root_.Nat) :
    CalmIn M ι Γ defs c P Z (fun k => b (j + k)) :=
  fun ρ arms other hz hp k => by
    have := h ρ arms other hz hp (j + k)
    rwa [show (fun i => b (j + k + i)) = fun i => b (j + (k + i)) from funext fun i => by rw [Nat.add_assoc]] at this

/-- No `CASE` is known to leave no value open of any behavior. -/
theorem CalmIn.never {U : Type _} (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val))
    (defs : List (_root_.String × List _root_.String × Expr)) (c : Ctx) (P : Expr × Env → Prop)
    (b : _root_.Nat → _root_.String → U) : CalmIn M ι Γ defs c P Calm.never b :=
  fun _ _ _ h => by simp [Calm.never, pure, Except.pure] at h

universe u in
/-- Where `ref model` reports a property holds, of a module and
specification of the fragment, its constraints too, and no universe, and
the formula `f` it searched for, the fairness and the property's
negation as `toLtl` writes them, has atoms of `PropAtom`:
no behavior of the specification in every model satisfies `f`, its atoms meaning what `atomIn` has them
mean in the model. -/
theorem property_holds_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, outside, e, hex, -, -⟩ := Model.check_property h hx
  obtain ⟨init, hin, hall⟩ := Model.explore_reachable hex
  obtain ⟨levels', e, init', outside', f, hex', hxe, hin', hf, hn⟩ := Model.check_holds h hx
  rw [hex] at hex'
  cases hex'
  rw [hin] at hin'
  cases hin'
  suffices main : ∀ Z : Calm, (∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true) →
      toLtl md.c [] false e 0 Z = .ok f →
      ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) by
    obtain ⟨Z, hf, hZ⟩ : ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
        ∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true := by
      rcases Model.negated_ok hf with hf | hf
      · exact ⟨Calm.never, hf, fun ρ arms other hz => by simp [Calm.never, pure, Except.pure] at hz⟩
      · exact ⟨_, hf, fun _ _ _ hz => hz⟩
    obtain ⟨Z', hf', hh⟩ := main Z hZ hf
    exact ⟨e, f, Z', hxe, hf', hh⟩
  intro Z hZ hf
  refine ⟨Z, hf, fun hfc V M hM ι hι hΓw b hb0 hbs => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨run, h0, hs, hok⟩ := behavior_run mo hc hwd hwv hu hi hb hin
    (fun s hs => by obtain ⟨k, vv, -, rfl, hsucc⟩ := hall s hs; exact ⟨_, hsucc⟩) hM hι hE hΓw hkM hakM hb0 hbs
  -- what ref finds of an atom at a step of the run, the model finds
  have hcong : ∀ a : Expr × Env, ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1 →
      (∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) →
      ∀ j pos, evalAtoms md.atom a (run j) (run (j + 1)) pos ↔ AtomSat M ι (M.constScope ι Γ) defs a (b j) (b (j + 1)) pos := by
    intro a ⟨ha2, hap, ca⟩ hva j pos
    obtain ⟨v, ev⟩ := hva j
    show md.atom a (run j) (run (j + 1)) = .ok pos ↔
      (M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true)
    have hm : M.moment ι (run j) (run (j + 1)) = ⟨b j, b (j + 1), false⟩ := by
      rw [(hok j).2, (hok (j + 1)).2]; rfl
    rw [ev, ← hm, propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (hok j).1 (hok (j + 1)).1 ⟨⟨ha2, ha2.wf hM hι hap⟩, ca⟩ ev]
    cases v <;> cases pos <;> simp
  obtain ⟨hv, hns⟩ := hn run h0 hs
  refine ⟨fun ρ arms other hz hP k => ?_, fun hsat => hns ((Ltl.sat_congr _ ?_).2 hsat)⟩
  · obtain ⟨init2, hi2, hn2⟩ := Graph.settledAt_sound hex (hZ _ _ _ hz)
    obtain rfl : init2 = init := (Prod.mk.inj (Except.ok.inj (hi2.symm.trans hin))).1
    obtain ⟨hall2, hsat2⟩ := hn2 run h0 hs
    refine (Ltl.sat_congr _ (r := fun i => run (k + i)) (b := fun i => b (k + i)) ?_).1 (hsat2 k)
    refine (Ltl.All.and hall2 ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)).imp
      fun a ⟨hva, hp⟩ j pos => hcong a hp hva (k + j) pos
  · refine (Ltl.All.and hv hfc).imp fun a ⟨hva, hp⟩ j pos => hcong a hp hva j pos

/-- A formula with no negation, its atoms each with its polarity, is
satisfied wherever it is under a reading of its atoms that another
reading extends. -/
theorem Ltl.sat_mono {α : Type} {σ τ : Type _} {I : α → σ → σ → Bool → Prop} {J : α → τ → τ → Bool → Prop}
    {P : α → Prop} (g : σ → τ) : ∀ (f : Ltl α) {b : _root_.Nat → σ}, f.All P →
      (∀ a, P a → ∀ i pos, I a (b i) (b (i + 1)) pos → J a (g (b i)) (g (b (i + 1))) pos) →
      f.Sat I b → f.Sat J (fun k => g (b k))
  | .atom a pos, _, hp, h, hs => h a hp 0 pos hs
  | .tt, _, _, _, _ => trivial
  | .ff, _, _, _, hs => hs
  | .and f f', _, hp, h, hs => ⟨Ltl.sat_mono g f hp.1 h hs.1, Ltl.sat_mono g f' hp.2 h hs.2⟩
  | .or f f', _, hp, h, hs => hs.imp (Ltl.sat_mono g f hp.1 h) (Ltl.sat_mono g f' hp.2 h)
  | .always f, b, hp, h, hs => fun i => Ltl.sat_mono g f (b := fun k => b (i + k)) hp
      (fun a ha k pos hk => by have := h a ha (i + k) pos; rw [Nat.add_assoc] at this; exact this hk) (hs i)
  | .eventually f, b, hp, h, hs => let ⟨i, hi⟩ := hs
      ⟨i, Ltl.sat_mono g f (b := fun k => b (i + k)) hp
        (fun a ha k pos hk => by have := h a ha (i + k) pos; rw [Nat.add_assoc] at this; exact this hk) hi⟩

universe u in
/-- `property_violated_model`, and each initial atom holds, as ref finds
it, of the lasso's first two states too, not its first alone: ref
evaluates it with the first state, reading no next one. -/
theorem property_violated_model_init {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧
      (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e ⟨b 0, b 1, false⟩) ↔ pos = true)) ∧
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, init, e, hex, hxe, hbox | ⟨trace, j, hpl, hv⟩⟩ := Model.check_violated h hx
  · exfalso
    have hin : ∀ s t, md.inModel s t = .ok true := by
      intro s t; unfold Model.inModel; rw [hcon, hacon]; cases s <;> rfl
    obtain ⟨⟨is, -, hout⟩, hvis⟩ := Model.outside_exact hex
    have none : ∀ q, q ∉ md.found levels init := by
      intro ⟨p, t, d⟩ hq
      unfold Model.found at hq
      simp only [hcon, hacon, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.append_nil] at hq
      rcases outsideOf_mem hq with ⟨-, -, ht⟩ | ⟨k, v, hv, -, ht, -⟩
      · have := ((hout t).1 ht).2; rw [hin] at this; cases this
      · obtain ⟨_, _, _, _, _, hiff⟩ := hvis k v hv
        have := ((hiff t).1 ht).2.2; rw [hin] at this; cases this
    obtain ⟨-, -, -, -, -, -, -, -, -, q, hm, -⟩ := boxViolates_true hbox
    exact none q hm
  obtain ⟨hj, f, hf, h0, hsteps, -, hsat⟩ := Model.validate_sound hv
  refine ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have ok : ∀ i, StateOk M ι vars (lasso trace j hj i) := by
    intro i q hq
    have hp := List.all_eq_true.1 hpl _ (List.getElem_mem _ : lasso trace j hj i ∈ trace)
    simp only [State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := hp
    have g := hg q hq
    have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
    have gq := ground_of_canon _ cn g
    refine ⟨?_, gq, wf_of_apart hM hι gq (ha q hq)⟩
    rw [← hwv, ← tie_w (O := Oracle.exec) (w := w) (n := n), ← hc, ← hk]
    exact List.mem_map_of_mem hq
  have hm : ∀ i, M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)) =
      ⟨fun x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default,
       fun x => (((lasso trace j hj (i + 1)).lookup x).map (M.ofVal ι)).getD M.default, false⟩ := fun _ => rfl
  have hinit : ∀ {μ : Moment V}, μ.cur = (M.moment ι (lasso trace j hj 0) (lasso trace j hj 0)).cur →
      ∀ e' pos, Ltl.atom (e', ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e' μ) ↔ pos = true) := by
    intro μ hμ e' pos hat
    have h1 := allM_true h0 _ hat
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨bb, eb, hpos⟩ := bind_ok h1
    obtain ⟨e₀, pos₀, hf₀, ce⟩ := hi _ hat
    cases hf₀
    have hbp : bb = pos := by simpa [pure, Except.pure] using hpos
    subst hbp
    exact fragment_holds hM hι mo hΓw hwd hwv hE (stRep_init (ok 0) hμ) ce eb
  refine ⟨⟨fun x hx => by simp only; rw [stateOk_none (ok 0) hx]; rfl, hinit rfl,
      fun e he => (by rw [hcon] at he; cases he)⟩, hinit rfl,
    fun i => ⟨fun x hx => by simp only; rw [stateOk_none (ok (i + 1)) hx]; rfl, fun e' hbe => ?_,
      fun e he => (by rw [hcon] at he; cases he), fun e he => (by rw [hacon] at he; cases he)⟩, ?_, ?_⟩
  · have h1 := allM_true (hsteps i) _ hbe
    exact (atom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i) (ok (i + 1)) (a := (e', [])) ⟨⟨nofun, nofun⟩, (hb.atoms _ hbe).2⟩ (v := true) h1).2 rfl
  · intro ρ arms other hz hP k
    unfold Model.settledOn at hz
    have hI : ∀ a : Expr × Env, True → ∀ s ∈ trace, ∀ t ∈ trace, ∀ v, md.atom a s t = .ok v → ∀ pos,
        (evalAtoms md.atom a s t pos ↔ v = pos) := fun a _ s _ t _ v hv pos => by simp [evalAtoms, hv]
    have hsat := (holdsOnLasso_sat hj (I := evalAtoms md.atom) (P := fun _ => True) hI (.always (settledF md.c ρ other true arms))
      (Ltl.all_true _) (by omega) hz).2 rfl k
    simp only [Nat.zero_add] at hsat
    exact Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default) _
      ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)
      (fun a ha i pos hp => propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok (k + i)) (ok (k + i + 1))
        ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp) hsat
  · refine Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default)
      _ hfc (fun a ha i pos hp => ?_) hsat
    show M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)))) ↔ _
    exact propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i) (ok (i + 1))
      ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp

universe u in
/-- Where `ref model` reports a property violated, of a module and
specification of the fragment with no constraints and no universe, it
has a lasso of states that, in every model, draws a behavior of the specification, its first state
initial and each step one its actions allow, satisfying the formula `f`
ref searched for, the fairness and the property's negation as `toLtl`
writes them, where the atoms of `f` are of `PropAtom`, meaning what
`atomIn` has them mean in the model. -/
theorem property_violated_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := property_violated_model_init mo hc hwd hwv hcon hacon hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hi hb h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw =>
    let k := hn hfc V M hM ι hι hΓw; ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩

universe u in
/-- Where `ref model` reports a property holds, of a module and
specification of the fragment, its constraints too, and no universe, and
the formula `f` it searched for, the fairness and the property's
negation as `toLtl` writes them, has atoms of `PropAtom`:
no behavior of the specification in every model satisfies `f`, its atoms meaning what `atomIn` has them
mean in the model. -/
theorem propertyM_holds_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok true) ∈ r.properties) :
    ∃ e f Z, (x, e) ∈ md.properties ∧ toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, outside, e, hex, -, -⟩ := Model.check_property h hx
  obtain ⟨init, hin, hall⟩ := Model.explore_reachable hex
  obtain ⟨levels', e, init', outside', f, hex', hxe, hin', hf, hn⟩ := Model.check_holds h hx
  rw [hex] at hex'
  cases hex'
  rw [hin] at hin'
  cases hin'
  suffices main : ∀ Z : Calm, (∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true) →
      toLtl md.c [] false e 0 Z = .ok f →
      ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) →
      ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) Z b ∧
      ¬ (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) by
    obtain ⟨Z, hf, hZ⟩ : ∃ Z, toLtl md.c [] false e 0 Z = .ok f ∧
        ∀ ρ arms other, Z ρ arms other = .ok true → Graph.settledAt md.c (graph levels) ρ arms other = .ok true := by
      rcases Model.negated_ok hf with hf | hf
      · exact ⟨Calm.never, hf, fun ρ arms other hz => by simp [Calm.never, pure, Except.pure] at hz⟩
      · exact ⟨_, hf, fun _ _ _ hz => hz⟩
    obtain ⟨Z', hf', hh⟩ := main Z hZ hf
    exact ⟨e, f, Z', hxe, hf', hh⟩
  intro Z hZ hf
  refine ⟨Z, hf, fun hfc V M hM ι hι hΓw b hb0 hbs => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨run, h0, hs, hok⟩ := behavior_run mo hc hwd hwv hu hi hb hin
    (fun s hs => by obtain ⟨k, vv, -, rfl, hsucc⟩ := hall s hs; exact ⟨_, hsucc⟩) hM hι hE hΓw hkM hakM hb0 hbs
  -- what ref finds of an atom at a step of the run, the model finds
  have hcong : ∀ a : Expr × Env, ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1 →
      (∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) →
      ∀ j pos, evalAtoms md.atom a (run j) (run (j + 1)) pos ↔ AtomSat M ι (M.constScope ι Γ) defs a (b j) (b (j + 1)) pos := by
    intro a ⟨ha2, hap, ca⟩ hva j pos
    obtain ⟨v, ev⟩ := hva j
    show md.atom a (run j) (run (j + 1)) = .ok pos ↔
      (M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true)
    have hm : M.moment ι (run j) (run (j + 1)) = ⟨b j, b (j + 1), false⟩ := by
      rw [(hok j).2, (hok (j + 1)).2]; rfl
    rw [ev, ← hm, propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (hok j).1 (hok (j + 1)).1 ⟨⟨ha2, ha2.wf hM hι hap⟩, ca⟩ ev]
    cases v <;> cases pos <;> simp
  -- what ref finds of an atom at a step of the run, the model finds
  have hcongM : ∀ a : Expr × Env, ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1 →
      (∀ k, ∃ v, md.atom a (run k) (run (k + 1)) = .ok v) →
      ∀ j pos, evalAtoms md.atom a (run j) (run (j + 1)) pos ↔ (M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true) := by
    intro a ⟨ha2, hap, ca⟩ hva j pos
    obtain ⟨v, ev⟩ := hva j
    show md.atom a (run j) (run (j + 1)) = .ok pos ↔
      (M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨b j, b (j + 1), false⟩) ↔ pos = true)
    have hm : M.moment ι (run j) (run (j + 1)) = ⟨b j, b (j + 1), false⟩ := by
      rw [(hok j).2, (hok (j + 1)).2]; rfl
    rw [ev, ← hm, propAtomM_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (hok j).1 (hok (j + 1)).1 ⟨⟨ha2, ha2.wf hM hι hap⟩, ca⟩ ev]
    cases v <;> cases pos <;> simp
  obtain ⟨hv, hns⟩ := hn run h0 hs
  refine ⟨fun ρ arms other hz hP k => ?_, fun hsat => hns ((Ltl.sat_congr _ ?_).2 hsat)⟩
  · obtain ⟨init2, hi2, hn2⟩ := Graph.settledAt_sound hex (hZ _ _ _ hz)
    obtain rfl : init2 = init := (Prod.mk.inj (Except.ok.inj (hi2.symm.trans hin))).1
    obtain ⟨hall2, hsat2⟩ := hn2 run h0 hs
    refine (Ltl.sat_congr _ (r := fun i => run (k + i)) (b := fun i => b (k + i)) ?_).1 (hsat2 k)
    refine (Ltl.All.and hall2 ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)).imp
      fun a ⟨hva, hp⟩ j pos => hcong a hp hva (k + j) pos
  · refine (Ltl.All.and hv hfc).imp fun a ⟨hva, hp⟩ j pos => hcongM a hp hva j pos


universe u in
/-- `property_violated_model`, and each initial atom holds, as ref finds
it, of the lasso's first two states too, not its first alone: ref
evaluates it with the first state, reading no next one. -/
theorem propertyM_violated_model_init {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧
      (∀ e pos, Ltl.atom (e, ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e ⟨b 0, b 1, false⟩) ↔ pos = true)) ∧
      (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨levels, init, e, hex, hxe, hbox | ⟨trace, j, hpl, hv⟩⟩ := Model.check_violated h hx
  · exfalso
    have hin : ∀ s t, md.inModel s t = .ok true := by
      intro s t; unfold Model.inModel; rw [hcon, hacon]; cases s <;> rfl
    obtain ⟨⟨is, -, hout⟩, hvis⟩ := Model.outside_exact hex
    have none : ∀ q, q ∉ md.found levels init := by
      intro ⟨p, t, d⟩ hq
      unfold Model.found at hq
      simp only [hcon, hacon, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.append_nil] at hq
      rcases outsideOf_mem hq with ⟨-, -, ht⟩ | ⟨k, v, hv, -, ht, -⟩
      · have := ((hout t).1 ht).2; rw [hin] at this; cases this
      · obtain ⟨_, _, _, _, _, hiff⟩ := hvis k v hv
        have := ((hiff t).1 ht).2.2; rw [hin] at this; cases this
    obtain ⟨-, -, -, -, -, -, -, -, -, q, hm, -⟩ := boxViolates_true hbox
    exact none q hm
  obtain ⟨hj, f, hf, h0, hsteps, -, hsat⟩ := Model.validate_sound hv
  refine ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw => ?_⟩
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have hE : EnabledOk M ι θ w.defs w := enabledOk_oracle hM hι ⟨hd₀, hv₀, hst₀, hen₀.1, hen₀.2⟩ (by rw [hwv]; exact mo.hv) hst hen hk₀
  have ok : ∀ i, StateOk M ι vars (lasso trace j hj i) := by
    intro i q hq
    have hp := List.all_eq_true.1 hpl _ (List.getElem_mem _ : lasso trace j hj i ∈ trace)
    simp only [State.plain, State.canonical, State.apart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
    obtain ⟨⟨⟨hk, hg⟩, hcn⟩, ha⟩ := hp
    have g := hg q hq
    have cn : Canon q.2 := (code_inj (ground_canon _ g) g (hcn q hq)) ▸ canon_canon q.2
    have gq := ground_of_canon _ cn g
    refine ⟨?_, gq, wf_of_apart hM hι gq (ha q hq)⟩
    rw [← hwv, ← tie_w (O := Oracle.exec) (w := w) (n := n), ← hc, ← hk]
    exact List.mem_map_of_mem hq
  have hm : ∀ i, M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)) =
      ⟨fun x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default,
       fun x => (((lasso trace j hj (i + 1)).lookup x).map (M.ofVal ι)).getD M.default, false⟩ := fun _ => rfl
  have hinit : ∀ {μ : Moment V}, μ.cur = (M.moment ι (lasso trace j hj 0) (lasso trace j hj 0)).cur →
      ∀ e' pos, Ltl.atom (e', ([] : Env)) pos ∈ md.init →
        (M.holds (M.sem (M.constScope ι Γ) defs e' μ) ↔ pos = true) := by
    intro μ hμ e' pos hat
    have h1 := allM_true h0 _ hat
    simp only [Ltl.holdsInit, hc] at h1
    obtain ⟨bb, eb, hpos⟩ := bind_ok h1
    obtain ⟨e₀, pos₀, hf₀, ce⟩ := hi _ hat
    cases hf₀
    have hbp : bb = pos := by simpa [pure, Except.pure] using hpos
    subst hbp
    exact fragment_holds hM hι mo hΓw hwd hwv hE (stRep_init (ok 0) hμ) ce eb
  refine ⟨⟨fun x hx => by simp only; rw [stateOk_none (ok 0) hx]; rfl, hinit rfl,
      fun e he => (by rw [hcon] at he; cases he)⟩, hinit rfl,
    fun i => ⟨fun x hx => by simp only; rw [stateOk_none (ok (i + 1)) hx]; rfl, fun e' hbe => ?_,
      fun e he => (by rw [hcon] at he; cases he), fun e he => (by rw [hacon] at he; cases he)⟩, ?_, ?_⟩
  · have h1 := allM_true (hsteps i) _ hbe
    exact (atom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i) (ok (i + 1)) (a := (e', [])) ⟨⟨nofun, nofun⟩, (hb.atoms _ hbe).2⟩ (v := true) h1).2 rfl
  · intro ρ arms other hz hP k
    unfold Model.settledOn at hz
    have hI : ∀ a : Expr × Env, True → ∀ s ∈ trace, ∀ t ∈ trace, ∀ v, md.atom a s t = .ok v → ∀ pos,
        (evalAtoms md.atom a s t pos ↔ v = pos) := fun a _ s _ t _ v hv pos => by simp [evalAtoms, hv]
    have hsat := (holdsOnLasso_sat hj (I := evalAtoms md.atom) (P := fun _ => True) hI (.always (settledF md.c ρ other true arms))
      (Ltl.all_true _) (by omega) hz).2 rfl k
    simp only [Nat.zero_add] at hsat
    exact Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default) _
      ((settledF_all (P := AtomOkP θ (opsOf defs S) Rs vars defs) other true arms).2 hP)
      (fun a ha i pos hp => propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok (k + i)) (ok (k + i + 1))
        ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp) hsat
  · refine Ltl.sat_mono (I := evalAtoms md.atom) (fun s x => ((s.lookup x).map (M.ofVal ι)).getD M.default)
      _ hfc (fun a ha i pos hp => ?_) hsat
    show M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι (lasso trace j hj i) (lasso trace j hj (i + 1)))) ↔ _
    exact propAtomM_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (ok i) (ok (i + 1))
      ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hp

universe u in
/-- Where `ref model` reports a property violated, of a module and
specification of the fragment with no constraints and no universe, it
has a lasso of states that, in every model, draws a behavior of the specification, its first state
initial and each step one its actions allow, satisfying the formula `f`
ref searched for, the fairness and the property's negation as `toLtl`
writes them, where the atoms of `f` are of `PropAtomM`, meaning what
`atomM` has them mean in the model. -/
theorem propertyM_violated_model {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hcon : md.constraints = []) (hacon : md.actionConstraints = [])
    (hst : w.states = none) {w₀ : World} {k : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth)
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x} (hx : (x, .ok false) ∈ r.properties) :
    ∃ e f, (x, e) ∈ md.properties ∧
      ∃ (trace : List State) (j : _root_.Nat) (hj : j < trace.length), toLtl md.c [] false e 0 (md.settledOn trace j hj) = .ok f ∧
      ((md.fairness.foldl .and f).All (fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtomM θ (opsOf defs S) Rs vars defs a.2 a.1) →
      ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → 
      let b := fun i x => (((lasso trace j hj i).lookup x).map (M.ofVal ι)).getD M.default
      modelInit M ι Γ defs vars md (b 0) ∧ (∀ i, modelStep M ι Γ defs vars md (b i) (b (i + 1))) ∧
      CalmIn M ι Γ defs md.c (AtomOkP θ (opsOf defs S) Rs vars defs) (md.settledOn trace j hj) b ∧
      (md.fairness.foldl .and f).Sat
        (fun a s t pos => M.holds (atomM M ι (M.constScope ι Γ) defs a.2 a.1 ⟨s, t, false⟩) ↔ pos = true) b) := by
  obtain ⟨e, f, hxe, trace, j, hj, hf, hn⟩ := propertyM_violated_model_init mo hc hwd hwv hcon hacon hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hi hb h hx
  exact ⟨e, f, hxe, trace, j, hj, hf, fun hfc V M hM ι hι hΓw =>
    let k := hn hfc V M hM ι hι hΓw; ⟨k.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩

/-- Where `ref trace` finds whether a formula holds of a lasso
(`holdsOnLasso`: `fair`, `property`), each of its atoms of `PropAtom`, it
holds of the lasso in every model exactly where ref says it does, its
atoms meaning what `atomIn` has them mean. The trace's states are as
`ref` checks them. -/
theorem trace_sat {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hst : w.states = none) {w₀ : World} {k : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k))) (hk₀ : k + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {trace : List State} (hok : ∀ s ∈ trace, (s.plain vars && s.canonical && s.apart) = true)
    {j : _root_.Nat} (hj : j < trace.length) {f : Formula}
    (hf : f.All fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1)
    {b : Bool} (h : holdsOnLasso md.atom trace j hj f 0 = .ok b) :
    f.Sat (fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι s t)) ↔ pos = true)
      (lasso trace j hj) ↔ b = true := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  have := holdsOnLasso_sat hj
    (I := fun a s t pos => M.holds (atomIn M ι (M.constScope ι Γ) defs a.2 a.1 (M.moment ι s t)) ↔ pos = true)
    (P := fun a => ValsOk Rs a.2 ∧ ValsApart a.2 ∧ PropAtom θ (opsOf defs S) Rs vars defs a.2 a.1)
    (fun a ha s hs t ht v hv pos => by
      rw [propAtom_holds mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hM hι hE hΓw (stateOk_of_check hM hι (hok s hs))
        (stateOk_of_check hM hι (hok t ht)) ⟨⟨ha.1, ha.1.wf hM hι ha.2.1⟩, ha.2.2⟩ hv]
      cases v <;> cases pos <;> simp)
    f hf (by omega) h
  simpa only [Nat.zero_add] using this

theorem initial_sub {md : Ref.Model} {init out : List State} (h : md.initial = .ok (init, out)) :
    ∃ is, md.initStates = .ok is ∧ ∀ t ∈ init, t ∈ is := by
  unfold Model.initial at h
  cases hi : md.initStates with
  | error => rw [hi] at h; cases h
  | ok is => rw [hi] at h; exact ⟨is, rfl, fun t ht => (partitionM_sub h).1 t ht⟩

theorem successors_sub {md : Ref.Model} {s : State} {ts out : List State} (h : md.successors s = .ok (ts, out)) :
    ∃ ss, md.steps s = .ok ss ∧ ∀ t ∈ ts, t ∈ ss := by
  unfold Model.successors at h
  cases hs : md.steps s with
  | error => rw [hs] at h; cases h
  | ok ss => rw [hs] at h; exact ⟨ss, rfl, fun t ht => (partitionM_sub h).1 t ht⟩

theorem initStates_holds {md : Ref.Model} {is : List State} (h : md.initStates = .ok is) {t} (ht : t ∈ is) :
    md.init.allM (·.holdsInit md.c t) = .ok true := by
  unfold Model.initStates at h
  obtain ⟨cs, -, hf⟩ := bind_ok h
  exact ((filterM_ok hf t).1 ht).2

theorem steps_step {md : Ref.Model} {s : State} {ss : List State} (h : md.steps s = .ok ss) {t} (ht : t ∈ ss) :
    md.step s t = .ok true := by
  unfold Model.steps at h
  obtain ⟨cs, -, hf⟩ := bind_ok h
  exact ((filterM_ok hf t).1 ht).2

/-- A value whole (`ground`), canonical and whose functions' arguments `=`
finds apart, as `ref` checks a trace's values, is one every model has. -/
theorem valOk_of_check (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {v : Val}
    (h : (v.ground && v.canon.code == v.code && v.apart) = true) : v.ground ∧ Ground v ∧ M.Wf ι v := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨g, hcn⟩, ha⟩ := h
  have cn : Canon v := (code_inj (ground_canon _ g) g hcn) ▸ canon_canon v
  have gv := ground_of_canon _ cn g
  exact ⟨g, gv, wf_of_apart hM hι gv ha⟩

universe u in
/-- Where `ref validate`'s search has a state follow a trace to its state
`k` (`Model.Follows`), of a module and specification of the fragment, its
next-state action `A` too, and the trace's values as `ref` checks them:
in every model, a run of states to it, the first initial, each step one
the specification allows and one of `A`, each state as the trace's has
it by the model's `=`. -/
theorem follows_model {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    (hnx : ∀ a ρ, md.next = some (a, ρ) → ρ = [] ∧ Core θ (opsOf defs S) Rs a)
    {trace : List Event} (hev : ∀ e ∈ trace, ∀ q ∈ e, (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true)
    {init out : List State} (hin : md.initial = .ok (init, out))
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {k : _root_.Nat} {s : State} (f : md.Follows trace init k s) :
    ∃ p : _root_.Nat → State, p k = s ∧ (∀ i ≤ k, StateOk M ι vars (p i)) ∧
      (specSys M ι Γ defs md).init (p 0) ∧
      (∀ i < k, (specSys M ι Γ defs md).step (p i) (p (i + 1)) ∧
        ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι Γ) defs a (M.moment ι (p i) (p (i + 1))))) ∧
      ∀ i ≤ k, ∃ e, trace[i]? = some e ∧
        ∀ q ∈ e, ∃ u, (p i).lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2 := by
  obtain ⟨p, hpk, h0, hst, hfit⟩ := f.run
  obtain ⟨is, his, hsub⟩ := initial_sub hin
  have hsteps : ∀ i < k, ∃ ss, md.steps (p i) = .ok ss ∧ p (i + 1) ∈ ss := fun i hi' => by
    obtain ⟨ts, o, a, ρ, h1, h2, -⟩ := hst i hi'
    obtain ⟨ss, hss, hsub'⟩ := successors_sub h1
    exact ⟨ss, hss, hsub' _ h2⟩
  have ok := run_ok mo hc hwd hwv hu hi hb his (hsub _ h0) hsteps hM hι hE hΓw
  have gr : ∀ i ≤ k, ∀ q ∈ p i, q.2.ground = true := by
    intro i hi' q hq
    have hp : (p i).plain md.c.w.vars := by
      cases i with
      | zero => exact Model.initStates_plain his _ (hsub _ h0)
      | succ j =>
        obtain ⟨ss, hss, hm⟩ := hsteps j (by omega)
        exact Model.steps_plain hss _ hm
    simp only [State.plain, Bool.and_eq_true, List.all_eq_true] at hp
    exact hp.2 q hq
  refine ⟨p, hpk, ok, ?_, fun i hi' => ?_, fun i hi' => ?_⟩
  · exact (init_iff mo hc hwd hwv hi hM hι hE hΓw (ok 0 (Nat.zero_le _)) (initStates_holds his (hsub _ h0))).2 rfl
  · obtain ⟨ts, o, a, ρ, h1, h2, h3, h4⟩ := hst i hi'
    obtain ⟨ss, hss, hsub'⟩ := successors_sub h1
    have hs := ok i (by omega)
    have ht := ok (i + 1) (by omega)
    obtain ⟨rfl, ca⟩ := hnx a ρ h3
    refine ⟨(step_iff mo hc hwd hwv hi hb hM hι hE hΓw hs ht (steps_step hss (hsub' _ h2))).2 rfl, a, h3, ?_⟩
    simp only [Ref.holds, hc] at h4
    exact (fragment_holds hM hι mo hΓw hwd hwv hE (stRep_step hs ht) ca h4).2 rfl
  · obtain ⟨e, he, hfe⟩ := hfit i hi'
    refine ⟨e, he, fun ⟨x, v⟩ hq => ?_⟩
    have hme : e ∈ trace := by
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 he
      exact List.getElem_mem hl
    obtain ⟨gv, Gv, wv⟩ := valOk_of_check hM hι (hev e hme _ hq)
    unfold Model.fits at hfe
    have hm := allOf_true hfe _ (List.mem_map_of_mem (f := fun (q : _root_.String × Val) => match (p i).lookup q.1 with
      | some u => if u.enc == q.2.enc then pure true else md.c.eq u q.2
      | none => pure false) hq)
    simp only at hm
    cases hl : (p i).lookup x with
    | none => rw [hl] at hm; cases hm
    | some u =>
      rw [hl] at hm
      dsimp only at hm
      have hu' := ok i hi' _ (mem_of_lookup hl)
      refine ⟨u, rfl, ?_⟩
      split at hm
      · next hen =>
        have := enc_inj (gr i hi' _ (mem_of_lookup hl)) gv (beq_iff_eq.1 hen)
        simp only at this ⊢
        rw [this]
      · rw [hc] at hm
        exact (eq_sound hM hι w n hu'.2.1 Gv hu'.2.2 wv hm).1 rfl

theorem first_total {md : Ref.Model} {trace : List Event} {init : List State} {first : List (_root_.Nat × State)}
    (hfirst : md.traceFirst trace init = .ok first) {e : Event} (he : trace[0]? = some e) {s : State} (hs : s ∈ init) :
    ∃ r, md.fits e s = .ok r := by
  unfold Model.traceFirst at hfirst; rw [he] at hfirst; dsimp only at hfirst
  cases hfs : init.filterM (md.fits e) with
  | error => rw [hfs] at hfirst; cases hfirst
  | ok fs => exact filterM_total hfs s hs

theorem traceNext_total {md : Ref.Model} {trace : List Event} {k : _root_.Nat} {s : State} {r}
    (h : md.traceNext trace (k, s) = .ok r) {e : Event} (he : trace[k + 1]? = some e)
    {a : Expr} {ρ : Env} (hnx : md.next = some (a, ρ)) :
    ∃ ts o, md.successors s = .ok (ts, o) ∧ (∀ t ∈ ts, ∃ b, Ref.holds md.c s (some t) ρ a = .ok b) ∧
      ∀ t ∈ ts, Ref.holds md.c s (some t) ρ a = .ok true → ∃ b, md.fits e t = .ok b := by
  unfold Model.traceNext at h
  simp only [he, hnx, bind, Except.bind] at h
  split at h
  · cases h
  · next r' hr =>
    split at h
    · cases h
    · next us hus =>
      split at h
      · cases h
      · next vs hvs =>
        exact ⟨r'.1, r'.2, hr, fun t ht => filterM_total hus t ht,
          fun t ht hh => filterM_total hvs t ((filterM_ok hus t).2 ⟨ht, hh⟩)⟩

theorem lookup_of_key {α : Type _} : ∀ {s : List (_root_.String × α)} {x : _root_.String}, x ∈ s.map (·.1) →
    ∃ v, s.lookup x = some v
  | [], _, h => by cases h
  | (y, u) :: s, x, h => by
    by_cases hxy : x = y
    · subst hxy; exact ⟨u, by simp [List.lookup]⟩
    · simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h hxy
      · obtain ⟨v, hv⟩ := lookup_of_key h
        have : (x == y) = false := by simpa using hxy
        exact ⟨v, by simp only [List.lookup, this]; exact hv⟩

/-- Where ref's `fits` answers of a state each of whose variables the
trace names has the trace's value in the model, it answers that it fits. -/
theorem fits_true (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) {md : Ref.Model} {w : World}
    {n : _root_.Nat} (hc : md.c = tie Oracle.exec w n) {e : Event} {s : State}
    (hs : ∀ q ∈ s, Ground q.2 ∧ M.Wf ι q.2)
    (hev : ∀ q ∈ e, (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true)
    (hm : ∀ q ∈ e, ∃ u, s.lookup q.1 = some u ∧ M.ofVal ι u = M.ofVal ι q.2)
    {r : Bool} (h : md.fits e s = .ok r) : r = true := by
  cases r
  · unfold Model.fits at h
    obtain ⟨m, hmem, hm0⟩ := allOf_false h
    obtain ⟨⟨x, v⟩, hq, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨u, hl, heq⟩ := hm _ hq
    dsimp only at hm0 heq
    rw [hl] at hm0
    dsimp only at hm0
    split at hm0
    · cases hm0
    · rw [hc] at hm0
      obtain ⟨-, Gv, wv⟩ := valOk_of_check hM hι (hev _ hq)
      have hu := hs _ (mem_of_lookup hl)
      have := eq_sound hM hι w n hu.1 Gv hu.2 wv hm0
      exact absurd (this.2 heq) Bool.false_ne_true
  · rfl

universe u in
/-- Where `ref validate`'s search answers (each state that follows the
trace has its steps known), of a module and specification of the
fragment, its next-state action `A` and constraints too, and the
trace's values as `ref` checks them, each of a variable: in every model,
each run of the specification, the first state initial, each step one
the specification allows, in its constraints, and one of `A`, its first
`k + 1` states each as the trace's has it by the model's `=`, ends at a
state that follows the trace to its state `k`, of ref's values. -/
theorem follows_reach {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    (hnx : ∀ a ρ, md.next = some (a, ρ) → ρ = [] ∧ Core θ (opsOf defs S) Rs a)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e)
    (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    {trace : List Event}
    (hev : ∀ e ∈ trace, ∀ q ∈ e, q.1 ∈ vars ∧ (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true)
    {init out : List State} (hin : md.initial = .ok (init, out)) {first : List (_root_.Nat × State)}
    (hfirst : md.traceFirst trace init = .ok first)
    (hnext : ∀ k s, md.Follows trace init k s → ∃ r, md.traceNext trace (k, s) = .ok r)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {k : _root_.Nat} (hkt : k < trace.length) {x : _root_.Nat → _root_.String → V}
    (hx0 : modelInit M ι Γ defs vars md (x 0))
    (hxs : ∀ i < k, modelStep M ι Γ defs vars md (x i) (x (i + 1)) ∧
      ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι Γ) defs a ⟨x i, x (i + 1), false⟩))
    (hfit : ∀ i ≤ k, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) :
    ∃ s, md.Follows trace init k s ∧ StateOk M ι vars s ∧
      x k = fun y => ((s.lookup y).map (M.ofVal ι)).getD M.default := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨hI0, hS⟩ := reached mo hc hwd hwv hu hi hb hin hM hι hE hΓw hkM hakM
  have hcw : md.c.w.vars = vars := by rw [hc, tie_w]; exact hwv
  have key : ∀ (s : State), s.plain md.c.w.vars → ∀ y ∈ vars, ∃ v, s.lookup y = some v := by
    intro s hp y hy
    simp only [State.plain, Bool.and_eq_true, beq_iff_eq] at hp
    exact lookup_of_key (by rw [hp.1, hcw]; exact hy)
  have fitsOf : ∀ i ≤ k, ∀ e, trace[i]? = some e → ∀ s : State, s.plain md.c.w.vars → StateOk M ι vars s →
      x i = (fun y => ((s.lookup y).map (M.ofVal ι)).getD M.default) → ∀ r, md.fits e s = .ok r → r = true := by
    intro i hi' e he s hp hok hxs' r hr
    have hme : e ∈ trace := by
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 he
      exact List.getElem_mem hl
    refine fits_true hM hι hc (fun q hq => ⟨(hok q hq).2.1, (hok q hq).2.2⟩) (fun q hq => (hev e hme q hq).2)
      (fun q hq => ?_) hr
    obtain ⟨v, hv⟩ := key s hp q.1 (hev e hme q hq).1
    refine ⟨v, hv, ?_⟩
    have := hfit i hi' e he q hq
    rw [hxs'] at this
    simpa [hv] using this
  have main : ∀ i ≤ k, ∃ s, md.Follows trace init i s ∧ s.plain md.c.w.vars ∧ StateOk M ι vars s ∧
      x i = fun y => ((s.lookup y).map (M.ofVal ι)).getD M.default := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨e, he⟩ : ∃ e, trace[0]? = some e := ⟨trace[0], List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨u, hu', hok, hbu⟩ := hI0 _ hx0
      have hp := Model.initial_plain hin u hu'
      obtain ⟨r, hr⟩ := first_total hfirst he hu'
      have := fitsOf 0 (Nat.zero_le _) e he u hp hok hbu r hr
      subst this
      exact ⟨u, .init hu' he hr, hp, hok, hbu⟩
    | succ i ih =>
      intro hi'
      obtain ⟨s, f, hp, hok, hxs'⟩ := ih (by omega)
      obtain ⟨e, he⟩ : ∃ e, trace[i + 1]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨hstep, a, hnxa, hA⟩ := hxs i (by omega)
      obtain ⟨r, hr⟩ := hnext i s f
      obtain ⟨ts, o, hsucc, htot, hftot⟩ := traceNext_total hr he hnxa
      rw [hxs'] at hstep
      obtain ⟨u, hu', hok', hbu⟩ := hS s ts o hsucc hok _ hstep
      have hpu := Model.successors_plain hsucc u hu'
      obtain ⟨b1, hb1⟩ := htot u hu'
      obtain ⟨-, ca⟩ := hnx a [] hnxa
      have hb1' := hb1
      simp only [Ref.holds, hc] at hb1'
      have hiffA := fragment_holds hM hι mo hΓw hwd hwv hE (stRep_step hok hok') ca hb1'
      rw [hxs', hbu] at hA
      have hbt : b1 = true := hiffA.1 hA
      subst hbt
      obtain ⟨r2, hr2⟩ := hftot u hu' hb1
      have := fitsOf (i + 1) hi' e he u hpu hok' hbu r2 hr2
      subst this
      exact ⟨u, .step f hsucc hu' hnxa hb1 he hr2, hpu, hok', hbu⟩
  obtain ⟨s, f, -, hok, hx⟩ := main k (Nat.le_refl _)
  exact ⟨s, f, hok, hx⟩

universe u in
/-- Where `ref validate` finds the first `c` states of a trace some
behavior's, of a module and specification of the fragment, its
next-state action `A` and constraints too, and the trace's values as
`ref` checks them, each of a variable: in every model, no run of the
specification, the first state initial, each step one the
specification allows, in its constraints, and one of `A`, has as many
as `k + 1` states each as the trace's has it by the model's `=`, unless
`k < c`. So where ref says `not a behavior c + 1`, no behavior has the
trace's first `c + 1`. -/
theorem follows_complete {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    (hnx : ∀ a ρ, md.next = some (a, ρ) → ρ = [] ∧ Core θ (opsOf defs S) Rs a)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat}
    (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀))) (hk₀ : k₀ + 1000 ≤ θ.depth) (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e)
    (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    {trace : List Event}
    (hev : ∀ e ∈ trace, ∀ q ∈ e, q.1 ∈ vars ∧ (q.2.ground && q.2.canon.code == q.2.code && q.2.apart) = true)
    {c : _root_.Nat} (h : md.followed trace = .ok c)
    {V : Type u} {M : Model V} (hM : M.Axioms) {ι : _root_.String → V} (hι : M.Fresh ι)
    (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {k : _root_.Nat} (hkt : k < trace.length) {x : _root_.Nat → _root_.String → V}
    (hx0 : modelInit M ι Γ defs vars md (x 0))
    (hxs : ∀ i < k, modelStep M ι Γ defs vars md (x i) (x (i + 1)) ∧
      ∃ a, md.next = some (a, []) ∧ M.holds (M.sem (M.constScope ι Γ) defs a ⟨x i, x (i + 1), false⟩))
    (hfit : ∀ i ≤ k, ∀ e, trace[i]? = some e → ∀ q ∈ e, x i q.1 = M.ofVal ι q.2) :
    k < c := by
  have hE₀ : EnabledOk M ι θ w₀.defs w₀ := enabledOk_blind rfl hst₀ hen₀
  obtain ⟨init, out, first, hin, hfirst, hiff, hnext⟩ := Model.followed_next h
  obtain ⟨s, f, -⟩ := follows_reach mo hc hwd hwv hu hi hb hnx hst hen hk₀ hd₀ hv₀ hst₀ hen₀ hk hak hev hin hfirst hnext
    hM hι hE hΓw hkt hx0 hxs hfit
  exact (hiff k).2 ⟨s, f⟩

end Manyanlib.Ref.Spec.Model
