import Manyanlib.Ref.Spec.Correct
import Manyanlib.Ref.Spec.Runs
import Manyanlib.Ref.Check
import Manyanlib.Ref.Spec.FixRun

/-!
# A module's definitions

`den` reads of its scope only the names an expression mentions
(`den_agree`). So a module's definitions, each mentioning only those
made before it, mean in `sem`'s scope what they mean where they are made
(`defsRep_built`), and what ref gives an expression of the fragment in
the module every model gives it, as `sem` means it (`module_sound`), in
the world ref makes of the module and a model's constants and
substitutions (`mkWorld_substs`).
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {θ : Kinds}

omit M in
/-- A name `l` makes, or one `r` and `r'` look up alike, `l` above them looks up alike. -/
theorem lookup_append_of {α} {r r' : List (_root_.String × α)} {y : _root_.String} :
    ∀ {l : List (_root_.String × α)}, y ∈ l.map (·.1) ∨ r.lookup y = r'.lookup y → (l ++ r).lookup y = (l ++ r').lookup y
  | [], h => by simpa using h
  | (k, v) :: l, h => by
    simp only [List.cons_append, List.lookup]
    by_cases e : y = k
    · simp [e]
    · rw [beq_eq_false_iff_ne.2 e]
      refine lookup_append_of (h.imp_left fun h => ?_)
      rw [List.map_cons] at h; exact (List.mem_cons.1 h).resolve_left e

theorem bindParams_keys (ps : List _root_.String) (as : List (Arg U)) : (M.bindParams ps as).map (·.1) = ps := by
  unfold bindParams; exact List.map_fst_zip (by simp; omega)

/-- An operator that does not apply itself, or names a parameter as
itself, means its body. -/
theorem opOf_plain {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} (hx : ¬ Mentions x d ∨ x ∈ ps) :
    M.opOf ρ x ps d = fun as => M.den (M.bindParams ps as ++ ρ) d := by
  have hc : ∀ G, M.opMean ρ x ps d (readOff (knotKinds (M.opMean ρ x ps d)) G) = M.opMean ρ x ps d [] := fun G => by
    unfold opMean
    refine congrArg (fun f => [(x, Meaning.op f)]) (funext fun as => ?_)
    rw [List.append_nil, List.append_assoc]
    refine den_agree _ fun y hy => lookup_append_of ?_
    by_cases hk : y ∈ (M.bindParams ps as).map (·.1)
    · exact .inl hk
    · refine .inr ?_
      have : (y == x) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl
        rcases hx with hx | hx
        · exact hx hy
        · exact hk (by rw [bindParams_keys]; exact hx)
      simp [readOff, readOffAt, knotKinds, List.lookup, this]
  funext as m
  unfold opOf
  rw [M.knotFn_const hc]
  simp [opMean, List.lookup, Meaning.at]

/-- A definition's meaning in scope `ρ`. -/
noncomputable def meaningOf (M : Model U) (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr) :
    Meaning U :=
  if ps.isEmpty then .exp (M.den ρ d) else .op (M.opOf ρ x ps d)

theorem scopeOf_cons (ρ : Scope U) (x : _root_.String) (ps : List _root_.String) (d : Expr)
    (defs : List (_root_.String × List _root_.String × Expr)) :
    M.scopeOf ρ ((x, ps, d) :: defs) = M.scopeOf ((x, M.meaningOf ρ x ps d) :: ρ) defs := rfl

/-- Where no definition mentions one after it, nor one without parameters
itself, `scopeRec` (what `sem` reads) is `scopeOf`. -/
theorem scopeRec_flat {ρ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (h : ∀ pre q post, defs = pre ++ q :: post →
      (∀ y ∈ post.map (·.1), ¬ Uses y q) ∧ (q.2.1 = [] → ¬ Mentions q.1 q.2.2)) :
    M.scopeRec ρ defs = M.scopeOf ρ defs := by
  have hself : ∀ q ∈ defs, q.2.1 = [] → ¬ Mentions q.1 q.2.2 := fun q hq => by
    obtain ⟨pre, post, e⟩ := List.mem_iff_append.1 hq
    exact (h pre q post e).2
  unfold scopeRec runFold
  rw [runsBy_flat defs fun pre q post e y hy => (h pre q post e).1 y (by simpa using hy)]
  suffices key : ∀ (l : List (_root_.String × List _root_.String × Expr)) (out : List (Bool × _root_.String × Meaning U)),
      (∀ q ∈ l, q.2.1 = [] → ¬ Mentions q.1 q.2.2) →
      ((l.map ([·])).foldl (M.runStep (fun q : _root_.String × List _root_.String × Expr => [q.1])
        Uses (fun _ ρ q => [(true, q.1, M.plainMeaning ρ q.2.1 q.2.2)]) [] ρ) out).map (·.2) ++ ρ =
        M.scopeOf (out.map (·.2) ++ ρ) l from key defs [] hself
  intro l
  induction l with
  | nil => intro out _; rfl
  | cons q l ih =>
    intro out hs
    obtain ⟨x, ps, d⟩ := q
    rw [List.map_cons, List.foldl_cons, scopeOf_cons, ih _ (fun q hq => hs q (.tail _ hq))]
    congr 1
    unfold runStep
    simp only [List.foldl_cons, List.foldl_nil, List.map_nil, List.append_nil, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.mem_singleton, exists_eq_left, List.map_append]
    by_cases hm : Uses x (x, ps, d)
    · have hne : ps.isEmpty = false := by
        cases ps with
        | nil => exact absurd hm.1 (hs _ (.head _) rfl)
        | cons => rfl
      rw [ite_pos ⟨_, List.mem_singleton_self _, x, by simp, hm⟩]
      have hF : (fun ρr => List.map (fun x => x.snd) [(true, x, M.plainMeaning (ρr ++ out.map (·.2) ++ ρ) ps d)]) =
          M.opMean (out.map (·.2) ++ ρ) x ps d :=
        funext fun ρr => by simp [plainMeaning, opMean, hne, List.append_assoc]
      rw [hF]
      simp [knot, readOff, readOffAt, knotKinds, opMean, Meaning.isOp, meaningOf, hne]
      rfl
    · rw [ite_neg (by
        rintro ⟨u, hu, y, hy, h'⟩
        simp only [List.mem_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu hy
        subst hu hy; exact hm h')]
      have hp : ¬ Mentions x d ∨ x ∈ ps := by
        rcases Classical.em (x ∈ ps) with hp | hp
        · exact .inr hp
        · exact .inl fun h' => hm ⟨h', hp⟩
      simp only [meaningOf, plainMeaning, M.opOf_plain hp, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append]


theorem scopeOf_append (ρ : Scope U) (pre post : List (_root_.String × List _root_.String × Expr)) :
    M.scopeOf ρ (pre ++ post) = M.scopeOf (M.scopeOf ρ pre) post := by
  unfold scopeOf; rw [List.foldl_append]

/-- A name no definition makes is looked up beneath them. -/
theorem scopeOf_lookup {y : _root_.String} : ∀ {ρ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)},
    y ∉ defs.map (·.1) → (M.scopeOf ρ defs).lookup y = ρ.lookup y
  | _, [], _ => rfl
  | ρ, (x, ps, d) :: defs, hy => by
    rw [scopeOf_cons, scopeOf_lookup fun h => hy (.tail _ h)]
    have : (y == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hy (.head _)
    simp only [List.lookup, this]

theorem GoodScope.cons {ρ : Scope U} (gd : GoodScope M ρ) {x : _root_.String} (hx : x ∉ reserved) (μ : Meaning U) :
    GoodScope M ((x, μ) :: ρ) :=
  gd.append [(x, μ)] fun p hp => by simp at hp; subst hp; exact hx

theorem GoodScope.knot {ρ : Scope U} (gd : GoodScope M ρ) (g : List (_root_.String × List _root_.String × Expr))
    (H : _root_.Nat × List (Arg U) × Moment U → U) (hg : ∀ q ∈ g, q.1 ∉ reserved) :
    GoodScope M (M.knotScope ρ g H ++ ρ) :=
  gd.append _ fun p hp => by
    have := List.mem_map_of_mem (f := (·.1)) hp
    rw [M.knotScope_names, List.mem_reverse] at this
    obtain ⟨q, hq, e⟩ := List.mem_map.1 this
    exact e ▸ hg q hq

/-- A scope `scopeRec` makes of definitions above `ρ`, but each run of
operators that apply each other (all of `R`) bound to any function `H`
that agrees with what `N` expansions of them fix (`fixedAt`), and each run
of two functions that apply each other (`Fx`, `FixData`) bound to a function `H`
that satisfies them. Each definition mentions none after its run. -/
inductive Built (M : Model U) (N : _root_.Nat) (R : _root_.String → Prop)
    (Fx : List (_root_.String × List _root_.String × Expr) → Prop) :
    Scope U → List (_root_.String × List _root_.String × Expr) → Scope U → Prop
  | nil {ρ} : Built M N R Fx ρ [] ρ
  | next {ρ x ps d defs Δ'} : x ∉ reserved → (∀ y ∈ x :: defs.map (·.1), ¬ Mentions y d) →
      Built M N R Fx ((x, M.plainMeaning ρ ps d) :: ρ) defs Δ' → Built M N R Fx ρ ((x, ps, d) :: defs) Δ'
  | run {ρ g defs Δ'} {H : _root_.Nat × List (Arg U) × Moment U → U} : g ≠ [] →
      (∀ q ∈ g, q.2.1 ≠ [] ∧ R q.1 ∧ q.1 ∉ reserved) →
      (∀ q ∈ g, ∀ y ∈ defs.map (·.1), ¬ Mentions y q.2.2) →
      (∀ b v, fixedAt (M.knotBody (M.runMean ρ g)) N b = some v → H b = v) →
      Built M N R Fx (M.knotScope ρ g H ++ ρ) defs Δ' → Built M N R Fx ρ (g ++ defs) Δ'
  | fix {ρ g defs Δ'} {H : _root_.Nat × List (Arg U) × Moment U → U} : FixData g → Fx g →
      (∀ q ∈ g, ∀ y ∈ defs.map (·.1), ¬ Mentions y q.2.2) →
      (∀ c, H c = M.knotBody (M.runMean ρ g) H c) →
      Built M N R Fx (M.knotScope ρ g H ++ ρ) defs Δ' → Built M N R Fx ρ (g ++ defs) Δ'

theorem Built.mono {N j : _root_.Nat} {R Fx} {ρ : Scope U} {defs Δ'} (hb : Built M N R Fx ρ defs Δ') (hj : j ≤ N) :
    Built M j R Fx ρ defs Δ' := by
  induction hb with
  | nil => exact .nil
  | next hx hm _ ih => exact .next hx hm ih
  | run hg hR hm hH _ ih => exact .run hg hR hm (fun b v e => hH b v (fixedAt_le hj e)) ih
  | fix fd fx hm hH _ ih => exact .fix fd fx hm hH ih

/-- A name none of them makes is looked up beneath them. -/
theorem Built.lookup {N : _root_.Nat} {R Fx} {ρ : Scope U} {defs Δ'} (hb : Built M N R Fx ρ defs Δ') {y : _root_.String}
    (hy : y ∉ defs.map (·.1)) : Δ'.lookup y = ρ.lookup y := by
  induction hb with
  | nil => rfl
  | @next ρ x _ _ _ _ _ _ _ ih =>
    rw [ih fun h => hy (.tail _ h)]
    have : (y == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hy (.head _)
    simp only [List.lookup, this]
  | @run ρ g _ _ H _ _ _ _ _ ih =>
    rw [ih fun h => hy (by simp only [List.map_append, List.mem_append]; exact .inr h), List.lookup_append]
    have : (M.knotScope ρ g H).lookup y = none := lookup_none_iff.2 fun h => hy (by
      rw [M.knotScope_names, List.mem_reverse] at h
      simp only [List.map_append, List.mem_append]; exact .inl h)
    rw [this]; rfl
  | @fix ρ g _ _ H _ _ _ _ _ ih =>
    rw [ih fun h => hy (by simp only [List.map_append, List.mem_append]; exact .inr h), List.lookup_append]
    have : (M.knotScope ρ g H).lookup y = none := lookup_none_iff.2 fun h => hy (by
      rw [M.knotScope_names, List.mem_reverse] at h
      simp only [List.map_append, List.mem_append]; exact .inl h)
    rw [this]; rfl

/-- The same definitions, above any scope that reads the reserved names as the prelude does, to any depth. -/
theorem Built.rebase (h : M.Axioms) {N : _root_.Nat} {R Fx} {ρ : Scope U} {defs Δ'} (hb : Built M N R Fx ρ defs Δ') :
    ∀ (j : _root_.Nat) (ρ' : Scope U), GoodScope M ρ' → ∃ Δ'', Built M j R Fx ρ' defs Δ'' := by
  induction hb with
  | nil => exact fun j ρ' _ => ⟨_, .nil⟩
  | @next ρ x ps d _ _ hx hm _ ih =>
    intro j ρ' gd
    obtain ⟨Δ'', hb⟩ := ih j ((x, M.plainMeaning ρ' ps d) :: ρ') (gd.cons hx _)
    exact ⟨Δ'', .next hx hm hb⟩
  | @run ρ g _ _ _ hg hR hm _ _ ih =>
    intro j ρ' gd
    obtain ⟨Δ'', hb⟩ := ih j (M.knotScope ρ' g (M.knotFn (M.runMean ρ' g)) ++ ρ')
      (gd.knot g _ fun q hq => (hR q hq).2.2)
    exact ⟨Δ'', .run hg hR hm (fun b v e => M.knotFn_fixed e) hb⟩
  | @fix ρ g _ _ _ fd fx hm _ _ ih =>
    intro j ρ' gd
    obtain ⟨H', hH'⟩ := fixData_exists h gd fd
    obtain ⟨Δ'', hb⟩ := ih j (M.knotScope ρ' g H' ++ ρ') (gd.knot g _ fd.names)
    exact ⟨Δ'', .fix fd fx hm hH' hb⟩

/-- Where definition `q` is bound in a `Built` scope: on its own, in the
scope `ρ` beneath it, mentioning none after it; or in a run
`g1 ++ q :: g2` of operators, bound to `H` at index `g2.length`, the run mentioning
none after it, and the same derivation, to each lesser depth, with any
`H'` that agrees with what that many expansions fix; or in a run of two
functions that apply each other, bound to `H`. -/
theorem Built.find (h : M.Axioms) {N : _root_.Nat} {R Fx} {ρ0 : Scope U} {defs Δ'} (hb : Built M N R Fx ρ0 defs Δ') :
    GoodScope M ρ0 → ∀ {q : _root_.String × List _root_.String × Expr}, q ∈ defs →
    (∃ pre post ρ, defs = pre ++ q :: post ∧ (∀ y ∈ q.1 :: post.map (·.1), ¬ Mentions y q.2.2) ∧
      Built M N R Fx ((q.1, M.plainMeaning ρ q.2.1 q.2.2) :: ρ) post Δ') ∨
    (∃ pre g1 g2 post ρ H, defs = pre ++ (g1 ++ q :: g2) ++ post ∧ q.2.1 ≠ [] ∧ R q.1 ∧
      (∀ p ∈ g1 ++ q :: g2, ∀ y ∈ post.map (·.1), ¬ Mentions y p.2.2) ∧
      (∀ b v, fixedAt (M.knotBody (M.runMean ρ (g1 ++ q :: g2))) N b = some v → H b = v) ∧
      Built M N R Fx (M.knotScope ρ (g1 ++ q :: g2) H ++ ρ) post Δ' ∧
      ∀ j ≤ N, ∀ H' : _root_.Nat × List (Arg U) × Moment U → U,
        (∀ b v, fixedAt (M.knotBody (M.runMean ρ (g1 ++ q :: g2))) j b = some v → H' b = v) →
        ∃ Δ'', Built M j R Fx ρ0 defs Δ'' ∧ Built M j R Fx (M.knotScope ρ (g1 ++ q :: g2) H' ++ ρ) post Δ'') ∨
    (∃ pre g1 g2 post ρ H, defs = pre ++ (g1 ++ q :: g2) ++ post ∧ FixData (g1 ++ q :: g2) ∧ Fx (g1 ++ q :: g2) ∧
      (∀ p ∈ g1 ++ q :: g2, ∀ y ∈ post.map (·.1), ¬ Mentions y p.2.2) ∧
      (∀ c, H c = M.knotBody (M.runMean ρ (g1 ++ q :: g2)) H c) ∧
      Built M N R Fx (M.knotScope ρ (g1 ++ q :: g2) H ++ ρ) post Δ') := by
  induction hb with
  | nil => intro _ q hq; cases hq
  | @next ρ x ps d defs Δ' hx hm hb ih =>
    intro gd q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl ⟨[], defs, ρ, rfl, hm, hb⟩
    · rcases ih (gd.cons hx _) hq with ⟨pre, post, ρ1, e, h1, h2⟩ | ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5, h6⟩ |
        ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5⟩
      · exact .inl ⟨(x, ps, d) :: pre, post, ρ1, by rw [e]; rfl, h1, h2⟩
      · refine .inr (.inl ⟨(x, ps, d) :: pre, g1, g2, post, ρ1, H, by rw [e]; rfl, h1, h2, h3, h4, h5, fun j hj H' hH' => ?_⟩)
        obtain ⟨Δ'', b1, b2⟩ := h6 j hj H' hH'
        exact ⟨Δ'', .next hx hm b1, b2⟩
      · exact .inr (.inr ⟨(x, ps, d) :: pre, g1, g2, post, ρ1, H, by rw [e]; rfl, h1, h2, h3, h4, h5⟩)
  | @run ρ g defs Δ' H0 hg hR hm hH hb ih =>
    intro gd q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨g1, g2, rfl⟩ := List.mem_iff_append.1 hq
      refine .inr (.inl ⟨[], g1, g2, defs, ρ, H0, by simp, (hR q hq).1, (hR q hq).2.1, hm, hH, hb, fun j hj H' hH' => ?_⟩)
      obtain ⟨Δ'', h'⟩ := hb.rebase h j (M.knotScope ρ (g1 ++ q :: g2) H' ++ ρ) (gd.knot _ _ fun p hp => (hR p hp).2.2)
      exact ⟨Δ'', .run hg hR hm hH' h', h'⟩
    · rcases ih (gd.knot _ _ fun p hp => (hR p hp).2.2) hq with ⟨pre, post, ρ1, e, h1, h2⟩ |
        ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5, h6⟩ | ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5⟩
      · exact .inl ⟨g ++ pre, post, ρ1, by rw [e]; simp, h1, h2⟩
      · refine .inr (.inl ⟨g ++ pre, g1, g2, post, ρ1, H, by rw [e]; simp, h1, h2, h3, h4, h5, fun j hj H' hH' => ?_⟩)
        obtain ⟨Δ'', b1, b2⟩ := h6 j hj H' hH'
        exact ⟨Δ'', .run hg hR hm (fun b v e => hH b v (fixedAt_le hj e)) b1, b2⟩
      · exact .inr (.inr ⟨g ++ pre, g1, g2, post, ρ1, H, by rw [e]; simp, h1, h2, h3, h4, h5⟩)
  | @fix ρ g defs Δ' H0 fd fx hm hH hb ih =>
    intro gd q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨g1, g2, rfl⟩ := List.mem_iff_append.1 hq
      exact .inr (.inr ⟨[], g1, g2, defs, ρ, H0, by simp, fd, fx, hm, hH, hb⟩)
    · rcases ih (gd.knot _ _ fd.names) hq with ⟨pre, post, ρ1, e, h1, h2⟩ |
        ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5, h6⟩ | ⟨pre, g1, g2, post, ρ1, H, e, h1, h2, h3, h4, h5⟩
      · exact .inl ⟨g ++ pre, post, ρ1, by rw [e]; simp, h1, h2⟩
      · refine .inr (.inl ⟨g ++ pre, g1, g2, post, ρ1, H, by rw [e]; simp, h1, h2, h3, h4, h5, fun j hj H' hH' => ?_⟩)
        obtain ⟨Δ'', b1, b2⟩ := h6 j hj H' hH'
        exact ⟨Δ'', .fix fd fx hm hH b1, b2⟩
      · exact .inr (.inr ⟨g ++ pre, g1, g2, post, ρ1, H, by rw [e]; simp, h1, h2, h3, h4, h5⟩)


/-- Of `scopeRec`'s definitions run by run: a run's meanings where `ρr`
gives theirs. -/
theorem runStep_mean (ρr : Scope U) (out : List (Bool × _root_.String × Meaning U)) (base : Scope U) :
    ∀ (g : List (_root_.String × List _root_.String × Expr)) (a : List (Bool × _root_.String × Meaning U)),
    (g.foldl (fun acc u => [(true, u.1, M.plainMeaning (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ base) u.2.1 u.2.2)] ++ acc)
      a).map (·.2) =
    g.foldl (fun acc q => (q.1, M.plainMeaning (ρr ++ acc ++ (out.map (·.2) ++ base)) q.2.1 q.2.2) :: acc) (a.map (·.2))
  | [], _ => rfl
  | q :: g, a => by
    rw [List.foldl_cons, List.foldl_cons, runStep_mean ρr out base g]
    simp [List.append_assoc]

/-- A run none of whose definitions mentions one of them, nor one after it,
defines them one by one. -/
theorem built_flatRun {N : _root_.Nat} {R Fx} {ρc : Scope U} {rest Δ}
    : ∀ (g : List (_root_.String × List _root_.String × Expr)) (acc : Scope U),
    (∀ q ∈ g, ∀ y ∈ g.map (·.1) ++ rest.map (·.1), ¬ Mentions y q.2.2) → (∀ q ∈ g, q.1 ∉ reserved) →
    Built M N R Fx (g.foldl (fun acc q => (q.1, M.plainMeaning ([] ++ acc ++ ρc) q.2.1 q.2.2) :: acc) acc ++ ρc) rest Δ →
    Built M N R Fx (acc ++ ρc) (g ++ rest) Δ
  | [], _, _, _, hb => hb
  | (x, ps, d) :: g, acc, hm, hres, hb => by
    refine .next (hres _ (.head _)) (fun y hy => hm _ (.head _) y (by
      simp only [List.append_eq, List.map_cons, List.map_append, List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with h | h | h <;> simp [h])) ?_
    have := built_flatRun g ((x, M.plainMeaning ([] ++ acc ++ ρc) ps d) :: acc)
      (fun q hq y hy => hm q (.tail _ hq) y (by
        simp only [List.map_cons, List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with h | h <;> simp [h])) (fun q hq => hres q (.tail _ hq)) hb
    simpa using this

/-- Where a function satisfying the definitions of a run exists, `knotFn` is one. -/
theorem knotFn_isFixed {mean : Scope U → Scope U} (hex : ∃ G, ∀ a, G a = M.knotBody mean G a) :
    ∀ a, M.knotFn mean a = M.knotBody mean (M.knotFn mean) a := by
  have e : M.knotFn mean = Classical.choose hex := by
    unfold knotFn; rw [dif_pos hex]
  intro a; rw [e]; exact Classical.choose_spec hex a

/-- `scopeRec` builds its scope: each run that mentions its own
definitions is of operators of `R`, or two functions that apply each other (`Fx`). -/
theorem built_scopeRec (h : M.Axioms) {N : _root_.Nat} {R Fx} (ρ : Scope U) (gρ : GoodScope M ρ)
    (defs : List (_root_.String × List _root_.String × Expr))
    (hr : ∀ g ∈ runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs,
      (∃ q ∈ g, ∃ y ∈ g.flatMap fun q => [q.1], Mentions y q.2.2) →
        (∀ q ∈ g, q.2.1 ≠ [] ∧ R q.1) ∨ (FixData g ∧ Fx g))
    (hpa : ∀ q ∈ defs, ∀ p ∈ q.2.1, p ∉ defs.map (·.1)) (hres : ∀ q ∈ defs, q.1 ∉ reserved) :
    Built M N R Fx ρ defs (M.scopeRec ρ defs) := by
  unfold scopeRec
  rw [M.runFold_congr (m' := fun y q => Mentions y q.2.2) _ _ _ fun u hu y hy =>
    ⟨fun h => h.1, fun h => ⟨h, fun hp => hpa u hu y hp (by simpa using hy)⟩⟩]
  unfold runFold
  generalize hrs : runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs = rs
    at hr
  have hcut := runsBy_cut (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs
  have hne := runsBy_ne_nil (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs
  have hfl := runsBy_flatten (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs
  rw [hrs] at hcut hne hfl
  conv => lhs; rw [← hfl]
  suffices key : ∀ (rs' pre : List (List (_root_.String × List _root_.String × Expr)))
      (out : List (Bool × _root_.String × Meaning U)), rs = pre ++ rs' → GoodScope M (out.map (·.2) ++ ρ) →
      Built M N R Fx (out.map (·.2) ++ ρ) rs'.flatten
        ((rs'.foldl (M.runStep (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2)
          (fun _ ρ q => [(true, q.1, M.plainMeaning ρ q.2.1 q.2.2)]) [] ρ) out).map (·.2) ++ ρ) from
    key rs [] [] rfl (by simpa using gρ)
  intro rs'
  induction rs' with
  | nil => intro _ _ _ _; exact .nil
  | cons g rs' ih =>
    intro pre out e hgo
    have hg : g ∈ rs := by rw [e]; simp
    have hc : ∀ u ∈ g, ∀ y ∈ rs'.flatten.map (·.1), ¬ Mentions y u.2.2 := fun u hu y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact hcut pre g rs' e u hu q.1 (List.mem_flatMap.2 ⟨q, hq, List.mem_singleton_self _⟩)
    have hgres : ∀ u ∈ g, u.1 ∉ reserved := fun u hu => hres u (by rw [← hfl]; exact List.mem_flatten.2 ⟨g, hg, hu⟩)
    have hmean : ∀ ρr, ((g.foldl (fun acc u => [(true, u.1, M.plainMeaning (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ ρ)
        u.2.1 u.2.2)] ++ acc) []).map (·.2)) = M.runMean (out.map (·.2) ++ ρ) g ρr := fun ρr => by
      rw [runStep_mean]; rfl
    have hk : (fun ρr => (g.foldl (fun acc u => [(true, u.1, M.plainMeaning (ρr ++ acc.map (·.2) ++ out.map (·.2) ++ ρ)
          u.2.1 u.2.2)] ++ acc) []).map (·.2)) = M.runMean (out.map (·.2) ++ ρ) g := funext hmean
    have hgn : GoodScope M ((M.runStep (fun q : _root_.String × List _root_.String × Expr => [q.1])
        (fun y q => Mentions y q.2.2) (fun _ ρ q => [(true, q.1, M.plainMeaning ρ q.2.1 q.2.2)]) [] ρ out g).map (·.2) ++ ρ) := by
      unfold runStep
      dsimp only
      by_cases hcnd : ∃ u ∈ g, ∃ y ∈ g.flatMap (fun q : _root_.String × List _root_.String × Expr => [q.1]), Mentions y u.2.2
      · rw [ite_pos hcnd, List.map_append, zipWith_snd _ _ (by rw [knot_length, List.length_map]), hk, List.append_assoc]
        exact hgo.knot g (M.knotFn (M.runMean (out.map (·.2) ++ ρ) g)) hgres
      · rw [ite_neg hcnd, List.map_append, hmean, List.append_assoc]
        refine hgo.append _ fun p hp => ?_
        have := List.mem_map_of_mem (f := (·.1)) hp
        rw [M.runMean_names, List.mem_reverse] at this
        obtain ⟨q, hq, e⟩ := List.mem_map.1 this
        exact e ▸ hgres q hq
    have hb := ih (pre ++ [g]) (M.runStep (fun q : _root_.String × List _root_.String × Expr => [q.1])
      (fun y q => Mentions y q.2.2) (fun _ ρ q => [(true, q.1, M.plainMeaning ρ q.2.1 q.2.2)]) [] ρ out g)
      (by rw [e]; simp) hgn
    rw [List.flatten_cons, List.foldl_cons]
    generalize (rs'.foldl _ _) = fin at hb ⊢
    unfold runStep at hb
    dsimp only at hb
    by_cases hcnd : ∃ u ∈ g, ∃ y ∈ g.flatMap (fun q : _root_.String × List _root_.String × Expr => [q.1]), Mentions y u.2.2
    · rw [ite_pos hcnd, List.map_append, zipWith_snd _ _ (by rw [knot_length, List.length_map]), hk,
        List.append_assoc] at hb
      rcases hr g hg hcnd with hop | ⟨fd, fx⟩
      · exact .run (hne g hg) (fun q hq => ⟨(hop q hq).1, (hop q hq).2, hgres q hq⟩) hc
          (fun b v e => M.knotFn_fixed e) hb
      · obtain ⟨H0, hH0⟩ := fixData_exists h hgo fd
        exact .fix fd fx hc (M.knotFn_isFixed ⟨H0, hH0⟩) hb
    · rw [ite_neg hcnd, List.map_append, hmean, List.append_assoc] at hb
      refine built_flatRun g [] (fun q hq y hy hm => ?_) hgres (by simpa [runMean] using hb)
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hy
        exact hcnd ⟨q, hq, q'.1, List.mem_flatMap.2 ⟨q', hq', List.mem_singleton_self _⟩, hm⟩
      · exact hc q hq y hy hm

omit M in
/-- A module's definitions as ref has them (`mkWorld`, of no model's
values): each closed but for the module's. -/
def defsEnv (defs : List (_root_.String × List _root_.String × Expr)) : Env :=
  defs.map fun (x, ps, e) => (x, if ps.isEmpty then .expr e [] else .op ps e [])

omit M in
omit M in
/-- Its operators, and the definitions `S` names, of set expressions. -/
def opsOf (defs : List (_root_.String × List _root_.String × Expr)) (S : List _root_.String) : List _root_.String :=
  (defs.filter fun q => !q.2.1.isEmpty || S.contains q.1).map (·.1)

omit M in
theorem defsEnv_none {y : _root_.String} : ∀ {defs : List (_root_.String × List _root_.String × Expr)},
    y ∉ defs.map (·.1) → (defsEnv defs).lookup y = none
  | [], _ => rfl
  | (x, ps, d) :: defs, hy => by
    have : (y == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hy (.head _)
    simp only [defsEnv, List.map_cons, List.lookup, this]
    exact defsEnv_none fun h => hy (.tail _ h)

omit M in
theorem defsEnv_some {x : _root_.String} {ps : List _root_.String} {d : Expr} :
    ∀ {defs : List (_root_.String × List _root_.String × Expr)}, (defs.map (·.1)).Nodup → (x, ps, d) ∈ defs →
    (defsEnv defs).lookup x = some (if ps.isEmpty then .expr d [] else .op ps d [])
  | (y, qs, e) :: defs, hn, hq => by
    rcases List.mem_cons.1 hq with he | ht
    · cases he; simp [defsEnv]
    · have hy : (x == y) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        exact (List.nodup_cons.1 hn).1 (e ▸ List.mem_map_of_mem (f := fun q => q.1) ht)
      simp only [defsEnv, List.map_cons, List.lookup, hy]
      exact defsEnv_some (List.nodup_cons.1 hn).2 ht

omit M in
/-- A module's definitions in the order `order` names them. -/
def reorder (defs : List (_root_.String × List _root_.String × Expr)) (order : List _root_.String) :
    List (_root_.String × List _root_.String × Expr) :=
  order.filterMap fun x => defs.find? (·.1 == x)

omit M in
theorem defsEnv_lookup (x : _root_.String) : ∀ defs : List (_root_.String × List _root_.String × Expr),
    (defsEnv defs).lookup x = (defs.find? (·.1 == x)).map fun q => if q.2.1.isEmpty then .expr q.2.2 [] else .op q.2.1 q.2.2 []
  | [] => rfl
  | (y, ps, d) :: defs => by
    simp only [defsEnv, List.map_cons, List.lookup, List.find?_cons]
    by_cases e : x = y
    · subst e; simp
    · have h1 : (x == y) = false := by simpa using e
      have h2 : (y == x) = false := by simpa using Ne.symm e
      simp only [h1, h2]
      exact defsEnv_lookup x defs

omit M in
theorem reorder_find (defs : List (_root_.String × List _root_.String × Expr)) (x : _root_.String) :
    ∀ order : List _root_.String,
    (reorder defs order).find? (·.1 == x) = if x ∈ order then defs.find? (·.1 == x) else none
  | [] => by simp [reorder]
  | y :: order => by
    have ih := reorder_find defs x order
    simp only [reorder, List.filterMap_cons] at ih ⊢
    cases hy : defs.find? (·.1 == y) with
    | none =>
      simp only
      rw [ih]
      by_cases e : x = y
      · subst e; simp [hy]
      · simp [e]
    | some q =>
      have hq : q.1 = y := by simpa using List.find?_some hy
      simp only [List.find?_cons]
      by_cases e : x = y
      · subst e; simp [hq, hy]
      · have : (q.1 == x) = false := by simpa [hq] using Ne.symm e
        simp only [this]
        rw [ih]; simp [e]

omit M in
/-- Of a definition's name the order names, it gives the definition ref looks up. -/
theorem reorder_lookup {defs : List (_root_.String × List _root_.String × Expr)} {order : List _root_.String}
    {x : _root_.String} (h : ∀ q ∈ defs, q.1 = x → x ∈ order) :
    (defsEnv (reorder defs order)).lookup x = (defsEnv defs).lookup x := by
  rw [defsEnv_lookup, defsEnv_lookup, reorder_find]
  split
  · rfl
  · rename_i hx
    cases e : defs.find? (·.1 == x) with
    | none => rfl
    | some q =>
      have := List.find?_some e
      simp only [beq_iff_eq] at this
      exact absurd (h q (List.mem_of_find?_eq_some e) this) hx

omit M in
theorem lookup_map_snd {α β} (g : α → β) (x : _root_.String) : ∀ l : List (_root_.String × α),
    (l.map fun p => (p.1, g p.2)).lookup x = (l.lookup x).map g
  | [] => rfl
  | (y, a) :: l => by
    simp only [List.map_cons, List.lookup]
    split <;> first | rfl | exact lookup_map_snd g x l

omit M in
theorem lookup_of_not_mem {α} {x : _root_.String} : ∀ {l : List (_root_.String × α)}, x ∉ l.map (·.1) → l.lookup x = none
  | [], _ => rfl
  | (y, a) :: l, h => by
    have : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact h (.head _)
    simp only [List.lookup, this]; exact lookup_of_not_mem fun h' => h (.tail _ h')

omit M in
theorem lookup_some_of_mem {α} {x : _root_.String} : ∀ {l : List (_root_.String × α)}, x ∈ l.map (·.1) → ∃ a, l.lookup x = some a
  | (y, a) :: l, h => by
    by_cases e : x = y
    · subst e; exact ⟨a, by simp [List.lookup]⟩
    · have : (x == y) = false := by simp [e]
      simp only [List.lookup, this]
      exact lookup_some_of_mem (by simpa [e] using h)

omit M in
/-- A model's constants' values, as ref has them. -/
def constEnv (Γ : List (_root_.String × Val)) : Env := Γ.map fun p => (p.1, .val p.2)

/-- As `sem`'s scope has them: each its value's element. -/
noncomputable def constScope (M : Model U) (ι : _root_.String → U) (Γ : List (_root_.String × Val)) : Scope U :=
  Γ.map fun p => (p.1, .exp fun _ => M.ofVal ι p.2)

omit M in
theorem map_ok {α β} {f : α → β} {x : Ref.M α} {w : β} (e : f <$> x = .ok w) : ∃ a, x = .ok a ∧ w = f a := by
  rcases x with _ | a
  · cases e
  · cases e; exact ⟨a, rfl, rfl⟩

omit M in
theorem mapM_vals {α} {f : α → Ref.M (_root_.String × Def)} (hf : ∀ a r, f a = .ok r → ∃ v, r.2 = .val v) :
    ∀ {l : List α} {r : Env}, l.mapM f = .ok r → ∃ Γ : List (_root_.String × Val), r = constEnv Γ
  | [], r, e => by cases e; exact ⟨[], rfl⟩
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    obtain ⟨v, hv⟩ := hf a b eb
    obtain ⟨Γ, rfl⟩ := mapM_vals hf er
    obtain ⟨x, d⟩ := b
    cases hv
    exact ⟨(x, v) :: Γ, rfl⟩

omit M in
/-- The definitions `C <- D` gives: `C` defined as `D` is. -/
def substDefs (substs : List (_root_.String × _root_.String)) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × List _root_.String × Expr) :=
  substs.filterMap fun p => (defs.find? (·.1 == p.2)).map fun q => (p.1, q.2)

omit M in
theorem mapM_fst {α β} {f : α × β → Ref.M (α × Def)} (hf : ∀ a r, f a = .ok r → r.1 = a.1) :
    ∀ {l : List (α × β)} {r}, l.mapM f = .ok r → r.map (·.1) = l.map (·.1)
  | [], r, e => by cases e; rfl
  | a :: l, r, e => by
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := bind_ok e
    obtain ⟨r', er, e⟩ := bind_ok e
    cases e
    simp [hf a b eb, mapM_fst hf er]

omit M in
theorem lookup_map_find {α} (F : _root_.String × List _root_.String × Expr → α) (y : _root_.String) :
    ∀ l : List (_root_.String × List _root_.String × Expr), (l.map fun x => (x.1, F x)).lookup y = (l.find? (·.1 == y)).map F
  | [] => rfl
  | (x, q) :: l => by
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases e : y = x
    · subst e; simp
    · have h1 : (y == x) = false := by simpa using e
      have h2 : (x == y) = false := by simpa using Ne.symm e
      simp only [h1, h2]
      exact lookup_map_find F y l

omit M in
theorem mapM_pure {α β} {f : α → Ref.M β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = .ok (g a)) →
    l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (.head _), mapM_pure fun b hb => h b (.tail _ hb)]; rfl

omit M in
/-- Ref's world of a module, of a model that gives constants values and
substitutes for constants or definitions `C <- D` only definitions `D` of
the module: the constants' values, then `C` defined as `D`, then the
module's definitions as `defsEnv` has them, and its variables. -/
theorem mkWorld_substs (m : Module) (cfg : Config)
    (hs : ∀ p ∈ cfg.allSubsts, p.2 ∉ cfg.allConsts.map (·.1) ∧ p.2 ∈ m.defs.map (·.1))
    {w : World} (hw : mkWorld m cfg = .ok w) :
    ∃ Γ : List (_root_.String × Val), Γ.map (·.1) = cfg.allConsts.map (·.1) ∧
      w = { defs := constEnv Γ ++ defsEnv (substDefs cfg.allSubsts m.defs ++ m.defs), vars := m.vars } := by
  have hd : (m.defs.map fun x => (x.1, if x.2.1 = [] then Def.expr x.2.2 [] else Def.op x.2.1 x.2.2 [])) = defsEnv m.defs := by
    simp [defsEnv]
  unfold mkWorld at hw
  simp at hw
  obtain ⟨consts, ec, hw⟩ := bind_ok hw
  obtain ⟨subs, es, rfl⟩ := map_ok hw
  have hn : consts.map (·.1) = cfg.allConsts.map (·.1) := mapM_fst (fun a r e => by
    obtain ⟨v, -, rfl⟩ := map_ok e; rfl) ec
  obtain ⟨Γ, rfl⟩ := mapM_vals (fun a r e => by
    obtain ⟨v, -, rfl⟩ := map_ok e
    exact ⟨v, rfl⟩) ec
  have hn' : (constEnv Γ).map (·.1) = cfg.allConsts.map (·.1) := hn
  refine ⟨Γ, by rw [← hn']; simp [constEnv, Function.comp_def], ?_⟩
  let F : _root_.String × List _root_.String × Expr → Def := fun x => if x.2.1 = [] then Def.expr x.2.2 [] else Def.op x.2.1 x.2.2 []
  let G := fun p : _root_.String × _root_.String => (p.1, ((m.defs.find? (·.1 == p.2)).map F).getD (.val (.bool true)))
  obtain rfl : subs = cfg.allSubsts.map G := by
    rw [mapM_pure (g := G) (fun p hp => ?_)] at es
    · exact (Except.ok.inj es).symm
    have hl : List.lookup p.2 (constEnv Γ ++ List.map (fun x => (x.1, F x)) m.defs) = (m.defs.find? (·.1 == p.2)).map F := by
      rw [List.lookup_append, lookup_of_not_mem (by rw [hn']; exact (hs p hp).1), lookup_map_find]; rfl
    obtain ⟨q, hq, eq⟩ := List.mem_map.1 (hs p hp).2
    have hf : (m.defs.find? (·.1 == p.2)).isSome := List.find?_isSome.2 ⟨q, hq, by simpa using eq⟩
    obtain ⟨q', e'⟩ := Option.isSome_iff_exists.1 hf
    show (match List.lookup p.2 (constEnv Γ ++ List.map (fun x => (x.1, F x)) m.defs) with
      | some d => pure (p.1, d) | none => _) = _
    rw [hl, e']
    simp only [Option.map_some, G, e', Option.getD_some]
    rfl
  have hsub : ∀ l : List (_root_.String × _root_.String), (∀ p ∈ l, p.2 ∈ m.defs.map (·.1)) →
      l.map G = defsEnv (substDefs l m.defs) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih =>
      intro hl
      obtain ⟨q, hq, eq⟩ := List.mem_map.1 (hl p (.head _))
      have hf : (m.defs.find? (fun x => x.1 == p.2)).isSome := List.find?_isSome.2 ⟨q, hq, by simpa using eq⟩
      obtain ⟨q', e'⟩ := Option.isSome_iff_exists.1 hf
      have := ih fun p hp => hl p (.tail _ hp)
      simp only [substDefs, defsEnv] at this ⊢
      have e'' : List.find? (fun x => x.fst == p.snd) m.defs = some q' := e'
      simp only [List.map_cons, List.filterMap_cons, e'', Option.map_some, ← this, G, F, Option.getD_some]
      simp
  rw [hsub _ fun p hp => (hs p hp).2]
  simp [defsEnv, substDefs]

/-- A definition `q` without parameters, of a run `g1 ++ q :: g2` bound to a function `H` that satisfies the run:
the final scope reads its name as `H` at its index, which is `q`'s body's meaning there. -/
theorem fix_member {N R Fx} {ρ : Scope U} {g1 g2 post : List (_root_.String × List _root_.String × Expr)}
    {q : _root_.String × List _root_.String × Expr} {H : _root_.Nat × List (Arg U) × Moment U → U} {Δ' : Scope U}
    (hgn : ((g1 ++ q :: g2).map (·.1)).Nodup) (hq0 : q.2.1 = [])
    (hmrun : ∀ p ∈ g1 ++ q :: g2, ∀ y ∈ post.map (·.1), ¬ Mentions y p.2.2)
    (hfix : ∀ c, H c = M.knotBody (M.runMean ρ (g1 ++ q :: g2)) H c)
    (hrest : Built M N R Fx (M.knotScope ρ (g1 ++ q :: g2) H ++ ρ) post Δ') (hpost : q.1 ∉ post.map (·.1)) :
    Δ'.lookup q.1 = some (.exp fun m => H (g2.length, [], m)) ∧ ∀ m, M.den Δ' q.2.2 m = H (g2.length, [], m) := by
  refine ⟨?_, fun m => ?_⟩
  · rw [hrest.lookup hpost, List.lookup_append, knotScope_lookup_exp M ρ hgn hq0 H]; rfl
  · rw [hfix (g2.length, [], m), knotBody_at_exp M ρ (g1 := g1) (g2 := g2) (q := q) hq0 H ([], m)]
    refine (congrFun (den_agree q.2.2 fun y hy => ?_) m)
    rw [hrest.lookup fun h => hmrun q (by simp) y h hy, lookup_shadow fun z hz => by
      rw [M.knotScope_names, List.mem_reverse]
      rw [M.runMean_names, List.mem_reverse] at hz
      simp only [List.map_append, List.mem_append]; exact .inl hz]

/-- A module's definitions, of distinct names none reserved, each of the
fragment and mentioning no definition made after it nor itself, above a
model's constants of values that stand for their elements, are as
`sem`'s scope gives them, each operator that applies itself to depth
`N` (`Built`). Those `Rs` are recursive functions over `Nat` (`natRec`),
named only where they are applied, and definitions not read. -/
theorem defsRep_built (h : M.Axioms) {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)}
    (hΓ : ∀ p ∈ Γ, p.1 ∉ reserved ∧ p.1 ∉ defs.map (·.1) ∧ Ground p.2 ∧ M.Wf ι p.2)
    (hn : (defs.map (·.1)).Nodup) {S Rs : List _root_.String}
    (hr : ∀ q ∈ defs, q.1 ∉ reserved ∧ ∀ p ∈ q.2.1, p ∉ reserved ∧ p ∉ Rs) (hRs : ∀ x ∈ Rs, x ∈ defs.map (·.1))
    (hc : ∀ q ∈ defs, ((Core θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∨
      q.2.1 ≠ [] ∧ θ.sets q.1 = true ∧ SetE θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∧
        (θ.recs q.1 = true → FinSet θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2)) ∧
      (∀ p ∈ opsIn q.2.1 (θ q.1), ∀ j, kindAt θ p j = false) ∧
      (∀ j p, q.2.1[j]? = some p → setAt θ q.1 j = true → θ.sets p = true ∧ θ.recs p = false) ∧ q.1 ∉ Rs) ∨
      (q.2.1 = [] ∧ q.1 ∈ S ∧ SetE θ (opsOf defs S) Rs q.2.2 ∧ q.1 ∉ Rs) ∨
      (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ ∃ y γ a b, q.2.2 = natRec q.1 y γ a b ∧ NatRecOk θ (opsOf defs S) Rs q.1 y γ a b) ∨
      (q.1 ∈ Rs ∧ (q.2.1 = [] → q.1 ∉ S)) ∨
      (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ θ.fcns q.1 = true ∧
        ∃ y s e, q.2.2 = .bind .fcn y s e ∧ FcnLit θ (opsOf defs S) Rs y s e)) :
    ∀ N {Δ'}, Built M N (fun x => θ.recs x = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) x = true)
      (FixRun θ (opsOf defs S) Rs) (M.constScope ι Γ ++ M.preludeScope) defs Δ' →
      DefsRep M ι θ (constEnv Γ ++ defsEnv defs) N Δ' (opsOf defs S) Rs := by
  intro N
  induction N using _root_.Nat.strongRecOn with | _ N IH =>
  intro Δ' hb
  rw [DefsRep.eq_1]
  have names : ∀ o ∈ reserved, o ∉ defs.map (·.1) := fun o ho h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h; exact (hr q hq).1 ho
  have cnames : ∀ o ∈ reserved, o ∉ Γ.map (·.1) := fun o ho h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact (hΓ p hp).1 ho
  have ops : ∀ x ∈ opsOf defs S, x ∈ defs.map (·.1) := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx; exact List.mem_map_of_mem (List.mem_filter.1 hq).1
  have hΓl : ∀ x, (constEnv Γ).lookup x = (Γ.lookup x).map .val := fun x => lookup_map_snd _ x Γ
  have hκl : ∀ x, (M.constScope ι Γ).lookup x = (Γ.lookup x).map fun v => .exp fun _ => M.ofVal ι v :=
    fun x => lookup_map_snd (fun v => Meaning.exp fun _ => M.ofVal ι v) x Γ
  have hΓn : ∀ x, x ∉ Γ.map (·.1) → Γ.lookup x = none := fun x hx => lookup_of_not_mem hx
  refine ⟨fun o ho => ⟨?_, ?_⟩, fun x hx hxr => names x hxr (ops x hx), fun x hx => ?_⟩
  · rw [List.lookup_append, hΓl, hΓn o (cnames o ho), defsEnv_none (names o ho)]; rfl
  · rw [hb.lookup (names o ho), List.lookup_append, hκl, hΓn o (cnames o ho)]; rfl
  by_cases hg : x ∈ Γ.map (·.1)
  · obtain ⟨v, hv⟩ := lookup_some_of_mem hg
    have hd : x ∉ defs.map (·.1) := by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg; exact (hΓ p hp).2.1
    have hp := hΓ _ (mem_of_lookup hv)
    refine .inr (.inl ⟨v, M.ofVal ι v, ?_, ?_, ⟨hp.2.2.1, hp.2.2.2, rfl⟩, fun h => hd (hRs x h)⟩)
    · rw [List.lookup_append, hΓl, hv]; rfl
    · rw [hb.lookup hd, List.lookup_append, hκl, hv]; rfl
  have base : ∀ y, y ∉ Γ.map (·.1) → (M.constScope ι Γ ++ M.preludeScope).lookup y = M.preludeScope.lookup y :=
    fun y hy => by rw [List.lookup_append, hκl, hΓn y hy]; rfl
  have henv : (constEnv Γ ++ defsEnv defs).lookup x = (defsEnv defs).lookup x := by
    rw [List.lookup_append, hΓl, hΓn x hg]; rfl
  rw [henv]
  rcases (Classical.em (x ∈ defs.map (·.1))).symm with hd | hd
  · have hp : x ∉ prelude.map (·.1) := fun h => hx (by simp [reserved, h])
    exact .inl ⟨defsEnv_none hd, by rw [hb.lookup hd, base x hg, preludeScope_none hp], fun h => hd (ops x h)⟩
  obtain ⟨⟨x', ps, d⟩, hq, rfl⟩ := List.mem_map.1 hd
  -- the clause that does not read `Δ'`: `x'` an unread definition
  by_cases hu : x' ∈ Rs ∧ (ps = [] → x' ∉ S)
  · obtain ⟨hxR, hS⟩ := hu
    have hd' := defsEnv_some hn hq
    have hcase : ((defsEnv defs).lookup x' = some (.expr d []) ∧ ps = []) ∨
        ((defsEnv defs).lookup x' = some (.op ps d []) ∧ ps ≠ []) := by
      cases ps with
      | nil => exact .inl ⟨by simpa using hd', rfl⟩
      | cons => exact .inr ⟨by simpa using hd', nofun⟩
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, hcase.elim (fun h => .inl h.1) fun h => .inr ⟨ps, h.1⟩,
      fun ho => ?_, hxR⟩))))))
    rcases hcase with ⟨h0, rfl⟩ | ⟨h1, hne⟩
    · obtain ⟨⟨x'', ps', d'⟩, hq', e⟩ := List.mem_map.1 ho
      obtain ⟨hq', hf⟩ := List.mem_filter.1 hq'
      simp only at e hf; subst e
      have h2 := defsEnv_some hn hq'
      rw [h0] at h2
      cases ps' with
      | nil => exact absurd (by simpa using hf) (hS rfl)
      | cons => simp at h2
    · exact ⟨ps, hne, h1⟩
  have inOD : ps ≠ [] → x' ∈ opsOf defs S := fun hne =>
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by cases ps; exact absurd rfl hne; rfl⟩, rfl⟩
  have gdBase : GoodScope M (M.constScope ι Γ ++ M.preludeScope) := fun o ho => by
    rw [base o (cnames o ho)]
  rcases hb.find h gdBase hq with ⟨pre, post, ρ, hsplit, hmq, hrest⟩ |
    ⟨pre, g1, g2, post, ρ, H, hsplit, hps, hθ, hmrun, hH, hrest, hstage⟩ |
    ⟨pre, g1, g2, post, ρ, H, hsplit, fd, fx, hmrun, hfix, hrest⟩
  · -- on its own: its plain meaning in the scope beneath it
    have hn' := hsplit ▸ hn
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn'
    have hpost : x' ∉ post.map (·.1) := hn'.2.1.1
    have hl : Δ'.lookup x' = some (M.plainMeaning ρ ps d) := by rw [hrest.lookup hpost]; simp [List.lookup]
    have agree : Agree ρ Δ' d := fun y hy => by
      rw [hrest.lookup fun h => hmq y (.tail _ h) hy]
      have : (y == x') = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hmq _ (.head _) hy
      simp only [List.lookup, this]
    rcases hc _ hq with ⟨cd, hfo, hsl, hxR⟩ | ⟨hps, hS, cd, hxR⟩ | ⟨hps, hS, hxR, y, γ, a, b, hdq, hnr⟩ | ⟨hxR, hS⟩ |
        ⟨hps, hS, hxR, hfc, y, s, e, hdq, hl'⟩
    · by_cases hps : ps = []
      · subst hps
        replace cd : Core θ (opsOf defs S) Rs d := cd.resolve_right fun h => h.1 rfl
        refine .inr (.inr (.inl ⟨d, by rw [defsEnv_some hn hq]; rfl, ?_, cd, hxR⟩))
        rw [hl]; simp only [plainMeaning, List.isEmpty_nil, ↓reduceIte, den_agree _ agree]
      · have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
        replace cd : OpBody θ x' (opsIn ps (θ x') ++ opsOf defs S) Rs d :=
          cd.elim .of_core fun ⟨_, hs, c, cf⟩ => by unfold OpBody; simp only [hs, ↓reduceIte]; exact ⟨c, cf⟩
        refine .inr (.inr (.inr (.inl ⟨ps, d, fun as => M.den (M.bindParams ps as ++ ρ) d,
          by rw [defsEnv_some hn hq, hne]; rfl, by rw [hl, plainMeaning, hne]; rfl,
          .inl fun as => den_agree _ (agree.append _), hps, fun p hp => ((hr _ hq).2 p hp).1,
          fun p hp => ((hr _ hq).2 p hp).2, hfo, hsl, cd, inOD hps⟩)))
    · simp only at hps hS cd hxR; subst hps
      refine .inr (.inr (.inr (.inr (.inl ⟨d, by rw [defsEnv_some hn hq]; rfl, ?_, cd, ?_, hxR⟩))))
      · rw [hl]; simp only [plainMeaning, List.isEmpty_nil, ↓reduceIte, den_agree _ agree]
      · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩
    · simp only at hps hS hxR hdq hnr; subst hps hdq
      refine .inr (.inr (.inr (.inr (.inr (.inl ⟨y, γ, a, b, by rw [defsEnv_some hn hq]; rfl, ?_, hnr, ?_, hxR⟩)))))
      · rw [hl]; simp only [plainMeaning, List.isEmpty_nil, ↓reduceIte, den_agree _ agree]
      · exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩
    · exact absurd ⟨hxR, hS⟩ hu
    · simp only at hps hS hxR hdq; subst hps hdq
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨y, s, e, by rw [defsEnv_some hn hq]; rfl, ?_, hl', hfc,
        List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hq, by simp [hS]⟩, rfl⟩, hxR⟩))))))
      rw [hl]; simp only [plainMeaning, List.isEmpty_nil, ↓reduceIte, den_agree _ agree]
  · -- in a run: `H` at its index, the body `knotBody` there
    simp only at hps hθ
    have hn' := hsplit ▸ hn
    simp only [List.map_append, List.map_cons, List.nodup_append] at hn'
    have hgn : ((g1 ++ (x', ps, d) :: g2).map (·.1)).Nodup := by
      simpa only [List.map_append, List.map_cons, List.nodup_append] using hn'.1.2.1
    have hpost : x' ∉ post.map (·.1) := fun h => hn'.2.2 x' (by simp) x' h rfl
    have hl : Δ'.lookup x' = some (.op fun as m => H (g2.length, as, m)) := by
      rw [hrest.lookup hpost, List.lookup_append, M.knotScope_lookup _ hgn hps]; rfl
    -- the body, in a scope the run bound to `H'` builds, is `knotBody` at the index
    have body : ∀ {j Δ''} (H' : _root_.Nat × List (Arg U) × Moment U → U),
        Built M j (fun x => θ.recs x = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) x = true) (FixRun θ (opsOf defs S) Rs) (M.knotScope ρ (g1 ++ (x', ps, d) :: g2) H' ++ ρ) post Δ'' →
        ∀ a, M.den (M.bindParams ps a.1 ++ Δ'') d a.2 =
          M.knotBody (M.runMean ρ (g1 ++ (x', ps, d) :: g2)) H' (g2.length, a) := fun H' hb' a => by
      rw [M.knotBody_at ρ hps H' a]
      refine congrFun (den_agree d (Agree.append (fun y hy => ?_) _)) a.2
      rw [hb'.lookup fun h => hmrun (x', ps, d) (by simp) y h hy, lookup_shadow (fun z hz => by
        rw [M.knotScope_names, List.mem_reverse]
        rw [M.runMean_names, List.mem_reverse] at hz
        simp only [List.map_append, List.mem_append]; exact .inl hz)]
    rcases hc _ hq with ⟨cd, hfo, hsl, hxR⟩ | ⟨hps', -, -, -⟩ | ⟨hps', -⟩ | ⟨hxR, hS⟩ | ⟨hps', -⟩
    · have hne : ps.isEmpty = false := by cases ps; exact absurd rfl hps; rfl
      replace cd : OpBody θ x' (opsIn ps (θ x') ++ opsOf defs S) Rs d :=
        cd.elim .of_core fun ⟨_, hs, c, cf⟩ => by unfold OpBody; simp only [hs, ↓reduceIte]; exact ⟨c, cf⟩
      refine .inr (.inr (.inr (.inl ⟨ps, d, fun as m => H (g2.length, as, m),
        by rw [defsEnv_some hn hq, hne]; rfl, hl,
        .inr ⟨hθ, g2.length, M.knotBody (M.runMean ρ (g1 ++ (x', ps, d) :: g2)), H, fun _ => rfl,
          body H hrest, hH, fun j hj H' hH' => ?_⟩, hps, fun p hp => ((hr _ hq).2 p hp).1,
        fun p hp => ((hr _ hq).2 p hp).2, hfo, hsl, cd, inOD hps⟩)))
      obtain ⟨Δ'', b1, b2⟩ := hstage j (Nat.le_of_lt hj) H' hH'
      exact ⟨Δ'', IH j hj b1, body H' b2⟩
    · exact absurd hps' hps
    · exact absurd hps' hps
    · exact absurd ⟨hxR, hS⟩ hu
    · exact absurd hps' hps
  · -- in a run of two functions that apply each other: `H` at its index
    have hn' := hsplit ▸ hn
    simp only [List.map_append, List.map_cons, List.nodup_append] at hn'
    have hgn : ((g1 ++ (x', ps, d) :: g2).map (·.1)).Nodup := by
      simpa only [List.map_append, List.map_cons, List.nodup_append] using hn'.1.2.1
    have hpost : x' ∉ post.map (·.1) := fun h => hn'.2.2 x' (by simp) x' h rfl
    obtain ⟨f1, f2, n', y', γ, a, b, hg, hf1, hf2, hn1, hy1, h12, hnf, hyf1, fa, fb, fcb, fcl, hfc1, hfc2, hf1O, hf1R, hf2O, hf2R⟩ := fx
    -- which of the two it is
    have hwhich : ((x', ps, d) = (f1, [], fixFcn f2 n') ∧ g1 = [] ∧ g2 = [(f2, [], fixLit y' γ a b)]) ∨
        ((x', ps, d) = (f2, [], fixLit y' γ a b) ∧ g1 = [(f1, [], fixFcn f2 n')] ∧ g2 = []) := by
      simp only [fixRunDefs] at hg
      rcases g1 with _ | ⟨u, g1⟩
      · simp only [List.nil_append, List.cons.injEq] at hg
        exact .inl ⟨hg.1, rfl, hg.2⟩
      · simp only [List.cons_append, List.cons.injEq] at hg
        rcases g1 with _ | ⟨v, g1⟩
        · simp only [List.nil_append, List.cons.injEq] at hg
          exact .inr ⟨hg.2.1, by rw [hg.1], hg.2.2⟩
        · have := congrArg List.length hg.2
          simp at this
    have hfm : ∀ (hq0 : ps = []), Δ'.lookup x' = some (.exp fun m => H (g2.length, [], m)) ∧
        ∀ m, M.den Δ' d m = H (g2.length, [], m) := fun hq0 =>
      fix_member (q := (x', ps, d)) hgn hq0 hmrun hfix hrest hpost
    rcases hwhich with ⟨hqq, -, -⟩ | ⟨hqq, -, -⟩
    · simp only [Prod.mk.injEq] at hqq; obtain ⟨rfl, rfl, rfl⟩ := hqq
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨n', .name "Nat", .op "app" [.name f2, .name n'],
        by rw [defsEnv_some hn hq]; rfl, ?_, fcl, hfc1, hf1O, hf1R⟩))))))
      rw [(hfm rfl).1]
      exact congrArg some (congrArg Meaning.exp (funext fun m => ((hfm rfl).2 m).symm))
    · simp only [Prod.mk.injEq] at hqq; obtain ⟨rfl, rfl, rfl⟩ := hqq
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨y', .name "Nat", natIf y' γ a b,
        by rw [defsEnv_some hn hq]; rfl, ?_, fcb, hfc2, hf2O, hf2R⟩))))))
      rw [(hfm rfl).1]
      exact congrArg some (congrArg Meaning.exp (funext fun m => ((hfm rfl).2 m).symm))

/-- A module of the fragment: its definitions have distinct names none
reserved, are of the fragment (those `S` names, without parameters, may
be set expressions), and mention a definition after them, or themselves,
only as operators that apply each other (those `Rs`, recursive functions over `Nat`, are named only
where applied; the rest of `Rs`, as a temporal formula or an operator
none applies, are not read); its constants, of values with nothing kept unevaluated,
are named apart from them. -/
structure ModOk (θ : Kinds) (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars S Rs : List _root_.String) : Prop where
  /-- The depth `ENABLED` is searched at is within that of the environments (`Kinds.depth`). -/
  depth : fuel + 1000 ≤ θ.depth
  hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING", "$any"], x ∉ vars
  hΓ : ∀ p ∈ Γ, p.1 ∉ reserved ∧ p.1 ∉ defs.map (·.1) ∧ Ground p.2
  /-- Each constant's functions have arguments `=` finds apart: every model has it (`ModOk.wf`). -/
  hΓa : ∀ p ∈ Γ, p.2.apart = true
  hn : (defs.map (·.1)).Nodup
  hr : ∀ q ∈ defs, q.1 ∉ reserved ∧ ∀ p ∈ q.2.1, p ∉ reserved ∧ p ∉ Rs
  /-- No parameter is named as a definition (`Module.paramsApart`). -/
  hpa : ∀ q ∈ defs, ∀ p ∈ q.2.1, p ∉ defs.map (·.1)
  hRs : ∀ x ∈ Rs, x ∈ defs.map (·.1)
  hc : ∀ q ∈ defs, ((Core θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∨
      q.2.1 ≠ [] ∧ θ.sets q.1 = true ∧ SetE θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2 ∧
        (θ.recs q.1 = true → FinSet θ (opsIn q.2.1 (θ q.1) ++ opsOf defs S) Rs q.2.2)) ∧
      (∀ p ∈ opsIn q.2.1 (θ q.1), ∀ j, kindAt θ p j = false) ∧
      (∀ j p, q.2.1[j]? = some p → setAt θ q.1 j = true → θ.sets p = true ∧ θ.recs p = false) ∧ q.1 ∉ Rs) ∨
    (q.2.1 = [] ∧ q.1 ∈ S ∧ SetE θ (opsOf defs S) Rs q.2.2 ∧ q.1 ∉ Rs) ∨
    (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ ∃ y γ a b, q.2.2 = natRec q.1 y γ a b ∧ NatRecOk θ (opsOf defs S) Rs q.1 y γ a b) ∨
    (q.1 ∈ Rs ∧ (q.2.1 = [] → q.1 ∉ S)) ∨
    (q.2.1 = [] ∧ q.1 ∈ S ∧ q.1 ∈ Rs ∧ θ.fcns q.1 = true ∧
      ∃ y s e, q.2.2 = .bind .fcn y s e ∧ FcnLit θ (opsOf defs S) Rs y s e)
  /-- Each run of definitions that apply each other (`runsBy`), as
  `RECURSIVE` lets them, is of operators of `θ.recs`, each applying
itself through the others (`cyclic?`, which ref reads), or of two functions
that apply each other (`FixRun`). -/
  hm : ∀ g ∈ runsBy (fun q : _root_.String × List _root_.String × Expr => [q.1]) (fun y q => Mentions y q.2.2) defs,
    (∃ q ∈ g, ∃ y ∈ g.flatMap (fun q : _root_.String × List _root_.String × Expr => [q.1]), Mentions y q.2.2) →
      (∀ q ∈ g, q.2.1 ≠ [] ∧ θ.recs q.1 = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) q.1 = true) ∨
        FixRun θ (opsOf defs S) Rs g
  /-- Where `\cdot` is read beside a recursive operator (`Kinds.cdotU`): each definition is a bound name (`Kinds.bound`) and
  no parameter of one is a clean name, and each clean name is a definition that is not hidden nor recursive and
  mentions only reserved names, names the module does not define, and its own parameters (`ModOk.modClean`). -/
  hcl : θ.cdotU = true → (∀ q ∈ defs, q.1 ∈ θ.bound ∧ ∀ p ∈ q.2.1, p ∈ θ.bound ∧ p ∉ θ.clean) ∧
    ∀ q ∈ defs, q.1 ∈ θ.clean → q.1 ∉ reserved ∧ q.1 ∉ Rs ∧ θ.recs q.1 = false ∧
      ∀ y, Mentions y q.2.2 → y ∈ reserved ∨ y ∉ defs.map (·.1) ∨ y ∈ q.2.1

/-- The world ref makes of a module (`mkWorld_substs`). -/
def modWorld (Γ : List (_root_.String × Val)) (defs : List (_root_.String × List _root_.String × Expr))
    (vars : List _root_.String) : World :=
  { defs := constEnv Γ ++ defsEnv defs, vars }

theorem ModOk.good {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (ι : _root_.String → U) :
    GoodScope M (M.constScope ι Γ ++ M.preludeScope) := fun o ho => by
  have hg : Γ.lookup o = none := lookup_of_not_mem fun h => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).1 ho
  rw [List.lookup_append, show (M.constScope ι Γ).lookup o = (Γ.lookup o).map fun v => Meaning.exp fun _ => M.ofVal ι v from
    lookup_map_snd (fun v => Meaning.exp fun _ => M.ofVal ι v) o Γ, hg]
  rfl

theorem ModOk.defsRep {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) {N : _root_.Nat} (h : M.Axioms := by assumption) :
    DefsRep M ι θ (modWorld Γ defs vars).defs N (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) (opsOf defs S) Rs :=
  defsRep_built h (fun p hp => ⟨(mo.hΓ p hp).1, (mo.hΓ p hp).2.1, (mo.hΓ p hp).2.2, hw p hp⟩) mo.hn mo.hr mo.hRs mo.hc
    N (built_scopeRec h _ (mo.good ι) defs (fun g hg hi => (mo.hm g hg hi).elim (fun h => .inl fun q hq => ⟨(h q hq).1, (h q hq).2⟩) (fun fr => .inr ⟨fr.data, fr⟩))
      mo.hpa fun q hq => (mo.hr q hq).1)

omit M in
theorem defs_unique {defs : List (_root_.String × List _root_.String × Expr)} (hn : (defs.map (·.1)).Nodup)
    {q q' : _root_.String × List _root_.String × Expr} (hq : q ∈ defs) (hq' : q' ∈ defs) (h : q.1 = q'.1) : q = q' := by
  induction defs with
  | nil => cases hq
  | cons r defs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : q = r
    · by_cases e' : q' = r
      · rw [e, e']
      · have hd : q' ∈ defs := (List.mem_cons.1 hq').resolve_left e'
        have := List.mem_map_of_mem (f := (·.1)) hd
        rw [← h, e] at this
        exact absurd this hn.1
    · have hd : q ∈ defs := (List.mem_cons.1 hq).resolve_left e
      by_cases e' : q' = r
      · have := List.mem_map_of_mem (f := (·.1)) hd
        rw [h, e'] at this
        exact absurd this hn.1
      · exact ih hn.2 hd ((List.mem_cons.1 hq').resolve_left e')

omit M in
/-- A name the module does not define is a constant's or none. -/
theorem ModOk.lookup_undefined {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} (hy : y ∉ defs.map (·.1)) :
    (modWorld Γ defs vars).defs.lookup y = none ∨ ∃ v, (modWorld Γ defs vars).defs.lookup y = some (.val v) := by
  have h2 : (defsEnv defs).lookup y = none := lookup_of_not_mem fun h => hy (by simpa [defsEnv] using h)
  rw [modWorld, List.lookup_append, h2, constEnv, lookup_map_snd]
  cases Γ.lookup y with
  | none => exact .inl rfl
  | some v => exact .inr ⟨v, rfl⟩

/-- What `\cdot` beside a recursive operator asks of the module, as `EnvRep.nil` keeps it: the module's definitions at
each depth, the names its operands may mention (`Kinds.ag`) agree across depths, and a clean definition is read only through
names that do. -/
theorem ModOk.modClean {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2) (h : M.Axioms := by assumption) :
    θ.cdotU = true → ModClean M ι θ (modWorld Γ defs vars).defs (opsOf defs S) Rs := by
  intro hcu
  obtain ⟨hb, hcl⟩ := mo.hcl hcu
  have hnd : ∀ y, y ∉ θ.bound → y ∉ defs.map (·.1) := fun y hy hm => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm; exact hy (hb q hq).1
  have hg : ∀ x, x ∈ defs.map (·.1) → Γ.lookup x = none := fun x hx => lookup_of_not_mem fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).2.1 (e ▸ hx)
  have tame : ∀ y, y ∈ reserved ∨ y ∉ defs.map (·.1) → Tame (modWorld Γ defs vars).defs (fun z => z ∈ θ.clean ∧ IsDef (modWorld Γ defs vars).defs z) y :=
    fun y hy => hy.elim .inl fun hy => (mo.lookup_undefined hy).elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inl e))
  have hent : ∀ {x : _root_.String} {ps : List _root_.String} {d : Expr} {m : Def},
      (modWorld Γ defs vars).defs.lookup x = some m → (m = .expr d [] ∨ m = .op ps d []) →
      ∃ q ∈ defs, q.1 = x ∧ (m = .expr d [] → q.2.1 = [] ∧ q.2.2 = d) ∧ (m = .op ps d [] → q.2.1 = ps ∧ q.2.2 = d) := by
    intro x ps d m hl hm
    have hx : x ∈ defs.map (·.1) := by
      refine Classical.byContradiction fun hn => ?_
      rw [modWorld, List.lookup_append, lookup_of_not_mem (l := defsEnv defs) (fun h => hn (by simpa [defsEnv] using h)),
        constEnv, lookup_map_snd] at hl
      cases hlg : Γ.lookup x <;> simp [hlg] at hl
      subst hl; rcases hm with hm | hm <;> cases hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨x, qs, e⟩ := q
    have := defsEnv_some (x := x) mo.hn hq
    rw [modWorld, List.lookup_append, constEnv, lookup_map_snd, hg x hx] at hl
    simp only [Option.map_none, Option.none_or, this] at hl
    refine ⟨(x, qs, e), hq, rfl, fun h1 => ?_, fun h1 => ?_⟩
    · subst h1
      by_cases he : qs.isEmpty <;> simp [he] at hl
      · exact ⟨List.isEmpty_iff.1 he, hl⟩
    · subst h1
      by_cases he : qs.isEmpty <;> simp [he] at hl
      · exact ⟨hl.1, hl.2⟩
  have hdefn : ∀ y, IsDef (modWorld Γ defs vars).defs y → ∃ q ∈ defs, q.1 = y := by
    intro y ⟨d, hy⟩
    rcases hy with hy | ⟨ps, hy⟩
    · obtain ⟨q, hq, h1, -⟩ := hent (ps := []) hy (.inl rfl); exact ⟨q, hq, h1⟩
    · obtain ⟨q, hq, h1, -⟩ := hent hy (.inr rfl); exact ⟨q, hq, h1⟩
  have hlk : ∀ y, (modWorld Γ defs vars).defs.lookup y = none ∨ (∃ v, (modWorld Γ defs vars).defs.lookup y = some (.val v)) ∨
      IsDef (modWorld Γ defs vars).defs y := by
    intro y
    by_cases hy : y ∈ defs.map (·.1)
    · obtain ⟨⟨x, qs, e⟩, hq, rfl⟩ := List.mem_map.1 hy
      have := defsEnv_some (x := x) mo.hn hq
      have hl : (modWorld Γ defs vars).defs.lookup x = some (if qs.isEmpty then .expr e [] else .op qs e []) := by
        rw [modWorld, List.lookup_append, constEnv, lookup_map_snd, hg x hy, Option.map_none, Option.none_or, this]
      right; right
      by_cases he : qs.isEmpty
      · exact ⟨e, .inl (by simp [he] at hl; exact hl)⟩
      · exact ⟨e, .inr ⟨qs, by simp [he] at hl; exact hl⟩⟩
    · rcases mo.lookup_undefined hy with h | h
      · exact .inl h
      · exact .inr (.inl h)
  refine ⟨fun N' => ⟨_, mo.defsRep hw⟩, fun y hy => ?_, fun x ps d hl p hp hcu' => ?_, fun _ => 0, fun x hx hxd => ?_⟩
  · rcases Kinds.ag_iff.1 hy with hy | hy | hy
    · exact tame y (.inl hy)
    · rcases hlk y with h | ⟨v, h⟩ | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl ⟨v, h⟩))
      · exact .inr (.inr (.inr ⟨hy, h⟩))
    · exact tame y (.inr (hnd y hy))
  · obtain ⟨q, hq, rfl, -, h2⟩ := hent hl (.inr rfl)
    obtain ⟨hpb, hpc⟩ := (hb q hq).2 p (by rw [(h2 rfl).1]; exact hp)
    exact Kinds.ag_false.2 ⟨((mo.hr q hq).2 p (by rw [(h2 rfl).1]; exact hp)).1, hpc, hpb⟩
  · obtain ⟨q, hq, rfl⟩ := hdefn x hxd
    obtain ⟨hxr, hxR, hxrec, hq2⟩ := hcl q hq hx
    refine ⟨hxr, hxR, hxrec, fun y hs => ?_⟩
    have hyM : Mentions y q.2.2 ∧ (y ∈ reserved ∨ y ∉ defs.map (·.1) ∨ y ∈ q.2.1) := by
      rcases hs with ⟨d, hl, hm⟩ | ⟨ps, d, hl, hm⟩
      · obtain ⟨q', hq', hq'1, h1, -⟩ := hent (ps := []) hl (.inl rfl)
        have : q' = q := defs_unique mo.hn hq' hq hq'1
        subst this
        obtain ⟨-, rfl⟩ := h1 rfl
        exact ⟨hm, hq2 y hm⟩
      · obtain ⟨q', hq', hq'1, -, h1⟩ := hent hl (.inr rfl)
        have : q' = q := defs_unique mo.hn hq' hq hq'1
        subst this
        obtain ⟨-, rfl⟩ := h1 rfl
        exact ⟨hm, hq2 y hm⟩
    have hyN : ¬ (y ∈ θ.clean ∧ IsDef (modWorld Γ defs vars).defs y) := by
      rintro ⟨hyc, hyd⟩
      obtain ⟨q', hq', rfl⟩ := hdefn y hyd
      rcases hyM.2 with h1 | h1 | h1
      · exact (hcl q' hq' hyc).1 h1
      · exact h1 (List.mem_map_of_mem hq')
      · exact mo.hpa q hq q'.1 h1 (List.mem_map_of_mem hq')
    refine ⟨tame y ?_, fun hyc => absurd hyc hyN⟩
    rcases hyM.2 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact .inr (mo.hpa q hq y h1)

/-- The parameters of a definition are no names `\cdot`'s operands may mention (`ModOk.hcl`). -/
theorem ModOk.param_free {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {q : _root_.String × List _root_.String × Expr}
    (hq : q ∈ defs) : ∀ p ∈ q.2.1, θ.Free p := fun p hp hcu =>
  Kinds.ag_false.2 ⟨((mo.hr q hq).2 p hp).1, (((mo.hcl hcu).1 q hq).2 p hp).2, (((mo.hcl hcu).1 q hq).2 p hp).1⟩

/-- The environment with nothing bound: the module's definitions, in a world whose definitions look up as the module's. -/
theorem ModOk.envNil {ι : _root_.String → U} {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String} {Δ : Env} {w : World} {N : _root_.Nat}
    (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, Δ.lookup x = (modWorld Γ defs vars).defs.lookup x) (h : M.Axioms := by assumption) :
    EnvRep M ι θ Δ w N (opsOf defs S) Rs [] (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) :=
  .nil ((mo.defsRep hw).congr fun x => (hwd x).symm) fun hc => (mo.modClean hw h hc).congr fun x => (hwd x).symm

/-- A definition without parameters: ref reads its name as its body, and
the module's scope gives the name the body's meaning in a scope that
agrees with it on what the body mentions. -/
theorem ModOk.lookup_def {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} {d : Expr}
    (hq : (y, [], d) ∈ defs) (κ : Scope U) (h : M.Axioms := by assumption) (gκ : GoodScope M κ := by exact mo.good _) :
    (modWorld Γ defs vars).defs.lookup y = some (.expr d []) ∧
      ∃ Δ₀, (M.scopeRec κ defs).lookup y = some (.exp (M.den Δ₀ d)) ∧ Agree Δ₀ (M.scopeRec κ defs) d := by
  have hg : Γ.lookup y = none := lookup_of_not_mem fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).2.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hq)
  refine ⟨?_, ?_⟩
  · rw [modWorld, List.lookup_append, constEnv, lookup_map_snd _ y Γ, hg, defsEnv_some mo.hn hq]; rfl
  rcases (M.built_scopeRec h (N := 0) (R := fun x => θ.recs x = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) x = true)
      (Fx := FixRun θ (opsOf defs S) Rs) κ gκ defs (fun g hg hi => (mo.hm g hg hi).elim
        (fun h' => .inl fun q hq => ⟨(h' q hq).1, (h' q hq).2⟩) (fun fr => .inr ⟨fr.data, fr⟩))
      mo.hpa fun q hq => (mo.hr q hq).1).find h gκ hq with ⟨pre, post, ρ, hsplit, hmq, hrest⟩ |
    ⟨-, -, -, -, -, -, -, hps, -⟩ | ⟨pre, g1, g2, post, ρ, H, hsplit, fd, fx, hmrun, hfix, hrest⟩
  · have hn' := hsplit ▸ mo.hn
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn'
    refine ⟨ρ, by rw [hrest.lookup hn'.2.1.1]; simp [List.lookup, plainMeaning], fun x hx => ?_⟩
    rw [hrest.lookup fun h => hmq x (.tail _ h) hx]
    have : (x == y) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact hmq _ (.head _) hx
    simp only [List.lookup, this]
  · exact absurd rfl hps
  · have hn' := hsplit ▸ mo.hn
    simp only [List.map_append, List.map_cons, List.nodup_append] at hn'
    have hgn : ((g1 ++ (y, [], d) :: g2).map (·.1)).Nodup := by
      simpa only [List.map_append, List.map_cons, List.nodup_append] using hn'.1.2.1
    have hpost : y ∉ post.map (·.1) := fun h => hn'.2.2 y (by simp) y h rfl
    have hfm := fix_member (q := (y, [], d)) hgn rfl hmrun hfix hrest hpost
    exact ⟨_, by rw [hfm.1]; exact congrArg some (congrArg Meaning.exp (funext fun m => (hfm.2 m).symm)), fun x _ => rfl⟩

/-- An operator that is not recursive: ref reads its name as the operator, and the module's scope gives it its body's
meaning of its arguments, in a scope that agrees with the module's on what the body mentions. -/
theorem ModOk.lookup_op {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {y : _root_.String} {ps : List _root_.String} {d : Expr}
    (hq : (y, ps, d) ∈ defs) (hps : ps ≠ []) (hrec : θ.recs y = false) (κ : Scope U) (h : M.Axioms := by assumption)
    (gκ : GoodScope M κ := by exact mo.good _) :
    (modWorld Γ defs vars).defs.lookup y = some (.op ps d []) ∧
      ∃ G, (M.scopeRec κ defs).lookup y = some (.op G) ∧ ∀ as, G as = M.den (M.bindParams ps as ++ M.scopeRec κ defs) d := by
  have hg : Γ.lookup y = none := lookup_of_not_mem fun h => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 h
    exact (mo.hΓ p hp).2.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hq)
  refine ⟨?_, ?_⟩
  · rw [modWorld, List.lookup_append, constEnv, lookup_map_snd _ y Γ, hg, defsEnv_some mo.hn hq]
    cases ps with
    | nil => exact absurd rfl hps
    | cons => rfl
  rcases (M.built_scopeRec h (N := 0) (R := fun x => θ.recs x = true ∧ cyclic? (constEnv Γ ++ defsEnv defs) x = true)
      (Fx := FixRun θ (opsOf defs S) Rs) κ gκ defs (fun g hg hi => (mo.hm g hg hi).elim
        (fun h' => .inl fun q hq => ⟨(h' q hq).1, (h' q hq).2⟩) (fun fr => .inr ⟨fr.data, fr⟩))
      mo.hpa fun q hq => (mo.hr q hq).1).find h gκ hq with ⟨pre, post, ρ, hsplit, hmq, hrest⟩ |
    ⟨-, -, -, -, -, -, -, -, hθ, -⟩ | ⟨pre, g1, g2, post, ρ, H, hsplit, fd, fx, hmrun, hfix, hrest⟩
  · have hn' := hsplit ▸ mo.hn
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons] at hn'
    have ha : Agree ρ (M.scopeRec κ defs) d := fun x hx => by
      rw [hrest.lookup fun h => hmq x (.tail _ h) hx]
      have : (x == y) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hmq _ (.head _) hx
      simp only [List.lookup, this]
    refine ⟨fun as => M.den (M.bindParams ps as ++ ρ) d, ?_, fun as => den_agree d (ha.append _)⟩
    rw [hrest.lookup hn'.2.1.1]
    cases ps with
    | nil => exact absurd rfl hps
    | cons => simp [List.lookup, plainMeaning]
  · exact absurd hθ.1 (by simp [hrec])
  · exact absurd (fd.nil (y, ps, d) (by simp)) hps

/-- Where ref gives a value of an expression of the fragment at a step
from `s` to `t`, or in `s` alone, in a module of definitions `defs` and variables `vars`,
its constants of values `Γ`, every model of TLAPS's axioms gives the
expression, as `sem` means it in the module, that value at the step: an
action ref finds TRUE holds in every model, one it finds FALSE in none.
The module is of the fragment (`ModOk`), its constants' values standing
for their elements. -/
theorem module_sound (h : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι)
    {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    {s : State} {t : Option State} (hs : ∀ p ∈ s, p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    (ht : ∀ t' ∈ t, ∀ p ∈ t', p.1 ∈ vars ∧ Ground p.2 ∧ M.Wf ι p.2)
    {e : Expr} (ce : Core θ (opsOf defs S) Rs e) {n : _root_.Nat} {v : Val}
    (ev : Ref.sem Oracle.exec (modWorld Γ defs vars) n (.mk s t false) [] e = .ok v) :
    Rep M ι v (M.sem (M.constScope ι Γ) defs e (M.moment ι s (t.getD s))) :=
  sem_sound h hι (w := modWorld Γ defs vars) mo.hv (enabledOk_blind rfl rfl ⟨rfl, rfl⟩) (mo.defsRep hw) (mo.modClean hw) hs ht ce ev

end Manyanlib.Ref.Spec.Model
