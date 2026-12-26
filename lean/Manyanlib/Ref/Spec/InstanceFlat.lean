import Manyanlib.Ref.Spec.Flatten
import Manyanlib.Ref.Spec.Order

/-!
# Flattening an instance

What `ref`'s flattening makes of `I == INSTANCE N WITH c <- e` or
`INSTANCE N WITH c <- e` (no parameters, no `ENABLED` in `N`): a
definition `I!$c == e` (`N$c == e`; `instSub`, of parameters for an
operator constant) for each
constant and variable `c` of `N`, but one an unnamed instance leaves as
it is (`c <- c`), then each definition `D` of `N` as `I!D` (`D`), `N`'s
names in it renamed so (`instanceDefs_simple`). Each `I!D` means, in
the scope where the instance is, what `D` means in `N` where each `c`
means what `e` does there and the prelude's operators their own
(`instance_step`, `inst_base`): the meaning `Manyanlib/Ref/Spec/Instance.lean`
gives `I!D`. So flattening keeps a module's meaning
(`flatten_instances`, `Manyanlib/Ref/Spec/Instances.lean`).
-/

namespace Manyanlib.Ref

/-- What instance `i` puts before each name of its module: `I!`, or
nothing where it has no name. -/
def instPre (i : Instance) : String := if i.name.isEmpty then "" else i.name ++ "!"

/-- What instance `i` substitutes for `v`: by default, `v`. -/
def instEs (i : Instance) (v : String) : Expr := (i.substs.lookup v).getD (.name v)

/-- The parameters and body of the definition instance `i` (without
parameters) of `n` makes for its constant or variable `v`: an operator
constant's takes values (`Manyanlib/Ref/Spec/OpConst.lean`). -/
def instSub (i : Instance) (n : Module) (v : String) : List String × Expr :=
  substDef (instEs i v) ((n.arities.lookup v).getD 0)

/-- A constant or variable `v` an instance without a name gives `v`:
the instance leaves it as it is. -/
def instKept (i : Instance) (v : String) : Bool :=
  (instPre i).isEmpty && match instEs i v with | .name y => y == v | _ => false

/-- The name instance `i` of `n` gives `x`: `I!x` (`x`, unnamed), or a
name no module can write, `I!$x` (`N$x`), for a constant or variable
`x` it substitutes. -/
def instInner (i : Instance) (n : Module) (x : String) : String :=
  if !(n.vars ++ n.consts).contains x || instKept i x then instPre i ++ x
  else (if (instPre i).isEmpty then i.module else instPre i) ++ "$" ++ x

/-- The renaming instance `i` of `n`, without parameters, makes. -/
def instR (i : Instance) (n : Module) (x : String) : Option String :=
  if (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x then some (instInner i n x) else none

theorem instEnabled_nil (of_ : String) (ds : List (String × List String × Expr)) (e : Expr) :
    e.instEnabled of_ [] ds = e := by
  unfold Expr.instEnabled; simp

theorem filterMap_eq_map_of {α β} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, h x (.head _), List.map_cons, filterMap_eq_map_of fun y hy => h y (.tail _ hy)]

theorem filterMap_ite {α β} {c : α → Bool} {h g : α → β} :
    ∀ {l : List α}, (∀ v ∈ l, c v = false → h v = g v) →
      l.filterMap (fun v => if c v = true then none else some (h v)) = (l.filter (!c ·)).map g
  | [], _ => rfl
  | v :: l, hv => by
    rw [List.filterMap_cons, List.filter_cons]
    cases hc : c v
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.map_cons,
        hv v (.head _) hc, filterMap_ite fun w hw => hv w (.tail _ hw)]
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, filterMap_ite fun w hw => hv w (.tail _ hw)]

theorem isEmpty_bang (s : String) : (s ++ "!").isEmpty = false := by
  cases h : (s ++ "!").isEmpty
  · rfl
  · have := congrArg String.length (String.isEmpty_iff.1 h); simp at this

theorem instanceDefs_simple {i : Instance} {n : Module} (hp : i.params = [])
    (he : (∀ q ∈ n.defs, q.2.2.enabledActs = []) ∨ (∀ v ∈ n.vars, instKept i v) ∧ passesIn n = false) :
    instanceDefs i n = ((n.vars ++ n.consts).filter (!instKept i ·)).map
        (fun v => (instInner i n v, (instSub i n v).1, (instSub i n v).2)) ++
      n.defs.map fun q => (instPre i ++ q.1, q.2.1, q.2.2.rename (renamer (instR i n)) q.2.1) := by
  unfold instanceDefs
  simp only [hp, List.length_nil, List.range_zero, List.map_nil, List.nil_append]
  -- the names `ENABLED` takes as its own: none, with no `ENABLED` or each variable kept
  rw [show ∀ (P : Prop) [Decidable P] (b : List _root_.String), (¬ P → b = []) → (if P then [] else b) = [] from
    fun P _ b h => ite_eq_left_iff.2 h]
  · simp only [List.isEmpty_nil, ite_true, instEnabledAll, instEnabled_nil, List.map_map, List.append_nil, List.contains_nil, Bool.false_eq_true,
      ite_false]
    congr 1
    · refine filterMap_ite fun v _ _ => ?_
      rfl
    · refine List.map_congr_left fun q _ => ?_
      refine congrArg (fun f => (instPre i ++ q.1, q.2.1, Expr.rename f q.2.1 q.2.2)) (funext fun x => ?_)
      unfold renamer instR
      by_cases hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains x = true
      · simp only [hown, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Option.map_some]
        congr 1; funext a; cases a
        · rfl
        · rfl
      · simp only [Bool.not_eq_true] at hown
        simp only [hown, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Option.map_none]

  · intro hP
    rcases he with he | he
    · exact absurd (by simp only [List.all_eq_true]; intro q hq; simp [he q hq]) hP
    · refine List.filter_eq_nil_iff.2 fun v hv => ?_
      have := he.1 v hv
      simp only [instKept, instPre, instEs] at this
      intro h
      rw [he.2, Bool.or_false, Bool.not_eq_true'] at h
      exact absurd (this.symm.trans h) (by decide)

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- `r`, and `x` renamed `x'`. -/
def extR (r : _root_.String → Option _root_.String) (x x' : _root_.String) : _root_.String → Option _root_.String :=
  fun y => if y = x then some x' else r y

theorem Ren.consRen {r : _root_.String → Option _root_.String} {F T : Scope U} (h : Ren r F T) {x x' : _root_.String}
    (μ : Meaning U) (hx : r x = none) (hx' : ∀ y, r y ≠ some x') :
    Ren (extR r x x') ((x', μ) :: F) ((x, μ) :: T) := by
  refine ⟨fun z hz hi => ?_, fun z z' hr => ?_⟩
  · have hzx : z ≠ x := fun e => by simp [extR, e] at hz
    have hzx' : z ≠ x' := fun e => hi x (by simp [extR, e])
    have hrz : r z = none := by simpa [extR, hzx] using hz
    have hi' : ∀ y, r y ≠ some z := fun y hy => by
      by_cases hyx : y = x
      · subst hyx; rw [hx] at hy; cases hy
      · exact hi y (by simp [extR, hyx, hy])
    simp only [List.lookup, beq_false_of_ne hzx, beq_false_of_ne hzx']
    exact h.1 z hrz hi'
  · by_cases hzx : z = x
    · subst hzx
      simp only [extR, ite_true, Option.some.injEq] at hr
      subst hr
      simp [List.lookup]
    · have hr' : r z = some z' := by simpa [extR, hzx] using hr
      have hne : z' ≠ x' := fun e => hx' z (e ▸ hr')
      simp only [List.lookup, beq_false_of_ne hne, beq_false_of_ne hzx]
      exact h.2 z z' hr'

theorem Untouched.of_extR {r : _root_.String → Option _root_.String} {x x' : _root_.String} {S : List _root_.String}
    (hx : r x = none) (h : Untouched (extR r x x') S) : Untouched r S := by
  refine ⟨fun y hy => ?_, fun z z' hr hm => ?_⟩
  · by_cases hyx : y = x
    · subst hyx; exact hx
    · have := h.1 y hy; simpa [extR, hyx] using this
  · have hzx : z ≠ x := fun e => by subst e; rw [hx] at hr; cases hr
    exact h.2 z z' (by simp [extR, hzx, hr]) hm

theorem rename_extR {r : _root_.String → Option _root_.String} {x x' : _root_.String} {d : Expr} {B : List _root_.String}
    (hd : ¬ Mentions x d) : d.rename (renamer (extR r x x')) B = d.rename (renamer r) B :=
  rename_congr d B fun z _ hz a => congrFun (renameAct_of_eq (by
    have hzx : z ≠ x := fun e => hd (e ▸ hz)
    simp [renamer, extR, hzx])) a

/-- A definition renamed, `x` to `x'` and the names it uses by `r`, means
in a scope `r` renames what it means unrenamed. -/
theorem meaningOf_rename {r : _root_.String → Option _root_.String} {F T : Scope U} (h : Ren r F T)
    {x x' : _root_.String} {ps : List _root_.String} {d : Expr} (hx : r x = none) (hx' : ∀ y, r y ≠ some x')
    (hc : Untouched (extR r x x') ["@", "$self", "$any", "SelectSeq"])
    (hU : Untouched (extR r x x') d.binders) (hp : Untouched (extR r x x') ps)
    (hI : ∀ z, Mentions z d → extR r x x' z = none → ∀ y, extR r x x' y ≠ some z) (hrec : ps = [] → ¬ Mentions x d) :
    M.meaningOf F x' ps (d.rename (renamer (extR r x x')) ps) = M.meaningOf T x ps d := by
  by_cases hp0 : ps = []
  · subst hp0
    have hm := hrec rfl
    unfold meaningOf
    simp only [List.isEmpty_nil, ite_true]
    rw [rename_extR hm]
    congr 1
    refine den_rename (hc.of_extR hx) d h (fun _ h => by cases h) (hU.of_extR hx) fun z hz hzn y hy => ?_
    have hyx : y ≠ x := fun e => by subst e; rw [hx] at hy; cases hy
    have hzx : z ≠ x := fun e => hm (e ▸ hz)
    exact hI z hz (by simp [extR, hzx, hzn]) y (by simp [extR, hyx, hy])
  · have key : ∀ G : List (Arg U) → Exp U, ∀ as,
        M.den (M.bindParams ps as ++ (x', .op G) :: F) (d.rename (renamer (extR r x x')) ps) =
        M.den (M.bindParams ps as ++ (x, .op G) :: T) d := fun G as =>
      den_rename hc d ((h.consRen (.op G) hx hx').push _ (hp.mono fun y hy => keys_zip hy)) hp.1 hU hI
    unfold meaningOf
    rw [M.opOf_ext key]
    simp only [List.isEmpty_iff, hp0, ite_false]

/-- `r`, and each of `defs` renamed by `g`. -/
def extAll (g : _root_.String → _root_.String) :
    (_root_.String → Option _root_.String) → List (_root_.String × List _root_.String × Expr) → _root_.String → Option _root_.String
  | r, [] => r
  | r, (x, _, _) :: l => extAll g (extR r x (g x)) l

omit M in
theorem extAll_not {g : _root_.String → _root_.String} {z : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, z ∉ l.map (·.1) → extAll g r l z = r z
  | _, [], _ => rfl
  | r, (x, _, _) :: l, hz => by
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    rw [extAll, extAll_not hz.2]
    simp [extR, hz.1]

omit M in
/-- What `extAll` renames is what `r` does, or one of `l`. -/
theorem extAll_some {g : _root_.String → _root_.String} {z z' : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, extAll g r l z = some z' →
      r z = some z' ∨ (z ∈ l.map (·.1) ∧ z' = g z)
  | _, [], h => .inl h
  | r, (x, _, _) :: l, h => by
    rw [extAll] at h
    rcases extAll_some h with h | ⟨hm, e⟩
    · by_cases hzx : z = x
      · subst hzx; simp [extR] at h; exact .inr ⟨by simp, h.symm⟩
      · simp only [extR, hzx, ite_false] at h; exact .inl h
    · exact .inr ⟨by simp [hm], e⟩

omit M in
theorem extAll_mono {g : _root_.String → _root_.String} {y z : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, (l.map (·.1)).Nodup → r y = some z →
      (∀ q ∈ l, r q.1 = none) → extAll g r l y = some z
  | _, [], _, h, _ => h
  | r, (x, _, _) :: l, hn, h, hl => by
    rw [extAll]
    have hn' := List.nodup_cons.1 hn
    refine extAll_mono hn'.2 ?_ fun q hq => ?_
    · have hyx : y ≠ x := fun e => by subst e; rw [hl _ (.head _)] at h; cases h
      simp [extR, hyx, h]
    · have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [extR, hqx, hl q (.tail _ hq)]

theorem Untouched.sub {r r' : _root_.String → Option _root_.String} {S : List _root_.String} (h : Untouched r S)
    (hs : ∀ y z, r' y = some z → r y = some z) : Untouched r' S := by
  refine ⟨fun y hy => ?_, fun z z' hr hm => h.2 z z' (hs z z' hr) hm⟩
  cases hr : r' y with
  | none => rfl
  | some z => have := hs y z hr; rw [h.1 y hy] at this; cases this

/-- Definitions, each mentioning none after it, renamed by `g` and the
names they use renamed alike: over scopes `r` renames, each renamed
name means what it does unrenamed. -/
theorem scopeOf_rename (g : _root_.String → _root_.String) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) (r : _root_.String → Option _root_.String) (F T : Scope U),
      Ren r F T → (l.map (·.1)).Nodup → (∀ q ∈ l, r q.1 = none) → (∀ q ∈ l, ∀ y, r y ≠ some (g q.1)) →
      (∀ q ∈ l, ∀ q' ∈ l, g q.1 = g q'.1 → q.1 = q'.1) → Later l →
      Untouched (extAll g r l) ["@", "$self", "$any", "SelectSeq"] →
      (∀ q ∈ l, Untouched (extAll g r l) q.2.2.binders ∧ Untouched (extAll g r l) q.2.1 ∧
        ∀ z, Mentions z q.2.2 → extAll g r l z = none → ∀ y, extAll g r l y ≠ some z) →
      Ren (extAll g r l) (M.scopeOf F (l.map fun q => (g q.1, q.2.1, q.2.2.rename (renamer (extAll g r l)) q.2.1)))
        (M.scopeOf T l)
  | [], _, _, _, h, _, _, _, _, _, _, _ => h
  | (x, ps, d) :: l, r, F, T, h, hn, hr, hg, hinj, hl, hc, hQ => by
    have hn' := List.nodup_cons.1 hn
    have hx : r x = none := hr _ (.head _)
    have hx' : ∀ y, r y ≠ some (g x) := hg _ (.head _)
    -- what the rest is renamed by, the same
    have hR : extAll g r ((x, ps, d) :: l) = extAll g (extR r x (g x)) l := rfl
    rw [hR] at hc hQ ⊢
    have hsub : ∀ y z, extR r x (g x) y = some z → extAll g (extR r x (g x)) l y = some z := fun y z h =>
      extAll_mono hn'.2 h fun q hq => by
        have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
        simp [extR, hqx, hr q (.tail _ hq)]
    obtain ⟨hU, hp, hI⟩ := hQ _ (.head _)
    have hl0 := hl [] (x, ps, d) l rfl
    have hren : d.rename (renamer (extAll g (extR r x (g x)) l)) ps = d.rename (renamer (extR r x (g x))) ps :=
      rename_congr d ps fun z hzB hz a => congrFun (renameAct_of_eq (by
        have hzl : z ∉ l.map (·.1) := fun hm => hl0.1 z hm ⟨hz, hzB⟩
        simp only [renamer, extAll_not hzl])) a
    have hmean := meaningOf_rename (M := M) h hx hx' (hc.sub hsub) (hU.sub hsub) (hp.sub hsub)
      (fun z hz hzn y hy => hI z hz (by
        by_cases hzp : z ∈ ps
        · exact hp.1 z hzp
        · rw [extAll_not fun hm => hl0.1 z hm ⟨hz, hzp⟩]; exact hzn) y (hsub y z hy)) hl0.2
    simp only [List.map_cons]
    rw [scopeOf_cons, scopeOf_cons, hren, hmean]
    refine scopeOf_rename g l (extR r x (g x)) _ _ (h.consRen _ hx hx') hn'.2 (fun q hq => ?_) (fun q hq y hy => ?_)
      (fun q hq q' hq' e => hinj q (.tail _ hq) q' (.tail _ hq') e) (fun pre q post e => hl ((x, ps, d) :: pre) q post (by rw [e]; rfl))
      hc (fun q hq => hQ q (.tail _ hq))
    · have hqx : q.1 ≠ x := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [extR, hqx, hr q (.tail _ hq)]
    · by_cases hyx : y = x
      · subst hyx
        simp only [extR, ite_true, Option.some.injEq] at hy
        have hqx : q.1 ≠ y := fun e => hn'.1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
        exact hqx (hinj q (.tail _ hq) _ (.head _) hy.symm)
      · simp only [extR, hyx, ite_false] at hy
        exact hg q (.tail _ hq) y hy

/-- Definitions made over scopes that agree on what `S` holds, each
mentioning only names `S` holds and those of definitions before it, agree
on those and on their own names. -/
theorem scopeOf_agree_later (S : _root_.String → Prop) :
    ∀ (l : List (_root_.String × List _root_.String × Expr)) {ρa ρb : Scope U}, (∀ y, S y → ρa.lookup y = ρb.lookup y) →
      (∀ pre q post, l = pre ++ q :: post → ∀ y, Mentions y q.2.2 → S y ∨ y ∈ pre.map (·.1)) →
      ∀ y, (S y ∨ y ∈ l.map (·.1)) → (M.scopeOf ρa l).lookup y = (M.scopeOf ρb l).lookup y
  | [], _, _, h, _, y, hy => h y (by simpa using hy)
  | (x, ps, d) :: l, ρa, ρb, h, hm, y, hy => by
    rw [scopeOf_cons, scopeOf_cons]
    have hmean : M.meaningOf ρa x ps d = M.meaningOf ρb x ps d := meaningOf_congr fun z hz => by
      rcases hm [] (x, ps, d) l rfl z hz with hs | hs
      · exact h z hs
      · simp at hs
    rw [hmean]
    refine scopeOf_agree_later (fun z => S z ∨ z = x) l (fun z hz => ?_) (fun pre q post e z hz => ?_) y ?_
    · simp only [List.lookup]
      split
      · rfl
      · next hne => exact h z (hz.resolve_right (by simpa using hne))
    · rcases hm ((x, ps, d) :: pre) q post (by rw [e]; rfl) z hz with hs | hs
      · exact .inl (.inl hs)
      · simp only [List.map_cons, List.mem_cons] at hs
        rcases hs with hs | hs
        · exact .inl (.inr hs)
        · exact .inr hs
    · simp only [List.map_cons, List.mem_cons] at hy
      rcases hy with hy | hy | hy
      · exact .inl (.inl hy)
      · exact .inl (.inr hy)
      · exact .inr hy

omit M in
theorem extAll_at {g : _root_.String → _root_.String} {x : _root_.String} :
    ∀ {r} {l : List (_root_.String × List _root_.String × Expr)}, (l.map (·.1)).Nodup → x ∈ l.map (·.1) →
      extAll g r l x = some (g x)
  | _, [], _, hx => by simp at hx
  | r, (y, _, _) :: l, hn, hx => by
    rw [extAll]
    have hn' := List.nodup_cons.1 hn
    by_cases hxy : x = y
    · subst hxy
      rw [extAll_not hn'.1]
      simp [extR]
    · exact extAll_at hn'.2 (by simpa [hxy] using hx)

/-- Each substitution's definition, in the scope above which they are
made, means what its body does there, the bodies mentioning none of
their names but as parameters. -/
theorem substs_lookup {ρ : Scope U} {decl : List _root_.String} {imgc : _root_.String → _root_.String}
    {sp : _root_.String → List _root_.String} {sb : _root_.String → Expr} (hn : (decl.map imgc).Nodup)
    (hes : ∀ c ∈ decl, ∀ z, Mentions z (sb c) → z ∉ sp c → z ∉ decl.map imgc) {c : _root_.String} (hc : c ∈ decl) :
    (M.scopeOf ρ (decl.map fun c => (imgc c, sp c, sb c))).lookup (imgc c) = some (M.plainMeaning ρ (sp c) (sb c)) := by
  obtain ⟨pre, post, hd⟩ := List.append_of_mem hc
  have hm : (decl.map fun c => (imgc c, sp c, sb c)) =
      pre.map (fun c => (imgc c, sp c, sb c)) ++ (imgc c, sp c, sb c) :: post.map fun c => (imgc c, sp c, sb c) := by
    rw [hd]; simp
  have hn' : (decl.map imgc).Nodup := hn
  rw [hd] at hn'
  simp only [List.map_append, List.map_cons] at hn'
  have hpost : imgc c ∉ (post.map fun c => (imgc c, sp c, sb c)).map (·.1) := by
    simp only [List.map_map]
    exact (List.nodup_cons.1 (List.nodup_append.1 hn').2.1).1
  rw [scopeOf_at hm hpost]
  -- beneath the substitutions before it, its body reads what it does above them
  have hpre : ∀ z, Mentions z (sb c) → z ∉ sp c →
      (M.scopeOf ρ (pre.map fun c => (imgc c, sp c, sb c))).lookup z = ρ.lookup z := fun z hz hp =>
    scopeOf_lookup fun h => by
      simp only [List.map_map] at h
      have : z ∈ decl.map imgc := by rw [hd]; simp only [List.map_append, List.mem_append]; exact .inl (by simpa using h)
      exact hes c hc z hz hp this
  have hden : ∀ l : Scope U, l.map (·.1) = sp c →
      M.den (l ++ M.scopeOf ρ (pre.map fun c => (imgc c, sp c, sb c))) (sb c) = M.den (l ++ ρ) (sb c) := fun l hl =>
    den_agree _ fun z hz => by
      by_cases hk : z ∈ l.map (·.1)
      · rw [lookup_app_mem hk, lookup_app_mem hk]
      · rw [lookup_app_not hk, lookup_app_not hk, hpre z hz (by rwa [← hl])]
  unfold meaningOf plainMeaning
  split
  · rename_i h0
    have := hden [] (by simp [List.isEmpty_iff.1 h0])
    simp only [List.nil_append] at this
    rw [this]
  · have hself : ¬ Mentions (imgc c) (sb c) ∨ imgc c ∈ sp c := by
      by_cases hs : imgc c ∈ sp c
      · exact .inr hs
      · exact .inl fun hm' => hes c hc _ hm' hs (List.mem_map_of_mem hc)
    rw [M.opOf_plain hself]
    congr 2; funext as
    exact hden _ (bindParams_keys _ _)

omit M in
theorem lookup_map_self {α} {f : _root_.String → α} {z : _root_.String} :
    ∀ {l : List _root_.String}, z ∈ l → (l.map fun c => (c, f c)).lookup z = some (f z)
  | c :: l, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hz : z = c
    · subst hz; simp
    · simp only [beq_false_of_ne hz]
      exact lookup_map_self (List.mem_of_ne_of_mem hz h)

/-- An expression meaning alike as an argument means alike substituted. -/
theorem substMeaning_congr {k : _root_.Nat} {ρ ρ' : Scope U} {e : Expr} (h : M.argMeaning ρ e = M.argMeaning ρ' e) :
    M.substMeaning k ρ e = M.substMeaning k ρ' e := by
  unfold substMeaning
  split
  · congr 1
    unfold argMeaning at h
    cases e with
    | lambda ps body => simp [den]
    | name g =>
      simp only [denArgs] at h
      rcases h1 : ρ.lookup g with _ | ⟨e1 | f1⟩ <;> rcases h2 : ρ'.lookup g with _ | ⟨e2 | f2⟩ <;>
        simp [den, h1, h2] at h ⊢ <;> exact h
    | _ => simpa [denArgs] using h
  · rw [h]

/-- What an instance renames its module's constants and variables to. -/
def declR (decl : List _root_.String) (imgc : _root_.String → _root_.String) : _root_.String → Option _root_.String :=
  fun z => if z ∈ decl then some (imgc z) else none

/-- An instance, flattened: over the scope `ρ` where it is, a definition
for each constant and variable `c` of its module (`imgc c`, its
substitution `es c`), then each definition of the module renamed (`g x`):
each `g x` means what `x` does in the module where each `c` means what
`es c` does at the instance, and the prelude's operators their own. -/
theorem instance_step {ρ : Scope U} {decl : List _root_.String} {kp : _root_.String → Bool} {opd : _root_.String → _root_.Nat}
    {imgc g : _root_.String → _root_.String}
    {es : _root_.String → Expr} {sp : _root_.String → List _root_.String} {sb : _root_.String → Expr}
    {defs : List (_root_.String × List _root_.String × Expr)}
    (hdn : decl.Nodup) (hin : ((decl.filter (!kp ·)).map imgc).Nodup) (hnd : (defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ decl, c ∉ defs.map (·.1))
    (hg : ∀ x ∈ defs.map (·.1), ∀ x' ∈ defs.map (·.1), g x = g x' → x = x')
    (hcg : ∀ c ∈ decl, ∀ x ∈ defs.map (·.1), imgc c ≠ g x)
    (hkept : ∀ c ∈ decl, kp c → imgc c = c ∧ c ∉ (decl.filter (!kp ·)).map imgc ∧
      ρ.lookup c = some (M.substMeaning (opd c) ρ (es c)))
    (hes : ∀ c ∈ decl.filter (!kp ·), ∀ z, Mentions z (sb c) → z ∉ sp c → z ∉ (decl.filter (!kp ·)).map imgc)
    (hent : ∀ c ∈ decl.filter (!kp ·), M.plainMeaning ρ (sp c) (sb c) = M.substMeaning (opd c) ρ (es c))
    (hrec : ∀ q ∈ defs, ¬ Mentions q.1 q.2.2) (hl : Later defs)
    (hm : ∀ pre q post, defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (extAll g (declR decl imgc) defs) ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ defs, Untouched (extAll g (declR decl imgc) defs) q.2.2.binders ∧
      Untouched (extAll g (declR decl imgc) defs) q.2.1 ∧
      ∀ z, Mentions z q.2.2 → extAll g (declR decl imgc) defs z = none → ∀ y, extAll g (declR decl imgc) defs y ≠ some z) :
    ∀ x ∈ defs.map (·.1), (M.scopeOf ρ (((decl.filter (!kp ·)).map fun c => (imgc c, sp c, sb c)) ++
        defs.map fun q => (g q.1, q.2.1, q.2.2.rename (renamer (extAll g (declR decl imgc) defs)) q.2.1))).lookup (g x) =
      (M.scopeOf ((decl.map fun c => (c, M.substMeaning (opd c) ρ (es c))) ++ M.preludeScope) defs).lookup x := by
  intro x hx
  let F0 := M.scopeOf ρ ((decl.filter (!kp ·)).map fun c => (imgc c, sp c, sb c))
  let T0 : Scope U := (decl.map fun c => (c, M.substMeaning (opd c) ρ (es c))) ++ F0
  have hkeys : (decl.map fun c => (c, M.substMeaning (opd c) ρ (es c))).map (·.1) = decl := by
    rw [List.map_map]; exact List.map_id' _
  have hF0 : ∀ y, y ∉ (decl.filter (!kp ·)).map imgc → F0.lookup y = ρ.lookup y := fun y hy =>
    scopeOf_lookup (by rw [List.map_map]; simpa using hy)
  have hbase : Ren (declR decl imgc) F0 T0 := by
    refine ⟨fun z hz _ => ?_, fun z z' hr => ?_⟩
    · have hzd : z ∉ decl := fun h => by simp [declR, h] at hz
      show F0.lookup z = T0.lookup z
      rw [lookup_app_not (by rw [hkeys]; exact hzd)]
    · have hzd : z ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hr
      simp only [declR, hzd, ite_true, Option.some.injEq] at hr
      subst hr
      show F0.lookup (imgc z) = T0.lookup z ∧ (F0.lookup (imgc z)).isSome
      rw [lookup_app_mem (by rw [hkeys]; exact hzd), lookup_map_self hzd]
      cases hk : kp z
      · have hzf : z ∈ decl.filter (!kp ·) := List.mem_filter.2 ⟨hzd, by simp [hk]⟩
        rw [substs_lookup hin hes hzf, hent z hzf]
        simp
      · obtain ⟨h1, h2, h3⟩ := hkept z hzd hk
        rw [h1, hF0 z h2, h3]
        simp
  have hren := scopeOf_rename (M := M) g defs (declR decl imgc) F0 T0 hbase hnd
    (fun q hq => by
      have : q.1 ∉ decl := fun h => hdisj q.1 h (List.mem_map.2 ⟨q, hq, rfl⟩)
      simp [declR, this])
    (fun q hq y hy => by
      have hyd : y ∈ decl := Decidable.byContradiction fun h => by simp [declR, h] at hy
      simp only [declR, hyd, ite_true, Option.some.injEq] at hy
      exact hcg y hyd q.1 (List.mem_map.2 ⟨q, hq, rfl⟩) hy)
    (fun q hq q' hq' e => hg _ (List.mem_map.2 ⟨q, hq, rfl⟩) _ (List.mem_map.2 ⟨q', hq', rfl⟩) e)
    hl hc hq
  rw [scopeOf_append, (hren.2 x (g x) (extAll_at hnd hx)).1]
  refine (scopeOf_agree_later (fun y => y ∈ decl ∨ (y ∉ decl.map imgc ∧ ρ.lookup y = M.preludeScope.lookup y))
    defs (fun y hy => ?_) hm x (.inr hx)).symm
  rcases hy with hy | ⟨hy1, hy2⟩
  · rw [lookup_app_mem (by rw [hkeys]; exact hy), lookup_app_mem (by rw [hkeys]; exact hy)]
  · by_cases hyd : y ∈ decl
    · rw [lookup_app_mem (by rw [hkeys]; exact hyd), lookup_app_mem (by rw [hkeys]; exact hyd)]
    · rw [lookup_app_not (by rw [hkeys]; exact hyd), lookup_app_not (by rw [hkeys]; exact hyd)]
      show M.preludeScope.lookup y = F0.lookup y
      rw [hF0 y fun h => hy1 (by
        obtain ⟨c, hc, e⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨c, (List.mem_filter.1 hc).1, e⟩), hy2]

variable (M) in
/-- What an instance `i` of `N` adds where `ρ` is in scope: each name
`N` exports, `x`, as `I!x`. -/
noncomputable def instEntries (mods : List Module) (n : _root_.Nat) (i : Instance) (N : Module) (ρ : Scope U) : Scope U :=
  let σN (ρ : Scope U) : Scope U := (declared mods n N).map (fun c =>
    (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope
  let N := twinMod mods n N
  let pre := if i.name.isEmpty then "" else i.name ++ "!"
  let names := (((M.definedSeq mods n N (σN [])).filter (·.1)).map (·.2.1)).eraseDups
  names.reverse.map (fun x => (pre ++ x, M.withParams i.params ρ fun ρ' =>
    (((M.definedSeq mods n N (σN ρ')).filter (·.1)).map (·.2)).lookup x |>.getD (.exp fun _ => M.default)))

omit M in
theorem lookup_prefix {α} {p z : _root_.String} {f : _root_.String → α} :
    ∀ {l : List _root_.String}, z ∈ l → (l.map fun x => (p ++ x, f x)).lookup (p ++ z) = some (f z)
  | x :: l, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hz : z = x
    · subst hz; simp
    · have : (p ++ z == p ++ x) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hz ((String.append_right_inj p).mp e)
      simp only [this]
      exact lookup_prefix (List.mem_of_ne_of_mem hz h)

omit M in
theorem lookup_prefix_not {α} {p y : _root_.String} {f : _root_.String → α} :
    ∀ {l : List _root_.String}, (∀ x ∈ l, y ≠ p ++ x) → (l.map fun x => (p ++ x, f x)).lookup y = none
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.lookup]
    have : (y == p ++ x) = false := by simpa using h x (.head _)
    simp only [this]
    exact lookup_prefix_not fun x hx => h x (.tail _ hx)

variable (M) in
/-- The constants and variables of `N` given their meanings where `ρ`
is, and the prelude. -/
noncomputable def σN (mods : List Module) (n : _root_.Nat) (i : Instance) (N : Module) (ρ : Scope U) : Scope U :=
  (declared mods n N).map (fun c => (c, M.substMeaning (declaredArity mods n N c) ρ ((i.substs.lookup c).getD (.name c)))) ++ M.preludeScope

variable (M) in
/-- What an instance's proof takes of the module `N` it instantiates,
`n'` its flattening, `H` the names `n'` defines that `N` does not
export: `N`, as an instance reads it (`twinMod`), runs as a sequence, declares what `n'` does, exports the
other names `n'` defines, and each means in `N`, wherever the instance
is, what `n'`'s definitions make it. -/
structure FlatAt (mods : List Module) (n : _root_.Nat) (i : Instance) (N n' : Module) (H : List _root_.String) : Prop where
  units : UnitsFlat mods n (twinMod mods n N)
  decl : ∀ c, c ∈ declared mods n N ↔ c ∈ n'.vars ++ n'.consts
  names : ∀ (σ : Scope U) x, x ∈ ((M.definedSeq mods n (twinMod mods n N) σ).filter (·.1)).map (·.2.1) ↔
    x ∈ n'.defs.map (·.1) ∧ x ∉ H
  agree : ∀ ρ : Scope U, ∀ x ∈ n'.defs.map (·.1), x ∉ H →
    (((M.definedSeq mods n (twinMod mods n N) (M.σN mods n i N ρ)).filter (·.1)).map (·.2)).lookup x =
      (M.scopeOf (M.σN mods n i N ρ) n'.defs).lookup x

/-- What a named instance adds: `I!x` for each `x` its module exports,
meaning `x` there under the instance's parameters. -/
theorem instEntries_lookup {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    {H : List _root_.String} (h : M.FlatAt mods n i N n' H) {x : _root_.String} (hx : x ∈ n'.defs.map (·.1))
    (hH : x ∉ H) :
    (M.instEntries mods n i N ρ).lookup (instPre i ++ x) = some (M.withParams i.params ρ fun ρ' =>
      ((M.scopeOf (M.σN mods n i N ρ') n'.defs).lookup x).getD (.exp fun _ => M.default)) := by
  have hmem : x ∈ ((((M.definedSeq mods n (twinMod mods n N) (M.σN mods n i N [])).filter (·.1)).map (·.2.1)).eraseDups).reverse := by
    rw [List.mem_reverse, List.mem_eraseDups]; exact (h.names _ x).2 ⟨hx, hH⟩
  unfold instEntries instPre
  simp only [σN] at hmem
  rw [lookup_prefix hmem]
  congr 2
  funext ρ'
  have := h.agree ρ' x hx hH
  simp only [σN] at this
  rw [this]
  rfl

/-- What a named instance without parameters adds: `I!x` for each `x`
its module exports, meaning what `x` does there. -/
theorem instEntries_lookup_nil {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    {H : List _root_.String} (hp : i.params = []) (h : M.FlatAt mods n i N n' H) {x : _root_.String}
    (hx : x ∈ n'.defs.map (·.1)) (hH : x ∉ H) :
    (M.instEntries mods n i N ρ).lookup (instPre i ++ x) = (M.scopeOf (M.σN mods n i N ρ) n'.defs).lookup x := by
  rw [instEntries_lookup h hx hH, hp]
  simp only [withParams, List.isEmpty_nil, ite_true]
  have hk : x ∈ (M.scopeOf (M.σN mods n i N ρ) n'.defs).map (·.1) := by
    rw [scopeOf_names (M := M), List.mem_append, List.mem_reverse]; exact .inl hx
  obtain ⟨μ, hμ⟩ := lookup_some_of_mem hk
  rw [hμ]; rfl

omit M in
/-- `instance_step`'s renaming is the flattening's. -/
theorem extAll_instR {i : Instance} {n : Module} (hnd : (n.defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ n.vars ++ n.consts, c ∉ n.defs.map (·.1)) :
    extAll (instPre i ++ ·) (declR (n.vars ++ n.consts) (instInner i n)) n.defs = instR i n := by
  funext z
  by_cases hz : z ∈ n.defs.map (·.1)
  · have hzd : z ∉ n.vars ++ n.consts := fun h => hdisj z h hz
    rw [extAll_at hnd hz]
    have hc : (n.vars ++ n.consts).contains z = false := by simpa using hzd
    have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = true := by simp [hz]
    simp only [instR, instInner, hown, hc, ite_true, Bool.not_false, Bool.true_or]
  · rw [extAll_not hz]
    by_cases hzd : z ∈ n.vars ++ n.consts
    · have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = true := by
        simp only [List.contains_append, Bool.or_eq_true]; exact .inl (by simpa using hzd)
      simp only [declR, instR, hzd, hown, ite_true]
    · have hown : (n.vars ++ n.consts ++ n.defs.map (·.1)).contains z = false := by
        simp only [List.contains_append, Bool.or_eq_false_iff]
        exact ⟨by simpa using hzd, by simpa using hz⟩
      simp only [declR, instR, hzd, hown, ite_false, Bool.false_eq_true]

omit M in
theorem lookup_map_congr {α} {f : _root_.String → α} {l l' : List _root_.String} (h : ∀ z, z ∈ l ↔ z ∈ l')
    (y : _root_.String) : (l.map fun c => (c, f c)).lookup y = (l'.map fun c => (c, f c)).lookup y := by
  by_cases hy : y ∈ l
  · rw [lookup_map_self hy, lookup_map_self ((h y).1 hy)]
  · have k : ∀ l : List _root_.String, y ∉ l → y ∉ (l.map fun c => (c, f c)).map (·.1) := fun l hl => by
      rw [List.map_map]; simpa using hl
    rw [lookup_of_not_mem (k l hy), lookup_of_not_mem (k l' fun h' => hy ((h y).2 h'))]

omit M in
theorem instPre_kept {i : Instance} {c : _root_.String} (h : instKept i c = true) : instPre i = "" := by
  simp only [instKept, Bool.and_eq_true, String.isEmpty_iff] at h; exact h.1

omit M in
theorem instInner_kept {i : Instance} {n : Module} {c : _root_.String} (h : instKept i c = true) :
    instInner i n c = c := by
  simp [instInner, h, instPre_kept h]

omit M in
theorem instInner_subst {i : Instance} {n : Module} {c : _root_.String} (h : c ∈ n.vars ++ n.consts)
    (hk : instKept i c = false) :
    instInner i n c = (if (instPre i).isEmpty then i.module else instPre i) ++ "$" ++ c := by
  have : (n.vars ++ n.consts).contains c = true := by simpa using h
  simp only [instInner, this, hk, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]

/-- A name that is not `instPre i ++ x` for a definition `x` of the
module, nor a substitution's: neither the draft nor the flattening gives
it, so both read it beneath. -/
theorem inst_other {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    {H : List _root_.String} (hp : i.params = []) (hf : M.FlatAt mods n i N n' H)
    (hen : (∀ q ∈ n'.defs, q.2.2.enabledActs = []) ∨ (∀ v ∈ n'.vars, instKept i v) ∧ passesIn n' = false)
    (y : _root_.String) (hy : y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (hx : ¬ ∃ x ∈ n'.defs.map (·.1), y = instPre i ++ x) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i n')).lookup y := by
  rw [instanceDefs_simple hp hen]
  have hnot : (M.instEntries mods n i N ρ).lookup y = none := by
    unfold instEntries
    refine lookup_prefix_not fun x hxl e => hx ⟨x, ?_, e⟩
    rw [List.mem_reverse, List.mem_eraseDups] at hxl
    exact ((hf.names _ x).1 hxl).1
  rw [List.lookup_append, hnot, Option.none_or, scopeOf_lookup]
  rw [List.map_append, List.mem_append, not_or, List.map_map, List.map_map]
  refine ⟨fun h => hy ?_, fun h => hx ?_⟩
  · obtain ⟨c, hc, e⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨c, hc, e⟩
  · obtain ⟨q, hq, e⟩ := List.mem_map.1 h; exact ⟨q.1, List.mem_map.2 ⟨q, hq, rfl⟩, e.symm⟩

/-- Right after an instance, without parameters, of a plain module: what
the draft defines and what the flattening does agree, but on the
flattening's names of the substitutions. -/
theorem inst_base {mods : List Module} {n : _root_.Nat} {i : Instance} {N n' : Module} {ρ : Scope U}
    {H : List _root_.String} (hp : i.params = []) (hf : M.FlatAt mods n i N n' H)
    (hen : (∀ q ∈ n'.defs, q.2.2.enabledActs = []) ∨ (∀ v ∈ n'.vars, instKept i v) ∧ passesIn n' = false)
    (hdn : (n'.vars ++ n'.consts).Nodup) (hnd : (n'.defs.map (·.1)).Nodup)
    (hdisj : ∀ c ∈ n'.vars ++ n'.consts, c ∉ n'.defs.map (·.1))
    (hcg : ∀ c ∈ n'.vars ++ n'.consts, ∀ x ∈ n'.defs.map (·.1), instInner i n' c ≠ instPre i ++ x)
    (hkept : ∀ c ∈ n'.vars ++ n'.consts, instKept i c →
      c ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n') ∧
      ρ.lookup c = some (M.substMeaning (declaredArity mods n N c) ρ (instEs i c)))
    (hes : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·), ∀ z, Mentions z (instSub i n' c).2 →
      z ∉ (instSub i n' c).1 → z ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (hent : ∀ c ∈ (n'.vars ++ n'.consts).filter (!instKept i ·),
      M.plainMeaning ρ (instSub i n' c).1 (instSub i n' c).2 = M.substMeaning (declaredArity mods n N c) ρ (instEs i c))
    (hrec : ∀ q ∈ n'.defs, ¬ Mentions q.1 q.2.2) (hl : Later n'.defs)
    (hm : ∀ pre q post, n'.defs = pre ++ q :: post → ∀ y, Mentions y q.2.2 →
      (y ∈ n'.vars ++ n'.consts ∨ (y ∉ (n'.vars ++ n'.consts).map (instInner i n') ∧
        ρ.lookup y = M.preludeScope.lookup y)) ∨ y ∈ pre.map (·.1))
    (hc : Untouched (instR i n') ["@", "$self", "$any", "SelectSeq"])
    (hq : ∀ q ∈ n'.defs, Untouched (instR i n') q.2.2.binders ∧ Untouched (instR i n') q.2.1 ∧
      ∀ z, Mentions z q.2.2 → instR i n' z = none → ∀ y, instR i n' y ≠ some z)
    (y : _root_.String) (hy : y ∉ ((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n'))
    (hyH : y ∉ H.map (instPre i ++ ·)) :
    (M.instEntries mods n i N ρ ++ ρ).lookup y = (M.scopeOf ρ (instanceDefs i n')).lookup y := by
  by_cases hx : ∃ x ∈ n'.defs.map (·.1), y = instPre i ++ x
  · rw [instanceDefs_simple hp hen]
    obtain ⟨x, hx, rfl⟩ := hx
    have hH : x ∉ H := fun h => hyH (List.mem_map_of_mem h)
    have hin : (((n'.vars ++ n'.consts).filter (!instKept i ·)).map (instInner i n')).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      refine (List.Pairwise.sublist List.filter_sublist hdn).imp_of_mem fun {a b} ha hb hab e => hab ?_
      obtain ⟨ha1, ha2⟩ := List.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
      rw [instInner_subst ha1 (by simpa using ha2), instInner_subst hb1 (by simpa using hb2)] at e
      exact (String.append_right_inj _).mp e
    have hstep := instance_step (M := M) (ρ := ρ) (kp := instKept i) (opd := declaredArity mods n N) (g := (instPre i ++ ·))
      (imgc := instInner i n') (es := instEs i) (sp := fun c => (instSub i n' c).1) (sb := fun c => (instSub i n' c).2)
      hdn hin hnd hdisj
      (fun a _ b _ e => (String.append_right_inj _).mp e) hcg
      (fun c hc hk => ⟨instInner_kept hk, hkept c hc hk⟩)
      hes hent hrec hl hm (by rw [extAll_instR hnd hdisj]; exact hc) (by rw [extAll_instR hnd hdisj]; exact hq) x hx
    rw [extAll_instR hnd hdisj] at hstep
    rw [hstep]
    have hkey : instPre i ++ x ∈ (M.instEntries mods n i N ρ).map (·.1) := Decidable.byContradiction fun hc => by
      have h0 := lookup_of_not_mem hc
      rw [instEntries_lookup hf hx hH] at h0; cases h0
    rw [lookup_app_mem hkey, instEntries_lookup_nil hp hf hx hH]
    refine (scopeOf_agree_later (fun _ => True) n'.defs (fun z _ => ?_) (fun _ _ _ _ _ _ => .inl trivial) x
      (.inl trivial)).symm
    unfold σN
    rw [List.lookup_append, List.lookup_append, lookup_map_congr (l := declared mods n N) hf.decl]
    rfl
  · exact inst_other hp hf hen y hy hx

end Manyanlib.Ref.Spec.Model
