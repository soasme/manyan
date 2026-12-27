import Manyanlib.Ref.Spec.Den
import Manyanlib.Ref.Spec.Tuples

/-!
# Recursive operators

What `opOf` gives a recursive definition where expanding it a finite
number of times computes a value (`fixedAt`): that value, which every
operator satisfying the definition has too, and the definition holds
there (`opOf_fixed`).
-/

namespace Manyanlib.Ref.Spec
universe u v
namespace Model
variable {α β : Type u} {T : (α → β) → α → β}

/-- What `n + 1` expansions fix, each operator with the values of `n`
has. -/
theorem fixedAt_spec {n : _root_.Nat} {as : α} {v : β} (h : fixedAt T (n + 1) as = some v)
    (G : α → β) (hG : ∀ bs w, fixedAt T n bs = some w → G bs = w) : T G as = v := by
  unfold fixedAt at h
  split at h
  · next hex => cases h; exact Classical.choose_spec hex G hG
  · cases h

/-- A value fixed stays fixed with one more expansion. -/
theorem fixedAt_succ : ∀ {n : _root_.Nat} {as : α} {v : β},
    fixedAt T n as = some v → fixedAt T (n + 1) as = some v
  | 0, _, _, h => by simp [fixedAt] at h
  | n + 1, as, v, h => by
    have low : ∀ G : α → β, (∀ bs w, fixedAt T (n + 1) bs = some w → G bs = w) →
        ∀ bs w, fixedAt T n bs = some w → G bs = w := fun G hG bs w hw => hG bs w (fixedAt_succ hw)
    have hex : ∃ v', ∀ G : α → β, (∀ bs w, fixedAt T (n + 1) bs = some w → G bs = w) → T G as = v' :=
      ⟨v, fun G hG => fixedAt_spec h G (low G hG)⟩
    have e : fixedAt T (n + 1 + 1) as = some (Classical.choose hex) := by
      unfold fixedAt; rw [dif_pos hex]; rfl
    rw [e]
    let G₀ : α → β := fun bs => (fixedAt T (n + 1) bs).getD v
    have hG₀ : ∀ bs w, fixedAt T (n + 1) bs = some w → G₀ bs = w := fun bs w hw => by simp [G₀, hw]
    rw [← Classical.choose_spec hex G₀ hG₀, fixedAt_spec h G₀ (low G₀ hG₀)]

/-- What every operator with the values of `n` expansions gives at `a`,
`n + 1` fix. -/
theorem fixedAt_of {n : _root_.Nat} {as : α} {v : β}
    (h : ∀ G : α → β, (∀ bs w, fixedAt T n bs = some w → G bs = w) → T G as = v) : fixedAt T (n + 1) as = some v := by
  have hex : ∃ v', ∀ G : α → β, (∀ bs w, fixedAt T n bs = some w → G bs = w) → T G as = v' := ⟨v, h⟩
  have e : fixedAt T (n + 1) as = some (Classical.choose hex) := by rw [fixedAt]; exact dif_pos hex
  rw [e]
  let G₀ : α → β := fun bs => (fixedAt T n bs).getD v
  have hG₀ : ∀ bs w, fixedAt T n bs = some w → G₀ bs = w := fun bs w hw => by simp [G₀, hw]
  rw [← Classical.choose_spec hex G₀ hG₀, h G₀ hG₀]

theorem fixedAt_le {m n : _root_.Nat} (hmn : m ≤ n) {as : α} {v : β}
    (h : fixedAt T m as = some v) : fixedAt T n as = some v := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact fixedAt_succ ih

/-- Expansions fix one value at most. -/
theorem fixedAt_eq {m n : _root_.Nat} {as : α} {v v' : β}
    (h : fixedAt T m as = some v) (h' : fixedAt T n as = some v') : v = v' := by
  have := (fixedAt_le (Nat.le_max_left m n) h).symm.trans (fixedAt_le (Nat.le_max_right m n) h')
  exact Option.some.inj this

/-- Each operator that satisfies the definition has the values its
expansions fix. -/
theorem solution_fixed {G : α → β} (hG : ∀ as, G as = T G as) :
    ∀ {n : _root_.Nat} {as : α} {v : β}, fixedAt T n as = some v → G as = v
  | 0, _, _, h => by simp [fixedAt] at h
  | _ + 1, as, _, h => (hG as).trans (fixedAt_spec h G fun _ _ hw => solution_fixed hG hw)

variable {U : Type u} (M : Model U)

/-- Where expanding definitions a finite number of times computes a
value, `knotFn` has it. -/
theorem knotFn_fixed {mean : Scope U → Scope U} {n : _root_.Nat} {a} {v : U}
    (h : fixedAt (M.knotBody mean) n a = some v) : M.knotFn mean a = v := by
  unfold knotFn
  split
  · next hs => exact solution_fixed (Classical.choose_spec hs) h
  · have hex : ∃ n v, fixedAt (M.knotBody mean) n a = some v := ⟨n, v, h⟩
    unfold fixedOp; rw [dif_pos hex]
    exact fixedAt_eq (Classical.choose_spec (Classical.choose_spec hex)) h

/-- One operator's body, of `knot`'s function read at its name. -/
theorem knotBody_opMean {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (G : _root_.Nat × List (Arg U) × Moment U → U) (b : List (Arg U) × Moment U) :
    M.knotBody (M.opMean ρ x ps d) G (0, b.1, b.2) = M.bodyOf ρ x ps d (fun c => G (0, c.1, c.2)) b := by
  simp [knotBody, opMean, knotKinds, readOff, readOffAt, Meaning.isOp, Meaning.at, bodyOf]

/-- What expanding one operator fixes, expanding it as `knot` does fixes. -/
theorem fixedAt_opMean {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} :
    ∀ {n : _root_.Nat} {b : List (Arg U) × Moment U} {w : U}, fixedAt (M.bodyOf ρ x ps d) n b = some w →
      fixedAt (M.knotBody (M.opMean ρ x ps d)) n (0, b.1, b.2) = some w
  | 0, _, _, h => by simp [fixedAt] at h
  | n + 1, b, w, h => fixedAt_of fun G hG => by
    rw [knotBody_opMean]
    exact fixedAt_spec h _ fun c u hc => hG _ _ (fixedAt_opMean hc)

/-- `knotFn` reads of `mean` only whether each name is an operator and
the meanings where the names are read off a function, not the names. -/
theorem knotFn_congr {mean mean' : Scope U → Scope U} (hk : (knotKinds mean).map (·.2) = (knotKinds mean').map (·.2))
    (h : ∀ G, (mean (readOff (knotKinds mean) G)).map (·.2) = (mean' (readOff (knotKinds mean') G)).map (·.2)) :
    M.knotFn mean = M.knotFn mean' := by
  have hb : M.knotBody mean = M.knotBody mean' := funext fun G => funext fun a => by
    unfold knotBody
    have e := congrArg (·[a.1]?) (h G)
    simp only [List.getElem?_map] at e
    rw [show ((mean (readOff (knotKinds mean) G))[a.1]?).map (·.2.at a.2) =
        (((mean (readOff (knotKinds mean) G))[a.1]?).map (·.2)).map (·.at a.2) by simp [Option.map_map, Function.comp_def],
      e]
    simp [Option.map_map, Function.comp_def]
  unfold knotFn; rw [hb]

/-- Operators mean alike where their bodies do, wherever each is applied
to itself, under each binding of their parameters. -/
theorem opOf_ext {F T : Scope U} {x x' : _root_.String} {ps : List _root_.String} {d d' : Expr}
    (hc : ∀ (G : List (Arg U) → Exp U) as,
      M.den (M.bindParams ps as ++ (x', .op G) :: F) d' = M.den (M.bindParams ps as ++ (x, .op G) :: T) d) :
    M.opOf F x' ps d' = M.opOf T x ps d := by
  have e := M.knotFn_congr (mean := M.opMean F x' ps d') (mean' := M.opMean T x ps d) rfl fun G => by
    simp only [opMean, knotKinds, readOff, readOffAt, List.map_cons, List.map_nil, Meaning.isOp, ite_true,
      List.append_assoc, List.singleton_append]
    exact congrArg (fun f => [Meaning.op f]) (funext fun as => hc _ _)
  unfold opOf; rw [e]

/-- An operator means alike above scopes where its body does, wherever
it is applied to itself. -/
theorem opOf_congr {ρ ρ' : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (hc : ∀ (l : Scope U) (G : List (Arg U) → Exp U), M.den (l ++ (x, .op G) :: ρ) d = M.den (l ++ (x, .op G) :: ρ') d) :
    M.opOf ρ x ps d = M.opOf ρ' x ps d :=
  M.opOf_ext fun G as => hc _ G

/-- Where expanding `x(ps) == d` a finite number of times computes a
value of arguments `as` at moment `m`, the operator `opOf` gives has
it, and satisfies the definition there. -/
theorem opOf_fixed {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr} {n : _root_.Nat}
    {as : List (Arg U)} {m : Moment U} {v : U} (h : fixedAt (M.bodyOf ρ x ps d) n (as, m) = some v) :
    M.opOf ρ x ps d as m = v ∧ M.den (M.bindParams ps as ++ (x, .op (M.opOf ρ x ps d)) :: ρ) d m = v := by
  have val : ∀ {n bs w}, fixedAt (M.bodyOf ρ x ps d) n bs = some w → M.opOf ρ x ps d bs.1 bs.2 = w :=
    fun hw => M.knotFn_fixed (M.fixedAt_opMean hw)
  refine ⟨val h, ?_⟩
  cases n with
  | zero => simp [fixedAt] at h
  | succ n => exact fixedAt_spec h (fun a => M.opOf ρ x ps d a.1 a.2) fun _ _ hw => val hw

/-- Where some operator satisfies `x(ps) == d`, `opOf` is one: `knotFn`
takes a function the definitions give back wherever there is one. -/
theorem opOf_fix {ρ : Scope U} {x : _root_.String} {ps : List _root_.String} {d : Expr}
    (hex : ∃ F : List (Arg U) → Exp U, ∀ as m, F as m = M.den (M.bindParams ps as ++ (x, .op F) :: ρ) d m) :
    ∀ as m, M.opOf ρ x ps d as m = M.den (M.bindParams ps as ++ (x, .op (M.opOf ρ x ps d)) :: ρ) d m := by
  obtain ⟨F, hF⟩ := hex
  have hG : ∃ G : _root_.Nat × List (Arg U) × Moment U → U, ∀ a, G a = M.knotBody (M.opMean ρ x ps d) G a := by
    refine ⟨fun a => if a.1 = 0 then F a.2.1 a.2.2 else M.default, fun a => ?_⟩
    obtain ⟨i, as, m⟩ := a
    cases i with
    | zero =>
      rw [knotBody_opMean (G := fun a => if a.1 = 0 then F a.2.1 a.2.2 else M.default) (b := (as, m))]
      simp only [bodyOf, ↓reduceIte]
      exact hF as m
    | succ i =>
      simp [knotBody, opMean, knotKinds, readOff, readOffAt, Meaning.isOp]
  intro as m
  have e := Classical.choose_spec hG (0, as, m)
  have hk : M.knotFn (M.opMean ρ x ps d) = Classical.choose hG := by
    unfold knotFn; rw [dif_pos hG]
  rw [← hk] at e
  unfold opOf
  rw [e]
  exact M.knotBody_opMean (G := M.knotFn (M.opMean ρ x ps d)) (b := (as, m))

end Model
/-! ## Functions over `Nat` that apply each other

`f_i[n \in Nat] == B_i(F, n)`, the functions a run defines, each applying
the others (`fact1[n] == fact[n]`, `fact[n] == ... fact1[n - 1]`). No
finite expansion fixes a whole function, only its applications, yet
every model has one solution of the run (`mutualNat_exists`), and any two
solutions are one (`mutualNat_unique`), where each application is of
applications below it: at a smaller `n`, or the same `n` and an earlier
position, `r` well-founded. -/

namespace Model
variable {U : Type u} {M : Model U} (h : M.Axioms)

/-- `f_j[m]` is below `f_i[n]`: `m < n`, or `m = n` and `r j i`. -/
def Calls {κ : Type v} (r : κ → κ → Prop) (j : κ) (m : _root_.Nat) (i : κ) (n : _root_.Nat) : Prop :=
  m < n ∨ (m = n ∧ r j i)

/-- The body `B i F` of `f_i`, `F j` standing for `f_j`, reads `F` only through
applications `F j [m]` below the one it gives (`Calls`). -/
def BodyBelow (M : Model U) {κ : Type v} (r : κ → κ → Prop) (B : κ → (κ → U) → U → U) : Prop :=
  ∀ i F F' n, (∀ j m, Calls r j m i n → M.fapply (F j) (M.numeral m) = M.fapply (F' j) (M.numeral m)) →
    B i F (M.numeral n) = B i F' (M.numeral n)

/-- `F` solves the run: each `f_i` is the function over `Nat` whose value at `n` is `B i F n`. -/
def SolvesNat (M : Model U) {κ : Type v} (B : κ → (κ → U) → U → U) (F : κ → U) : Prop :=
  ∀ i, F i = M.Fcn M.Nat (B i F)

theorem calls_wf {κ : Type v} {r : κ → κ → Prop} (hr : WellFounded r) :
    WellFounded fun p q : κ × _root_.Nat => Calls r p.1 p.2 q.1 q.2 := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) r) fun p : κ × _root_.Nat => (p.2, p.1)) ?_
    (InvImage.wf _ (Prod.lex (⟨(· < ·), _root_.Nat.lt_wfRel.wf⟩ : WellFoundedRelation _root_.Nat) ⟨r, hr⟩).wf)
  intro p q hpq
  rcases hpq with hlt | ⟨he, hr'⟩
  · exact Prod.Lex.left _ _ hlt
  · show Prod.Lex _ _ (p.2, p.1) (q.2, q.1)
    rw [he]; exact Prod.Lex.right _ hr'

include h in
/-- Every model has a solution of the run, by recursion on `(n, position)`. -/
theorem mutualNat_exists {κ : Type v} {r : κ → κ → Prop} (hr : WellFounded r) {B : κ → (κ → U) → U → U}
    (hB : BodyBelow M r B) : ∃ F, SolvesNat M B F := by
  classical
  let idx : U → _root_.Nat := fun n => if hn : ∃ j, n = M.numeral j then Classical.choose hn else 0
  have hidx : ∀ j, idx (M.numeral j) = j := fun j => by
    have hn : ∃ i, M.numeral j = M.numeral i := ⟨j, rfl⟩
    simp only [idx, hn, dite_true]
    exact (numeral_inj h (Classical.choose_spec hn)).symm
  have hR := calls_wf hr
  let V : κ × _root_.Nat → U := hR.fix fun q ih =>
    B q.1 (fun j => M.Fcn M.Nat fun x => if hc : Calls r j (idx x) q.1 q.2 then ih (j, idx x) hc else M.emptyset)
      (M.numeral q.2)
  have hV : ∀ q, V q = B q.1 (fun j => M.Fcn M.Nat fun x => if hc : Calls r j (idx x) q.1 q.2 then V (j, idx x) else M.emptyset)
      (M.numeral q.2) := fun q => hR.fix_eq _ q
  let F : κ → U := fun j => M.Fcn M.Nat fun x => V (j, idx x)
  have app : ∀ j m, M.fapply (F j) (M.numeral m) = V (j, m) := fun j m => by
    show M.fapply (M.Fcn M.Nat _) _ = _
    rw [Fcn_apply h (numeral_mem_Nat h m), hidx]
  refine ⟨F, fun i => Fcn_congr h fun x hx => ?_⟩
  obtain ⟨n, rfl⟩ := Nat_numeral h hx
  show V (i, idx (M.numeral n)) = _
  rw [hidx, hV]
  refine hB i _ F n fun j m hc => ?_
  rw [app, Fcn_apply h (numeral_mem_Nat h m), hidx]
  exact (dif_pos hc).symm ▸ rfl

include h in
/-- Any two solutions of the run are one, by induction on `(n, position)`: they agree on each application, so as functions. -/
theorem mutualNat_unique {κ : Type v} {r : κ → κ → Prop} (hr : WellFounded r) {B : κ → (κ → U) → U → U}
    (hB : BodyBelow M r B) {F F' : κ → U} (hF : SolvesNat M B F) (hF' : SolvesNat M B F') : F = F' := by
  have key : ∀ q : κ × _root_.Nat, M.fapply (F q.1) (M.numeral q.2) = M.fapply (F' q.1) (M.numeral q.2) := by
    intro q
    induction q using (calls_wf hr).induction with
    | _ q ih =>
      rw [hF q.1, hF' q.1, Fcn_apply h (numeral_mem_Nat h q.2), Fcn_apply h (numeral_mem_Nat h q.2)]
      exact hB q.1 F F' q.2 fun j m hc => ih (j, m) hc
  funext i
  rw [hF i, hF' i]
  refine Fcn_congr h fun x hx => ?_
  obtain ⟨n, rfl⟩ := Nat_numeral h hx
  exact hB i F F' n fun j m _ => key (j, m)

/-- Definitions that are nullary functions over `Nat` (`fact[n \in Nat] == B i F n`, the others
standing as `F`), at each moment their own run: `knotBody` reads each position's value off the
functions at its moment. -/
def NatKnot (M : Model U) (mean : Scope U → Scope U) (B : _root_.Nat → (_root_.Nat → U) → U → U) : Prop :=
  ∀ G a, M.knotBody mean G a = M.Fcn M.Nat (B a.1 fun j => G (j, [], a.2.2))

include h in
/-- Where a run's definitions are such functions, `G` solves the knot only if `G` is one: at each moment the run's
solution (`mutualNat_unique`). -/
theorem knot_unique {mean : Scope U → Scope U} {r : _root_.Nat → _root_.Nat → Prop} (hr : WellFounded r)
    {B : _root_.Nat → (_root_.Nat → U) → U → U} (hB : BodyBelow M r B) (hK : NatKnot M mean B)
    {G G' : _root_.Nat × List (Arg U) × Moment U → U}
    (hG : ∀ a, G a = M.knotBody mean G a) (hG' : ∀ a, G' a = M.knotBody mean G' a) : G = G' := by
  have fns : ∀ m, (fun j => G (j, [], m)) = fun j => G' (j, [], m) := fun m =>
    mutualNat_unique h hr hB (fun i => by rw [hG (i, [], m), hK]) (fun i => by rw [hG' (i, [], m), hK])
  funext a
  rw [hG a, hG' a, hK, hK, fns]

include h in
/-- Where a run's definitions are such functions, the knot has a solution (`mutualNat_exists`), which
`knotFn` is: no finite expansion fixes a whole function, yet they mean what the run's one solution gives. -/
theorem knotFn_solves {mean : Scope U → Scope U} {r : _root_.Nat → _root_.Nat → Prop} (hr : WellFounded r)
    {B : _root_.Nat → (_root_.Nat → U) → U → U} (hB : BodyBelow M r B) (hK : NatKnot M mean B) :
    (∀ a, M.knotFn mean a = M.knotBody mean (M.knotFn mean) a) ∧
      ∀ G, (∀ a, G a = M.knotBody mean G a) → G = M.knotFn mean := by
  classical
  have ex : ∃ G, ∀ a, G a = M.knotBody mean G a := by
    have e : ∀ _ : Moment U, ∃ F, SolvesNat M B F := fun _ => mutualNat_exists h hr hB
    let F : Moment U → _root_.Nat → U := fun m => Classical.choose (e m)
    have hF : ∀ m, SolvesNat M B (F m) := fun m => Classical.choose_spec (e m)
    refine ⟨fun a => M.Fcn M.Nat (B a.1 (F a.2.2)), fun a => ?_⟩
    rw [hK]
    have : (fun j => M.Fcn M.Nat (B j (F a.2.2))) = F a.2.2 := funext fun j => (hF a.2.2 j).symm
    simp only [this]
  have sol : ∀ a, M.knotFn mean a = M.knotBody mean (M.knotFn mean) a := by
    unfold knotFn; rw [dif_pos ex]; exact Classical.choose_spec ex
  exact ⟨sol, fun G hG => knot_unique h hr hB hK hG sol⟩

end Model

end Manyanlib.Ref.Spec
