import Manyanlib.Ref.Spec.FcnLazy
import Manyanlib.Ref.Spec.PartRep

/-!
# A whole function ref keeps unevaluated, in every model

`[i \in Nat |-> SUBSET {i}]` is a function whose values are sets, over a set ref keeps unevaluated:
ref gives `.lazy (.fcn ..)` and does not look at the body. `FcnLazy.lean` has it where the body is of
`Core` (`LazyFcnRep`); here the body is a set expression, so no value of the function is known to be
one `Rep` has. What ref says of such a function, compared with another, needs only its domain:
`=` answers `FALSE` of a function written out, whose domain is finite (`PartValRep.eq`), and of two
kept unevaluated nothing.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref Manyanlib.Ref.Ctx

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {w : World} {K : _root_.Nat}

/-- `v` is a function ref keeps unevaluated, standing for `F`: its domain is `F`'s, as a set kept
unevaluated. -/
def LazyPartRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (F : U) : Prop :=
  ∃ L x e ρ σ, v = .lazy (.fcn (.lazy L) x e ρ σ) ∧ SetRep M ι w K (.lazy L) (M.DOMAIN F)

/-- A function of ref's whose values may be kept unevaluated: written out (`PartRep`), or kept so. -/
def PartValRep (M : Model U) (ι : _root_.String → U) (w : World) (K : _root_.Nat) (v : Val) (F : U) : Prop :=
  PartRep M ι w K v F ∨ LazyPartRep M ι w K v F

/-- A function kept unevaluated over an infinite set is not one written out, whose domain is finite. -/
theorem LazyPartRep.ne_part (h : M.Axioms) {v : Val} {F G : U} {L : Lazy} {x : _root_.String} {e : Expr} {ρ : Env}
    {σ : St} (hv : v = .lazy (.fcn (.lazy L) x e ρ σ)) (rf : LazyPartRep M ι w K v F) (hL : L.infinite = true)
    {g : List (Val × Val)} (rg : PartRep M ι w K (.fcn g) G) : ¬ M.holds (M.eq F G) := by
  intro hq
  obtain ⟨L', x', e', ρ', σ', hv', hS⟩ := rf
  cases hv.symm.trans hv'
  have hi := SetRep.infinite hS hL
  obtain ⟨g', hg', -, -, -, hd, -⟩ := rg
  rw [holds_eq.1 hq, hd] at hi
  exact not_infinite_enum h _ hi

/-- A function ref has, kept unevaluated or not, in canonical form. -/
theorem PartValRep.canon (h : M.Axioms) {v : Val} {F : U} (rf : PartValRep M ι w K v F) :
    PartValRep M ι w K v.canon F := by
  rcases rf with rf | ⟨L, x, e, ρ, σ, rfl, hS⟩
  · exact .inl (rf.canon h)
  · have hc : (Val.lazy (Lazy.fcn (Val.lazy L) x e ρ σ)).canon = .lazy (Lazy.fcn (Val.lazy L) x e ρ σ) := by
      unfold Val.canon; rfl
    rw [hc]; exact .inr ⟨L, x, e, ρ, σ, rfl, hS⟩

/-- Such a function is not enumerated by `force`. -/
theorem PartValRep.force {v : Val} {F : U} (rf : PartValRep M ι w K v F) (c : Ctx) : c.force v = pure v := by
  rcases rf with rf | ⟨L, x, e, ρ, σ, rfl, -⟩
  · exact rf.force c
  · simp [Ctx.force]

/-- Where nothing is kept unevaluated, it is `Rep`. -/
theorem PartValRep.rep (h : M.Axioms) {v : Val} {F : U} (rf : PartValRep M ι w K v F) (gv : Ground v) : Rep M ι v F := by
  rcases rf with rf | ⟨L, x, e, ρ, σ, rfl, -⟩
  · exact rf.rep h gv
  · cases gv

/-- Where `=` answers of two such functions, it answers whether they are one: of one kept
unevaluated over an infinite set and one written out, that they are not; of two kept unevaluated,
nothing. -/
theorem PartValRep.eq (h : M.Axioms) (hι : M.Fresh ι) {k : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : PartValRep M ι w K a F) (rb : PartValRep M ι w K b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  rcases ra with ra | ra <;> rcases rb with rb | rb
  · exact PartRep.eq h hι ra rb e
  all_goals cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j => ?_
  · obtain ⟨L, x, b', ρ, σ, rfl, hS⟩ := id rb
    obtain ⟨g, rfl, -, gk, -⟩ := id ra
    obtain ⟨hr, g', hg, hL⟩ := equal_lazyFcn (w := w) (k := j) (x := x) (e := b') (ρ := ρ) (σ := σ) (b := .fcn g)
      (hS.elim (fun g => nomatch g.1) (·.2.1)) (.inl gk) (.inr e)
    subst hr
    refine rep_of_holds isBool_eq ?_
    simp only [Bool.false_eq_true, iff_false]
    exact fun hq => LazyPartRep.ne_part h rfl ⟨L, x, b', ρ, σ, rfl, hS⟩ hL ra (holds_eq.2 (holds_eq.1 hq).symm)
  · obtain ⟨L, x, b', ρ, σ, rfl, hS⟩ := id ra
    obtain ⟨g, rfl, -, gk, -⟩ := id rb
    obtain ⟨hr, g', hg, hL⟩ := equal_lazyFcn (w := w) (k := j) (x := x) (e := b') (ρ := ρ) (σ := σ) (b := .fcn g)
      (hS.elim (fun g => nomatch g.1) (·.2.1)) (.inl gk) (.inl e)
    subst hr
    refine rep_of_holds isBool_eq ?_
    simp only [Bool.false_eq_true, iff_false]
    exact fun hq => LazyPartRep.ne_part h rfl ⟨L, x, b', ρ, σ, rfl, hS⟩ hL rb (holds_eq.2 (holds_eq.1 hq))
  · obtain ⟨L, x, b', ρ, σ, rfl, hS⟩ := id ra
    obtain ⟨L', x', b'', ρ', σ', rfl, hS'⟩ := id rb
    obtain ⟨-, g, hg, -⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
      (.inr ⟨L', hS'.elim (fun g => nomatch g.1) (·.2.1), x', b'', ρ', σ', rfl⟩) (.inl e)
    cases hg

end Manyanlib.Ref.Spec.Model
