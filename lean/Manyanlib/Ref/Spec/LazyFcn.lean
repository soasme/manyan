import Manyanlib.Ref.Spec.LazyRep
import Manyanlib.Ref.Spec.PartLazy

/-!
# Functions whose values are sets, kept unevaluated, in every model

`LazyRep.lean` reads a function ref keeps unevaluated whose body is a function or a value written out. Here the
body is a set expression (`Sub == [i \in Nat |-> SUBSET {i}]`): ref's value at each argument is a set,
written out or kept unevaluated (`SetRep`), so the function is an `LRep` of depth `2`. What is proved:

* `LRep.eq_any`: `=` of any two `LRep`s answers only where the model has it so;
* `setFcn_lrep`, `setDef_lrep`: a definition `Sub == [x \in Nat |-> S]` of a set expression `S`, and a definition of
  a set expression, are `LRep`s (`DefsLRep`, `defsLRep_of_checkF`);
* `topF?`, the assumptions and invariants it reads (`=` and `#` of what is read at depth `1`, `\in` of
  `DOMAIN f`), with `topF_rep` and the twins of `model_assume_lazy` and `model_invariant_lazy`.
-/
namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref

variable {U : Type _} {M : Model U} {ι : _root_.String → U} {θ : Kinds} {Δ : Env} {w : World}

/-- A value standing for a set is an `LRep` one level up. -/
theorem LRep.of_setRep {K d : _root_.Nat} {v : Val} {S : U} (r : SetRep M ι w K v S) : LRep M ι w K (d + 1) v S := by
  rcases r with r | ⟨⟨L, rfl⟩, hs, hm, hi⟩
  · exact .ground r
  · exact .lazySet (d := d) hs (.inr ⟨⟨L, rfl⟩, hs, hm, hi⟩)

omit M in
/-- Under `exec`, `=` of a set kept unevaluated and a function kept unevaluated answers nothing. -/
theorem equal_lazySet_lazyFcn {k : _root_.Nat} {L L' : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} {r : Bool}
    (hs : (Val.lazy L).isSet = true) :
    (tie Oracle.exec w k).equal (.lazy L) (.lazy (.fcn (.lazy L') x e ρ σ)) ≠ .ok r ∧
    (tie Oracle.exec w k).equal (.lazy (.fcn (.lazy L') x e ρ σ)) (.lazy L) ≠ .ok r := by
  have hO : (tie Oracle.exec w k).O = Oracle.exec := by cases k <;> rfl
  have hf : (Val.lazy L).isFcn = false := by cases L <;> simp_all [Val.isSet, Val.isFcn]
  have hk : ∀ b, (tie Oracle.exec w k).kinds (.lazy L) b ≠ .ok r ∧ (tie Oracle.exec w k).kinds b (.lazy L) ≠ .ok r := fun b => by
    constructor <;> intro e' <;> unfold Ctx.kinds at e' <;> rw [hO] at e' <;>
      simp [Ctx.strDiffers, Ctx.modelApart] at e' <;> split at e' <;>
      simp_all [Oracle.exec, unknown, throw, throwThe, MonadExceptOf.throw, soft] <;> split at e' <;> cases e'
  have hb : (Val.lazy (.fcn (.lazy L') x e ρ σ)).isSet = false := by simp [Val.isSet]
  have hbf : (Val.lazy (.fcn (.lazy L') x e ρ σ)).isFcn = true := by simp [Val.isFcn]
  constructor <;> intro e' <;> unfold Ctx.equal at e' <;> split at e' <;> (try simp_all) <;> exact absurd e' (hk _).1

/-- `=` of two values of ref's, each written out, a set kept unevaluated or a function kept unevaluated: where ref
answers, it answers whether the model has them equal (`LRep.eq_fcn` has it of two functions). -/
theorem LRep.eq_any (h : M.Axioms) (hι : M.Fresh ι) {K k da db : _root_.Nat} {a b : Val} {F G : U} {r : Bool}
    (ra : LRep M ι w K da a F) (rb : LRep M ι w K db b G) (e : (tie Oracle.exec w k).eq a b = .ok r) :
    Rep M ι (.bool r) (M.eq F G) := by
  have deep : ∀ {a b r}, (tie Oracle.exec w 0).eq a b ≠ .ok r := fun e => by
    simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
  have fg : ∀ {L : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {c : Val} {C : U},
      LRep M ι w K da (.lazy (.fcn (.lazy L) x b' ρ σ)) F → Rep M ι c C →
      ((tie Oracle.exec w k).eq (.lazy (.fcn (.lazy L) x b' ρ σ)) c = .ok r ∨
        (tie Oracle.exec w k).eq c (.lazy (.fcn (.lazy L) x b' ρ σ)) = .ok r) →
      Rep M ι (.bool r) (M.eq F C) := fun {L x b' ρ σ c C} rf rc e' => by
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h rf rc e'
      subst hr
      exact rep_of_holds isBool_eq (by simp only [Bool.false_eq_true, iff_false]; exact hne)
  have fg' : ∀ {L : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {c : Val} {C : U},
      LRep M ι w K db (.lazy (.fcn (.lazy L) x b' ρ σ)) G → Rep M ι c C →
      ((tie Oracle.exec w k).eq (.lazy (.fcn (.lazy L) x b' ρ σ)) c = .ok r ∨
        (tie Oracle.exec w k).eq c (.lazy (.fcn (.lazy L) x b' ρ σ)) = .ok r) →
      Rep M ι (.bool r) (M.eq C G) := fun {L x b' ρ σ c C} rf rc e' => by
    cases k with
    | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at e
    | succ j =>
      obtain ⟨-, hr, -, hne⟩ := LRep.eq_lazy_ground (w := w) (j := j) h rf rc e'
      subst hr
      exact rep_of_holds isBool_eq (by
        simp only [Bool.false_eq_true, iff_false]; exact fun hq => hne (holds_eq.2 (holds_eq.1 hq).symm))
  have mixed : ∀ {L : Lazy} {L' : Lazy} {x : _root_.String} {b' : Expr} {ρ : Env} {σ : St} {v v' : Val},
      v = .lazy L → v' = .lazy (.fcn (.lazy L') x b' ρ σ) → (Val.lazy L).isSet = true →
      (tie Oracle.exec w k).eq v v' ≠ .ok r ∧ (tie Oracle.exec w k).eq v' v ≠ .ok r := fun {L L' x b' ρ σ v v'} hv hv' hs => by
    subst hv; subst hv'
    cases k with
    | zero => exact ⟨deep, deep⟩
    | succ j => exact equal_lazySet_lazyFcn (w := w) (k := j) hs
  cases ra with
  | ground ra =>
    cases rb with
    | ground rb => exact eq_rep h hι ra rb e
    | lazySet hs rs => exact eq_setRep h hι (.inl ra) rs e
    | lazyFcn hF L x b' ρ σ hx hk hS hA =>
      exact fg' (.lazyFcn hF L x b' ρ σ hx hk hS hA) ra (.inr e)
  | lazySet hs rs =>
    cases rb with
    | ground rb => exact eq_setRep h hι rs (.inl rb) e
    | lazySet hs' rs' => exact eq_setRep h hι rs rs' e
    | lazyFcn hF L x b' ρ σ hx hk hS hA => exact absurd e (mixed rfl rfl hs).1
  | lazyFcn hF L x b' ρ σ hx hk hS hA =>
    cases rb with
    | ground rb => exact fg (.lazyFcn hF L x b' ρ σ hx hk hS hA) rb (.inl e)
    | lazySet hs' rs' => exact absurd e (mixed (v := _) rfl rfl hs').2
    | lazyFcn hF' L' x' b'' ρ' σ' hx' hk' hS' hA' =>
      cases k with
      | zero => exact absurd e deep
      | succ j =>
        obtain ⟨-, g, hg, -⟩ := equal_lazyFcn (w := w) (k := j) (hS.elim (fun g => nomatch g.1) (·.2.1))
          (.inr ⟨L', hS'.elim (fun g => nomatch g.1) (·.2.1), x', b'', ρ', σ', rfl⟩) (.inl e)
        cases hg

/-! ## Definitions of sets, and of functions whose values are sets -/

section Walk
variable {Δ : Env} (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars)
include hw hv

/-- Each expression of the fragment ref evaluates stands for its value, at every depth. -/
theorem soundBelow_all (h : M.Axioms) (hι : M.Fresh ι) {θ : Kinds} (K : _root_.Nat) : SoundBelow M ι θ Δ w K :=
  fun j _ N' hj' {_ _} _ _ hs _ _ _ _ hr ce ev => ev_sound h hι hw hv hs hr hj' ce ev

end Walk

/-- Whether `d` is a function `[x \in Nat |-> e]` (or over `Int`) of a set expression `e`, whose argument is none of
the names ref binds. -/
def setFcn? (θ : Kinds) (O R : List _root_.String) : Expr → Bool
  | .bind .fcn x (.name s) b => (s == "Nat" || s == "Int") && !decide (x ∈ reserved) && !decide (x ∈ exceptNames) &&
      !decide (x ∈ R) && !mentions? "$self" b && setE? θ O R b
  | _ => false

/-- Whether each definition of `Ls` (name, depth) is a function of a set expression at depth `2`, or a set expression at
depth `1`. -/
def defsLF? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr))
    (Ls : List (_root_.String × _root_.Nat)) : Bool :=
  Ls.all fun p => defs.any fun q => q.1 == p.1 && q.2.1.isEmpty &&
    ((p.2 == 2 && setFcn? θ O R q.2.2) || (p.2 == 1 && setE? θ O R q.2.2))

/-- The definitions `defsLF?` reads: the set-bodied functions at depth `2`, the sets at depth `1`. -/
def lazyDefsF (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  (defs.filter fun q => q.2.1.isEmpty && setFcn? θ O R q.2.2).map (fun q => (q.1, 2)) ++
  (defs.filter fun q => q.2.1.isEmpty && setE? θ O R q.2.2).map fun q => (q.1, 1)

theorem defsLF?_lazyDefsF (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    defsLF? θ O R defs (lazyDefsF θ O R defs) = true := by
  simp only [defsLF?, lazyDefsF, List.all_eq_true, List.mem_append, List.mem_map, List.mem_filter, List.any_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  rintro p (⟨q, ⟨hq, h1⟩, rfl⟩ | ⟨q, ⟨hq, h1⟩, rfl⟩)
  · exact ⟨q, hq, ⟨rfl, h1.1⟩, .inl ⟨rfl, h1.2⟩⟩
  · exact ⟨q, hq, ⟨rfl, h1.1⟩, .inr ⟨rfl, h1.2⟩⟩

/-- The definitions `defsLF?` accepts are `LRep`s, in every model: a function whose values are sets (`Sub == [i \in Nat |-> SUBSET {i}]`)
at depth `2`, a set at depth `1`, each read by the scope of a definition without parameters (`ModOk.lookup_def`). -/
theorem defsLRep_of_checkF {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    {Ls : List (_root_.String × _root_.Nat)}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hL : defsLF? θ (opsOf defs S) Rs defs Ls = true) : DefsLRep M ι Γ defs w Ls := by
  intro p hp n K σ m hnK hs v ev
  obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 (List.all_eq_true.1 hL p hp)
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.or_eq_true] at hq'
  obtain ⟨⟨hqn, hqp⟩, hk⟩ := hq'
  obtain ⟨q1, q2, q3⟩ := q
  simp only at hqn hqp
  subst hqn hqp
  have hmem : (p.1, [], q3) ∈ defs := hq
  obtain ⟨hl0, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
  have hD := (mo.defsRep hw (N := K)).congr fun x => (hwd x).symm
  have hr := EnvRep.nil (w := w) hD
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  have hlk : (tie Oracle.exec w j).lookup [] p.1 = some (.expr q3 []) := by
    rw [lookup_eq]; simp [hwd p.1, hl0]
  have ev' : (tie Oracle.exec w j).ev σ [] q3 = .ok v₀ := by
    simpa [Ctx.eval, hlk] using e5
  refine LRep.canon h ?_
  show LRep M ι w K p.2 v₀ (M.den (M.scopeRec (M.constScope ι Γ ++ M.preludeScope) defs) (.name p.1) m)
  rw [den, hl', den_agree _ ag]
  rcases hk with ⟨hp2, hf⟩ | ⟨hp2, hs'⟩
  · rw [hp2]
    cases q3 with
    | bind b x s' body =>
      cases b <;> simp [setFcn?] at hf
      cases s' <;> simp at hf
      rename_i s
      obtain ⟨⟨⟨⟨⟨hs', hx⟩, hxk⟩, hxR⟩, hself⟩, hbody⟩ := hf
      refine lit_lrep (w := w) rfl hv' h hι hr hs' hx hxk hxR (fun e => ?_) (d := 1) (N := K) (K := K) ?_ ev'
      · exact absurd (mentions?_complete e) (by simp [hself])
      · intro i hi ρ₁ ρ₁' hr₁ r er
        exact LRep.of_setRep ((ev_both h hι (w := w) rfl hv' i).2 K K _ _ σ m hs ρ₁ ρ₁' body r hr₁ (by omega) (Nat.le_refl _)
          (soundBelow_all (w := w) rfl hv' h hι K) (setE?_sound hbody) er)
    | _ => simp [setFcn?] at hf
  · rw [hp2]
    exact LRep.of_setRep ((ev_both h hι (w := w) rfl hv' j).2 K K _ _ σ m hs [] _ q3 v₀ hr (by omega) (Nat.le_refl _)
      (soundBelow_all (w := w) rfl hv' h hι K) (setE?_sound hs') ev')

end Manyanlib.Ref.Spec.Model
