import Manyanlib.Ref.Spec.LazyRep
import Manyanlib.Ref.Spec.PartLazy
import Manyanlib.Ref.Spec.SetValue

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
variable (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- Each expression of the fragment ref evaluates stands for its value, at every depth. -/
theorem soundBelow_all (h : M.Axioms) (hι : M.Fresh ι) (K : _root_.Nat) : SoundBelow M ι θ Δ w K :=
  fun j _ N' hj' {_ _} _ _ hs _ _ _ _ hr ce ev => ev_sound h hι hw hv hE hs hr hj' ce ev

/-- `FcnRep.raise` with the soundness it reads, from `ev_sound`: a recursive function's `FcnRep` at a depth holds at every
greater one, from the data `EnvRep.fcn` keeps. -/
theorem FcnRep.raise_sound (h : M.Axioms) (hι : M.Fresh ι) {O R : List _root_.String} {S : Val} {x f : _root_.String} {b : Expr} {ρc : Env} {ρc' : Scope U}
    {σc : St} {mc : Moment U} {L : Val} {F : U} (hx : x ∉ reserved) (hxR : x ∉ R) (hf : f ∉ reserved)
    (hfc : θ.fcns f = false) (hfl : θ.flat = false) (cb : Core θ (f :: O) (f :: R) b) (hs : StRep M ι σc mc)
    (hLe : L = .lazy (.fcn S x (.letIn f [] (.name "$self") b) ρc σc))
    (hF : ∀ k a A r, Canon a → Rep M ι a A → (tie Oracle.exec w k).app L a = .ok r →
      Rep M ι r (M.den ((x, .exp fun _ => A) :: ("$self", .exp fun _ => F) :: ρc') (.letIn f [] (.name "$self") b) mc) →
      Rep M ι r (M.fapply F A))
    {N K : _root_.Nat} (hNK : N ≤ K) (hN : FcnRep M ι w N L F) (hrK : EnvRep M ι θ Δ w K O R ρc ρc') :
    FcnRep M ι w K L F :=
  FcnRep.raise h (fun j N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => ev_sound h hι hw hv hE hs hr hj' ce ev)
    hx hxR hf hfc hfl cb hs hLe hF hNK hN hrK

/-- `EnvRep.raise` where no operator is recursive, beside recursive functions: an environment at a depth is one at every
depth (`EnvRep.raiseFcn`, with `ev_sound`). -/
theorem EnvRep.raise_sound (h : M.Axioms) (hι : M.Fresh ι) (hrec : ∀ x, θ.recs x = false) {N O R} {ρ : Env} {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R ρ ρ') (K : _root_.Nat) : EnvRep M ι θ Δ w K O R ρ ρ' :=
  EnvRep.raiseFcn h hrec (fun j N' hj' {_ _} σ m hs ρ ρ' e v hr ce ev => ev_sound h hι hw hv hE hs hr hj' ce ev) hr K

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
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w)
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
      refine lit_lrep (w := w) rfl hv' hE h hι hr hs' hx hxk hxR (fun e => ?_) (d := 1) (N := K) (K := K) ?_ ev'
      · exact absurd (mentions?_complete e) (by simp [hself])
      · intro i hi ρ₁ ρ₁' hr₁ r er
        exact LRep.of_setRep ((ev_both h hι (w := w) rfl hv' hE i).2 K K _ _ σ m hs ρ₁ ρ₁' body r hr₁ (by omega) (Nat.le_refl _)
          (soundBelow_all (w := w) rfl hv' hE h hι K) (setE?_sound hbody) er)
    | _ => simp [setFcn?] at hf
  · rw [hp2]
    exact LRep.of_setRep ((ev_both h hι (w := w) rfl hv' hE j).2 K K _ _ σ m hs [] _ q3 v₀ hr (by omega) (Nat.le_refl _)
      (soundBelow_all (w := w) rfl hv' hE h hι K) (setE?_sound hs') ev')

/-! ## `=` and `#` of what the walk reads at depth `1`, and `\in DOMAIN` -/

/-- A function kept unevaluated is one `LazyPartRep` has. -/
theorem LRep.lazyPart {K d : _root_.Nat} {L : Lazy} {x : _root_.String} {e : Expr} {ρ : Env} {σ : St} {F : U}
    (rf : LRep M ι w K d (.lazy (.fcn (.lazy L) x e ρ σ)) F) : LazyPartRep M ι w K (.lazy (.fcn (.lazy L) x e ρ σ)) F := by
  cases rf with
  | ground rf => cases rf.1
  | lazySet hs _ => simp [Val.isSet] at hs
  | lazyFcn hF _ _ _ _ _ hx hk hS hA => exact ⟨_, _, _, _, _, rfl, hS⟩

/-- `=` or `#` of two values: what `strict` gives of them is what `eq` says. -/
theorem eqop_rep (h : M.Axioms) {k : _root_.Nat} {o : _root_.String} (ho : o = "=" ∨ o = "#") {va vb v : Val} {A B : U}
    (heq : ∀ {r : Bool}, (tie Oracle.exec w k).eq va vb = .ok r → Rep M ι (.bool r) (M.eq A B))
    (e : (tie Oracle.exec w k).strict o [va, vb] = .ok v) : Rep M ι v (M.op o [A, B]) := by
  rcases ho with rfl | rfl
  · rw [strict_eq] at e
    obtain ⟨x, ee, rfl⟩ := bool_map_ok e
    exact heq ee
  · have e' : (tie Oracle.exec w k).strict2 "#" va vb = .ok v := by rw [← e]; unfold Ctx.strict; rfl
    rw [strict2_neq] at e'
    obtain ⟨x, ee, rfl⟩ := bool_map_not_ok e'
    have := heq ee
    show Rep M ι _ (M.not _)
    exact rep_of_holds isBool_not (by rw [holds_not, holds_of_rep this]; cases x <;> simp)

/-- Whether `e` is a name of a function whose values are sets (`lazyDefsF`, depth `2`). -/
def fcnName? (Ls : List (_root_.String × _root_.Nat)) : Expr → Bool
  | .name y => Ls.any fun p => p.1 == y && p.2 == 2
  | _ => false

/-- Whether `e` is an operand the walk reads, at depth `1` or `2` (a function whose values are functions): `lazyE?`, or a
set expression. -/
def operand? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) (e : Expr) : Bool :=
  lazyE? θ O R Ls [] 1 e || lazyE? θ O R Ls [] 2 e || setE? θ O R e

/-- The function of `DOMAIN f`. -/
def domArg? : Expr → Option Expr
  | .op "DOMAIN" [f] => some f
  | _ => none

theorem domArg?_eq {b f : Expr} (h : domArg? b = some f) : b = .op "DOMAIN" [f] := by
  unfold domArg? at h
  split at h <;> simp_all

/-- What the walk reads where a verdict is asked: `a = b` and `a # b` of two operands (`operand?`), or of a name of a function
whose values are sets and a function `[x \in S |-> e]` of set expressions; `a \in DOMAIN f` and `a \notin DOMAIN f` of
an expression `a` of the fragment and a function `f` kept unevaluated. -/
def topF? (θ : Kinds) (O R : List _root_.String) (Ls : List (_root_.String × _root_.Nat)) : Expr → Bool
  | .op o [a, b] =>
    if o == "=" || o == "#" then
      (operand? θ O R Ls a && operand? θ O R Ls b) || (fcnName? Ls a && partE? θ O R b) || (partE? θ O R a && fcnName? Ls b)
    else if o == "\\in" || o == "\\notin" then
      core? θ O R a && match domArg? b with
        | some f => lazyE? θ O R Ls [] 1 f || lazyE? θ O R Ls [] 2 f
        | none => false
    else false
  | _ => false

section Walk
variable (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- The value of an operand the walk reads stands for the expression's meaning, at some depth. -/
theorem operand_lrep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)}
    {n K N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hnK : n ≤ K) (hKN : K ≤ N) {x : Expr} {v : Val} (hx : operand? θ O R Ls x = true)
    (ev : (tie Oracle.exec w n).ev σ [] x = .ok v) : ∃ d, LRep M ι w K d v (M.den ρ' x m) := by
  unfold operand? at hx
  rcases Bool.or_eq_true_iff.1 hx with hx | hx
  · rcases Bool.or_eq_true_iff.1 hx with hx | hx
    · exact ⟨1, lazyE_rep hw hv hE h hι x 1 n K N hs hr (fun p hp n σ m => hD p hp n K σ m) (.inl rfl) hnK hKN hx ev⟩
    · exact ⟨2, lazyE_rep hw hv hE h hι x 2 n K N hs hr (fun p hp n σ m => hD p hp n K σ m) (.inl rfl) hnK hKN hx ev⟩
  · exact ⟨1, LRep.of_setRep ((ev_both h hι hw hv hE n).2 N K O R σ m hs [] ρ' x v hr hnK hKN
      (soundBelow_all hw hv hE h hι K) (setE?_sound hx) ev)⟩

end Walk

/-- A name `fcnName?` reads is a function kept unevaluated: `hF` is what `defsLRep_of_checkF` has of the definitions
(`setFcn_shape`), and `hD` the definitions' `LRep`s. -/
theorem fcnName_part (h : M.Axioms) {Ls : List (_root_.String × _root_.Nat)} {j : _root_.Nat} {σ : St} {m : Moment U}
    {ρ' : Scope U} (hs : StRep M ι σ m)
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hF : ∀ p ∈ Ls, p.2 = 2 → ∀ n σ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      ∃ L x e ρ σ', v = .lazy (.fcn (.lazy L) x e ρ σ'))
    {a : Expr} (ha : fcnName? Ls a = true) {v : Val} (ev : (tie Oracle.exec w j).ev σ [] a = .ok v) :
    PartValRep M ι w j v (M.den ρ' a m) := by
  obtain ⟨y, rfl⟩ : ∃ y, a = .name y := by
    cases a <;> simp [fcnName?] at ha
    exact ⟨_, rfl⟩
  obtain ⟨p, hp, hq⟩ := List.any_eq_true.1 ha
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨rfl, h2⟩ := hq
  obtain ⟨L, x, e, ρ, σ', rfl⟩ := hF p hp h2 j σ v ev
  exact .inr (LRep.lazyPart (hD p hp j j σ m (Nat.le_refl _) hs _ ev))

section Walk
variable (hw : w.defs = Δ) (hv : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars) (hE : EnabledOk M ι θ Δ w)
include hw hv hE

/-- `a = b` and `a # b` of what `topF?` reads: where ref answers, the model has the answer. -/
theorem eqTop_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)}
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hF : ∀ p ∈ Ls, p.2 = 2 → ∀ n σ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      ∃ L x e ρ σ', v = .lazy (.fcn (.lazy L) x e ρ σ'))
    (hn : n ≤ N) {o : _root_.String} (ho2 : o = "=" ∨ o = "#") {a b : Expr} {v : Val}
    (hab : ((operand? θ O R Ls a && operand? θ O R Ls b) || (fcnName? Ls a && partE? θ O R b) ||
      (partE? θ O R a && fcnName? Ls b)) = true)
    (ev : (tie Oracle.exec w n).ev σ [] (.op o [a, b]) = .ok v) : Rep M ι v (M.den ρ' (.op o [a, b]) m) := by
  have hoc : o ∈ coreOps := by rcases ho2 with rfl | rfl <;> simp [coreOps]
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine rep_canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core hoc
  have hl : (tie Oracle.exec w j).lookup [] o = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp hoc l2]
  simp only [List.map_cons, List.map_nil]
  rw [op_eq _ hl ho2] at e5
  split at e5
  · rename_i hs'
    cases Expr.eq_of_same a hs'
    cases e5
    rcases ho2 with rfl | rfl
    · show Rep M ι _ (M.eq _ _); rw [M.refl]; exact rep_ofBool (by simp)
    · show Rep M ι _ (M.not (M.eq _ _)); rw [M.refl, not, cond_pos rfl]; exact rep_ofBool (by simp)
  rename_i hns
  replace e5 := predicate_ok e5
  rcases bothOpen_eq (operand o ((tie Oracle.exec w j).ev σ [] a)) (operand o ((tie Oracle.exec w j).ev σ [] b))
    (fun x y => do (tie Oracle.exec w j).strict o (← [x, y].mapM (tie Oracle.exec w j).force)) with e2 | ⟨why, e2⟩
  · rw [e2] at e5
    rcases ea : operand o ((tie Oracle.exec w j).ev σ [] a) with _ | va
    · rw [ea] at e5; cases e5
    rcases eb : operand o ((tie Oracle.exec w j).ev σ [] b) with _ | vb
    · rw [ea, eb] at e5; cases e5
    rw [ea, eb] at e5; simp only [bind, Except.bind] at e5
    have ea' := operand_ok_iff.1 ea
    have eb' := operand_ok_iff.1 eb
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hab
    obtain ⟨hfa, hfb, heq⟩ : (tie Oracle.exec w j).force va = pure va ∧ (tie Oracle.exec w j).force vb = pure vb ∧
        (∀ {r : Bool}, (tie Oracle.exec w j).eq va vb = .ok r →
          Rep M ι (.bool r) (M.eq (M.den ρ' a m) (M.den ρ' b m))) := by
      rcases hab with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
      · obtain ⟨_, ra⟩ := operand_lrep hw hv hE h hι (n := j) (K := j) hs hr hD (Nat.le_refl j) (by omega) ha ea'
        obtain ⟨_, rb⟩ := operand_lrep hw hv hE h hι (n := j) (K := j) hs hr hD (Nat.le_refl j) (by omega) hb eb'
        exact ⟨ra.force _, rb.force _, fun e => LRep.eq_any h hι ra rb e⟩
      · have ra := fcnName_part h hs hD hF ha ea'
        have rb := ev_part_sound h hι hw hv hE hs hr (by omega : j ≤ N) (.part (partE?_sound' hb)) eb'
        exact ⟨ra.force _, rb.force _, fun e => PartValRep.eq h hι ra rb e⟩
      · have ra := ev_part_sound h hι hw hv hE hs hr (by omega : j ≤ N) (.part (partE?_sound' ha)) ea'
        have rb := fcnName_part h hs hD hF hb eb'
        exact ⟨ra.force _, rb.force _, fun e => PartValRep.eq h hι ra rb e⟩
    simp only [List.mapM_cons, List.mapM_nil, hfa, hfb, bind, Except.bind, pure, Except.pure] at e5
    exact eqop_rep h ho2 heq e5
  · rw [e2] at e5; cases e5

/-- `DOMAIN f` of a function kept unevaluated, or written out, that `lazyE?` reads. -/
theorem domain_setRep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)}
    {n K N d : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hnK : n ≤ K) (hKN : K ≤ N) {f : Expr} {vS : Val} (hf : lazyE? θ O R Ls [] d f = true)
    (ev : (tie Oracle.exec w n).ev σ [] (.op "DOMAIN" [f]) = .ok vS) : SetRep M ι w K vS (M.DOMAIN (M.den ρ' f m)) := by
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine SetRep.canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
  have hl : (tie Oracle.exec w j).lookup [] "DOMAIN" = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  have hop : (tie Oracle.exec w j).op σ [] "DOMAIN" [f] = Ctx.op.strictOp (tie Oracle.exec w j) σ [] "DOMAIN" [f] := by
    unfold Ctx.op; rw [hl]; rfl
  rw [hop] at e5
  have rf : ∀ vf, (tie Oracle.exec w j).ev σ [] f = .ok vf → LRep M ι w K d vf (M.den ρ' f m) := fun vf ef =>
    lazyE_rep hw hv hE h hι f d j K N hs hr (fun p hp n σ m => hD p hp n K σ m) (.inl rfl) (by omega) hKN hf ef
  obtain ⟨vs, e2, e3⟩ := strictOp_vals (by decide) e5 fun b hb vb eb => by
    simp only [List.mem_singleton] at hb; subst hb
    exact (rf vb eb).force _
  obtain ⟨vf, ef, rfl⟩ := mapM_one e2
  have e4 : (tie Oracle.exec w j).strict1 "DOMAIN" vf = .ok v₀ := by rw [← e3]; unfold Ctx.strict; rfl
  exact LRep.domain h (rf vf ef) e4

/-- `a \in DOMAIN f` and `a \notin DOMAIN f` of an expression `a` of the fragment and a function `lazyE?` reads. -/
theorem inTop_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)}
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hn : n ≤ N) {o : _root_.String} (ho : o = "\\in" ∨ o = "\\notin") {a f : Expr} {v : Val}
    (ha : core? θ O R a = true) (hf : lazyE? θ O R Ls [] 1 f = true ∨ lazyE? θ O R Ls [] 2 f = true)
    (ev : (tie Oracle.exec w n).ev σ [] (.op o [a, .op "DOMAIN" [f]]) = .ok v) :
    Rep M ι v (M.den ρ' (.op o [a, .op "DOMAIN" [f]]) m) := by
  have hoc : o ∈ coreOps := by rcases ho with rfl | rfl <;> simp [coreOps]
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  refine rep_canon h ?_
  have ⟨l1, l2⟩ := hr.lookup_core hoc
  have hl : (tie Oracle.exec w j).lookup [] o = none := by rw [lookup_eq, hw, l1]
  simp only [Ctx.eval] at e5
  rw [den_coreOp hoc l2]
  simp only [List.map_cons, List.map_nil]
  rcases op_shape (tie Oracle.exec w j) (σ := σ) (args := [a, .op "DOMAIN" [f]]) hl hoc with
    e1 | ⟨_, _, _, h', -⟩ | ⟨_, _, h', -⟩ | ⟨_, _, h', -⟩
  rotate_left
  · rcases ho with rfl | rfl <;> exact absurd h' (by decide)
  · rcases ho with rfl | rfl <;> rcases h' with h' | h' <;> exact absurd h' (by decide)
  · rcases ho with rfl | rfl <;> rcases h' with h' | h' | h' <;> exact absurd h' (by decide)
  rw [e1] at e5
  have rS : ∀ vS, (tie Oracle.exec w j).ev σ [] (.op "DOMAIN" [f]) = .ok vS →
      SetRep M ι w j vS (M.DOMAIN (M.den ρ' f m)) := fun vS eS => by
    rcases hf with hf | hf
    · exact domain_setRep hw hv hE h hι hs hr hD (Nat.le_refl _) (by omega) hf eS
    · exact domain_setRep hw hv hE h hι hs hr hD (Nat.le_refl _) (by omega) hf eS
  obtain ⟨vs, e2, e3⟩ := strictOp_vals (by rcases ho with rfl | rfl <;> decide) e5 fun b hb vb eb => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact force_ground _ (ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) eb).1
    · exact (rS vb eb).force _
  obtain ⟨va, vS, ea, eS, rfl⟩ := mapM_two e2
  obtain ⟨ga, wa, ea'⟩ := ev_sound h hι hw hv hE hs hr (by omega) (core?_sound ha) ea
  have mS := (rS vS eS).memRep h hι
  have hd : M.den ρ' (.op "DOMAIN" [f]) m = M.DOMAIN (M.den ρ' f m) := by
    have ⟨_, l2D⟩ := hr.lookup_core (show "DOMAIN" ∈ coreOps by decide)
    rw [den_coreOp (show "DOMAIN" ∈ coreOps by decide) l2D]; rfl
  rw [hd]
  rcases ho with rfl | rfl
  · rw [strict_in] at e3
    obtain ⟨b, eb, rfl⟩ := bool_map_ok e3
    refine rep_of_holds (isBool_mem h) ?_
    show M.holds (M.mem _ _) ↔ _
    rw [ea']; exact (mS j (Nat.le_refl _) va b ga wa eb).symm
  · rw [strict_notin] at e3
    rcases eb : (tie Oracle.exec w j).mem va vS with _ | b
    · rw [eb] at e3; cases e3
    rw [eb] at e3; cases e3
    refine rep_of_holds isBool_not ?_
    show M.holds (M.not (M.mem _ _)) ↔ _
    rw [holds_not, ea', ← mS j (Nat.le_refl _) va b ga wa eb]; cases b <;> simp

/-- Where ref evaluates an expression `topF?` reads, its value is what the model has: in every model. -/
theorem topF_rep (h : M.Axioms) (hι : M.Fresh ι) {Ls : List (_root_.String × _root_.Nat)}
    {n N : _root_.Nat} {O R : List _root_.String} {σ : St} {m : Moment U} (hs : StRep M ι σ m) {ρ' : Scope U}
    (hr : EnvRep M ι θ Δ w N O R [] ρ')
    (hD : ∀ p ∈ Ls, ∀ n K σ m, n ≤ K → StRep M ι σ m → ∀ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      LRep M ι w K p.2 v (M.den ρ' (.name p.1) m))
    (hF : ∀ p ∈ Ls, p.2 = 2 → ∀ n σ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      ∃ L x e ρ σ', v = .lazy (.fcn (.lazy L) x e ρ σ'))
    (hn : n ≤ N) {e : Expr} {v : Val} (ht : topF? θ O R Ls e = true)
    (ev : (tie Oracle.exec w n).ev σ [] e = .ok v) : Rep M ι v (M.den ρ' e m) := by
  match e, ht with
  | .op o [a, b], ht =>
    unfold topF? at ht
    by_cases ho : (o == "=" || o == "#") = true
    · simp only [ho, ↓reduceIte] at ht
      simp only [Bool.or_eq_true, beq_iff_eq] at ho
      exact eqTop_rep hw hv hE h hι hs hr hD hF hn ho ht ev
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at ht
      by_cases ho' : (o == "\\in" || o == "\\notin") = true
      · simp only [ho', ↓reduceIte, Bool.and_eq_true] at ht
        simp only [Bool.or_eq_true, beq_iff_eq] at ho'
        obtain ⟨ha, hb⟩ := ht
        cases hf : domArg? b with
        | none => rw [hf] at hb; cases hb
        | some f =>
          rw [hf] at hb
          cases domArg?_eq hf
          exact inTop_rep hw hv hE h hι hs hr hD hn ho' ha (by simpa using hb) ev
      · simp [ho'] at ht
  | .bool _, ht | .int _, ht | .str _, ht | .name _, ht | .op _ [], ht | .op _ [_], ht | .op _ (_ :: _ :: _ :: _), ht
  | .record _, ht | .bind .., ht | .letIn .., ht | .except .., ht | .lambda .., ht => simp [topF?] at ht

end Walk

/-- A definition `defsLF?` reads at depth `2` is, where ref evaluates its name, a function kept unevaluated. -/
theorem setFcn_shape {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    {Ls : List (_root_.String × _root_.Nat)}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w)
    (hL : defsLF? θ (opsOf defs S) Rs defs Ls = true) :
    ∀ p ∈ Ls, p.2 = 2 → ∀ n σ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      ∃ L x e ρ σ', v = .lazy (.fcn (.lazy L) x e ρ σ') := by
  intro p hp h2 n σ v ev
  obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 (List.all_eq_true.1 hL p hp)
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Bool.or_eq_true] at hq'
  obtain ⟨⟨hqn, hqp⟩, hk⟩ := hq'
  obtain ⟨q1, q2, q3⟩ := q
  simp only at hqn hqp
  subst hqn hqp
  have hf : setFcn? θ (opsOf defs S) Rs q3 = true := by
    rcases hk with ⟨-, hf⟩ | ⟨hp1, -⟩
    · exact hf
    · omega
  have hmem : (p.1, [], q3) ∈ defs := hq
  obtain ⟨hl0, -⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
  have hD := (mo.defsRep hw (N := n)).congr fun x => (hwd x).symm
  have hr := EnvRep.nil (w := w) hD
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  obtain ⟨j, v₀, rfl, e5, rfl⟩ := ev_eval ev
  have hlk : (tie Oracle.exec w j).lookup [] p.1 = some (.expr q3 []) := by
    rw [lookup_eq]; simp [hwd p.1, hl0]
  have ev' : (tie Oracle.exec w j).ev σ [] q3 = .ok v₀ := by
    simpa [Ctx.eval, hlk] using e5
  cases q3 with
  | bind b x s' body =>
    cases b <;> simp [setFcn?] at hf
    cases s' <;> simp at hf
    rename_i s
    obtain ⟨⟨⟨⟨⟨hs', hx⟩, hxk⟩, hxR⟩, hself⟩, hbody⟩ := hf
    obtain ⟨i, v₁, rfl, e6, rfl⟩ := ev_eval ev'
    simp only [Ctx.eval] at e6
    obtain ⟨S', eS, e6⟩ := bind_ok e6
    obtain ⟨S₀, es, ef⟩ := bind_ok eS
    obtain ⟨L, rfl, -, rS⟩ := ev_builtin (w := w) rfl hv' hE h hι hr hs' es (m := M.moment ι [] [])
    rw [(rS 0).force] at ef; cases ef
    cases binder_fcn_lazy e6
    exact ⟨L, x, body, [], σ, by unfold Val.canon; unfold Val.canon; rfl⟩
  | _ => simp [setFcn?] at hf

/-! ## The headlines -/

/-- The definitions the walk reads: `lazyDefs` of `LazyRep.lean`, and the functions of sets and the sets (`lazyDefsF`). -/
def lazyDefsAll (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) :
    List (_root_.String × _root_.Nat) :=
  lazyDefs θ O R defs ++ lazyDefsF θ O R defs

/-- The definitions `lazyDefsAll` has are `LRep`s, and those at depth `2` functions kept unevaluated. -/
theorem defsAll {Γ : List (_root_.String × Val)}
    {defs : List (_root_.String × List _root_.String × Expr)} {vars S Rs : List _root_.String}
    (h : M.Axioms) (hι : M.Fresh ι) (mo : ModOk θ Γ defs vars S Rs) (hw : ∀ p ∈ Γ, M.Wf ι p.2)
    (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars) (hE : EnabledOk M ι θ w.defs w) :
    DefsLRep M ι Γ defs w (lazyDefsAll θ (opsOf defs S) Rs defs) ∧
    ∀ p ∈ lazyDefsAll θ (opsOf defs S) Rs defs, p.2 = 2 → ∀ n σ v, (tie Oracle.exec w n).ev σ [] (.name p.1) = .ok v →
      ∃ L x e ρ σ', v = .lazy (.fcn (.lazy L) x e ρ σ') := by
  have h1 := defsLRep_of_check (Ls := lazyDefs θ (opsOf defs S) Rs defs) h hι mo hw hwd hwv hE (defsL?_lazyDefs θ _ Rs _)
  have h2 := defsLRep_of_checkF (Ls := lazyDefsF θ (opsOf defs S) Rs defs) h hι mo hw hwd hwv hE (defsLF?_lazyDefsF θ _ Rs _)
  refine ⟨fun p hp => (List.mem_append.1 hp).elim (h1 p) (h2 p), fun p hp h2' => ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · simp only [lazyDefs, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    omega
  · exact setFcn_shape h hι mo hw hwd hwv hE (defsLF?_lazyDefsF θ _ Rs _) p hp h2'

universe u in
/-- Where `ref model` finds an assumption of a module TRUE or FALSE, of such a configuration, and the checkers find
the module of the fragment and the assumption one `topF?` reads (`=` and `#` of a function whose values are sets,
`\in DOMAIN`), so does every model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_assume_lazyF {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    {a : Expr} (ha : topF? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (lazyDefsAll θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order)) a = true)
    {n : _root_.Nat} {b : Bool} (ev : ((tie Oracle.exec w n).ev .empty [] a >>= asBool) = .ok b) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) a (M.moment ι [] [])) ↔ b = true) := by
  intro V M hM ι hι
  have hΓw := (modOk?_sound hok).wf hM hι
  obtain ⟨hv, hwd⟩ := mkWorld_defs h3 hsub hw hord
  obtain ⟨v, ev, eb⟩ := bind_ok ev
  cases asBool_ok eb
  have mo := modOk?_sound hok
  obtain ⟨hD, hF⟩ := defsAll (w := w) hM hι mo hΓw hwd hv (enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2)
  have hr := EnvRep.nil (N := n) (w := w) ((mo.defsRep hΓw).congr fun x => (hwd x).symm)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hv]; exact mo.hv
  exact holds_of_rep (topF_rep (w := w) rfl hv' (enabledOk_blind rfl (mkWorld_blind hw).1 (mkWorld_blind hw).2) hM hι (stRep_state (vars := m.vars) fun _ h => by cases h) hr hD hF
    (Nat.le_refl _) ha ev)

/-- Whether an invariant is one `topF?` reads, or a name for one. -/
def invF? (θ : Kinds) (O R : List _root_.String) (defs : List (_root_.String × List _root_.String × Expr)) (e : Expr) : Bool :=
  topF? θ O R (lazyDefsAll θ O R defs) e || match e with
  | .name y => match defs.lookup y with
    | some ([], d) => topF? θ O R (lazyDefsAll θ O R defs) d
    | _ => false
  | _ => false


universe u in
/-- Where ref finds an invariant `invF?` accepts TRUE or FALSE at a state, every model does, as `invariant_den` has it
of `InvE`. -/
theorem invariant_den_lazyF {M : Model U} {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hM : M.Axioms) {ι : _root_.String → U} (hι : M.Fresh ι) (hE : EnabledOk M ι θ w.defs w)
    (hΓw : ∀ q ∈ Γ, M.Wf ι q.2)
    {s : State} (hs : StateOk M ι vars s) {e : Expr}
    (hinv : invF? θ (opsOf defs S) Rs defs e = true)
    {b : Bool} (ev : Ref.holds md.c s none [] e = .ok b) :
    M.holds (M.sem (M.constScope ι Γ) defs e (M.moment ι s s)) ↔ b = true := by
  unfold Ref.holds at ev
  rw [hc] at ev
  obtain ⟨va, ea, eb⟩ := bind_ok ev
  cases asBool_ok eb
  obtain ⟨hD, hF⟩ := defsAll (w := w) hM hι mo hΓw hwd hwv hE
  have hr := EnvRep.nil (N := n) (w := w) ((mo.defsRep hΓw).congr fun x => (hwd x).symm)
  have hv' : ∀ x ∈ ["BOOLEAN", "Nat", "Int", "STRING"], x ∉ w.vars := by rw [hwv]; exact mo.hv
  have key : ∀ d k, k ≤ n → topF? θ (opsOf defs S) Rs (lazyDefsAll θ (opsOf defs S) Rs defs) d = true →
      (tie Oracle.exec w k).ev (.mk s none false) [] d = .ok (.bool b) →
      M.sem (M.constScope ι Γ) defs d (M.moment ι s s) = if b then M.TRUE else M.FALSE := fun d k hk hd ev' => by
    have := topF_rep (w := w) rfl hv' hE hM hι (stRep_state hs) hr hD hF hk hd ev'
    unfold Model.sem
    rw [this.2.2, ofVal_bool]
  suffices hh : M.sem (M.constScope ι Γ) defs e (M.moment ι s s) = if b then M.TRUE else M.FALSE by
    rw [hh]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; exact not_holds_false
    · simp only [↓reduceIte, iff_true]; rfl
  unfold invF? at hinv
  simp only [Bool.or_eq_true] at hinv
  rcases hinv with hl | hl
  · exact key e n (Nat.le_refl _) hl ea
  · cases e with
    | name y =>
      simp only at hl
      split at hl
      · rename_i d hq
        have hmem := mem_of_lookup hq
        obtain ⟨hl0, Δ₀, hl', ag⟩ := mo.lookup_def (M := M) hmem (M.constScope ι Γ ++ M.preludeScope)
        cases n with
        | zero => simp [tie, unknown, throw, throwThe, MonadExceptOf.throw] at ea
        | succ m =>
          rw [tie_ev] at ea
          obtain ⟨v, ev', hv⟩ := map_ok ea
          have hlk : (tie Oracle.exec w m).lookup [] y = some (.expr d []) := by
            rw [lookup_eq]; simp [hwd y, hl0]
          have ev'' : (tie Oracle.exec w m).ev (.mk s none false) [] d = .ok v := by
            simpa [Ctx.eval, hlk] using ev'
          cases canon_bool hv.symm
          unfold Model.sem
          rw [den, hl', den_agree _ ag]
          exact key d m (by omega) hl ev''
      · cases hl
    | _ => cases hl

universe u in
/-- `invariant_holds` of an invariant `invF?` accepts (functions kept unevaluated, applied, `EXCEPT`ed, compared), where
`invariant_den_lazyF` stands for `invariant_den`. -/
theorem invariant_holds_lazyF {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x)
    (hwv : w.vars = vars) (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hk : ∀ e ∈ md.constraints, InvE θ (opsOf defs S) Rs defs e) (hak : ∀ e ∈ md.actionConstraints, InvE θ (opsOf defs S) Rs defs e)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invF? θ (opsOf defs S) Rs defs e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (∀ q ∈ Γ, M.Wf ι q.2) → ∀ b : _root_.Nat → _root_.String → V, modelInit M ι Γ defs vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι Γ defs vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι Γ) defs e ⟨b k, b k, false⟩) := by
  obtain ⟨init, outside, hin, hall⟩ := Model.check_invariant_holds h hxe hx
  intro V M hM ι hι hΓw b hb0 hbs k
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨hkM, hakM⟩ := constraints_den mo hc hwd hwv hst hen hd₀ hv₀ hst₀ hen₀ hk hak hM hι hE hΓw
  obtain ⟨s, hrs, hok, hbk⟩ := behavior_reached mo hc hwd hwv hu hi hb hin (fun s hs => (hall s hs).2) hM hι hE hΓw hkM hakM hb0 hbs k
  rw [hbk]
  exact (invariant_den_lazyF mo hc hwd hwv hM hι hE hΓw hok hinv (hall s hrs).1).2 rfl

universe u in
/-- Where `ref model` reports an invariant of a module not violated, of
such a configuration and the checkers find the
module and what `ref model` checks of it of the fragment, the invariant
holds at every state of every behavior of the specification, in every
model of TLAPS's axioms where the constants are as ref has them. -/
theorem model_invariant_lazyF {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {r} (h : md.check = .ok r) {x e} (hxe : (x, e) ∈ md.invariants)
    (hinv : invF? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) (hx : ∀ d, (x, d) ∉ r.invariants) :
    ∀ (V : Type u) (M : Model V), M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      ∀ b : _root_.Nat → _root_.String → V,
      modelInit M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b 0) →
      (∀ i, b (i + 1) = b i ∨ modelStep M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars md (b i) (b (i + 1))) →
      ∀ k, M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e ⟨b k, b k, false⟩) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, hd''.symm, hv''.symm, rfl, hen₁⟩
  exact fun V M hM ι hι => invariant_holds_lazyF (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm rfl hen₁ hk hak hi hb h hxe
    hinv hx V M hM ι hι ((modOk?_sound hok).wf hM hι)


universe u in
/-- Where `ref model` reports an invariant violated, of invariants `invF?` accepts, a run of the specification ends at a state
the invariant is false of, in every model where the module's constants and the run's states are as ref has them
(`invariant_violated`, with `invariant_den_lazyF` for `invariant_den`). -/
theorem invariant_violated_lazyF {Γ : List (_root_.String × Val)} {defs : List (_root_.String × List _root_.String × Expr)}
    {vars S Rs : List _root_.String} (mo : ModOk θ Γ defs vars S Rs) {md : Ref.Model} {w : World} {n : _root_.Nat}
    (hc : md.c = tie Oracle.exec w n) (hwd : ∀ x, w.defs.lookup x = (modWorld Γ defs vars).defs.lookup x) (hwv : w.vars = vars)
    (hu : md.univ = none)
    (hst : w.states = none) {w₀ : World} {k₀ : _root_.Nat} (hen : w.enabled = some (enabledAt (tie Oracle.exec w₀ k₀)) ∧ w.cdot = some (cdotBy (tie Oracle.exec w₀ k₀)))
    (hd₀ : w₀.defs = w.defs) (hv₀ : w₀.vars = w.vars) (hst₀ : w₀.states = none) (hen₀ : w₀.enabled = none ∧ w₀.cdot = none)
    (hi : ∀ f ∈ md.init, ∃ e pos, f = .atom (e, []) pos ∧ Core θ (opsOf defs S) Rs e)
    (hb : BoxOk θ (opsOf defs S) Rs md w)
    {x d} (h : md.ReportsInvariant x d) (he : ∀ e, (x, e) ∈ md.invariants → invF? θ (opsOf defs S) Rs defs e = true) :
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
  have hE := hb.enabledOk hM hι (by rw [hwv]; exact mo.hv)
  obtain ⟨ok, hinit, hstep⟩ := run_sound mo hc hwd hwv hu hi hb his h0 hs V M hM ι hι hΓw
    fun i hik q hq => (run_ok mo hc hwd hwv hu hi hb his h0 hs hM hι hE hΓw i hik q hq).2.2
  refine ⟨hinit, hstep, ?_⟩
  intro hh
  exact absurd ((invariant_den_lazyF mo hc hwd hwv hM hι hE hΓw (ok k (Nat.le_refl _)) (he _ hxe) hf).1 hh) Bool.false_ne_true

universe u in
/-- Where `ref model` reports an invariant violated, of a module and an invariant `invF?` accepts (functions whose values are sets,
`\in DOMAIN`), a run of the specification ends at a state the invariant is false of, in every model of TLAPS's axioms
where the constants are as ref has them: the violated half of `model_invariant_lazyF`. -/
theorem model_invariant_violated_lazyF {m : Module} {cfg : Config} (h3 : cfg.rows = [])
    (hsub : cfg.allSubsts.all (fun p => !decide (p.2 ∈ cfg.allConsts.map (·.1)) && decide (p.2 ∈ m.defs.map (·.1))) = true)
    {w : World} (hw : mkWorld m cfg = .ok w) {md : Ref.Model} (hmd : mkModel m cfg none = .ok md)
    {order S Rs : List _root_.String}
    (hord : (substDefs cfg.allSubsts m.defs ++ m.defs).all
      (fun q => decide (q.1 ∈ order) || decide (q.1 ∈ cfg.allConsts.map (·.1))) = true)
    (hok : modOk? θ (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) m.vars S Rs = true)
    (hspec : specOk? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md = true)
    {x d} (h : md.ReportsInvariant x d) (hinv : ∀ e, (x, e) ∈ md.invariants → invF? θ (opsOf (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) S) Rs
      (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e = true) :
    ∃ e, (x, e) ∈ md.invariants ∧ ∃ (k : _root_.Nat) (p : _root_.Nat → State), ∀ (V : Type u) (M : Model V),
      M.Axioms → ∀ ι : _root_.String → V, M.Fresh ι →
      (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).init (p 0) ∧
      (∀ i < k, (specSys M ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length)
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) md).step (p i) (p (i + 1))) ∧
      ¬ M.holds (M.sem (M.constScope ι (constsOf w.defs (substDefs cfg.allSubsts m.defs ++ m.defs).length))
        (reorder (substDefs cfg.allSubsts m.defs ++ m.defs) order) e (M.moment ι (p k) (p k))) := by
  obtain ⟨w', n, hc, hv, hu, hwd⟩ := model_world h3 hsub hw hmd hord
  obtain ⟨w₁, w'', -, hc'', hd'', hv'', -, hst, hen, hen₁⟩ := mkModel_ctx hmd
  obtain rfl : w' = w'' := by simpa [tie_w] using congrArg Ctx.w (hc.symm.trans hc'')
  obtain ⟨-, hi, hbA, hhA, hk, hak⟩ := specOk?_sound hspec
  have hb := BoxOk.mk hbA hhA hst ⟨_, _, hen, hd''.symm, hv''.symm, rfl, hen₁⟩
  obtain ⟨e, hxe, k, p, hp⟩ := invariant_violated_lazyF (modOk?_sound hok) hc hwd hv hu hst hen hd''.symm hv''.symm rfl hen₁ hi hb h hinv
  exact ⟨e, hxe, k, p, fun V M hM ι hι => hp V M hM ι hι ((modOk?_sound hok).wf hM hι)⟩

end Manyanlib.Ref.Spec.Model
