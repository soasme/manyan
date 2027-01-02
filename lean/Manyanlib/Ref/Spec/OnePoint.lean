import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Sets
import Manyanlib.Ref.Spec.OpenOperand

/-!
# One-point and bounded-by-conjunct forms

TLC refuses `\E x : x = e /\ P`, `\A x : x = e => P`, `\E x : x = e`,
`CHOOSE x : x = e`, `\E x : x \in S /\ P` and `\A x : x \in S => P`: a
quantifier over all values. `Expr.onePoint` writes each as the bounded form
or the value it is, and `den_onePoint` says that it means the same in
every model (Specifying Systems §16.1: the quantifiers and `CHOOSE`, and
`\E x \in S : P` as `\E x : x \in S /\ P`). So whatever is proved of the
bounded forms is proved of these.

`e = e` and `e # e`, where `e` has a quantifier over all values, are `TRUE` and `FALSE`, and `e \/ TRUE`
and `e => TRUE` are `TRUE`, `e /\ FALSE` is `FALSE` (`Expr.openNode`, `den_openNode`): `CHOOSE` is a
function of its predicate, so the unspecified `CHOOSE x : TRUE` is equal to itself, which `ref` leaves open.
Nor is such an `e` a part of the value where it is never evaluated: in the branch of `IF` not taken, as the body of
`\A x \in {}` and `\E x \in {}`, and as an argument of a definition of the module that does not read it
(`Const(a) == 1`, `Same(a) == a = a`), where `Expr.callNode` writes `TRUE` for it. That the definition does not read
it is `IgnScope`, which `ignScope_scopeRec` says the scope of a flat module's definitions is.

`x` is a bound name, so `P` reads it as a constant: `x = e /\ P` is
`x \in {e} /\ P`, not `P` with `e` in place of `x`, which would read `x'`
as `e'`.
-/

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

theorem not_bool (A : U) : M.not A = M.TRUE ∨ M.not A = M.FALSE := by
  unfold Model.not
  by_cases h : M.holds A
  · rw [cond_pos h]; exact .inr rfl
  · rw [cond_neg h]; exact .inl rfl

theorem Ex_bool (P : U → U) : M.Ex P = M.TRUE ∨ M.Ex P = M.FALSE := by
  unfold Model.Ex
  by_cases h : M.holds (M.eq (P (M.Choice fun x => M.eq (P x) M.TRUE)) M.TRUE)
  · exact .inl h
  · exact .inr (M.eqBoolean _ _ h)

theorem All_bool (P : U → U) : M.All P = M.TRUE ∨ M.All P = M.FALSE := not_bool _

/-- `\E` over members that are alike, whatever the body, is alike. -/
theorem Ex_conj_congr {A A' : U → U} (hA : ∀ u, M.holds (A u) ↔ M.holds (A' u)) (B : U → U) :
    M.Ex (fun u => M.conj (A u) (B u)) = M.Ex (fun u => M.conj (A' u) (B u)) :=
  bool_ext (Ex_bool _) (Ex_bool _) (by
    rw [holds_Ex, holds_Ex]
    simp only [holds_conj, hA])

theorem All_imp_congr {A A' : U → U} (hA : ∀ u, M.holds (A u) ↔ M.holds (A' u)) (B : U → U) :
    M.All (fun u => M.imp (A u) (B u)) = M.All (fun u => M.imp (A' u) (B u)) :=
  bool_ext (All_bool _) (All_bool _) (by
    rw [holds_All, holds_All]
    simp only [holds_imp, hA])

/-- `\E x : x = d` -/
theorem Ex_point (d : U) : M.Ex (fun u => M.eq u d) = M.TRUE :=
  holds_Ex.2 ⟨d, M.refl d⟩

/-- `CHOOSE x : x = d` -/
theorem Choice_point (d : U) : M.Choice (fun u => M.eq u d) = d :=
  M.eq_reflection _ _ (M.chooseI (fun u => M.eq u d) d (M.refl d))


/-! ## The forms -/

end Manyanlib.Ref.Spec.Model

namespace Manyanlib.Ref

/-- The operators the forms are read by, which a scope must not bind. -/
def onePointOps : List String := ["=", "#", "/\\", "\\/", "=>", "\\in", "{}", "IF"]

/-- The mark of a quantifier over all values. -/
def Expr.isAny : Expr → Bool
  | .name "$any" => true
  | _ => false

/-- A conjunction `a /\ b /\ c` (which is `(a /\ b) /\ c`): its first
conjunct, and the others as one conjunction. -/
def Expr.lead : Expr → Expr × Option Expr
  | .op "/\\" [l, r] =>
    ((l.lead).1, some (match (l.lead).2 with | none => r | some t => .op "/\\" [t, r]))
  | e => (e, none)
termination_by e => sizeOf e
decreasing_by all_goals simp_wf <;> omega

/-- The form `e` is, written as its bounded form or its value, where its
bound name is not one `d` or `S` mentions. `CHOOSE x : x = d` is `d`, or
`LET x == d IN x` where `d` is a name, which `den` reads as an operator's
argument and an expression it is not. -/
def Expr.onePointNode : Expr → Expr
  | e@(.bind .ex x (.name "$any") body) =>
    match body.lead with
    | (.op "=" [.name y, d], t) =>
      if x == y && !(Spec.Model.allNames d).contains x then
        match t with
        | none => .bool true
        | some t => .bind .ex x (.op "{}" [d]) t
      else e
    | (.op "\\in" [.name y, S], some t) =>
      if x == y && !S.isAny && !(Spec.Model.allNames S).contains x then .bind .ex x S t else e
    | _ => e
  | e@(.bind .all x (.name "$any") (.op "=>" [.op "=" [.name y, d], p])) =>
    if x == y && !(Spec.Model.allNames d).contains x then .bind .all x (.op "{}" [d]) p else e
  | e@(.bind .all x (.name "$any") (.op "=>" [.op "\\in" [.name y, S], p])) =>
    if x == y && !S.isAny && !(Spec.Model.allNames S).contains x then .bind .all x S p else e
  | e@(.bind .choose x (.name "$any") (.op "=" [.name y, d])) =>
    if x == y && !(Spec.Model.allNames d).contains x then (if d.argLike then d else .letIn x [] d (.name x)) else e
  | e => e

/-- `e` with each of the forms written as its bounded form or its value, `T` the names of the definitions that
have a quantifier over all values (`Expr.opens`), `Ig` the operators that do not read some of their arguments
(`Expr.callNode`). -/
def Expr.onePoint (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) : Expr → Expr
  | .op o args => ((Expr.op o (args.attach.map fun ⟨a, _⟩ => a.onePoint T Ig)).callNode T Ig).openNode T
  | .bind b x s body => ((Expr.bind b x (s.onePoint T Ig) (body.onePoint T Ig)).onePointNode).emptyBound T
  | .lambda ps body => .lambda ps (body.onePoint T Ig)
  | .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint T Ig))
  | .recordSet fs => .recordSet (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint T Ig))
  | .except f us => .except (f.onePoint T Ig)
      (us.attach.map fun ⟨q, _⟩ => (q.1.attach.map fun ⟨k, _⟩ => k.onePoint T Ig, q.2.onePoint T Ig))
  | .letIn x ps d body =>
    (Expr.letIn x ps (d.onePoint T Ig) (body.onePoint (if (d.onePoint T Ig).opens T then x :: T else T) Ig)).unusedLet T
  | .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (a.1.onePoint T Ig, a.2.onePoint T Ig))
      (match other with | some o => some (o.onePoint T Ig) | none => none)
  | e => e
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ fs›; cases fe; simp at *; omega)
    | (have h1 := List.sizeOf_lt_of_mem ‹_ ∈ us›; have h2 := List.sizeOf_lt_of_mem ‹_ ∈ q.1›; cases q;
       simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ us›; cases q; simp at *; omega)
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ arms›; cases a; simp at *; omega)

theorem Expr.onePoint_op (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (o : String) (args : List Expr) :
    (Expr.op o args).onePoint T Ig = ((Expr.op o (args.map (Expr.onePoint T Ig))).callNode T Ig).openNode T := by
  rw [Expr.onePoint]; simp

theorem Expr.onePoint_bind (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (b : Binder) (x : String) (s body : Expr) :
    (Expr.bind b x s body).onePoint T Ig = ((Expr.bind b x (s.onePoint T Ig) (body.onePoint T Ig)).onePointNode).emptyBound T := by
  rw [Expr.onePoint]

theorem Expr.onePoint_record (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (fs : List (String × Expr)) :
    (Expr.record fs).onePoint T Ig = .record (fs.map fun fe => (fe.1, fe.2.onePoint T Ig)) := by
  rw [Expr.onePoint]; exact congrArg Expr.record (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint T Ig)))

theorem Expr.onePoint_recordSet (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (fs : List (String × Expr)) :
    (Expr.recordSet fs).onePoint T Ig = .recordSet (fs.map fun fe => (fe.1, fe.2.onePoint T Ig)) := by
  rw [Expr.onePoint]; exact congrArg Expr.recordSet (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint T Ig)))

theorem Expr.onePoint_except (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (f : Expr) (us : List (List Expr × Expr)) :
    (Expr.except f us).onePoint T Ig =
      .except (f.onePoint T Ig) (us.map fun q => (q.1.map (Expr.onePoint T Ig), q.2.onePoint T Ig)) := by
  rw [Expr.onePoint.eq_6]
  refine congrArg (Expr.except _) ?_
  rw [← List.attach_map_val (l := us) (f := fun q : List Expr × Expr => (q.1.map (Expr.onePoint T Ig), q.2.onePoint T Ig))]
  refine List.map_congr_left fun q _ => ?_
  rw [← List.attach_map_val (l := q.1.1) (f := Expr.onePoint T Ig)]

theorem Expr.onePoint_case (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (arms : List (Expr × Expr)) (other : Option Expr) :
    (Expr.case arms other).onePoint T Ig =
      .case (arms.map fun a => (a.1.onePoint T Ig, a.2.onePoint T Ig)) (other.map (Expr.onePoint T Ig)) := by
  have h1 := congrArg (fun l => Expr.case l (other.map (Expr.onePoint T Ig)))
    (List.attach_map_val (l := arms) (f := fun a : Expr × Expr => (a.1.onePoint T Ig, a.2.onePoint T Ig)))
  refine Eq.trans ?_ h1
  cases other
  · rw [Expr.onePoint.eq_9]; rfl
  · rw [Expr.onePoint.eq_8]; rfl

theorem Expr.onePoint_lambda (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (ps : List String) (body : Expr) :
    (Expr.lambda ps body).onePoint T Ig = .lambda ps (body.onePoint T Ig) := by
  rw [Expr.onePoint.eq_3]

theorem Expr.onePoint_letIn (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (x : String) (ps : List String) (d body : Expr) :
    (Expr.letIn x ps d body).onePoint T Ig =
      (Expr.letIn x ps (d.onePoint T Ig) (body.onePoint (if (d.onePoint T Ig).opens T then x :: T else T) Ig)).unusedLet T := by
  rw [Expr.onePoint.eq_7]

/-- The names no definition of `Ig`, nor an operator the forms are read by, is bound as. -/
def Expr.bindsOk (Ig : List (_root_.String × List _root_.Nat)) (e : Expr) : Bool :=
  e.binders.all fun y => !onePointOps.contains y && !(Ig.map (·.1)).contains y

/-- `e` with the forms written as their bounded form or value, unless a name it
binds is one of the operators they are read by, or one of `Ig`; `T` are the names of the definitions that have a
quantifier over all values. -/
def Expr.rewriteForms (e : Expr) (T : List String := []) (Ig : List (String × List Nat) := []) : Expr :=
  if e.bindsOk Ig then e.onePoint T Ig else e

/-- The positions of the parameters of `x(ps) == d` that `d` does not read once it is written with them open:
`a = a` of a parameter is `TRUE`, and reads no `a`. -/
def Expr.ignored (T : List String) (Ig : List (String × List Nat)) (ps : List String) (d : Expr) : List Nat :=
  let names := Spec.Model.allNames (d.onePoint (ps ++ T) Ig)
  (List.range ps.length).filter fun j => !names.contains (ps.getD j "")

/-- A module whose definitions have each its own name alone, and apply none of the ones after it, nor itself, and are
not named by an operator the forms are read by: what its `scopeRec` is `scopeOf` of (`scopeRec_flat`). -/
def Module.flat? : List (String × List String × Expr) → Bool
  | [] => true
  | (x, _, d) :: rest =>
    let names := Spec.Model.allNames d
    !names.contains x && !(rest.any fun q => names.contains q.1) && !onePointOps.contains x && Module.flat? rest

/-- What a definition adds to the operators before it that do not read some of their parameters
(`Expr.callNode`), as `Expr.ignored` gives them, and the definition as it is read. -/
def Module.ignStep (T : List String) (acc : List (String × List Nat) × List (String × List String × Expr))
    (q : String × List String × Expr) : List (String × List Nat) × List (String × List String × Expr) :=
  let Ig := acc.1.filter (·.1 != q.1)
  let ok := !q.2.1.isEmpty && q.1 != "$self" && q.1 != "@" &&
    q.2.1.all (fun p => !onePointOps.contains p && !(Ig.map (·.1)).contains p) && q.2.2.bindsOk Ig
  (if ok then (q.1, Expr.ignored T Ig q.2.1 q.2.2) :: Ig else Ig, acc.2 ++ [(q.1, q.2.1, q.2.2.rewriteForms T acc.1)])

/-- Each of a flat module's definitions with the operators before it that do not read some of their parameters,
and the definitions as they are read. -/
def Module.ignoring (T : List String) (defs : List (String × List String × Expr)) :
    List (String × List Nat) × List (String × List String × Expr) :=
  defs.foldl (Module.ignStep T) ([], [])

/-- `m` with the forms in its definitions and assumptions written as their bounded form or value. -/
def Module.rewriteForms (m : Module) : Module :=
  let T := m.defs.foldl (fun T q => if q.2.2.opens T then q.1 :: T else T) []
  if Module.flat? m.defs then
    let r := Module.ignoring T m.defs
    { m with defs := r.2, assumes := m.assumes.map (·.rewriteForms T r.1) }
  else
    { m with defs := m.defs.map fun q => (q.1, q.2.1, q.2.2.rewriteForms T), assumes := m.assumes.map (·.rewriteForms T) }

end Manyanlib.Ref

namespace Manyanlib.Ref.Spec.Model
open Manyanlib.Ref
variable {U : Type _} {M : Model U}

/-- A scope that binds none of the operators the forms are read by. -/
def OnePointFree (ρ : Scope U) : Prop := ∀ o ∈ onePointOps, ρ.lookup o = none

theorem OnePointFree.cons {ρ : Scope U} (h : OnePointFree ρ) {y : _root_.String} (hy : y ∉ onePointOps)
    (w : Meaning U) : OnePointFree ((y, w) :: ρ) := fun o ho => by
  have : o ≠ y := fun e => hy (e ▸ ho)
  simp only [List.lookup, beq_false_of_ne this]; exact h o ho

theorem OnePointFree.append {ρ : Scope U} (h : OnePointFree ρ) (l : Scope U) (hl : ∀ p ∈ l, p.1 ∉ onePointOps) :
    OnePointFree (l ++ ρ) := fun o ho => by
  rw [lookup_app_not (fun hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; exact hl p hp ho)]
  exact h o ho

theorem conj_assoc (A B C : U) : M.conj (M.conj A B) C = M.conj A (M.conj B C) :=
  bool_ext (conj_bool _ _) (conj_bool _ _) (by simp only [holds_conj, and_assoc])

theorem den_conj {ρ : Scope U} (hρ : OnePointFree ρ) (a b : Expr) (m : Moment U) :
    M.den ρ (.op "/\\" [a, b]) m = M.conj (M.den ρ a m) (M.den ρ b m) := by
  rw [den_prim2 (hρ _ (by simp [onePointOps]))]; rfl

theorem den_enum1 {ρ : Scope U} (hρ : OnePointFree ρ) (d : Expr) (m : Moment U) :
    M.den ρ (.op "{}" [d]) m = M.enum [M.den ρ d m] := by
  rw [den_prim1 (hρ _ (by simp [onePointOps]))]; rfl

/-- `x = d` and `x \in S`, read under the quantifier's own `x`. -/
theorem den_point_eq {ρ : Scope U} (hρ : OnePointFree ρ) {x : _root_.String} (hx : x ∉ onePointOps)
    {d : Expr} (hd : x ∉ allNames d) (u : U) (m : Moment U) :
    M.den ((x, .exp fun _ => u) :: ρ) (.op "=" [.name x, d]) m = M.eq u (M.den ρ d m) := by
  have hρ' := hρ.cons hx (.exp fun _ => u)
  rw [den_prim2 (hρ' _ (by simp [onePointOps])), den_cons_fresh hd]
  simp [prim, den, List.lookup]; rfl

theorem den_point_mem {ρ : Scope U} (hρ : OnePointFree ρ) {x : _root_.String} (hx : x ∉ onePointOps)
    {S : Expr} (hS : x ∉ allNames S) (u : U) (m : Moment U) :
    M.den ((x, .exp fun _ => u) :: ρ) (.op "\\in" [.name x, S]) m = M.mem u (M.den ρ S m) := by
  have hρ' := hρ.cons hx (.exp fun _ => u)
  rw [den_prim2 (hρ' _ (by simp [onePointOps])), den_cons_fresh hS]
  simp [prim, den, List.lookup]; rfl

/-- A conjunction read as its first conjunct and the others. -/
def _root_.Manyanlib.Ref.Expr.relead (e : Expr) : Expr :=
  match e.lead with
  | (a, none) => a
  | (a, some t) => .op "/\\" [a, t]

theorem lead_conj (l r : Expr) : (Expr.op "/\\" [l, r]).lead =
    (l.lead.1, some (match l.lead.2 with | none => r | some t => .op "/\\" [t, r])) := by
  rw [Expr.lead]

theorem lead_other (e : Expr) (h : ∀ l r, e = Expr.op "/\\" [l, r] → False) : e.lead = (e, none) := by
  rw [Expr.lead.eq_2 e h]

theorem den_lead {ρ : Scope U} (hρ : OnePointFree ρ) :
    ∀ e : Expr, M.den ρ e = M.den ρ e.relead := by
  intro e
  induction e using Expr.lead.induct with
  | case1 l r ih =>
    funext m
    unfold Expr.relead at ih ⊢
    rw [lead_conj]
    cases hl : l.lead with
    | mk a t =>
      rw [hl] at ih
      cases t with
      | none => simp only [den_conj hρ, ih]
      | some t => simp only [den_conj hρ, congrFun ih m, conj_assoc]
  | case2 e h => unfold Expr.relead; rw [lead_other e h]

theorem den_ex_any {ρ : Scope U} {x : _root_.String} {b : Expr} (m : Moment U) :
    M.den ρ (.bind .ex x (.name "$any") b) m = M.Ex fun u => M.den ((x, .exp fun _ => u) :: ρ) b m := by
  rw [den]; rfl

theorem den_all_any {ρ : Scope U} {x : _root_.String} {b : Expr} (m : Moment U) :
    M.den ρ (.bind .all x (.name "$any") b) m = M.All fun u => M.den ((x, .exp fun _ => u) :: ρ) b m := by
  rw [den]; rfl

theorem den_choose_any {ρ : Scope U} {x : _root_.String} {b : Expr} (m : Moment U) :
    M.den ρ (.bind .choose x (.name "$any") b) m = M.Choice fun u => M.den ((x, .exp fun _ => u) :: ρ) b m := by
  rw [den]; rfl

theorem den_ex_bound {ρ : Scope U} {x : _root_.String} {S b : Expr} (hS : S ≠ .name "$any") (m : Moment U) :
    M.den ρ (.bind .ex x S b) m = M.bEx (M.den ρ S m) fun u => M.den ((x, .exp fun _ => u) :: ρ) b m := by
  rw [den] <;> first | exact hS | rfl

theorem den_all_bound {ρ : Scope U} {x : _root_.String} {S b : Expr} (hS : S ≠ .name "$any") (m : Moment U) :
    M.den ρ (.bind .all x S b) m = M.bAll (M.den ρ S m) fun u => M.den ((x, .exp fun _ => u) :: ρ) b m := by
  rw [den] <;> first | exact hS | rfl
theorem den_imp {ρ : Scope U} (hρ : OnePointFree ρ) (a b : Expr) (m : Moment U) :
    M.den ρ (.op "=>" [a, b]) m = M.imp (M.den ρ a m) (M.den ρ b m) := by
  rw [den_prim2 (hρ _ (by simp [onePointOps]))]; rfl

theorem isAny_false {S : Expr} (h : S.isAny = false) : S ≠ .name "$any" := by
  rintro rfl; simp [Expr.isAny] at h

theorem mem_enum1_iff (h : M.Axioms) (D u : U) : M.holds (M.mem u (M.enum [D])) ↔ M.holds (M.eq u D) := by
  rw [holds_mem_enum h, holds_eq]; simp

theorem eq_of_isTrue {a : Expr} (h : a.isTrue = true) : a = .bool true := by
  match a, h with | .bool true, _ => rfl

theorem eq_of_isFalse {a : Expr} (h : a.isFalse = true) : a = .bool false := by
  match a, h with | .bool false, _ => rfl

theorem den_prim0 {ρ : Scope U} (hρ : OnePointFree ρ) (m : Moment U) :
    M.den ρ (.op "{}" []) m = M.enum [] := by
  rw [den, hρ "{}" (by simp [onePointOps])]; rfl

theorem den_if {ρ : Scope U} (hρ : OnePointFree ρ) (c a b : Expr) (m : Moment U) :
    M.den ρ (.op "IF" [c, a, b]) m = M.cond (M.den ρ c m) (M.den ρ a m) (M.den ρ b m) := by
  rw [den, hρ "IF" (by simp [onePointOps])]; rfl

/-- What `Expr.openNode` writes means the same in every model, in a scope that binds none of `=`, `#`, `/\`, `\/`
and `=>`. -/
theorem den_openNode {ρ : Scope U} (hρ : OnePointFree ρ) (T : List _root_.String) (e : Expr) :
    M.den ρ (e.openNode T) = M.den ρ e := by
  funext m
  unfold Expr.openNode
  split
  · next a b =>
    split
    · next hs =>
      simp only [Bool.and_eq_true] at hs
      cases Expr.eq_of_same a hs.1
      rw [den_prim2 (hρ _ (by simp [onePointOps]))]
      show M.TRUE = M.eq _ _
      rw [M.refl]
    · rfl
  · next a b =>
    split
    · next hs =>
      simp only [Bool.and_eq_true] at hs
      cases Expr.eq_of_same a hs.1
      rw [den_prim2 (hρ _ (by simp [onePointOps]))]
      show M.FALSE = M.not (M.eq _ _)
      rw [M.refl, Model.not, cond_pos rfl]
    · rfl
  · next a b =>
    split
    · next hs =>
      rw [den_prim2 (hρ _ (by simp [onePointOps]))]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with ⟨ha, -⟩ | ⟨hb, -⟩
      · rw [eq_of_isTrue ha]; show M.TRUE = M.disj M.TRUE _; rw [disj_true_left]
      · rw [eq_of_isTrue hb]; show M.TRUE = M.disj _ M.TRUE; rw [disj_true_right]
    · rfl
  · next a b =>
    split
    · next hs =>
      rw [den_prim2 (hρ _ (by simp [onePointOps]))]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with ⟨ha, -⟩ | ⟨hb, -⟩
      · rw [eq_of_isFalse ha]; show M.FALSE = M.conj M.FALSE _; rw [conj_false_left]
      · rw [eq_of_isFalse hb]; show M.FALSE = M.conj _ M.FALSE; rw [conj_false_right]
    · rfl
  · next a b =>
    split
    · next hs =>
      rw [den_prim2 (hρ _ (by simp [onePointOps]))]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
      rcases hs with ⟨ha, -⟩ | ⟨hb, -⟩
      · rw [eq_of_isFalse ha]; show M.TRUE = M.imp M.FALSE _; rw [imp_false_left]
      · rw [eq_of_isTrue hb]; show M.TRUE = M.imp _ M.TRUE; rw [imp_true_right]
    · rfl
  · next c a b =>
    split
    · next hs =>
      simp only [Bool.and_eq_true] at hs
      rw [den_if hρ, eq_of_isFalse hs.1.1, cond_neg (by simpa [den] using (M.not_holds_false : ¬ M.holds M.FALSE))]
    · split
      · next hs =>
        simp only [Bool.and_eq_true] at hs
        rw [den_if hρ, eq_of_isTrue hs.1.1, cond_pos (show M.holds (M.den ρ (.bool true) m) from rfl)]
      · rfl
  · rfl

/-- A bounded quantifier over `{}` is `TRUE` or `FALSE` whatever its body is. -/
theorem den_emptyBound (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (T : List _root_.String) (e : Expr) :
    M.den ρ (e.emptyBound T) = M.den ρ e := by
  funext m
  unfold Expr.emptyBound
  split
  · next x body =>
    split
    · next hc =>
      rw [den_all_bound (by nofun), den]
      show M.TRUE = M.bAll (M.den ρ (.op "{}" []) m) _
      rw [den_prim0 hρ]
      exact (holds_bAll.2 fun x hx => by simp [holds_mem_enum h] at hx).symm
    · rfl
  · next x body =>
    split
    · next hc =>
      rw [den_ex_bound (by nofun)]
      show M.FALSE = M.bEx (M.den ρ (.op "{}" []) m) _
      rw [den_prim0 hρ]
      exact ((Ex_bool _).resolve_left (fun hh => by
        obtain ⟨x, hx, _⟩ := holds_bEx.1 hh
        simp [holds_mem_enum h] at hx)).symm
    · rfl
  · rfl

/-- An open definition that is not used is no part of the meaning. -/
theorem den_unusedLet (ρ : Scope U) (T : List _root_.String) (e : Expr) : M.den ρ (e.unusedLet T) = M.den ρ e := by
  unfold Expr.unusedLet
  split
  · next x ps d body =>
    split
    · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hx : x ∉ allNames body := fun hm => by
        have := hc.2; rw [List.contains_iff_mem.2 hm] at this; cases this
      rw [den]; split <;> rw [den_cons_fresh hx]
    · rfl
  · rfl

theorem den_onePointNode (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (e : Expr)
    (hb : ∀ b x s body, e = .bind b x s body → x ∉ onePointOps) :
    M.den ρ e.onePointNode = M.den ρ e := by
  funext m
  unfold Expr.onePointNode
  split
  · next x body =>
    have hx : x ∉ onePointOps := hb _ _ _ _ rfl
    have hρ' := fun u : U => hρ.cons hx (.exp fun _ => u)
    split
    · next y d t hl =>
      have hbody := fun u => congrFun (den_lead (M := M) (hρ' u) body) m
      split
      · next hc =>
        simp at hc
        obtain ⟨rfl, hd⟩ := hc
        cases t with
        | none =>
          have hr : body.relead = .op "=" [.name x, d] := by unfold Expr.relead; rw [hl]
          rw [hr] at hbody
          rw [den_ex_any]
          simp only [hbody, den_point_eq hρ hx hd]
          rw [Ex_point]; rfl
        | some t =>
          have hr : body.relead = .op "/\\" [.op "=" [.name x, d], t] := by unfold Expr.relead; rw [hl]
          rw [hr] at hbody
          rw [den_ex_bound (by nofun), den_ex_any, den_enum1 hρ]
          simp only [hbody, den_conj (hρ' _), den_point_eq hρ hx hd]
          exact (Ex_conj_congr (fun u => mem_enum1_iff h _ u) _)
      · rfl
    · next y S t hl =>
      have hr : body.relead = .op "/\\" [.op "\\in" [.name y, S], t] := by unfold Expr.relead; rw [hl]
      have hbody := fun u => congrFun (den_lead (M := M) (hρ' u) body) m
      split
      · next hc =>
        simp at hc
        obtain ⟨⟨rfl, hS⟩, hS'⟩ := hc
        rw [hr] at hbody
        rw [den_ex_bound (isAny_false (by simpa using hS)), den_ex_any]
        simp only [hbody, den_conj (hρ' _), den_point_mem hρ hx hS']
        rfl
      · rfl
    · rfl
  · next x y d p =>
    have hx : x ∉ onePointOps := hb _ _ _ _ rfl
    have hρ' := fun u : U => hρ.cons hx (.exp fun _ => u)
    split
    · next hc =>
      simp at hc
      obtain ⟨rfl, hd⟩ := hc
      rw [den_all_bound (by nofun), den_all_any, den_enum1 hρ]
      simp only [den_imp (hρ' _), den_point_eq hρ hx hd]
      exact (All_imp_congr (fun u => mem_enum1_iff h _ u) _)
    · rfl
  · next x y S p =>
    have hx : x ∉ onePointOps := hb _ _ _ _ rfl
    have hρ' := fun u : U => hρ.cons hx (.exp fun _ => u)
    split
    · next hc =>
      simp at hc
      obtain ⟨⟨rfl, hS⟩, hS'⟩ := hc
      rw [den_all_bound (isAny_false (by simpa using hS)), den_all_any]
      simp only [den_imp (hρ' _), den_point_mem hρ hx hS']
      rfl
    · rfl
  · next x y d =>
    have hx : x ∉ onePointOps := hb _ _ _ _ rfl
    have hρ' := fun u : U => hρ.cons hx (.exp fun _ => u)
    split
    · next hc =>
      simp at hc
      obtain ⟨⟨rfl, -⟩, hd⟩ := hc
      rw [den_choose_any]
      simp only [den_point_eq hρ hx hd]
      rw [Choice_point]
      split
      · rfl
      · rw [den]; simp [den, List.lookup]
    · rfl
  · rfl

theorem onePoint_bool (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (b : Bool) : ((Expr.bool b).onePoint T Ig) = .bool b := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_int (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (n : _root_.Int) : ((Expr.int n).onePoint T Ig) = .int n := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_str (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (s : _root_.String) : ((Expr.str s).onePoint T Ig) = .str s := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_name (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (g : _root_.String) : ((Expr.name g).onePoint T Ig) = .name g := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem unusedLet_argLike (T : List _root_.String) (x : _root_.String) (ps : List _root_.String) (d body : Expr) :
    (Expr.unusedLet T (.letIn x ps d body)).argLike = true := by
  unfold Expr.unusedLet
  split <;> (try split) <;> simp_all [Expr.argLike]

theorem emptyBound_argLike (T : List _root_.String) (e : Expr) : (e.emptyBound T).argLike = e.argLike := by
  unfold Expr.emptyBound; split <;> (try split) <;> rfl

theorem emptyBound_ne_any (T : List _root_.String) (e : Expr) (h : e ≠ .name "$any") : e.emptyBound T ≠ .name "$any" := by
  unfold Expr.emptyBound; split <;> (try split) <;> simp_all

theorem onePoint_argLike (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (e : Expr) : (e.onePoint T Ig).argLike = e.argLike := by
  cases e with
  | bool b => rw [onePoint_bool]
  | int n => rw [onePoint_int]
  | str s => rw [onePoint_str]
  | name g => rw [onePoint_name]
  | op o args =>
    rw [Expr.onePoint_op]
    obtain ⟨args', hc⟩ := Expr.callNode_op T Ig o (args.map (Expr.onePoint T Ig))
    rw [hc]; unfold Expr.openNode; split <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]
  | lambda ps b => rw [Expr.onePoint_lambda]; rfl
  | record fs => rw [Expr.onePoint_record]; rfl
  | recordSet fs => rw [Expr.onePoint_recordSet]; rfl
  | except f us => rw [Expr.onePoint_except]; rfl
  | letIn x ps d b => rw [Expr.onePoint_letIn, unusedLet_argLike]; rfl
  | case arms o => rw [Expr.onePoint_case]; rfl
  | bind b x s body =>
    rw [Expr.onePoint_bind, emptyBound_argLike]
    unfold Expr.onePointNode
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]

theorem onePointNode_ne_any (e : Expr) (h : e ≠ .name "$any") : e.onePointNode ≠ .name "$any" := by
  intro hh
  unfold Expr.onePointNode at hh
  split at hh <;> (try split at hh) <;> (try split at hh) <;> (try split at hh) <;> simp_all [Expr.isAny, Expr.argLike]

theorem onePoint_ne_any (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) {e : Expr} (h : e ≠ .name "$any") : (e.onePoint T Ig) ≠ .name "$any" := by
  intro he
  apply h
  cases e with
  | bool b => rw [onePoint_bool] at he; cases he
  | int n => rw [onePoint_int] at he; cases he
  | str s => rw [onePoint_str] at he; cases he
  | name g => rw [onePoint_name] at he; exact he
  | op o args =>
    rw [Expr.onePoint_op] at he
    obtain ⟨args', hc⟩ := Expr.callNode_op T Ig o (args.map (Expr.onePoint T Ig))
    rw [hc] at he; unfold Expr.openNode at he
    split at he <;> (try split at he) <;> (try split at he) <;> first | (cases he; done) | simp_all [Expr.argLike]
  | lambda ps b => rw [Expr.onePoint_lambda] at he; cases he
  | record fs => rw [Expr.onePoint_record] at he; cases he
  | recordSet fs => rw [Expr.onePoint_recordSet] at he; cases he
  | except f us => rw [Expr.onePoint_except] at he; cases he
  | letIn x ps d b =>
    rw [Expr.onePoint_letIn] at he
    have := unusedLet_argLike T x ps (Expr.onePoint T Ig d) (Expr.onePoint (if (Expr.onePoint T Ig d).opens T then x :: T else T) Ig b)
    rw [he] at this; simp [Expr.argLike] at this
  | case arms o => rw [Expr.onePoint_case] at he; cases he
  | bind b x s body =>
    rw [Expr.onePoint_bind] at he
    exact absurd he (emptyBound_ne_any T _ (onePointNode_ne_any _ (by nofun)))

theorem denArgs_cons_plain {ρ : Scope U} {e : Expr} (h : e.argLike = true) (es : List Expr) :
    M.denArgs ρ (e :: es) = .exp (M.den ρ e) :: M.denArgs ρ es := by
  cases e <;> first | (simp [Expr.argLike] at h; done) | (rw [denArgs]; all_goals (intros; contradiction))

theorem denArgs_pick {T : List _root_.String} {ρ : Scope U} : ∀ {args : List Expr},
    (∀ a ∈ args, M.den ρ (a.onePoint T Ig) = M.den ρ a) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (M.bindParams ps (es.map .exp) ++ ρ) (b.onePoint T Ig) = M.den (M.bindParams ps (es.map .exp) ++ ρ) b) →
    M.denArgs ρ (args.map (Expr.onePoint T Ig)) = M.denArgs ρ args
  | [], _, _ => by rw [List.map_nil]
  | a :: args, hd, hb => by
    have ih := denArgs_pick (args := args) (fun b hb' => hd b (.tail _ hb')) (fun ps b hm => hb ps b (.tail _ hm))
    rw [List.map_cons]
    by_cases hl : a.argLike = true
    · rw [denArgs_cons_plain (by rw [onePoint_argLike]; exact hl), denArgs_cons_plain hl, ih,
        hd a (.head _)]
    · cases a with
      | name g => rw [onePoint_name]; simp only [denArgs, ih]
      | lambda ps b =>
        have := hb ps b (.head _)
        rw [Expr.onePoint_lambda]; simp only [denArgs, ih, this]
      | _ => simp [Expr.argLike] at hl

theorem bindParams_names {ps : List _root_.String} {as : List (Arg U)} :
    ∀ p ∈ M.bindParams ps as, p.1 ∈ ps := fun p hp => by
  unfold bindParams at hp
  obtain ⟨a, b⟩ := p
  exact (List.of_mem_zip hp).1

/-- An operator's meaning `g` that reads none of its arguments at the positions `I`. -/
def IgnOn (g : List (Arg U) → Exp U) (I : List _root_.Nat) : Prop :=
  ∀ l₁ l₂ : List (Arg U), l₁.length = l₂.length → (∀ j, j ∉ I → l₁[j]? = l₂[j]?) → g l₁ = g l₂

/-- A scope that binds each name of `Ig` to an operator that reads none of its arguments at the positions given. -/
def IgnScope (ρ : Scope U) (Ig : List (_root_.String × List _root_.Nat)) : Prop :=
  ∀ p ∈ Ig, p.1 ≠ "$self" ∧ p.1 ≠ "@" ∧ ∃ g, ρ.lookup p.1 = some (.op g) ∧ IgnOn g p.2

theorem IgnScope.nil {ρ : Scope U} : IgnScope ρ [] := fun _ h => by cases h

theorem IgnScope.cons {ρ : Scope U} {Ig : List (_root_.String × List _root_.Nat)} (h : IgnScope ρ Ig)
    {y : _root_.String} (hy : y ∉ Ig.map (·.1)) (w : Meaning U) : IgnScope ((y, w) :: ρ) Ig := fun p hp => by
  obtain ⟨h1, h2, g, hg, hi⟩ := h p hp
  have : p.1 ≠ y := fun e => hy (List.mem_map.2 ⟨p, hp, e⟩)
  exact ⟨h1, h2, g, by simp only [List.lookup, beq_false_of_ne this]; exact hg, hi⟩

theorem IgnScope.append {ρ : Scope U} {Ig : List (_root_.String × List _root_.Nat)} (h : IgnScope ρ Ig)
    (l : Scope U) (hl : ∀ q ∈ l, q.1 ∉ Ig.map (·.1)) : IgnScope (l ++ ρ) Ig := fun p hp => by
  obtain ⟨h1, h2, g, hg, hi⟩ := h p hp
  refine ⟨h1, h2, g, ?_, hi⟩
  rw [lookup_app_not (fun hm => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hm
    exact hl q hq (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩))]
  exact hg

theorem IgnScope.self {ρ : Scope U} {Ig : List (_root_.String × List _root_.Nat)} (h : IgnScope ρ Ig) :
    "$self" ∉ Ig.map (·.1) := fun hm => by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
  exact (h p hp).1 e

theorem IgnScope.at {ρ : Scope U} {Ig : List (_root_.String × List _root_.Nat)} (h : IgnScope ρ Ig) :
    "@" ∉ Ig.map (·.1) := fun hm => by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
  exact (h p hp).2.1 e

theorem denArgs_length (ρ : Scope U) : ∀ l : List Expr, (M.denArgs ρ l).length = l.length
  | [] => by rw [denArgs]; rfl
  | e :: l => by rw [denArgs_cons, List.length_append, denArgs_length ρ l]; cases e <;> simp [denArgs, Nat.add_comm]

/-- The argument an expression is, where it is the only one. -/
noncomputable def argOf (M : Model U) (ρ : Scope U) (e : Expr) : Arg U :=
  (M.denArgs ρ [e]).headD (.exp fun _ => M.default)

theorem denArgs_eq_map (ρ : Scope U) : ∀ l : List Expr, M.denArgs ρ l = l.map (M.argOf ρ)
  | [] => by rw [denArgs]; rfl
  | e :: l => by
    rw [denArgs_cons, denArgs_eq_map ρ l]
    have h := denArgs_length (M := M) ρ [e]
    match hd : M.denArgs ρ [e], h with
    | [a], _ => simp [argOf, hd]

/-- A call of an operator that reads none of its arguments at `I`, with `TRUE` for some of those, means the same. -/
theorem den_callNode {ρ : Scope U} {Ig : List (_root_.String × List _root_.Nat)} (hI : IgnScope ρ Ig)
    (T : List _root_.String) (e : Expr) : M.den ρ (e.callNode T Ig) = M.den ρ e := by
  funext m
  unfold Expr.callNode
  split
  · next f args =>
    split
    · next I hl =>
      obtain ⟨-, -, g, hg, hi⟩ := hI (f, I) (lookup_mem hl)
      simp only [den, hg]
      refine congrFun (hi _ _ ?_ ?_) m
      · rw [denArgs_length, denArgs_length, List.length_mapIdx]
      · intro j hj
        rw [denArgs_eq_map, denArgs_eq_map, List.getElem?_map, List.getElem?_map, List.getElem?_mapIdx]
        have hj' : j ∉ I := hj
        cases args[j]? <;> simp [hj']
    · rfl
  · rfl

theorem bindsOk_iff {Ig : List (_root_.String × List _root_.Nat)} {e : Expr} (hb : e.bindsOk Ig = true) :
    ∀ y ∈ e.binders, y ∉ onePointOps ∧ y ∉ Ig.map (·.1) := fun y hy => by
  have := List.all_eq_true.1 hb y hy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 := this.1
    rw [List.contains_iff_mem.2 hm] at h1; cases h1
  · have h2 := this.2
    rw [List.contains_iff_mem.2 hm] at h2; cases h2

/-- What the forms are rewritten as, in any expression whose binders are not the operators
they are read by, and any scope that binds none of them, means the same in every model. -/
theorem den_onePoint (h : M.Axioms) : ∀ (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat))
    (e : Expr) {ρ : Scope U}, OnePointFree ρ → IgnScope ρ Ig →
    (∀ y ∈ e.binders, y ∉ onePointOps ∧ y ∉ Ig.map (·.1)) → M.den ρ (e.onePoint T Ig) = M.den ρ e
  | T, Ig, .bool b, _, _, _, _ => by rw [onePoint_bool]
  | T, Ig, .int n, _, _, _, _ => by rw [onePoint_int]
  | T, Ig, .str s, _, _, _, _ => by rw [onePoint_str]
  | T, Ig, .name g, _, _, _, _ => by rw [onePoint_name]
  | T, Ig, .lambda ps b, _, _, _, _ => by rw [Expr.onePoint_lambda, den, den]
  | T, Ig, .op o args, ρ, hρ, hI, hb => by
    have hD : ∀ a ∈ args, M.den ρ (a.onePoint T Ig) = M.den ρ a := fun a ha => by
      have := List.sizeOf_lt_of_mem ha
      exact den_onePoint h T Ig a hρ hI fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨a, ha, hy⟩)
    have hL : ∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
        M.den (M.bindParams ps (es.map .exp) ++ ρ) (b.onePoint T Ig) = M.den (M.bindParams ps (es.map .exp) ++ ρ) b :=
      fun ps b hm es => by
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        have hps : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ Ig.map (·.1) := fun y hy => hb y (by
          simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
        exact den_onePoint h T Ig b (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1) (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2)
          fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
    have hLi : M.denList ρ (args.map (Expr.onePoint T Ig)) = M.denList ρ args := by
      rw [denList_eq, denList_eq, List.map_map]; exact List.map_congr_left hD
    rw [Expr.onePoint_op, den_openNode hρ T, den_callNode hI, den, den, denArgs_pick hD hL, hLi, List.isEmpty_map]
  | T, Ig, .bind b x s body, ρ, hρ, hI, hb => by
    have hx : x ∉ onePointOps := (hb x (by simp [Expr.binders])).1
    have hxI : x ∉ Ig.map (·.1) := (hb x (by simp [Expr.binders])).2
    have hS : M.den ρ (s.onePoint T Ig) = M.den ρ s := by
      have : sizeOf s < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h T Ig s hρ hI fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ u : U, M.den ((x, .exp fun _ => u) :: ρ) (body.onePoint T Ig) = M.den ((x, .exp fun _ => u) :: ρ) body :=
      fun u => by
        have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
        exact den_onePoint h T Ig body (hρ.cons hx _) (hI.cons hxI _) fun y hy => hb y (by simp [Expr.binders, hy])
    have hR : ∀ F u : U, M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) (body.onePoint T Ig) =
        M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body := fun F u => by
      have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h T Ig body ((hρ.cons (by simp [onePointOps]) _).cons hx _) ((hI.cons hI.self _).cons hxI _) fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_bind, den_emptyBound h hρ T, den_onePointNode h hρ _ (by
      intro b' x' s' body' he
      cases he
      exact hx)]
    cases b
    case select => rw [den, den]; simp only [hS, hB]
    all_goals
      by_cases hs : s = .name "$any"
      · subst hs
        rw [onePoint_name] at *
        conv => lhs; rw [den]
        conv => rhs; rw [den]
        simp only [hB, hR]
      · have hs' := onePoint_ne_any T Ig hs
        rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hB, hR]
  | T, Ig, .record fs, ρ, hρ, hI, hb => by
    have hF : (fs.map fun fe => (fe.1, (fe.2.onePoint T Ig))).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h T Ig fe.2 hρ hI fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_record, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | T, Ig, .recordSet fs, ρ, hρ, hI, hb => by
    have hF : (fs.map fun fe => (fe.1, (fe.2.onePoint T Ig))).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h T Ig fe.2 hρ hI fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_recordSet, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | T, Ig, .except f us, ρ, hρ, hI, hb => by
    have hf : M.den ρ (f.onePoint T Ig) = M.den ρ f := by
      have : sizeOf f < sizeOf (Expr.except f us) := by simp; omega
      exact den_onePoint h T Ig f hρ hI fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_except, den, den, denUpdates_eq, denUpdates_eq, hf, List.map_map]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    have hk : (q.1.map (Expr.onePoint T Ig)).map (M.den ρ) = q.1.map (M.den ρ) := by
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have h4 := List.sizeOf_lt_of_mem hk
      exact den_onePoint h T Ig k hρ hI fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inl ⟨k, hk, hy⟩⟩)
    have hv : ∀ old : U, M.den (("@", .exp fun _ => old) :: ρ) (q.2.onePoint T Ig) = M.den (("@", .exp fun _ => old) :: ρ) q.2 :=
      fun old => den_onePoint h T Ig q.2 (hρ.cons (by simp [onePointOps]) _) (hI.cons hI.at _) fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inr hy⟩)
    show (_, _) = (_, _)
    rw [hk]; congr 1; funext old; exact hv old
  | T, Ig, .letIn x ps d body, ρ, hρ, hI, hb => by
    have hx : x ∉ onePointOps := (hb x (by simp [Expr.binders])).1
    have hxI : x ∉ Ig.map (·.1) := (hb x (by simp [Expr.binders])).2
    have hps : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ Ig.map (·.1) := fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ m : Meaning U, M.den ((x, m) :: ρ) (body.onePoint (if (d.onePoint T Ig).opens T then x :: T else T) Ig) =
        M.den ((x, m) :: ρ) body := fun m => by
      have : sizeOf body < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h _ Ig body (hρ.cons hx m) (hI.cons hxI m) fun y hy => hb y (by simp [Expr.binders, hy])
    have hD0 : M.den ρ (d.onePoint T Ig) = M.den ρ d := by
      have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h T Ig d hρ hI fun y hy => hb y (by simp [Expr.binders, hy])
    have hD : ∀ as : List (Arg U), M.den (M.bindParams ps as ++ ρ) (d.onePoint T Ig) = M.den (M.bindParams ps as ++ ρ) d :=
      fun as => by
        have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
        exact den_onePoint h T Ig d (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1) (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2) fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_letIn, den_unusedLet, den, den]; simp only [hB, hD, hD0]
  | T, Ig, .case arms other, ρ, hρ, hI, hb => by
    have hA : (arms.map fun a => ((a.1.onePoint T Ig), (a.2.onePoint T Ig))).map (fun a => (M.den ρ a.1, M.den ρ a.2)) =
        arms.map (fun a => (M.den ρ a.1, M.den ρ a.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have := List.sizeOf_lt_of_mem hq
      show (_, _) = (_, _)
      rw [den_onePoint h T Ig q.1 hρ hI fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inl hy⟩),
          den_onePoint h T Ig q.2 hρ hI fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inr hy⟩)]
    cases other with
    | none => rw [Expr.onePoint_case, Option.map_none, den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      have ho : M.den ρ (o.onePoint T Ig) = M.den ρ o := by
        have : sizeOf o < sizeOf (Expr.case arms (some o)) := by simp; omega
        exact den_onePoint h T Ig o hρ hI fun y hy => hb y (by simp [Expr.binders, hy])
      rw [Expr.onePoint_case, Option.map_some, den, den, denArms_eq, denArms_eq, hA, ho]
termination_by T Ig e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- `den_onePoint` of any expression: the forms are written as their bounded form or value
(`Expr.rewriteForms`) with the same meaning, in every model of TLAPS's axioms and every scope
that binds none of `=`, `/\\`, `=>`, `\\in` and `{}`. -/
theorem den_rewriteForms (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (e : Expr) (T : List _root_.String := [])
    (Ig : List (_root_.String × List _root_.Nat) := []) (hI : IgnScope ρ Ig := by exact IgnScope.nil) :
    M.den ρ (e.rewriteForms T Ig) = M.den ρ e := by
  unfold Expr.rewriteForms
  split
  · next hb =>
    exact den_onePoint h T Ig e hρ hI (bindsOk_iff hb)
  · rfl


theorem lookup_bindParams_congr (ρ : Scope U) : ∀ (ps : List _root_.String) (l₁ l₂ : List (Arg U)),
    l₁.length = l₂.length → ∀ y, (∀ j : _root_.Nat, ps[j]? = some y → l₁[j]? = l₂[j]?) →
    (M.bindParams ps l₁ ++ ρ).lookup y = (M.bindParams ps l₂ ++ ρ).lookup y
  | [], l₁, l₂, _, y, _ => by simp [bindParams_nil]
  | p :: ps, [], [], _, y, _ => rfl
  | p :: ps, [], _ :: _, hl, _, _ => by simp at hl
  | p :: ps, _ :: _, [], hl, _, _ => by simp at hl
  | p :: ps, a :: as₁, b :: as₂, hl, y, h => by
    rw [bindParams_cons, bindParams_cons]
    simp only [List.cons_append, List.lookup]
    by_cases hy : y == p
    · have hyp : y = p := by simpa using hy
      have hab : a = b := by
        have := h 0 (by simp [hyp])
        simpa using this
      rw [hab, hy]
    · rw [show (y == p) = false by simpa using hy]
      exact lookup_bindParams_congr ρ ps as₁ as₂ (by simpa using hl) y fun j hj => by simpa using h (j + 1) (by simpa using hj)

/-- The operator `x(ps) == d` reads none of the parameters `Expr.ignored` gives, in a scope where the forms are read as
they are. -/
theorem ignOn_def (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) {Ig : List (_root_.String × List _root_.Nat)}
    (hI : IgnScope ρ Ig) (T : List _root_.String) (ps : List _root_.String) (d : Expr)
    (hps : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ Ig.map (·.1)) (hb : ∀ y ∈ d.binders, y ∉ onePointOps ∧ y ∉ Ig.map (·.1)) :
    IgnOn (fun as => M.den (M.bindParams ps as ++ ρ) d) (Expr.ignored T Ig ps d) := by
  intro l₁ l₂ hlen hag
  have key : ∀ l, M.den (M.bindParams ps l ++ ρ) d = M.den (M.bindParams ps l ++ ρ) (d.onePoint (ps ++ T) Ig) :=
    fun l => (den_onePoint h (ps ++ T) Ig d (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1)
      (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2) hb).symm
  simp only [key]
  refine den_agree _ fun y hy => lookup_bindParams_congr ρ ps l₁ l₂ hlen y fun j hj => hag j fun hmem => ?_
  simp only [Expr.ignored, List.mem_filter, Bool.not_eq_true'] at hmem
  have h1 := hmem.2
  rw [List.getD_eq_getElem?_getD, hj] at h1
  simp only [Option.getD_some] at h1
  rw [List.contains_iff_mem.2 (mentions_allNames hy)] at h1
  cases h1

theorem ignStep_scope (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) {T : List _root_.String}
    {acc : List (_root_.String × List _root_.Nat) × List (_root_.String × List _root_.String × Expr)}
    (hI : IgnScope ρ acc.1) (x : _root_.String) (ps : List _root_.String) (d : Expr) (hd : x ∉ allNames d) :
    IgnScope ((x, M.meaningOf ρ x ps d) :: ρ) (Module.ignStep T acc (x, ps, d)).1 := by
  have hI' : IgnScope ρ (acc.1.filter (·.1 != x)) := fun p hp => hI p (List.mem_filter.1 hp).1
  have hxI : x ∉ (acc.1.filter (·.1 != x)).map (·.1) := fun hm => by
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hm
    have := (List.mem_filter.1 hp).2
    simp [e] at this
  have base := hI'.cons hxI (M.meaningOf ρ x ps d)
  unfold Module.ignStep
  simp only
  split
  · next hok =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨⟨⟨hne, hs⟩, ha⟩, hps⟩, hbo⟩ := hok
    have hps' : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ (acc.1.filter (·.1 != x)).map (·.1) := fun y hy => by
      have := List.all_eq_true.1 hps y hy
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have h1 := this.1
        rw [List.contains_iff_mem.2 hm] at h1; cases h1
      · have h2 := this.2
        rw [List.contains_iff_mem.2 hm] at h2; cases h2
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · refine ⟨hs, ha, M.opOf ρ x ps d, ?_, ?_⟩
      · simp [List.lookup, meaningOf, hne]
      · rw [opOf_plain (.inl fun hm => hd (mentions_allNames hm))]
        exact ignOn_def h hρ hI' T ps d hps' (bindsOk_iff hbo)
    · exact base p hp
  · exact base

theorem flat_suffix : ∀ (pre : List (_root_.String × List _root_.String × Expr)) (q : _root_.String × List _root_.String × Expr)
    (post : List (_root_.String × List _root_.String × Expr)), Module.flat? (pre ++ q :: post) = true →
    Module.flat? (q :: post) = true
  | [], q, post, h => h
  | p :: pre, q, post, h => by
    obtain ⟨x, ps, d⟩ := p
    simp only [List.cons_append, Module.flat?, Bool.and_eq_true] at h
    exact flat_suffix pre q post h.2

/-- In a flat module, `scopeRec` is `scopeOf`. -/
theorem flat_scopeRec {ρ : Scope U} {defs : List (_root_.String × List _root_.String × Expr)}
    (hf : Module.flat? defs = true) : M.scopeRec ρ defs = M.scopeOf ρ defs := by
  refine scopeRec_flat fun pre q post e => ?_
  have := flat_suffix pre q post (e ▸ hf)
  obtain ⟨x, ps, d⟩ := q
  simp only [Module.flat?, Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨h1, h2⟩, _⟩, _⟩ := this
  refine ⟨fun y hy hu => ?_, fun _ hm => ?_⟩
  · have hmem := mentions_allNames hu.1
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
    have : (post.any fun q => (Spec.Model.allNames d).contains q.1) = true :=
      List.any_eq_true.2 ⟨q, hq, List.contains_iff_mem.2 (by rw [e]; exact hmem)⟩
    rw [this] at h2; cases h2
  · rw [List.contains_iff_mem.2 (mentions_allNames hm)] at h1; cases h1

theorem ignoring_scope (h : M.Axioms) : ∀ (defs : List (_root_.String × List _root_.String × Expr)) (T : List _root_.String)
    {ρ : Scope U} (acc : List (_root_.String × List _root_.Nat) × List (_root_.String × List _root_.String × Expr)),
    OnePointFree ρ → IgnScope ρ acc.1 → Module.flat? defs = true →
    IgnScope (M.scopeOf ρ defs) (defs.foldl (Module.ignStep T) acc).1
  | [], T, ρ, acc, _, hI, _ => hI
  | (x, ps, d) :: defs, T, ρ, acc, hρ, hI, hf => by
    simp only [Module.flat?, Bool.and_eq_true, Bool.not_eq_true'] at hf
    obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hf
    rw [scopeOf_cons, List.foldl_cons]
    refine ignoring_scope h defs T _ (hρ.cons (fun hm => by rw [List.contains_iff_mem.2 hm] at h3; cases h3) _)
      (ignStep_scope h hρ hI x ps d (fun hm => by rw [List.contains_iff_mem.2 hm] at h1; cases h1)) h4

/-- The scope of a flat module's definitions, above constants `κ` that bind none of the operators the forms are read
by, binds each operator `Module.ignoring` gives to one that reads none of its arguments at the positions given. -/
theorem ignScope_scopeRec (h : M.Axioms) {κ : Scope U} (hκ : OnePointFree κ) (T : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (hf : Module.flat? defs = true) :
    IgnScope (M.scopeRec κ defs) (Module.ignoring T defs).1 := by
  rw [flat_scopeRec hf]
  exact ignoring_scope h defs T ([], []) hκ IgnScope.nil hf

end Manyanlib.Ref.Spec.Model
