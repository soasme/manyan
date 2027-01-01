import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.Sets

/-!
# One-point and bounded-by-conjunct forms

TLC refuses `\E x : x = e /\ P`, `\A x : x = e => P`, `\E x : x = e`,
`CHOOSE x : x = e`, `\E x : x \in S /\ P` and `\A x : x \in S => P`: a
quantifier over all values. `Expr.onePoint` writes each as the bounded form
or the value it is, and `den_onePoint` says that it means the same in
every model (Specifying Systems §16.1: the quantifiers and `CHOOSE`, and
`\E x \in S : P` as `\E x : x \in S /\ P`). So whatever is proved of the
bounded forms is proved of these.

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
def onePointOps : List String := ["=", "/\\", "=>", "\\in", "{}"]

/-- `den` reads an operator's argument by its shape where it is a name or
a `LAMBDA`. -/
def Expr.argLike : Expr → Bool
  | .name _ | .lambda .. => false
  | _ => true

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

/-- `LET x(p1, ..., pn) == b IN x(a1, ..., an)` as `LET p1 == a1 IN ... LET pn == an IN b`. -/
def Expr.letCall : List String → List Expr → Expr → Expr
  | p :: ps, a :: as, b => .letIn p [] a (Expr.letCall ps as b)
  | _, _, b => b

/-- A function over all of `Nat`, `Int` or `STRING`, which ref keeps unevaluated. -/
def Expr.infFcn : Expr → Bool
  | .bind .fcn _ (.name s) _ => s == "Nat" || s == "Int" || s == "STRING"
  | _ => false

/-- Whether the call `x(args)` of `LET x(ps) == b IN ...` is read as the `LET`s of the parameters: each
argument is one `den` reads as an expression and mentions no parameter, and one is a function over all of
`Nat`, `Int` or `STRING`. -/
def Expr.callOk (ps : List String) (args : List Expr) : Bool :=
  !ps.isEmpty && ps.length == args.length &&
    args.all (fun a => a.argLike && ps.all fun p => !(Spec.Model.allNames a).contains p) && args.any Expr.infFcn

/-- `e` with each call `x(args)` along its operators' arguments (each one `den` reads as an expression)
that `callOk` accepts written as `Expr.letCall`. -/
def Expr.pushCall (x : String) (ps : List String) (b : Expr) : Expr → Expr
  | .op y args =>
    if y == x then (if Expr.callOk ps args then Expr.letCall ps args b else .op y args)
    else if args.all Expr.argLike then .op y (args.attach.map fun ⟨a, _⟩ => Expr.pushCall x ps b a) else .op y args
  | e => e
termination_by e => sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ args›
  simp; omega

/-- Whether `LET x(ps) == b IN e` is `e'`, the `LET` gone: `b` does not apply `x`, and `e'` does not. -/
def Expr.inlinable (x : String) (ps : List String) (b e' : Expr) : Bool :=
  !ps.isEmpty && decide ps.Nodup && !mentions? x b && !(Spec.Model.allNames e').contains x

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
  | e@(.letIn x ps b body) =>
    if Expr.inlinable x ps b (Expr.pushCall x ps b body) && (Spec.Model.allNames body).contains x
    then Expr.pushCall x ps b body else e
  | e => e

/-- `e` with each of the forms written as its bounded form or its value. -/
def Expr.onePoint : Expr → Expr
  | .op o args => .op o (args.attach.map fun ⟨a, _⟩ => a.onePoint)
  | .bind b x s body => (Expr.bind b x s.onePoint body.onePoint).onePointNode
  | .lambda ps body => .lambda ps body.onePoint
  | .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint))
  | .recordSet fs => .recordSet (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint))
  | .except f us => .except f.onePoint
      (us.attach.map fun ⟨q, _⟩ => (q.1.attach.map fun ⟨k, _⟩ => k.onePoint, q.2.onePoint))
  | .letIn x ps d body => (Expr.letIn x ps d.onePoint body.onePoint).onePointNode
  | .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (a.1.onePoint, a.2.onePoint))
      (match other with | some o => some o.onePoint | none => none)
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

theorem Expr.onePoint_op (o : String) (args : List Expr) :
    (Expr.op o args).onePoint = .op o (args.map Expr.onePoint) := by
  rw [Expr.onePoint]; simp

theorem Expr.onePoint_bind (b : Binder) (x : String) (s body : Expr) :
    (Expr.bind b x s body).onePoint = (Expr.bind b x s.onePoint body.onePoint).onePointNode := by
  rw [Expr.onePoint]

theorem Expr.onePoint_record (fs : List (String × Expr)) :
    (Expr.record fs).onePoint = .record (fs.map fun fe => (fe.1, fe.2.onePoint)) := by
  rw [Expr.onePoint]; exact congrArg Expr.record (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint)))

theorem Expr.onePoint_recordSet (fs : List (String × Expr)) :
    (Expr.recordSet fs).onePoint = .recordSet (fs.map fun fe => (fe.1, fe.2.onePoint)) := by
  rw [Expr.onePoint]; exact congrArg Expr.recordSet (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint)))

theorem Expr.onePoint_except (f : Expr) (us : List (List Expr × Expr)) :
    (Expr.except f us).onePoint =
      .except f.onePoint (us.map fun q => (q.1.map Expr.onePoint, q.2.onePoint)) := by
  rw [Expr.onePoint.eq_6]
  refine congrArg (Expr.except _) ?_
  rw [← List.attach_map_val (l := us) (f := fun q : List Expr × Expr => (q.1.map Expr.onePoint, q.2.onePoint))]
  refine List.map_congr_left fun q _ => ?_
  rw [← List.attach_map_val (l := q.1.1) (f := Expr.onePoint)]

theorem Expr.onePoint_case (arms : List (Expr × Expr)) (other : Option Expr) :
    (Expr.case arms other).onePoint =
      .case (arms.map fun a => (a.1.onePoint, a.2.onePoint)) (other.map Expr.onePoint) := by
  have h1 := congrArg (fun l => Expr.case l (other.map Expr.onePoint))
    (List.attach_map_val (l := arms) (f := fun a : Expr × Expr => (a.1.onePoint, a.2.onePoint)))
  refine Eq.trans ?_ h1
  cases other
  · rw [Expr.onePoint.eq_9]; rfl
  · rw [Expr.onePoint.eq_8]; rfl

theorem Expr.onePoint_lambda (ps : List String) (body : Expr) :
    (Expr.lambda ps body).onePoint = .lambda ps body.onePoint := by
  rw [Expr.onePoint.eq_3]

theorem Expr.onePoint_letIn (x : String) (ps : List String) (d body : Expr) :
    (Expr.letIn x ps d body).onePoint = (Expr.letIn x ps d.onePoint body.onePoint).onePointNode := by
  rw [Expr.onePoint.eq_7]

theorem Expr.pushCall_other (x : String) (ps : List String) (b : Expr) (e : Expr)
    (h : ∀ y args, e ≠ .op y args) : Expr.pushCall x ps b e = e := by
  rw [Expr.pushCall]; intro y args hc; exact h y args hc

theorem Expr.pushCall_op (x : String) (ps : List String) (b : Expr) (y : String) (args : List Expr) :
    Expr.pushCall x ps b (.op y args) =
      if y == x then (if Expr.callOk ps args then Expr.letCall ps args b else .op y args)
      else if args.all Expr.argLike then .op y (args.map (Expr.pushCall x ps b)) else .op y args := by
  rw [Expr.pushCall]; simp

/-- `e` with the forms written as their bounded form or value, unless a name it
binds is one of the operators they are read by. -/
def Expr.rewriteForms (e : Expr) : Expr :=
  if e.binders.all (!onePointOps.contains ·) then e.onePoint else e

/-- `m` with the forms in its definitions and assumptions written as their bounded form or value. -/
def Module.rewriteForms (m : Module) : Module :=
  { m with defs := m.defs.map fun q => (q.1, q.2.1, q.2.2.rewriteForms), assumes := m.assumes.map Expr.rewriteForms }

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

/-- The prelude binds none of the operators the forms are read by. -/
theorem onePointFree_prelude : OnePointFree (M.preludeScope : Scope U) := fun o ho => by
  apply preludeScope_none
  simp [onePointOps, prelude] at ho ⊢
  rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide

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

theorem denArgs_cons_plain {ρ : Scope U} {e : Expr} (h : e.argLike = true) (es : List Expr) :
    M.denArgs ρ (e :: es) = .exp (M.den ρ e) :: M.denArgs ρ es := by
  cases e <;> first | (simp [Expr.argLike] at h; done) | (rw [denArgs]; all_goals (intros; contradiction))

theorem denArgs_plain {ρ : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, a.argLike = true) →
    M.denArgs ρ args = args.map fun a => .exp (M.den ρ a)
  | [], _ => by simp [denArgs]
  | a :: args, h => by
    rw [denArgs_cons_plain (h a (.head _)), denArgs_plain (fun b hb => h b (.tail _ hb))]; rfl

theorem den_letCall : ∀ (ps : List _root_.String) (args : List Expr) (b : Expr) (ρ : Scope U),
    args.length = ps.length → ps.Nodup → (∀ a ∈ args, ∀ p ∈ ps, p ∉ allNames a) →
    M.den ρ (Expr.letCall ps args b) = M.den (M.bindParams ps (args.map fun a => .exp (M.den ρ a)) ++ ρ) b
  | [], [], b, ρ, _, _, _ => by simp [Expr.letCall, bindParams]
  | p :: ps, a :: args, b, ρ, hl, hnd, hf => by
    have hl' : args.length = ps.length := by simpa using hl
    obtain ⟨hp, hnd'⟩ := List.nodup_cons.1 hnd
    have ih := den_letCall ps args b ((p, .exp (M.den ρ a)) :: ρ) hl' hnd' (fun a' ha' q hq => hf a' (.tail _ ha') q (.tail _ hq))
    rw [Expr.letCall, den]
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [ih]
    have he : (args.map fun a' => Arg.exp (M.den ((p, Meaning.exp (M.den ρ a)) :: ρ) a')) = args.map fun a' => Arg.exp (M.den ρ a') :=
      List.map_congr_left fun a' ha' => by rw [den_cons_fresh (hf a' (.tail _ ha') p (.head _))]
    rw [he, List.map_cons, bindParams_cons_exp]
    rw [List.cons_append]
    refine den_agree _ fun z _ => ?_
    by_cases hz : z ∈ ps
    · have hk : z ∈ (M.bindParams ps (List.map (fun a => Arg.exp (M.den ρ a)) args)).map (·.1) := by
        rw [bindParams_keys]; exact hz
      have hzp : (z == p) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hp hz
      rw [lookup_app_mem hk, List.lookup, hzp]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [lookup_app_mem hk]
    · have hk : z ∉ (M.bindParams ps (List.map (fun a => Arg.exp (M.den ρ a)) args)).map (·.1) := by
        rw [bindParams_keys]; exact hz
      rw [lookup_app_not hk, List.lookup, List.lookup, lookup_app_not hk]
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

theorem letCall_argLike {ps : List _root_.String} {args : List Expr} {b : Expr} (hne : ps.isEmpty = false)
    (hl : ps.length = args.length) : (Expr.letCall ps args b).argLike = true := by
  cases ps with
  | nil => simp at hne
  | cons p ps =>
    cases args with
    | nil => simp at hl
    | cons a args => rfl

theorem pushCall_argLike {x : _root_.String} {ps : List _root_.String} {b : Expr} {e : Expr} (h : e.argLike = true) :
    (Expr.pushCall x ps b e).argLike = true := by
  cases e with
  | op y args =>
    rw [Expr.pushCall_op]
    split
    · split
      · next hc =>
        simp only [Expr.callOk, Bool.and_eq_true, beq_iff_eq] at hc
        exact letCall_argLike (by simpa using hc.1.1.1) hc.1.1.2
      · rfl
    · split <;> rfl
  | _ => rw [Expr.pushCall_other _ _ _ _ (by intros; nofun)]; exact h


theorem den_pushCall {x : _root_.String} {ps : List _root_.String} {b : Expr} {ρ₀ ρ₁ : Scope U}
    (hF : ρ₁.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) b))
    (hag : ∀ z, Mentions z b → ρ₀.lookup z = ρ₁.lookup z) (hnd : ps.Nodup) :
    ∀ e : Expr, M.den ρ₁ (Expr.pushCall x ps b e) = M.den ρ₁ e
  | .op y args => by
    rw [Expr.pushCall_op]
    by_cases hy : y = x
    · subst hy
      rw [if_pos (beq_self_eq_true _)]
      by_cases hc : Expr.callOk ps args = true
      · rw [if_pos hc]
        simp only [Expr.callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hne, hl⟩, hargs⟩, -⟩ := hc
        have hfresh : ∀ a ∈ args, a.argLike = true ∧ ∀ p ∈ ps, p ∉ allNames a := fun a ha => by
          have := hargs a ha
          refine ⟨this.1, fun q hq hm => ?_⟩
          have := this.2 q hq; rw [List.contains_iff_mem.2 hm] at this; cases this
        rw [den_letCall ps args b ρ₁ hl.symm hnd (fun a ha p hp => (hfresh a ha).2 p hp)]
        conv => rhs; rw [den]
        simp only [hF]
        rw [denArgs_plain (fun a ha => (hfresh a ha).1)]
        refine den_agree _ fun z hz => ?_
        by_cases hk : z ∈ ps
        · have hk' : z ∈ (M.bindParams ps (args.map fun a => .exp (M.den ρ₁ a))).map (·.1) := by
            rw [bindParams_keys]; exact hk
          rw [lookup_app_mem hk', lookup_app_mem hk']
        · have hk' : z ∉ (M.bindParams ps (args.map fun a => .exp (M.den ρ₁ a))).map (·.1) := by
            rw [bindParams_keys]; exact hk
          rw [lookup_app_not hk', lookup_app_not hk']
          exact (hag z hz).symm
      · rw [if_neg hc]
    · rw [if_neg (by simpa using hy)]
      by_cases hA : args.all Expr.argLike = true
      · rw [if_pos hA]
        simp only [List.all_eq_true] at hA
        have hD : ∀ a ∈ args, M.den ρ₁ (Expr.pushCall x ps b a) = M.den ρ₁ a := fun a ha => by
          have := List.sizeOf_lt_of_mem ha
          exact den_pushCall hF hag hnd a
        have hA' : ∀ a ∈ args.map (Expr.pushCall x ps b), a.argLike = true := fun a ha => by
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
          exact pushCall_argLike (hA a' ha')
        rw [den, den, denArgs_plain hA', denArgs_plain hA, List.map_map, denList_eq, denList_eq, List.map_map,
          List.isEmpty_map]
        have e1 : args.map ((fun a => Arg.exp (M.den ρ₁ a)) ∘ Expr.pushCall x ps b) = args.map (fun a => Arg.exp (M.den ρ₁ a)) :=
          List.map_congr_left fun a ha => by simp only [Function.comp, hD a ha]
        have e2 : args.map (M.den ρ₁ ∘ Expr.pushCall x ps b) = args.map (M.den ρ₁) :=
          List.map_congr_left fun a ha => by simp only [Function.comp, hD a ha]
        simp only [e1, e2]
      · rw [if_neg hA]
  | .bool _ | .int _ | .str _ | .name _ | .lambda .. | .bind .. | .record _ | .recordSet _ | .except .. | .letIn ..
  | .case .. => by rw [Expr.pushCall_other _ _ _ _ (by intros; nofun)]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

theorem inlinable_not_contains {x : _root_.String} {ps : List _root_.String} {b e' : Expr}
    (h : Expr.inlinable x ps b e' = true) : (allNames e').contains x = false := by
  simp only [Expr.inlinable, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem pushCall_inl_argLike {x : _root_.String} {ps : List _root_.String} {b body : Expr}
    (h : Expr.inlinable x ps b (Expr.pushCall x ps b body) = true) (h1 : x ∈ allNames body) :
    (Expr.pushCall x ps b body).argLike = true := by
  have h2 := inlinable_not_contains h
  cases body with
  | op y args => exact pushCall_argLike rfl
  | _ =>
    rw [Expr.pushCall_other _ _ _ _ (by intros; nofun), List.contains_iff_mem.2 h1] at h2
    cases h2

/-- `LET x(ps) == b IN e` is `e` with the calls of `x` read as `LET`s of the parameters, where that leaves none. -/
theorem den_letPush {x : _root_.String} {ps : List _root_.String} {b e : Expr}
    (h : Expr.inlinable x ps b (Expr.pushCall x ps b e) = true) (ρ : Scope U) :
    M.den ρ (.letIn x ps b e) = M.den ρ (Expr.pushCall x ps b e) := by
  have hx := inlinable_not_contains h
  simp only [Expr.inlinable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hne, hnd⟩, hm⟩, -⟩ := h
  have hxb : ¬ Mentions x b := fun hm' => by rw [mentions?_complete hm'] at hm; cases hm
  have hag : ∀ z, Mentions z b → ρ.lookup z = ((x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρ) b) :: ρ).lookup z :=
    fun z hz => by
      have : (z == x) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hxb hz
      simp [List.lookup, this]
  have key := den_pushCall (M := M) (x := x) (ps := ps) (b := b) (ρ₀ := ρ)
    (ρ₁ := (x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρ) b) :: ρ) (by simp [List.lookup]) hag hnd e
  rw [den, if_neg (by simpa using hne), ← key]
  exact den_cons_fresh (by simpa [List.contains_iff_mem] using hx)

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
  · next x ps b body =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      exact (congrFun (den_letPush hc.1 ρ) m).symm
    · rfl
  · rfl

theorem onePoint_bool (b : Bool) : (Expr.bool b).onePoint = .bool b := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_int (n : _root_.Int) : (Expr.int n).onePoint = .int n := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_str (s : _root_.String) : (Expr.str s).onePoint = .str s := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_name (g : _root_.String) : (Expr.name g).onePoint = .name g := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_argLike (e : Expr) : e.onePoint.argLike = e.argLike := by
  cases e with
  | bool b => rw [onePoint_bool]
  | int n => rw [onePoint_int]
  | str s => rw [onePoint_str]
  | name g => rw [onePoint_name]
  | op o args => rw [Expr.onePoint_op]; rfl
  | lambda ps b => rw [Expr.onePoint_lambda]; rfl
  | record fs => rw [Expr.onePoint_record]; rfl
  | recordSet fs => rw [Expr.onePoint_recordSet]; rfl
  | except f us => rw [Expr.onePoint_except]; rfl
  | letIn x ps d b =>
    rw [Expr.onePoint_letIn]
    unfold Expr.onePointNode
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]
    all_goals first | rfl | (rename_i hc; exact pushCall_inl_argLike hc.1 hc.2)
  | case arms o => rw [Expr.onePoint_case]; rfl
  | bind b x s body =>
    rw [Expr.onePoint_bind]
    unfold Expr.onePointNode
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]

theorem onePointNode_letIn (x : _root_.String) (ps : List _root_.String) (b body : Expr) :
    (Expr.letIn x ps b body).onePointNode =
      if Expr.inlinable x ps b (Expr.pushCall x ps b body) && (Spec.Model.allNames body).contains x
      then Expr.pushCall x ps b body else .letIn x ps b body := rfl

theorem onePointNode_ne_any (e : Expr) (h : e ≠ .name "$any") : e.onePointNode ≠ .name "$any" := by
  intro hh
  cases e with
  | letIn x ps b body =>
    rw [onePointNode_letIn] at hh
    split at hh
    · next hc =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
      have := pushCall_inl_argLike hc.1 hc.2
      rw [hh] at this; cases this
    · cases hh
  | _ =>
    unfold Expr.onePointNode at hh
    split at hh <;> (try split at hh) <;> (try split at hh) <;> (try split at hh) <;> simp_all [Expr.isAny, Expr.argLike]

theorem onePoint_ne_any {e : Expr} (h : e ≠ .name "$any") : e.onePoint ≠ .name "$any" := by
  intro he
  apply h
  cases e with
  | bool b => rw [onePoint_bool] at he; cases he
  | int n => rw [onePoint_int] at he; cases he
  | str s => rw [onePoint_str] at he; cases he
  | name g => rw [onePoint_name] at he; exact he
  | op o args => rw [Expr.onePoint_op] at he; cases he
  | lambda ps b => rw [Expr.onePoint_lambda] at he; cases he
  | record fs => rw [Expr.onePoint_record] at he; cases he
  | recordSet fs => rw [Expr.onePoint_recordSet] at he; cases he
  | except f us => rw [Expr.onePoint_except] at he; cases he
  | letIn x ps d b => rw [Expr.onePoint_letIn] at he; exact absurd he (onePointNode_ne_any _ (by nofun))
  | case arms o => rw [Expr.onePoint_case] at he; cases he
  | bind b x s body =>
    rw [Expr.onePoint_bind] at he
    exact absurd he (onePointNode_ne_any _ (by nofun))

theorem denArgs_pick {ρ : Scope U} : ∀ {args : List Expr},
    (∀ a ∈ args, M.den ρ a.onePoint = M.den ρ a) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (M.bindParams ps (es.map .exp) ++ ρ) b.onePoint = M.den (M.bindParams ps (es.map .exp) ++ ρ) b) →
    M.denArgs ρ (args.map Expr.onePoint) = M.denArgs ρ args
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

/-- What the forms are rewritten as, in any expression whose binders are not the operators
they are read by, and any scope that binds none of them, means the same in every model. -/
theorem den_onePoint (h : M.Axioms) : ∀ (e : Expr) {ρ : Scope U}, OnePointFree ρ →
    (∀ y ∈ e.binders, y ∉ onePointOps) → M.den ρ e.onePoint = M.den ρ e
  | .bool b, _, _, _ => by rw [onePoint_bool]
  | .int n, _, _, _ => by rw [onePoint_int]
  | .str s, _, _, _ => by rw [onePoint_str]
  | .name g, _, _, _ => by rw [onePoint_name]
  | .lambda ps b, _, _, _ => by rw [Expr.onePoint_lambda, den, den]
  | .op o args, ρ, hρ, hb => by
    have hD : ∀ a ∈ args, M.den ρ a.onePoint = M.den ρ a := fun a ha => by
      have := List.sizeOf_lt_of_mem ha
      exact den_onePoint h a hρ fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨a, ha, hy⟩)
    have hL : ∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
        M.den (M.bindParams ps (es.map .exp) ++ ρ) b.onePoint = M.den (M.bindParams ps (es.map .exp) ++ ρ) b :=
      fun ps b hm es => by
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        have hps : ∀ y ∈ ps, y ∉ onePointOps := fun y hy => hb y (by
          simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
        exact den_onePoint h b (hρ.append _ fun p hp => hps _ (bindParams_names p hp))
          fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
    have hLi : M.denList ρ (args.map Expr.onePoint) = M.denList ρ args := by
      rw [denList_eq, denList_eq, List.map_map]; exact List.map_congr_left hD
    rw [Expr.onePoint_op, den, den, denArgs_pick hD hL, hLi, List.isEmpty_map]
  | .bind b x s body, ρ, hρ, hb => by
    have hx : x ∉ onePointOps := hb x (by simp [Expr.binders])
    have hS : M.den ρ s.onePoint = M.den ρ s := by
      have : sizeOf s < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h s hρ fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ u : U, M.den ((x, .exp fun _ => u) :: ρ) body.onePoint = M.den ((x, .exp fun _ => u) :: ρ) body :=
      fun u => by
        have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
        exact den_onePoint h body (hρ.cons hx _) fun y hy => hb y (by simp [Expr.binders, hy])
    have hR : ∀ F u : U, M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body.onePoint =
        M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body := fun F u => by
      have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h body ((hρ.cons (by simp [onePointOps]) _).cons hx _) fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_bind, den_onePointNode h hρ _ (by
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
      · have hs' := onePoint_ne_any hs
        rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hB, hR]
  | .record fs, ρ, hρ, hb => by
    have hF : (fs.map fun fe => (fe.1, fe.2.onePoint)).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h fe.2 hρ fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_record, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | .recordSet fs, ρ, hρ, hb => by
    have hF : (fs.map fun fe => (fe.1, fe.2.onePoint)).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h fe.2 hρ fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_recordSet, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | .except f us, ρ, hρ, hb => by
    have hf : M.den ρ f.onePoint = M.den ρ f := by
      have : sizeOf f < sizeOf (Expr.except f us) := by simp; omega
      exact den_onePoint h f hρ fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_except, den, den, denUpdates_eq, denUpdates_eq, hf, List.map_map]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    have hk : (q.1.map Expr.onePoint).map (M.den ρ) = q.1.map (M.den ρ) := by
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have h4 := List.sizeOf_lt_of_mem hk
      exact den_onePoint h k hρ fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inl ⟨k, hk, hy⟩⟩)
    have hv : ∀ old : U, M.den (("@", .exp fun _ => old) :: ρ) q.2.onePoint = M.den (("@", .exp fun _ => old) :: ρ) q.2 :=
      fun old => den_onePoint h q.2 (hρ.cons (by simp [onePointOps]) _) fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inr hy⟩)
    show (_, _) = (_, _)
    rw [hk]; congr 1; funext old; exact hv old
  | .letIn x ps d body, ρ, hρ, hb => by
    have hx : x ∉ onePointOps := hb x (by simp [Expr.binders])
    have hps : ∀ y ∈ ps, y ∉ onePointOps := fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ m : Meaning U, M.den ((x, m) :: ρ) body.onePoint = M.den ((x, m) :: ρ) body := fun m => by
      have : sizeOf body < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h body (hρ.cons hx m) fun y hy => hb y (by simp [Expr.binders, hy])
    have hD0 : M.den ρ d.onePoint = M.den ρ d := by
      have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h d hρ fun y hy => hb y (by simp [Expr.binders, hy])
    have hD : ∀ as : List (Arg U), M.den (M.bindParams ps as ++ ρ) d.onePoint = M.den (M.bindParams ps as ++ ρ) d :=
      fun as => by
        have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
        exact den_onePoint h d (hρ.append _ fun p hp => hps _ (bindParams_names p hp)) fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_letIn, den_onePointNode h hρ _ (by
      intro b' x' s' body' he
      cases he), den, den]
    simp only [hB, hD, hD0]
  | .case arms other, ρ, hρ, hb => by
    have hA : (arms.map fun a => (a.1.onePoint, a.2.onePoint)).map (fun a => (M.den ρ a.1, M.den ρ a.2)) =
        arms.map (fun a => (M.den ρ a.1, M.den ρ a.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have := List.sizeOf_lt_of_mem hq
      show (_, _) = (_, _)
      rw [den_onePoint h q.1 hρ fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inl hy⟩),
          den_onePoint h q.2 hρ fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inr hy⟩)]
    cases other with
    | none => rw [Expr.onePoint_case, Option.map_none, den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      have ho : M.den ρ o.onePoint = M.den ρ o := by
        have : sizeOf o < sizeOf (Expr.case arms (some o)) := by simp; omega
        exact den_onePoint h o hρ fun y hy => hb y (by simp [Expr.binders, hy])
      rw [Expr.onePoint_case, Option.map_some, den, den, denArms_eq, denArms_eq, hA, ho]
termination_by e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- `den_onePoint` of any expression: the forms are written as their bounded form or value
(`Expr.rewriteForms`) with the same meaning, in every model of TLAPS's axioms and every scope
that binds none of `=`, `/\\`, `=>`, `\\in` and `{}`. -/
theorem den_rewriteForms (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (e : Expr) :
    M.den ρ e.rewriteForms = M.den ρ e := by
  unfold Expr.rewriteForms
  split
  · next hb =>
    exact den_onePoint h e hρ fun y hy hm => by
      have := List.all_eq_true.1 hb y hy
      simp at this
      exact this hm
  · rfl

end Manyanlib.Ref.Spec.Model
