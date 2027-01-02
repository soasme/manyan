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
def onePointOps : List String := ["=", "#", "/\\", "\\/", "=>", "\\in", "{}", "<<>>", "IF"]

/-- A function `den` reads as one in every scope: `[x \in S |-> e]`, `[h |-> e, ...]` and `<<e1, ...>>`. -/
def Expr.isFcnForm : Expr → Bool
  | .bind .fcn .. | .record .. | .op "<<>>" _ => true
  | _ => false

/-- A key that is a number or a string, which `den` reads as a value in every scope. -/
def Expr.isKey : Expr → Bool
  | .int _ | .str _ => true
  | _ => false

/-- A name among `bs`, the names binders have bound, each to a value and no operator. -/
def Expr.isBound (bs : List String) : Expr → Bool
  | .name g => bs.contains g
  | _ => false

/-- `[f EXCEPT ![k] = @]` of a function form `f` and a key `k` that is a number, a string or a name a binder
or a variable (`bs`) has bound is `f`. -/
def Expr.exceptSelf (bs : List String) : Expr → Expr
  | e@(.except f [([k], .name "@")]) => if f.isFcnForm && (k.isKey || k.isBound bs) then f else e
  | e => e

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
argument is one `den` reads as an expression, or a name a binder (`bs`) has bound, and mentions no parameter, and
one is a function over all of `Nat`, `Int` or `STRING`. -/
def Expr.callOk (bs : List String) (ps : List String) (args : List Expr) : Bool :=
  !ps.isEmpty && ps.length == args.length &&
    args.all (fun a => (a.argLike || a.isBound bs) && ps.all fun p => !(Spec.Model.allNames a).contains p) && args.any Expr.infFcn

/-- The binders whose body `den` reads in the scope of the name alone: not `f[x \in S] == e`, which binds `f` too,
nor `SelectSeq`'s. -/
def Binder.plain : Binder → Bool
  | .recfcn | .select => false
  | _ => true

/-- Whether a name a binder binds is neither `x` nor one `b` has, so that the scope it adds leaves what `x` is
and what `b` reads as they are. -/
def Expr.pushFree (x : String) (b : Expr) (y : String) : Bool :=
  y != x && !(Spec.Model.allNames b).contains y

/-- `e` with each call `x(args)` that `callOk` accepts written as `Expr.letCall`, where `e` reaches it along its
operators' arguments (each one `den` reads as an expression), and under a binder, a record, an `EXCEPT`, a `CASE`
and a `LET`, each of whose names is `pushFree`; `bs` are the names the binders on the way have bound to a value. -/
def Expr.pushCall (x : String) (ps : List String) (b : Expr) : List String → Expr → Expr
  | bs, .op y args =>
    if y == x then (if Expr.callOk bs ps args then Expr.letCall ps args b else .op y args)
    else .op y (args.attach.map fun ⟨a, _⟩ => Expr.pushCall x ps b bs a)
  | bs, .bind k y s body =>
    if k.plain && Expr.pushFree x b y then .bind k y (Expr.pushCall x ps b bs s) (Expr.pushCall x ps b (y :: bs) body)
    else .bind k y s body
  | bs, .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, Expr.pushCall x ps b bs fe.2))
  | bs, .except f us =>
    if Expr.pushFree x b "@" then
      .except (Expr.pushCall x ps b bs f) (us.attach.map fun ⟨q, _⟩ =>
        (q.1.attach.map fun ⟨k, _⟩ => Expr.pushCall x ps b bs k, Expr.pushCall x ps b bs q.2))
    else .except f us
  | bs, .letIn y qs d body =>
    if Expr.pushFree x b y && qs.all (Expr.pushFree x b) then
      .letIn y qs (Expr.pushCall x ps b (bs.filter (!qs.contains ·)) d)
        (Expr.pushCall x ps b (if qs.isEmpty then y :: bs else bs.filter (· != y)) body)
    else .letIn y qs d body
  | bs, .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (Expr.pushCall x ps b bs a.1, Expr.pushCall x ps b bs a.2))
      (match other with | some o => some (Expr.pushCall x ps b bs o) | none => none)
  | _, e => e
termination_by bs e => sizeOf e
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

/-- Whether `LET x(ps) == b IN e` is `e'`, the `LET` gone: `b` does not apply `x`, and `e'` does not. -/
def Expr.inlinable (x : String) (ps : List String) (b e' : Expr) : Bool :=
  !ps.isEmpty && decide ps.Nodup && !mentions? x b && !(Spec.Model.allNames e').contains x

/-- The form `e` is, written as its bounded form or its value, where its
bound name is not one `d` or `S` mentions. `CHOOSE x : x = d` is `d`, or
`LET x == d IN x` where `d` is a name, which `den` reads as an operator's
argument and an expression it is not. -/
def Expr.onePointNode (bs : List String) : Expr → Expr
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
    if Expr.inlinable x ps b (Expr.pushCall x ps b (bs.filter (· != x)) body) && (Spec.Model.allNames body).contains x
    then Expr.pushCall x ps b (bs.filter (· != x)) body else e
  | e => e

/-- `e` with each of the forms written as its bounded form or its value; `bs` are the names binders around `e` have
bound to a value, `T` the names of the definitions that have a quantifier over all values (`Expr.opens`). -/
def Expr.onePoint (T : List String) (Ig : List (String × List Nat)) : List String → Expr → Expr
  | bs, .op o args => ((Expr.op o (args.attach.map fun ⟨a, _⟩ => a.onePoint T Ig bs)).callNode T Ig).openNode T
  | bs, .bind b x s body => ((Expr.bind b x (s.onePoint T Ig bs) (body.onePoint T Ig (x :: bs))).onePointNode bs).emptyBound T
  | bs, .lambda ps body => .lambda ps (body.onePoint T Ig (bs.filter (!ps.contains ·)))
  | bs, .record fs => .record (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint T Ig bs))
  | bs, .recordSet fs => .recordSet (fs.attach.map fun ⟨fe, _⟩ => (fe.1, fe.2.onePoint T Ig bs))
  | bs, .except f us => (Expr.except (f.onePoint T Ig bs)
      (us.attach.map fun ⟨q, _⟩ => (q.1.attach.map fun ⟨k, _⟩ => k.onePoint T Ig bs, q.2.onePoint T Ig bs))).exceptSelf bs
  | bs, .letIn x ps d body => ((Expr.letIn x ps (d.onePoint T Ig (bs.filter (!ps.contains ·)))
      (body.onePoint (if (d.onePoint T Ig (bs.filter (!ps.contains ·))).opens T then x :: T else T) Ig
        (bs.filter (· != x)))).onePointNode bs).unusedLet T
  | bs, .case arms other => .case (arms.attach.map fun ⟨a, _⟩ => (a.1.onePoint T Ig bs, a.2.onePoint T Ig bs))
      (match other with | some o => some (o.onePoint T Ig bs) | none => none)
  | _, e => e
termination_by bs e => sizeOf e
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

theorem Expr.onePoint_op (T : List String) (Ig : List (String × List Nat)) (bs : List String) (o : String) (args : List Expr) :
    (Expr.op o args).onePoint T Ig bs = ((Expr.op o (args.map (Expr.onePoint T Ig bs))).callNode T Ig).openNode T := by
  rw [Expr.onePoint]; simp

theorem Expr.onePoint_bind (T : List String) (Ig : List (String × List Nat)) (bs : List String) (b : Binder) (x : String) (s body : Expr) :
    (Expr.bind b x s body).onePoint T Ig bs = ((Expr.bind b x (s.onePoint T Ig bs) (body.onePoint T Ig (x :: bs))).onePointNode bs).emptyBound T := by
  rw [Expr.onePoint]

theorem Expr.onePoint_record (T : List String) (Ig : List (String × List Nat)) (bs : List String) (fs : List (String × Expr)) :
    (Expr.record fs).onePoint T Ig bs = .record (fs.map fun fe => (fe.1, fe.2.onePoint T Ig bs)) := by
  rw [Expr.onePoint]; exact congrArg Expr.record (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint T Ig bs)))

theorem Expr.onePoint_recordSet (T : List String) (Ig : List (String × List Nat)) (bs : List String) (fs : List (String × Expr)) :
    (Expr.recordSet fs).onePoint T Ig bs = .recordSet (fs.map fun fe => (fe.1, fe.2.onePoint T Ig bs)) := by
  rw [Expr.onePoint]; exact congrArg Expr.recordSet (List.attach_map_val (f := fun fe : String × Expr => (fe.1, fe.2.onePoint T Ig bs)))

theorem Expr.onePoint_except (T : List String) (Ig : List (String × List Nat)) (bs : List String) (f : Expr) (us : List (List Expr × Expr)) :
    (Expr.except f us).onePoint T Ig bs =
      (Expr.except (f.onePoint T Ig bs) (us.map fun q => (q.1.map (Expr.onePoint T Ig bs), q.2.onePoint T Ig bs))).exceptSelf bs := by
  rw [Expr.onePoint.eq_6]
  refine congrArg (Expr.exceptSelf bs) (congrArg (Expr.except _) ?_)
  rw [← List.attach_map_val (l := us) (f := fun q : List Expr × Expr => (q.1.map (Expr.onePoint T Ig bs), q.2.onePoint T Ig bs))]
  refine List.map_congr_left fun q _ => ?_
  rw [← List.attach_map_val (l := q.1.1) (f := Expr.onePoint T Ig bs)]

theorem Expr.onePoint_case (T : List String) (Ig : List (String × List Nat)) (bs : List String) (arms : List (Expr × Expr)) (other : Option Expr) :
    (Expr.case arms other).onePoint T Ig bs =
      .case (arms.map fun a => (a.1.onePoint T Ig bs, a.2.onePoint T Ig bs)) (other.map (Expr.onePoint T Ig bs)) := by
  have h1 := congrArg (fun l => Expr.case l (other.map (Expr.onePoint T Ig bs)))
    (List.attach_map_val (l := arms) (f := fun a : Expr × Expr => (a.1.onePoint T Ig bs, a.2.onePoint T Ig bs)))
  refine Eq.trans ?_ h1
  cases other
  · rw [Expr.onePoint.eq_9]; rfl
  · rw [Expr.onePoint.eq_8]; rfl

theorem Expr.onePoint_lambda (T : List String) (Ig : List (String × List Nat)) (bs : List String) (ps : List String) (body : Expr) :
    (Expr.lambda ps body).onePoint T Ig bs = .lambda ps (body.onePoint T Ig (bs.filter (!ps.contains ·))) := by
  rw [Expr.onePoint.eq_3]

theorem Expr.onePoint_letIn (T : List String) (Ig : List (String × List Nat)) (bs : List String) (x : String) (ps : List String) (d body : Expr) :
    (Expr.letIn x ps d body).onePoint T Ig bs =
      ((Expr.letIn x ps (d.onePoint T Ig (bs.filter (!ps.contains ·)))
        (body.onePoint (if (d.onePoint T Ig (bs.filter (!ps.contains ·))).opens T then x :: T else T) Ig
          (bs.filter (· != x)))).onePointNode bs).unusedLet T := by
  rw [Expr.onePoint.eq_7]

/-- `pushCall` of an expression that is none of the others. -/
macro "push_leaf" : tactic => `(tactic| (rw [Expr.pushCall] <;> first | rfl | (intros; contradiction)))

theorem Expr.pushCall_bool (x : String) (ps : List String) (b : Expr) (bs : List String) (n : Bool) :
    Expr.pushCall x ps b bs (.bool n) = .bool n := by push_leaf

theorem Expr.pushCall_int (x : String) (ps : List String) (b : Expr) (bs : List String) (n : Int) :
    Expr.pushCall x ps b bs (.int n) = .int n := by push_leaf

theorem Expr.pushCall_str (x : String) (ps : List String) (b : Expr) (bs : List String) (n : String) :
    Expr.pushCall x ps b bs (.str n) = .str n := by push_leaf

theorem Expr.pushCall_name (x : String) (ps : List String) (b : Expr) (bs : List String) (n : String) :
    Expr.pushCall x ps b bs (.name n) = .name n := by
  push_leaf

theorem Expr.pushCall_lambda (x : String) (ps : List String) (b : Expr) (bs : List String) (qs : List String) (e : Expr) :
    Expr.pushCall x ps b bs (.lambda qs e) = .lambda qs e := by
  push_leaf

theorem Expr.pushCall_record (x : String) (ps : List String) (b : Expr) (bs : List String) (fs : List (String × Expr)) :
    Expr.pushCall x ps b bs (.record fs) = .record (fs.map fun fe => (fe.1, Expr.pushCall x ps b bs fe.2)) := by
  rw [Expr.pushCall]
  exact congrArg Expr.record (List.attach_map_val (f := fun fe : String × Expr => (fe.1, Expr.pushCall x ps b bs fe.2)))

theorem Expr.pushCall_recordSet (x : String) (ps : List String) (b : Expr) (bs : List String) (fs : List (String × Expr)) :
    Expr.pushCall x ps b bs (.recordSet fs) = .recordSet fs := by push_leaf

theorem Expr.pushCall_except (x : String) (ps : List String) (b : Expr) (bs : List String) (f : Expr) (us : List (List Expr × Expr)) :
    Expr.pushCall x ps b bs (.except f us) =
      if Expr.pushFree x b "@" then
        .except (Expr.pushCall x ps b bs f) (us.map fun q => (q.1.map (Expr.pushCall x ps b bs), Expr.pushCall x ps b bs q.2))
      else .except f us := by
  rw [Expr.pushCall]
  split
  · refine congrArg (Expr.except _) ?_
    rw [← List.attach_map_val (l := us) (f := fun q : List Expr × Expr => (q.1.map (Expr.pushCall x ps b bs), Expr.pushCall x ps b bs q.2))]
    refine List.map_congr_left fun q _ => ?_
    rw [← List.attach_map_val (l := q.1.1) (f := Expr.pushCall x ps b bs)]
  · rfl

theorem Expr.pushCall_case (x : String) (ps : List String) (b : Expr) (bs : List String) (arms : List (Expr × Expr)) (other : Option Expr) :
    Expr.pushCall x ps b bs (.case arms other) =
      .case (arms.map fun a => (Expr.pushCall x ps b bs a.1, Expr.pushCall x ps b bs a.2)) (other.map (Expr.pushCall x ps b bs)) := by
  have h1 := congrArg (fun l => Expr.case l (other.map (Expr.pushCall x ps b bs)))
    (List.attach_map_val (l := arms) (f := fun a : Expr × Expr => (Expr.pushCall x ps b bs a.1, Expr.pushCall x ps b bs a.2)))
  refine Eq.trans ?_ h1
  cases other
  · rw [Expr.pushCall]; rfl
  · rw [Expr.pushCall]; rfl

theorem Expr.pushCall_op (x : String) (ps : List String) (b : Expr) (bs : List String) (y : String) (args : List Expr) :
    Expr.pushCall x ps b bs (.op y args) =
      if y == x then (if Expr.callOk bs ps args then Expr.letCall ps args b else .op y args)
      else .op y (args.map (Expr.pushCall x ps b bs)) := by
  rw [Expr.pushCall]; simp

/-- The names no definition of `Ig`, nor an operator the forms are read by, is bound as. -/
def Expr.bindsOk (Ig : List (_root_.String × List _root_.Nat)) (e : Expr) : Bool :=
  e.binders.all fun y => !onePointOps.contains y && !(Ig.map (·.1)).contains y

/-- `e` with the forms written as their bounded form or value, unless a name it
binds is one of the operators they are read by, or one of `Ig`; `T` are the names of the definitions that have a
quantifier over all values, and `bs` the names bound to a value around `e`. -/
def Expr.rewriteForms (e : Expr) (T : List String := []) (Ig : List (String × List Nat) := []) (bs : List String := []) : Expr :=
  if e.bindsOk Ig then e.onePoint T Ig bs else e

/-- The positions of the parameters of `x(ps) == d` that `d` does not read once it is written with them open:
`a = a` of a parameter is `TRUE`, and reads no `a`. -/
def Expr.ignored (T : List String) (Ig : List (String × List Nat)) (ps : List String) (d : Expr) : List Nat :=
  let names := Spec.Model.allNames (d.onePoint (ps ++ T) Ig [])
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
def Module.ignStep (T : List String) (vs : List String) (acc : List (String × List Nat) × List (String × List String × Expr))
    (q : String × List String × Expr) : List (String × List Nat) × List (String × List String × Expr) :=
  let Ig := acc.1.filter (·.1 != q.1)
  let ok := !q.2.1.isEmpty && q.1 != "$self" && q.1 != "@" &&
    q.2.1.all (fun p => !onePointOps.contains p && !(Ig.map (·.1)).contains p) && q.2.2.bindsOk Ig
  (if ok then (q.1, Expr.ignored T Ig q.2.1 q.2.2) :: Ig else Ig, acc.2 ++ [(q.1, q.2.1, q.2.2.rewriteForms T acc.1 vs)])

/-- Each of a flat module's definitions with the operators before it that do not read some of their parameters,
and the definitions as they are read. -/
def Module.ignoring (T : List String) (vs : List String) (defs : List (String × List String × Expr)) :
    List (String × List Nat) × List (String × List String × Expr) :=
  defs.foldl (Module.ignStep T vs) ([], [])

/-- `m` with the forms in its definitions and assumptions written as their bounded form or value, a variable being a
name bound to a value. -/
def Module.rewriteForms (m : Module) : Module :=
  let T := m.defs.foldl (fun T q => if q.2.2.opens T then q.1 :: T else T) []
  if Module.flat? m.defs then
    let r := Module.ignoring T m.vars m.defs
    { m with defs := r.2, assumes := m.assumes.map (·.rewriteForms T r.1) }
  else
    { m with defs := m.defs.map fun q => (q.1, q.2.1, q.2.2.rewriteForms T [] m.vars), assumes := m.assumes.map (·.rewriteForms T) }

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
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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

/-- `g` is not an operator of the scope. -/
def NotOp (ρ : Scope U) (g : _root_.String) : Prop := ∀ f, ρ.lookup g ≠ some (Meaning.op f)

theorem NotOp.cons {ρ : Scope U} {g y : _root_.String} (h : g = y ∨ NotOp ρ g) (e : Exp U) :
    NotOp ((y, Meaning.exp e) :: ρ) g := fun f hf => by
  by_cases hg : g = y
  · subst hg; simp [List.lookup] at hf
  · simp only [List.lookup, beq_false_of_ne hg] at hf; exact h.resolve_left hg f hf

theorem NotOp.cons_ne {ρ : Scope U} {g y : _root_.String} (h : NotOp ρ g) (hg : g ≠ y) (w : Meaning U) :
    NotOp ((y, w) :: ρ) g := fun f hf => by
  simp only [List.lookup, beq_false_of_ne hg] at hf; exact h f hf

theorem NotOp.append {ρ : Scope U} {g : _root_.String} (h : NotOp ρ g) (l : Scope U) (hg : g ∉ l.map (·.1)) :
    NotOp (l ++ ρ) g := fun f hf => by
  rw [lookup_app_not hg] at hf; exact h f hf

/-- Arguments each `den` reads as an expression, or a name that is not an operator. -/
def ArgPlain (ρ : Scope U) (a : Expr) : Prop := a.argLike = true ∨ ∃ g, a = .name g ∧ NotOp ρ g

theorem argPlain_of_bound {bs : List _root_.String} {ρ : Scope U} (hbs : ∀ g ∈ bs, NotOp ρ g) {a : Expr}
    (h : (a.argLike || a.isBound bs) = true) : ArgPlain ρ a := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl h
  · cases a with
    | name g => exact .inr ⟨g, rfl, hbs g (List.contains_iff_mem.1 (by simpa [Expr.isBound] using h))⟩
    | _ => simp [Expr.isBound] at h

theorem denArgs_cons_plain {ρ : Scope U} {e : Expr} (h : e.argLike = true) (es : List Expr) :
    M.denArgs ρ (e :: es) = .exp (M.den ρ e) :: M.denArgs ρ es := by
  cases e <;> first | (simp [Expr.argLike] at h; done) | (rw [denArgs]; all_goals (intros; contradiction))

theorem denArgs_cons_name {ρ : Scope U} {g : _root_.String} (h : NotOp ρ g) (es : List Expr) :
    M.denArgs ρ (.name g :: es) = .exp (M.den ρ (.name g)) :: M.denArgs ρ es := by
  rw [denArgs]
  cases hl : ρ.lookup g with
  | none => rfl
  | some w => cases w with
    | exp e => rfl
    | op f => exact absurd hl (h f)

theorem denArgs_plain {ρ : Scope U} : ∀ {args : List Expr}, (∀ a ∈ args, ArgPlain ρ a) →
    M.denArgs ρ args = args.map fun a => .exp (M.den ρ a)
  | [], _ => by simp [denArgs]
  | a :: args, h => by
    rw [List.map_cons, ← denArgs_plain (fun b hb => h b (.tail _ hb))]
    rcases h a (.head _) with ha | ⟨g, rfl, hg⟩
    · rw [denArgs_cons_plain ha]
    · rw [denArgs_cons_name hg]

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

theorem pushCall_argLike {x : _root_.String} {ps : List _root_.String} {b : Expr} {bs : List _root_.String} {e : Expr} (h : e.argLike = true) :
    (Expr.pushCall x ps b bs e).argLike = true := by
  cases e with
  | op y args =>
    rw [Expr.pushCall_op]
    split
    · split
      · next hc =>
        simp only [Expr.callOk, Bool.and_eq_true, beq_iff_eq] at hc
        exact letCall_argLike (by simpa using hc.1.1.1) hc.1.1.2
      · rfl
    · rfl
  | name _ => simp [Expr.argLike] at h
  | lambda _ _ => simp [Expr.argLike] at h
  | bool _ | int _ | str _ => push_leaf
  | bind k y s body => rw [Expr.pushCall]; split <;> rfl
  | record fs => rw [Expr.pushCall_record]; rfl
  | recordSet fs => rw [Expr.pushCall_recordSet]; rfl
  | except f us => rw [Expr.pushCall_except]; split <;> rfl
  | letIn y qs d body => rw [Expr.pushCall]; split <;> rfl
  | case arms other => rw [Expr.pushCall_case]; rfl

theorem denArgs_pushCall {x : _root_.String} {ps : List _root_.String} {b : Expr} {bs : List _root_.String} (ρ : Scope U) :
    ∀ args : List Expr, (∀ a ∈ args, M.den ρ (Expr.pushCall x ps b bs a) = M.den ρ a) →
    M.denArgs ρ (args.map (Expr.pushCall x ps b bs)) = M.denArgs ρ args
  | [], _ => rfl
  | a :: args, h => by
    have ih := denArgs_pushCall (x := x) (ps := ps) (b := b) ρ args fun a ha => h a (.tail _ ha)
    rw [List.map_cons]
    by_cases ha : a.argLike = true
    · rw [denArgs_cons_plain (pushCall_argLike ha), denArgs_cons_plain ha, h a (.head _), ih]
    · cases a <;> simp [Expr.argLike] at ha
      · rw [Expr.pushCall_name, denArgs, denArgs, ih]
      · rw [Expr.pushCall_lambda, denArgs, denArgs, ih]

theorem pushCall_any {x : _root_.String} {ps : List _root_.String} {b : Expr} {bs : List _root_.String} {s : Expr} :
    Expr.pushCall x ps b bs s = .name "$any" ↔ s = .name "$any" := by
  constructor
  · intro h
    cases s with
    | name n => rw [Expr.pushCall_name] at h; exact h
    | lambda _ _ => rw [Expr.pushCall_lambda] at h; cases h
    | op y args =>
      rw [Expr.pushCall_op] at h; split at h
      · split at h
        · next hc =>
          simp only [Expr.callOk, Bool.and_eq_true, beq_iff_eq] at hc
          have := letCall_argLike (b := b) (by simpa using hc.1.1.1) hc.1.1.2
          rw [h] at this; cases this
        · cases h
      · cases h
    | bool n => rw [Expr.pushCall_bool] at h; cases h
    | int n => rw [Expr.pushCall_int] at h; cases h
    | str n => rw [Expr.pushCall_str] at h; cases h
    | bind k y s body => rw [Expr.pushCall] at h; split at h <;> cases h
    | record fs => rw [Expr.pushCall_record] at h; cases h
    | recordSet fs => rw [Expr.pushCall_recordSet] at h; cases h
    | except f us => rw [Expr.pushCall_except] at h; split at h <;> cases h
    | letIn y qs d body => rw [Expr.pushCall] at h; split at h <;> cases h
    | case arms other => rw [Expr.pushCall_case] at h; cases h
  · rintro rfl; exact Expr.pushCall_name _ _ _ _ _

/-- A scope of names `pushFree` leaves `x` and what `b` reads as they are. -/
theorem pushFree_env {x : _root_.String} {ps : List _root_.String} {b : Expr} {ρ₀ ρ₁ σ : Scope U}
    (hF : ρ₁.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) b))
    (hag : ∀ z, Mentions z b → ρ₀.lookup z = ρ₁.lookup z)
    (hσ : ∀ k ∈ σ.map (·.1), Expr.pushFree x b k = true) :
    (σ ++ ρ₁).lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) b) ∧
      ∀ z, Mentions z b → ρ₀.lookup z = (σ ++ ρ₁).lookup z := by
  refine ⟨?_, fun z hz => ?_⟩
  · have hx : x ∉ σ.map (·.1) := fun h => by simpa [Expr.pushFree] using hσ x h
    rw [lookup_app_not hx]; exact hF
  · have hx : z ∉ σ.map (·.1) := fun h => by
      have := hσ z h
      simp only [Expr.pushFree, Bool.and_eq_true, Bool.not_eq_true'] at this
      rw [List.contains_iff_mem.2 (mentions_allNames hz)] at this
      cases this.2
    rw [lookup_app_not hx]; exact hag z hz

theorem den_pushCall {x : _root_.String} {ps : List _root_.String} {b : Expr} {ρ₀ : Scope U} (hnd : ps.Nodup) :
    ∀ (bs : List _root_.String) (e : Expr) (ρ₁ : Scope U), ρ₁.lookup x = some (.op fun as => M.den (M.bindParams ps as ++ ρ₀) b) →
    (∀ z, Mentions z b → ρ₀.lookup z = ρ₁.lookup z) → (∀ g ∈ bs, NotOp ρ₁ g) →
    M.den ρ₁ (Expr.pushCall x ps b bs e) = M.den ρ₁ e
  | bs, .op y args, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall_op]
    by_cases hy : y = x
    · subst hy
      rw [if_pos (beq_self_eq_true _)]
      by_cases hc : Expr.callOk bs ps args = true
      · rw [if_pos hc]
        simp only [Expr.callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          Bool.not_eq_true'] at hc
        obtain ⟨⟨⟨hne, hl⟩, hargs⟩, -⟩ := hc
        have hfresh : ∀ a ∈ args, ArgPlain ρ₁ a ∧ ∀ p ∈ ps, p ∉ allNames a := fun a ha => by
          have := hargs a ha
          refine ⟨argPlain_of_bound hbs this.1, fun q hq hm => ?_⟩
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
      have hD : ∀ a ∈ args, M.den ρ₁ (Expr.pushCall x ps b bs a) = M.den ρ₁ a := fun a ha => by
        have := List.sizeOf_lt_of_mem ha
        exact den_pushCall hnd bs a ρ₁ hF hag hbs
      rw [den, den, denArgs_pushCall ρ₁ args hD, denList_eq, denList_eq, List.map_map, List.isEmpty_map]
      have e2 : args.map (M.den ρ₁ ∘ Expr.pushCall x ps b bs) = args.map (M.den ρ₁) :=
        List.map_congr_left fun a ha => by simp only [Function.comp, hD a ha]
      simp only [e2]
  | bs, .bool _, ρ₁, _, _, _ | bs, .int _, ρ₁, _, _, _ | bs, .str _, ρ₁, _, _, _ => by push_leaf
  | bs, .name n, ρ₁, _, _, _ => by rw [Expr.pushCall_name]
  | bs, .lambda qs e, ρ₁, _, _, _ => by rw [Expr.pushCall_lambda]
  | bs, .bind k y s body, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall]
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hS := den_pushCall hnd bs s ρ₁ hF hag hbs
      have hB : ∀ u : U, M.den ((y, .exp fun _ => u) :: ρ₁) (Expr.pushCall x ps b (y :: bs) body) =
          M.den ((y, .exp fun _ => u) :: ρ₁) body := fun u => by
        have h := pushFree_env (σ := [(y, .exp fun _ => u)]) hF hag (by simpa using hc.2)
        exact den_pushCall hnd (y :: bs) body _ h.1 h.2 fun g hg => NotOp.cons
          ((List.mem_cons.1 hg).imp id (hbs g)) _
      have hp := hc.1
      cases k <;> simp only [Binder.plain, Bool.false_eq_true] at hp
      all_goals
        by_cases hs : s = .name "$any"
        · subst hs
          rw [Expr.pushCall_name]
          conv => lhs; rw [den]
          conv => rhs; rw [den]
          simp only [hB]
        · have hs' : Expr.pushCall x ps b bs s ≠ .name "$any" := fun h => hs (pushCall_any.1 h)
          rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hB]
    · rfl
  | bs, .record fs, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall_record, den, den, denFields_eq, denFields_eq]
    have hF' : (fs.map fun fe => (fe.1, Expr.pushCall x ps b bs fe.2)).map (M.den ρ₁ ·.2) = fs.map (M.den ρ₁ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun (fe : _root_.String × Expr) hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_pushCall hnd bs fe.2 ρ₁ hF hag hbs
    have hK : (fs.map fun fe => (fe.1, Expr.pushCall x ps b bs fe.2)).map (fun (k, _) => M.str k) =
        fs.map (fun (k, _) => M.str k) := by simp [List.map_map, Function.comp_def]
    simp only [hF', hK]
  | bs, .recordSet fs, ρ₁, hF, hag, hbs => by rw [Expr.pushCall_recordSet]
  | bs, .except f us, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall_except]
    split
    · next hc =>
      have hf := den_pushCall hnd bs f ρ₁ hF hag hbs
      have hU : (us.map fun q => (q.1.map (Expr.pushCall x ps b bs), Expr.pushCall x ps b bs q.2)).map
          (fun q => (q.1.map (M.den ρ₁), fun old => M.den (("@", Meaning.exp fun _ => old) :: ρ₁) q.2)) =
          us.map fun q => (q.1.map (M.den ρ₁), fun old => M.den (("@", Meaning.exp fun _ => old) :: ρ₁) q.2) := by
        rw [List.map_map]
        refine List.map_congr_left fun q hq => ?_
        have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
        have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
        have h3 := List.sizeOf_lt_of_mem hq
        simp only [Function.comp, List.map_map]
        congr 1
        · exact List.map_congr_left fun k hk => by
            have := List.sizeOf_lt_of_mem hk
            exact den_pushCall hnd bs k ρ₁ hF hag hbs
        · funext old
          have h := pushFree_env (σ := [("@", Meaning.exp fun _ => old)]) hF hag (by simpa using hc)
          exact den_pushCall hnd bs q.2 _ h.1 h.2 fun g hg => NotOp.cons (.inr (hbs g hg)) _
      rw [den, den, denUpdates_eq, denUpdates_eq, hf, hU]
    · rfl
  | bs, .letIn y qs d body, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall]
    split
    · next hc =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      have hB : ∀ (bs' : List _root_.String) (m : Meaning U),
          (∀ g ∈ bs', NotOp ((y, m) :: ρ₁) g) →
          M.den ((y, m) :: ρ₁) (Expr.pushCall x ps b bs' body) = M.den ((y, m) :: ρ₁) body :=
        fun bs' m hb' => by
          have h := pushFree_env (σ := [(y, m)]) hF hag (by simpa using hc.1)
          exact den_pushCall hnd bs' body _ h.1 h.2 hb'
      have hD : ∀ l : Scope U, (∀ k ∈ l.map (·.1), Expr.pushFree x b k = true) →
          (∀ g ∈ bs.filter (!qs.contains ·), NotOp (l ++ ρ₁) g) →
          M.den (l ++ ρ₁) (Expr.pushCall x ps b (bs.filter (!qs.contains ·)) d) = M.den (l ++ ρ₁) d := fun l hl hb' => by
        have h := pushFree_env hF hag hl
        exact den_pushCall hnd _ d _ h.1 h.2 hb'
      have hD0 := hD [] (by simp) (fun g hg => hbs g ((List.mem_filter.1 hg).1))
      simp only [List.nil_append] at hD0
      have hDf : (fun as => M.den (M.bindParams qs as ++ ρ₁) (Expr.pushCall x ps b (bs.filter (!qs.contains ·)) d)) =
          fun as => M.den (M.bindParams qs as ++ ρ₁) d := funext fun as =>
        hD _ (by rw [bindParams_keys]; exact hc.2) (fun g hg => (hbs g ((List.mem_filter.1 hg).1)).append _ (by
          rw [bindParams_keys]; intro hm
          have := List.mem_filter.1 hg
          have h2 := this.2
          simp [List.contains_iff_mem.2 hm] at h2
          exact h2 hm))
      rw [den, den]
      by_cases hq : qs.isEmpty = true
      · simp only [hq, ↓reduceIte]
        simp only [hB (y :: bs) _ (fun g hg => NotOp.cons ((List.mem_cons.1 hg).imp id (hbs g)) _), hD0, hDf]
      · have hq' : qs.isEmpty = false := by simpa using hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte]
        simp only [hB (bs.filter (· != y)) _ (fun g hg => NotOp.cons_ne (hbs g ((List.mem_filter.1 hg).1)) (by
          have := List.mem_filter.1 hg; simpa using this.2) _), hD0, hDf]
    · rfl
  | bs, .case arms other, ρ₁, hF, hag, hbs => by
    rw [Expr.pushCall_case]
    have hA : (arms.map fun a => (Expr.pushCall x ps b bs a.1, Expr.pushCall x ps b bs a.2)).map
        (fun a => (M.den ρ₁ a.1, M.den ρ₁ a.2)) = arms.map fun a => (M.den ρ₁ a.1, M.den ρ₁ a.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have := List.sizeOf_lt_of_mem hq
      simp only [Function.comp]
      rw [den_pushCall hnd bs q.1 ρ₁ hF hag hbs, den_pushCall hnd bs q.2 ρ₁ hF hag hbs]
    cases other with
    | none => simp only [Option.map_none]; rw [den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      simp only [Option.map_some]
      rw [den, den, denArms_eq, denArms_eq, hA, den_pushCall hnd bs o ρ₁ hF hag hbs]
termination_by bs e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

theorem inlinable_not_contains {x : _root_.String} {ps : List _root_.String} {b e' : Expr}
    (h : Expr.inlinable x ps b e' = true) : (allNames e').contains x = false := by
  simp only [Expr.inlinable, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

theorem pushCall_inl_argLike {x : _root_.String} {ps : List _root_.String} {b body : Expr} {bs : List _root_.String}
    (h : Expr.inlinable x ps b (Expr.pushCall x ps b bs body) = true) (h1 : x ∈ allNames body) :
    (Expr.pushCall x ps b bs body).argLike = true := by
  have h2 := inlinable_not_contains h
  cases body with
  | name n => rw [Expr.pushCall_name, List.contains_iff_mem.2 h1] at h2; cases h2
  | lambda qs e => rw [Expr.pushCall_lambda, List.contains_iff_mem.2 h1] at h2; cases h2
  | bool _ | int _ | str _ => simp [Spec.Model.allNames] at h1
  | _ => exact pushCall_argLike rfl

/-- `LET x(ps) == b IN e` is `e` with the calls of `x` read as `LET`s of the parameters, where that leaves none. -/
theorem den_letPush {x : _root_.String} {ps : List _root_.String} {b e : Expr} {bs : List _root_.String}
    (h : Expr.inlinable x ps b (Expr.pushCall x ps b bs e) = true) (ρ : Scope U)
    (hbs : ∀ g ∈ bs, g ≠ x ∧ NotOp ρ g) :
    M.den ρ (.letIn x ps b e) = M.den ρ (Expr.pushCall x ps b bs e) := by
  have hx := inlinable_not_contains h
  simp only [Expr.inlinable, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hne, hnd⟩, hm⟩, -⟩ := h
  have hxb : ¬ Mentions x b := fun hm' => by rw [mentions?_complete hm'] at hm; cases hm
  have hag : ∀ z, Mentions z b → ρ.lookup z = ((x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρ) b) :: ρ).lookup z :=
    fun z hz => by
      have : (z == x) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hxb hz
      simp [List.lookup, this]
  have key := den_pushCall (M := M) (x := x) (ps := ps) (b := b) (ρ₀ := ρ) hnd bs e
    ((x, Meaning.op fun as => M.den (M.bindParams ps as ++ ρ) b) :: ρ) (by simp [List.lookup]) hag
    (fun g hg => NotOp.cons_ne (hbs g hg).2 (hbs g hg).1 _)
  rw [den, if_neg (by simpa using hne), ← key]
  exact den_cons_fresh (by simpa [List.contains_iff_mem] using hx)

theorem den_onePointNode (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) {bs : List _root_.String}
    (hbs : ∀ g ∈ bs, NotOp ρ g) (e : Expr)
    (hb : ∀ b x s body, e = .bind b x s body → x ∉ onePointOps) :
    M.den ρ (e.onePointNode bs) = M.den ρ e := by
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
      exact (congrFun (den_letPush hc.1 ρ fun g hg =>
        ⟨by simpa using (List.mem_filter.1 hg).2, hbs g (List.mem_filter.1 hg).1⟩) m).symm
    · rfl
  · rfl

theorem onePoint_bool (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (b : Bool) : (Expr.bool b).onePoint T Ig bs = .bool b := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_int (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (n : _root_.Int) : (Expr.int n).onePoint T Ig bs = .int n := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_str (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (s : _root_.String) : (Expr.str s).onePoint T Ig bs = .str s := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem onePoint_name (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (g : _root_.String) : (Expr.name g).onePoint T Ig bs = .name g := by
  rw [Expr.onePoint]; all_goals (intros; contradiction)

theorem isFcnForm_ne {f : Expr} (h : f.isFcnForm = true) : f.argLike = true ∧ f ≠ .name "$any" := by
  cases f <;> simp_all [Expr.isFcnForm, Expr.argLike]

theorem exceptSelf_argLike {bs : List _root_.String} {e : Expr} : (e.exceptSelf bs).argLike = e.argLike := by
  unfold Expr.exceptSelf
  split
  · next f k =>
    split
    · next hc => rw [(isFcnForm_ne (Bool.and_eq_true _ _ ▸ hc).1).1]; rfl
    · rfl
  · rfl

theorem exceptSelf_ne_any {bs : List _root_.String} {f : Expr} {us} : (Expr.except f us).exceptSelf bs ≠ .name "$any" := by
  unfold Expr.exceptSelf
  split
  · split
    · next hc => exact (isFcnForm_ne (Bool.and_eq_true _ _ ▸ hc).1).2
    · simp
  · simp

theorem emptyBound_argLike (T : List _root_.String) (e : Expr) : (e.emptyBound T).argLike = e.argLike := by
  unfold Expr.emptyBound; split <;> (try split) <;> rfl

theorem emptyBound_ne_any (T : List _root_.String) (e : Expr) (h : e ≠ .name "$any") : e.emptyBound T ≠ .name "$any" := by
  unfold Expr.emptyBound; split <;> (try split) <;> simp_all

theorem unusedLet_argLike (T : List _root_.String) (e : Expr) : (e.unusedLet T).argLike = e.argLike := by
  unfold Expr.unusedLet
  split
  · next x ps d body =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      rw [hc.1.2]; rfl
    · rfl
  · rfl

theorem unusedLet_ne_any (T : List _root_.String) {e : Expr} (h : e ≠ .name "$any") : e.unusedLet T ≠ .name "$any" := by
  intro he
  unfold Expr.unusedLet at he
  split at he
  · split at he
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      rw [he] at hc
      simp [Expr.argLike] at hc
    · exact h he
  · exact h he

theorem onePoint_argLike (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (e : Expr) : (e.onePoint T Ig bs).argLike = e.argLike := by
  cases e with
  | bool b => rw [onePoint_bool]
  | int n => rw [onePoint_int]
  | str s => rw [onePoint_str]
  | name g => rw [onePoint_name]
  | op o args =>
    rw [Expr.onePoint_op]
    obtain ⟨args', hc⟩ := Expr.callNode_op T Ig o (args.map (Expr.onePoint T Ig bs))
    rw [hc]; unfold Expr.openNode; split <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]
  | lambda ps b => rw [Expr.onePoint_lambda]; rfl
  | record fs => rw [Expr.onePoint_record]; rfl
  | recordSet fs => rw [Expr.onePoint_recordSet]; rfl
  | except f us => rw [Expr.onePoint_except]; exact exceptSelf_argLike
  | letIn x ps d b =>
    rw [Expr.onePoint_letIn, unusedLet_argLike]
    unfold Expr.onePointNode
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]
    all_goals first | rfl | (rename_i hc; exact pushCall_inl_argLike hc.1 hc.2)
  | case arms o => rw [Expr.onePoint_case]; rfl
  | bind b x s body =>
    rw [Expr.onePoint_bind, emptyBound_argLike]
    unfold Expr.onePointNode
    split <;> (try split) <;> (try split) <;> (try split) <;> simp_all [Expr.argLike]

theorem onePointNode_letIn (bs : List _root_.String) (x : _root_.String) (ps : List _root_.String) (b body : Expr) :
    (Expr.letIn x ps b body).onePointNode bs =
      if Expr.inlinable x ps b (Expr.pushCall x ps b (bs.filter (· != x)) body) && (Spec.Model.allNames body).contains x
      then Expr.pushCall x ps b (bs.filter (· != x)) body else .letIn x ps b body := rfl

theorem onePointNode_ne_any (bs : List _root_.String) (e : Expr) (h : e ≠ .name "$any") : e.onePointNode bs ≠ .name "$any" := by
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

theorem onePoint_ne_any {T : List _root_.String} {Ig : List (_root_.String × List _root_.Nat)} {bs : List _root_.String} {e : Expr} (h : e ≠ .name "$any") : e.onePoint T Ig bs ≠ .name "$any" := by
  intro he
  apply h
  cases e with
  | bool b => rw [onePoint_bool] at he; cases he
  | int n => rw [onePoint_int] at he; cases he
  | str s => rw [onePoint_str] at he; cases he
  | name g => rw [onePoint_name] at he; exact he
  | op o args =>
    rw [Expr.onePoint_op] at he
    obtain ⟨args', hc⟩ := Expr.callNode_op T Ig o (args.map (Expr.onePoint T Ig bs))
    rw [hc] at he; unfold Expr.openNode at he
    split at he <;> (try split at he) <;> (try split at he) <;> first | (cases he; done) | simp_all [Expr.argLike]
  | lambda ps b => rw [Expr.onePoint_lambda] at he; cases he
  | record fs => rw [Expr.onePoint_record] at he; cases he
  | recordSet fs => rw [Expr.onePoint_recordSet] at he; cases he
  | except f us => rw [Expr.onePoint_except] at he; exact absurd he exceptSelf_ne_any
  | letIn x ps d b => rw [Expr.onePoint_letIn] at he; exact absurd he (unusedLet_ne_any _ (onePointNode_ne_any _ _ (by nofun)))
  | case arms o => rw [Expr.onePoint_case] at he; cases he
  | bind b x s body =>
    rw [Expr.onePoint_bind] at he
    exact absurd he (emptyBound_ne_any T _ (onePointNode_ne_any _ _ (by nofun)))

theorem denArgs_pick {ρ : Scope U} {T : List _root_.String} {Ig : List (_root_.String × List _root_.Nat)} {bs : List _root_.String} : ∀ {args : List Expr},
    (∀ a ∈ args, M.den ρ (a.onePoint T Ig bs) = M.den ρ a) →
    (∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
      M.den (M.bindParams ps (es.map .exp) ++ ρ) (b.onePoint T Ig (bs.filter (!ps.contains ·))) = M.den (M.bindParams ps (es.map .exp) ++ ρ) b) →
    M.denArgs ρ (args.map (Expr.onePoint T Ig bs)) = M.denArgs ρ args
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

/-- `[f EXCEPT ![k] = @]` of a function `f` is `f`, whether or not `k` is in its domain: at `k` it
gives `f[k]`, which is `f`'s value there if there is one, and elsewhere `f`'s value. -/
theorem except_at_self (h : M.Axioms) {F k : U} (hF : M.holds (M.isAFcn F)) : M.except F k (M.fapply F k) = F := by
  have e := holds_eq.1 (show M.holds (M.eq F (M.Fcn (M.DOMAIN F) fun x => M.fapply F x)) from hF)
  unfold except
  refine Eq.trans ?_ e.symm
  apply Fcn_congr h
  intro x _
  by_cases hx : M.holds (M.eq x k)
  · rw [cond_pos hx, holds_eq.1 hx]
  · exact cond_neg hx _ _

/-- What `Expr.isFcnForm` reads is a function. -/
theorem den_isAFcn (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) {f : Expr} (hf : f.isFcnForm = true)
    (m : Moment U) : M.holds (M.isAFcn (M.den ρ f m)) := by
  cases f with
  | bind b x s body =>
    cases b <;> simp [Expr.isFcnForm] at hf
    rw [den]; exact h.fcnIsAFcn _ _
  | record fs => rw [den]; exact h.fcnIsAFcn _ _
  | op o args =>
    have ho : o = "<<>>" := by
      by_cases hne : o = "<<>>"
      · exact hne
      · simp [Expr.isFcnForm, hne] at hf
    subst ho
    rw [den, hρ "<<>>" (by simp [onePointOps])]
    show M.holds (M.isAFcn (M.tuple _))
    rw [tuple_eq h]; exact h.fcnIsAFcn _ _
  | _ => simp [Expr.isFcnForm] at hf

theorem den_exceptSelf (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (bs : List _root_.String) (e : Expr) :
    M.den ρ (e.exceptSelf bs) = M.den ρ e := by
  unfold Expr.exceptSelf
  split
  · next f k =>
    split
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      funext m
      rw [den, denUpdates_eq]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, den, List.lookup, beq_self_eq_true,
        ↓reduceIte]
      exact (except_at_self h (den_isAFcn h hρ hc.1 m)).symm
    · rfl
  · rfl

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
theorem den_onePoint (h : M.Axioms) : ∀ (T : List _root_.String) (Ig : List (_root_.String × List _root_.Nat)) (bs : List _root_.String) (e : Expr)
    {ρ : Scope U}, OnePointFree ρ → IgnScope ρ Ig →
    (∀ g ∈ bs, NotOp ρ g) → (∀ y ∈ e.binders, y ∉ onePointOps ∧ y ∉ Ig.map (·.1)) → M.den ρ (e.onePoint T Ig bs) = M.den ρ e
  | T, Ig, bs, .bool b, _, _, _, _, _ => by rw [onePoint_bool]
  | T, Ig, bs, .int n, _, _, _, _, _ => by rw [onePoint_int]
  | T, Ig, bs, .str s, _, _, _, _, _ => by rw [onePoint_str]
  | T, Ig, bs, .name g, _, _, _, _, _ => by rw [onePoint_name]
  | T, Ig, bs, .lambda ps b, _, _, _, _, _ => by rw [Expr.onePoint_lambda, den, den]
  | T, Ig, bs, .op o args, ρ, hρ, hI, hbs, hb => by
    have hD : ∀ a ∈ args, M.den ρ (a.onePoint T Ig bs) = M.den ρ a := fun a ha => by
      have := List.sizeOf_lt_of_mem ha
      exact den_onePoint h T Ig bs a hρ hI hbs fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨a, ha, hy⟩)
    have hL : ∀ ps b, .lambda ps b ∈ args → ∀ es : List (Exp U),
        M.den (M.bindParams ps (es.map .exp) ++ ρ) (b.onePoint T Ig (bs.filter (!ps.contains ·))) = M.den (M.bindParams ps (es.map .exp) ++ ρ) b :=
      fun ps b hm es => by
        have : sizeOf b < sizeOf (Expr.lambda ps b) := by simp; omega
        have := List.sizeOf_lt_of_mem hm
        have hps : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ Ig.map (·.1) := fun y hy => hb y (by
          simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
        exact den_onePoint h T Ig (bs.filter (!ps.contains ·)) b (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1)
          (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2)
          (fun g hg => (hbs g (List.mem_filter.1 hg).1).append _ (fun hm => by
            have h1 := (List.mem_filter.1 hg).2
            rw [bindParams_keys] at hm
            simp at h1
            exact h1 hm))
          fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨_, hm, by simp [Expr.binders, hy]⟩)
    have hLi : M.denList ρ (args.map (Expr.onePoint T Ig bs)) = M.denList ρ args := by
      rw [denList_eq, denList_eq, List.map_map]; exact List.map_congr_left hD
    rw [Expr.onePoint_op, den_openNode hρ T, den_callNode hI, den, den, denArgs_pick hD hL, hLi, List.isEmpty_map]
  | T, Ig, bs, .bind b x s body, ρ, hρ, hI, hbs, hb => by
    have hx : x ∉ onePointOps := (hb x (by simp [Expr.binders])).1
    have hxI : x ∉ Ig.map (·.1) := (hb x (by simp [Expr.binders])).2
    have hS : M.den ρ (s.onePoint T Ig bs) = M.den ρ s := by
      have : sizeOf s < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h T Ig bs s hρ hI hbs fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ u : U, M.den ((x, .exp fun _ => u) :: ρ) (body.onePoint T Ig (x :: bs)) = M.den ((x, .exp fun _ => u) :: ρ) body :=
      fun u => by
        have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
        exact den_onePoint h T Ig (x :: bs) body (hρ.cons hx _) (hI.cons hxI _) (fun g hg => NotOp.cons ((List.mem_cons.1 hg).imp id (hbs g)) _)
          fun y hy => hb y (by simp [Expr.binders, hy])
    have hR : ∀ F u : U, M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) (body.onePoint T Ig (x :: bs)) =
        M.den ((x, .exp fun _ => u) :: ("$self", .exp fun _ => F) :: ρ) body := fun F u => by
      have : sizeOf body < sizeOf (Expr.bind b x s body) := by simp; omega
      exact den_onePoint h T Ig (x :: bs) body ((hρ.cons (by simp [onePointOps]) _).cons hx _) ((hI.cons hI.self _).cons hxI _)
        (fun g hg => NotOp.cons ((List.mem_cons.1 hg).imp id fun hg' => NotOp.cons (.inr (hbs g hg')) _) _)
        fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_bind, den_emptyBound h hρ T, den_onePointNode h hρ hbs _ (by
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
      · have hs' := onePoint_ne_any (T := T) (Ig := Ig) (bs := bs) hs
        rw [den, den] <;> first | exact hs | exact hs' | simp only [hS, hB, hR]
  | T, Ig, bs, .record fs, ρ, hρ, hI, hbs, hb => by
    have hF : (fs.map fun fe => (fe.1, fe.2.onePoint T Ig bs)).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h T Ig bs fe.2 hρ hI hbs fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_record, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | T, Ig, bs, .recordSet fs, ρ, hρ, hI, hbs, hb => by
    have hF : (fs.map fun fe => (fe.1, fe.2.onePoint T Ig bs)).map (M.den ρ ·.2) = fs.map (M.den ρ ·.2) := by
      rw [List.map_map]
      refine List.map_congr_left fun fe hfe => ?_
      have : sizeOf fe.2 < sizeOf fe := by cases fe; simp; omega
      have := List.sizeOf_lt_of_mem hfe
      exact den_onePoint h T Ig bs fe.2 hρ hI hbs fun y hy => hb y (by simp only [Expr.binders, List.mem_flatMap]; exact ⟨fe, hfe, hy⟩)
    rw [Expr.onePoint_recordSet, den, den, denFields_eq, denFields_eq, hF]; simp only [List.map_map]; rfl
  | T, Ig, bs, .except f us, ρ, hρ, hI, hbs, hb => by
    have hf : M.den ρ (f.onePoint T Ig bs) = M.den ρ f := by
      have : sizeOf f < sizeOf (Expr.except f us) := by simp; omega
      exact den_onePoint h T Ig bs f hρ hI hbs fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_except, den_exceptSelf h hρ, den, den, denUpdates_eq, denUpdates_eq, hf, List.map_map]
    congr 1; funext m; congr 1
    refine List.map_congr_left fun q hq => ?_
    have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
    have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
    have h3 := List.sizeOf_lt_of_mem hq
    have hk : (q.1.map (Expr.onePoint T Ig bs)).map (M.den ρ) = q.1.map (M.den ρ) := by
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have h4 := List.sizeOf_lt_of_mem hk
      exact den_onePoint h T Ig bs k hρ hI hbs fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inl ⟨k, hk, hy⟩⟩)
    have hv : ∀ old : U, M.den (("@", .exp fun _ => old) :: ρ) (q.2.onePoint T Ig bs) = M.den (("@", .exp fun _ => old) :: ρ) q.2 :=
      fun old => den_onePoint h T Ig bs q.2 (hρ.cons (by simp [onePointOps]) _) (hI.cons hI.at _) (fun g hg => NotOp.cons (.inr (hbs g hg)) _) fun y hy => hb y (by
        simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨q, hq, Or.inr hy⟩)
    show (_, _) = (_, _)
    rw [hk]; congr 1; funext old; exact hv old
  | T, Ig, bs, .letIn x ps d body, ρ, hρ, hI, hbs, hb => by
    have hx : x ∉ onePointOps := (hb x (by simp [Expr.binders])).1
    have hxI : x ∉ Ig.map (·.1) := (hb x (by simp [Expr.binders])).2
    have hps : ∀ y ∈ ps, y ∉ onePointOps ∧ y ∉ Ig.map (·.1) := fun y hy => hb y (by simp [Expr.binders, hy])
    have hB : ∀ m : Meaning U, M.den ((x, m) :: ρ)
        (body.onePoint (if (d.onePoint T Ig (bs.filter (!ps.contains ·))).opens T then x :: T else T) Ig (bs.filter (· != x))) =
        M.den ((x, m) :: ρ) body := fun m => by
      have : sizeOf body < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h _ Ig (bs.filter (· != x)) body (hρ.cons hx m) (hI.cons hxI m) (fun g hg => NotOp.cons_ne (hbs g (List.mem_filter.1 hg).1)
        (by simpa using (List.mem_filter.1 hg).2) m) fun y hy => hb y (by simp [Expr.binders, hy])
    have hD0 : M.den ρ (d.onePoint T Ig (bs.filter (!ps.contains ·))) = M.den ρ d := by
      have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
      exact den_onePoint h T Ig (bs.filter (!ps.contains ·)) d hρ hI (fun g hg => hbs g (List.mem_filter.1 hg).1)
        fun y hy => hb y (by simp [Expr.binders, hy])
    have hD : ∀ as : List (Arg U), M.den (M.bindParams ps as ++ ρ) (d.onePoint T Ig (bs.filter (!ps.contains ·))) = M.den (M.bindParams ps as ++ ρ) d :=
      fun as => by
        have : sizeOf d < sizeOf (Expr.letIn x ps d body) := by simp; omega
        exact den_onePoint h T Ig (bs.filter (!ps.contains ·)) d (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1)
          (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2)
          (fun g hg => (hbs g (List.mem_filter.1 hg).1).append _ (fun hm => by
            have h1 := (List.mem_filter.1 hg).2
            rw [bindParams_keys] at hm
            simp at h1
            exact h1 hm))
          fun y hy => hb y (by simp [Expr.binders, hy])
    rw [Expr.onePoint_letIn, den_unusedLet, den_onePointNode h hρ hbs _ (by
      intro b' x' s' body' he
      cases he), den, den]
    simp only [hB, hD, hD0]
  | T, Ig, bs, .case arms other, ρ, hρ, hI, hbs, hb => by
    have hA : (arms.map fun a => (a.1.onePoint T Ig bs, a.2.onePoint T Ig bs)).map (fun a => (M.den ρ a.1, M.den ρ a.2)) =
        arms.map (fun a => (M.den ρ a.1, M.den ρ a.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have h1 : sizeOf q.1 < sizeOf q := by cases q; simp; omega
      have h2 : sizeOf q.2 < sizeOf q := by cases q; simp; omega
      have := List.sizeOf_lt_of_mem hq
      show (_, _) = (_, _)
      rw [den_onePoint h T Ig bs q.1 hρ hI hbs fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inl hy⟩),
          den_onePoint h T Ig bs q.2 hρ hI hbs fun y hy => hb y (by
            simp only [Expr.binders, List.mem_append, List.mem_flatMap]; exact .inl ⟨q, hq, .inr hy⟩)]
    cases other with
    | none => rw [Expr.onePoint_case, Option.map_none, den, den, denArms_eq, denArms_eq, hA]
    | some o =>
      have ho : M.den ρ (o.onePoint T Ig bs) = M.den ρ o := by
        have : sizeOf o < sizeOf (Expr.case arms (some o)) := by simp; omega
        exact den_onePoint h T Ig bs o hρ hI hbs fun y hy => hb y (by simp [Expr.binders, hy])
      rw [Expr.onePoint_case, Option.map_some, den, den, denArms_eq, denArms_eq, hA, ho]
termination_by T Ig bs e => sizeOf e
decreasing_by all_goals first | (simp_wf; omega) | (decreasing_tactic <;> omega)

/-- `den_onePoint` of any expression: the forms are written as their bounded form or value
(`Expr.rewriteForms`) with the same meaning, in every model of TLAPS's axioms and every scope
that binds none of `=`, `/\\`, `=>`, `\\in` and `{}`. -/
theorem den_rewriteForms (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) (e : Expr) (T : List _root_.String := [])
    (Ig : List (_root_.String × List _root_.Nat) := []) (bs : List _root_.String := [])
    (hI : IgnScope ρ Ig := by exact IgnScope.nil) (hbs : ∀ g ∈ bs, NotOp ρ g := by simp) :
    M.den ρ (e.rewriteForms T Ig bs) = M.den ρ e := by
  unfold Expr.rewriteForms
  split
  · next hb =>
    exact den_onePoint h T Ig bs e hρ hI hbs (bindsOk_iff hb)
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
  have key : ∀ l, M.den (M.bindParams ps l ++ ρ) d = M.den (M.bindParams ps l ++ ρ) (d.onePoint (ps ++ T) Ig []) :=
    fun l => (den_onePoint h (ps ++ T) Ig [] d (hρ.append _ fun p hp => (hps _ (bindParams_names p hp)).1)
      (hI.append _ fun p hp => (hps _ (bindParams_names p hp)).2) (fun g hg => absurd hg (List.not_mem_nil)) hb).symm
  simp only [key]
  refine den_agree _ fun y hy => lookup_bindParams_congr ρ ps l₁ l₂ hlen y fun j hj => hag j fun hmem => ?_
  simp only [Expr.ignored, List.mem_filter, Bool.not_eq_true'] at hmem
  have h1 := hmem.2
  rw [List.getD_eq_getElem?_getD, hj] at h1
  simp only [Option.getD_some] at h1
  rw [List.contains_iff_mem.2 (mentions_allNames hy)] at h1
  cases h1

theorem ignStep_scope (h : M.Axioms) {ρ : Scope U} (hρ : OnePointFree ρ) {T vs : List _root_.String}
    {acc : List (_root_.String × List _root_.Nat) × List (_root_.String × List _root_.String × Expr)}
    (hI : IgnScope ρ acc.1) (x : _root_.String) (ps : List _root_.String) (d : Expr) (hd : x ∉ allNames d) :
    IgnScope ((x, M.meaningOf ρ x ps d) :: ρ) (Module.ignStep T vs acc (x, ps, d)).1 := by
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

theorem ignoring_scope (h : M.Axioms) : ∀ (defs : List (_root_.String × List _root_.String × Expr)) (T vs : List _root_.String)
    {ρ : Scope U} (acc : List (_root_.String × List _root_.Nat) × List (_root_.String × List _root_.String × Expr)),
    OnePointFree ρ → IgnScope ρ acc.1 → Module.flat? defs = true →
    IgnScope (M.scopeOf ρ defs) (defs.foldl (Module.ignStep T vs) acc).1
  | [], T, vs, ρ, acc, _, hI, _ => hI
  | (x, ps, d) :: defs, T, vs, ρ, acc, hρ, hI, hf => by
    simp only [Module.flat?, Bool.and_eq_true, Bool.not_eq_true'] at hf
    obtain ⟨⟨⟨h1, _⟩, h3⟩, h4⟩ := hf
    rw [scopeOf_cons, List.foldl_cons]
    refine ignoring_scope h defs T vs _ (hρ.cons (fun hm => by rw [List.contains_iff_mem.2 hm] at h3; cases h3) _)
      (ignStep_scope h hρ hI x ps d (fun hm => by rw [List.contains_iff_mem.2 hm] at h1; cases h1)) h4

/-- The scope of a flat module's definitions, above constants `κ` that bind none of the operators the forms are read
by, binds each operator `Module.ignoring` gives to one that reads none of its arguments at the positions given. -/
theorem ignScope_scopeRec (h : M.Axioms) {κ : Scope U} (hκ : OnePointFree κ) (T vs : List _root_.String)
    (defs : List (_root_.String × List _root_.String × Expr)) (hf : Module.flat? defs = true) :
    IgnScope (M.scopeRec κ defs) (Module.ignoring T vs defs).1 := by
  rw [flat_scopeRec hf]
  exact ignoring_scope h defs T vs ([], []) hκ IgnScope.nil hf

end Manyanlib.Ref.Spec.Model
