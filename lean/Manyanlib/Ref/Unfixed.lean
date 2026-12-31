import Manyanlib.Ref.Sem

/-!
# Which recursive operators have a fixed point shown

`Den.knotFn` takes a fixed point of a `RECURSIVE` definition where one exists, so a call means what
every model gives only where one exists in each. Two kinds of definition have one shown:

* those no call of which comes back to itself inside a set or function formed from the elements of a
  set `ref` may keep unevaluated (the predicate of `{x \in Nat : P}`, the body of `{e : x \in Nat}` or
  `[x \in Nat |-> e]`): expanding the definition ends where it ends, or `ref` answers nothing
  (`Manyanlib/Ref/Spec/Recursive.lean`);
* a set `x(ps) == {y \in S : p}` that only grows (`unf?`, `Mono.exists`).

Of any other, `R(n) == {x \in Nat : x = n \/ ~(x \in R(n + 1))}`, a non-number `v` with `v + 1 = v`
leaves `R(v)` without a solution: no answer holds in every model, so `flatten` answers `unknown`
(`unfixed?`).
-/
namespace Manyanlib.Ref

/-- The connectives `Pos` and `Neg` read. -/
def posOps : List _root_.String := ["/\\", "\\/", "\\in", "\\notin", "~", "{}"]

/-- Whether `e` is of `Pos x av`. -/
def pos? (x : _root_.String) (av : List _root_.String) : Expr → Bool
  | .op o [a, b] => !mentions? x (.op o [a, b]) ||
      (if o == "/\\" || o == "\\/" then pos? x av a && pos? x av b
       else if o == "\\in" then
         match b with
         | .op x' args => x' == x && !mentions? x a && args.all fun c => !mentions? x c
         | _ => false
       else false)
  | .bind .ex y s b => !mentions? x (.bind .ex y s b) ||
      (!decide (y ∈ posOps) && !decide (y ∈ av) && y != x && !mentions? x s && pos? x av b)
  | e => !mentions? x e
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

/-- Whether `e` is of `Neg x`. -/
def neg? (x : _root_.String) : Expr → Bool
  | .op o [a, b] => !mentions? x (.op o [a, b]) ||
      (if o == "/\\" || o == "\\/" then neg? x a && neg? x b
       else if o == "\\notin" then
         match b with
         | .op x' args => x' == x && !mentions? x a && args.all fun c => !mentions? x c
         | _ => false
       else false)
  | e => !mentions? x e
termination_by e => sizeOf e
decreasing_by all_goals (simp_wf; omega)

/-- Whether `Unf x Q z y ps S p` holds. -/
def unf? (x Q z y : _root_.String) (ps : List _root_.String) (S p : Expr) : Bool :=
  !decide (x ∈ posOps) && !decide (x ∈ ps) && ps.all (fun q => !decide (q ∈ posOps)) && !decide (y ∈ posOps) &&
  y != x && !mentions? y S && !mentions? x S && pos? x [Q, z] p && !decide (Q ∈ posOps) && y != Q &&
  !decide (Q ∈ ps) && z != Q && z != x && !mentions? Q S && !mentions? Q p && !mentions? z p

/-- Whether the set `S` may be one `ref` keeps unevaluated: it reaches, through `ρ`, `Nat` or another set
that is infinite or may be too large to enumerate. -/
def lazySet (ρ : Env) (S : Expr) : Bool :=
  ["Nat", "Int", "Real", "STRING", "Seq", "SUBSET", "->", "\\X"].any fun o => reaches ρ o 32 (namesIn S)

/-- The names `e` uses inside a set or function it forms from the elements of a set `lazySet` (the
predicate of `{x \in S : P}`, the body of `{e : x \in S}` and `[x \in S |-> e]`): evaluated of each element,
not when the set is formed, so a definition that uses itself there is expanded without end, unseen. A
set `ref` enumerates is evaluated of every element at once, and expanding a definition in it ends or
`ref` answers nothing. -/
partial def lazyNames (ρ : Env) (e : Expr) : List String :=
  (match e with
   | .bind .filter _ S b | .bind .map _ S b | .bind .fcn _ S b | .bind .recfcn _ S b => if lazySet ρ S then namesIn b else []
   | _ => []) ++ ((e.mapKids (m := StateM (List Expr)) fun k => do modify (k :: ·); pure k).run []).2.flatMap (lazyNames ρ)

/-- Whether the recursive operator `x(ps) == d` of `defs`, of which `k` parameters are its context's
(a `LET`'s), has no fixed point shown: it uses itself, or an operator that comes back to it, inside a set
or function it forms from the elements of a set `ref` may keep unevaluated, and is not a set that only grows by itself. -/
def unfixed? (defs : List (_root_.String × List _root_.String × Expr)) (x : _root_.String) (k : _root_.Nat) : Bool :=
  match defs.find? (·.1 == x) with
  | some (_, ps, d) =>
    let ρ : Env := defs.map fun (y, qs, e) => (y, if qs.isEmpty then .expr e [] else .op qs e [])
    let back := (lazyNames ρ d).filter fun y => reaches ρ x 32 [y]
    !(ps.drop k).isEmpty && !back.isEmpty &&
      !(match d with
        | .bind .filter y S p => unf? x (x ++ "!1") (x ++ "!2") y ps S p && back.all (· == x)
        | _ => false)
  | none => false

end Manyanlib.Ref
