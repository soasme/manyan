import Lean.Data.Json
import Manyanlib.Ref.Check

/-!
# Traces checkers print

A trace is read as TLC prints it (`readTlc`), or in ITF (`readItf`).

TLC prints each state as `State N: <...>` and the conjunction of its
variables' values, `/\ x = e`, up to a blank line (with `-difftrace`, of
those that change); a lasso ends with `Back to state K` or `State N:
Stuttering`. Manyan prints the same.

ITF is the trace format Apalache, Quint and Manyan's `-run-dir` write: a
JSON object whose `states` are records of the variables, and whose `loop`,
if any, is the state the last one goes back to. `#bigint`, `#set`, `#tup`
and `#map` are what they encode, an array is a sequence, an object a
record, and a string the model value of that name if the configuration has
one. A variant is written `{"tag": T, "value": v}`, the record
`[T |-> v]` (`Variant` of Apalache's `Variants`); only its type, in
`#meta.varTypes` as Apalache writes types, tells it from a record, so a
value is read by its type where the trace gives one.
-/
namespace Manyanlib.Ref

/-- What a type in Apalache's syntax says of how a value is written. -/
inductive Ty where
  | any
  | set (t : Ty) | seq (t : Ty) | tup (ts : List Ty) | fn (a b : Ty)
  | record (fs : List (String × Ty))
  | variant (tags : List (String × Ty))
  deriving Inhabited

namespace Ty

/-- A type, read from `cs` on: the type and what is left. -/
partial def parse (cs : List Char) : Ty × List Char :=
  let (a, rest) := one (ws cs)
  match ws rest with
  | '-' :: '>' :: rest => let (b, rest) := parse rest; (.fn a b, rest)
  | _ => (a, rest)
where
  ws (cs : List Char) : List Char := cs.dropWhile (·.isWhitespace)
  name (cs : List Char) : String × List Char :=
    let n := cs.takeWhile fun c => c.isAlphanum || c == '_'
    (String.ofList n, cs.drop n.length)
  /-- Types separated by `sep`, up to `close`. -/
  list {α : Type} (sep close : Char) (item : List Char → α × List Char) (cs : List Char) : List α × List Char :=
    match ws cs with
    | c :: rest => if c == close then ([], rest) else
      let (x, rest) := item (c :: rest)
      match ws rest with
      | c :: rest => if c == sep then let (xs, rest) := list sep close item rest; (x :: xs, rest)
        else if c == close then ([x], rest) else ([x], c :: rest)
      | [] => ([x], [])
    | [] => ([], [])
  one (cs : List Char) : Ty × List Char :=
    match cs with
    | '(' :: rest => let (t, rest) := parse rest
      match ws rest with
      | ')' :: rest => (t, rest)
      | rest => (t, rest)
    | '<' :: '<' :: rest =>
      let rec tup (cs : List Char) (acc : List Ty) : List Ty × List Char :=
        match ws cs with
        | '>' :: '>' :: rest => (acc.reverse, rest)
        | ',' :: rest => tup rest acc
        | [] => (acc.reverse, [])
        | cs => let (t, rest) := parse cs; tup rest (t :: acc)
      let (ts, rest) := tup rest []
      (.tup ts, rest)
    | '{' :: rest =>
      let (fs, rest) := list ',' '}' (fun cs =>
        let (f, rest) := name (ws cs)
        match ws rest with
        | ':' :: rest => let (t, rest) := parse rest; ((f, t), rest)
        | rest => ((f, Ty.any), rest)) rest
      (.record fs, rest)
    | _ =>
      let (n, rest) := name cs
      match n, ws rest with
      | "Set", '(' :: rest => let (t, rest) := parse rest; (.set t, (ws rest).drop 1)
      | "Seq", '(' :: rest => let (t, rest) := parse rest; (.seq t, (ws rest).drop 1)
      | tag, '(' :: rest =>
        if tag.isEmpty then (.any, rest) else
        let (t, rest) := parse rest
        let rest := (ws rest).drop 1
        match ws rest with
        | '|' :: more => match one (ws more) with
          | (.variant tags, rest) => (.variant ((tag, t) :: tags), rest)
          | (_, rest) => (.variant [(tag, t)], rest)
        | rest => (.variant [(tag, t)], rest)
      | _, rest => (.any, rest)

def ofString (s : String) : Ty := (parse s.toList).1

end Ty

mutual
/-- The value ITF writes as `j`, of the type `t`. -/
partial def itfVal (c : Ctx) (models : List String) (t : Ty) (j : Lean.Json) : M Val := do
  let elem (i : Nat) : Ty := match t with
    | .set e | .seq e => e
    | .tup ts => ts.getD i .any
    | _ => .any
  let seq (a : Array Lean.Json) : M Val := do
    c.mkFcn ((← a.toList.zipIdx.mapM fun (x, i) => itfVal c models (elem i) x).zipIdx.map
      fun (v, i) => (.int (i + 1), v))
  match j with
  | .null => undef "null in a trace"
  | .bool b => pure (.bool b)
  | .num n => if n.exponent == 0 then pure (.int n.mantissa) else undef s!"{n}, a number not an integer"
  | .str s => pure (if models.contains s then .model s else .str s)
  | .arr a => seq a
  | .obj o => match o.toList, t with
    | [("#bigint", .str n)], _ => match n.toInt? with
      | some i => pure (.int i)
      | none => undef s!"#bigint {n}"
    | [("#set", .arr a)], _ => do c.mkSet (← a.toList.mapM (itfVal c models (elem 0)))
    | [("#tup", .arr a)], _ => seq a
    | [("#map", .arr a)], _ => do
      let (ta, tb) := match t with | .fn a b => (a, b) | _ => (.any, .any)
      c.mkFcn (← a.toList.mapM fun
        | .arr #[k, v] => do pure (← itfVal c models ta k, ← itfVal c models tb v)
        | _ => undef "a #map entry that is not a pair")
    | [("#unserializable", _)], _ => unknown "a value the checker could not write"
    | fs, .variant tags => do
      let some (.str tag) := fs.lookup "tag" | undef "a variant without a tag"
      let some v := fs.lookup "value" | undef "a variant without a value"
      c.mkFcn [(.str tag, ← itfVal c models ((tags.lookup tag).getD .any) v)]
    | fs, _ => itfRecord c models (match t with | .record ts => ts | _ => []) fs

/-- A record, its fields from `#` on, as ITF's `#meta`, left out. -/
partial def itfRecord (c : Ctx) (models : List String) (types : List (String × Ty))
    (fs : List (String × Lean.Json)) : M Val := do
  c.mkFcn (← (fs.filter (!·.1.startsWith "#")).mapM fun (k, v) => do
    pure (.str k, ← itfVal c models ((types.lookup k).getD .any) v))
end

/-- The model values a value has. -/
partial def Val.models : Val → List String
  | .model m => [m]
  | .set l => l.flatMap Val.models
  | .fcn g => g.flatMap fun (k, v) => k.models ++ v.models
  | _ => []

/-- The states of an ITF trace, and the state its last goes back to. -/
def readItf (md : Model) (vars : List String) (text : String) : M (List State × Option Nat) := do
  let j ← match Lean.Json.parse text with
    | .ok j => pure j
    | .error why => undef s!"a trace that is not JSON: {why}"
  let models := md.c.w.defs.flatMap fun | (_, .val v) => v.models | _ => []
  let types := match (j.getObjValD "#meta").getObjVal? "varTypes" with
    | .ok (.obj o) => o.toList.filterMap fun | (x, .str t) => some (x, Ty.ofString t) | _ => none
    | _ => []
  let .ok (.arr states) := j.getObjVal? "states" | undef "an ITF trace without states"
  let states ← states.toList.mapM fun
    | .obj o => do asState vars (Val.canon (← itfRecord md.c models types o.toList))
    | _ => undef "a state that is not an object"
  let loopTo := match j.getObjVal? "loop" with
    | .ok (.num n) => if n.exponent == 0 then n.mantissa.toNat? else none
    | _ => none
  pure (states, loopTo)

/-- The conjuncts of `e`. -/
partial def conjunctsOf : Expr → List Expr
  | .op "/\\" [a, b] => conjunctsOf a ++ conjunctsOf b
  | e => [e]

/-- The state a conjunction `/\ x = e` of the variables says, each one
it leaves out as in `prev`, as TLC's `-difftrace` prints a state. -/
def tlcState (md : Model) (vars : List String) (prev : Option State) (text : String) : M State := do
  let e ← match parse text with
    | .ok e => pure e
    | .error why => unknown s!"a state the reference cannot read: {why}"
  let eqs := (conjunctsOf e).filterMap fun | .op "=" [.name x, v] => some (x, v) | _ => none
  vars.mapM fun x => match eqs.lookup x, prev.bind (·.lookup x) with
    | some v, _ => do pure (x, Val.canon (← md.c.ev .empty (modelValues md.c.w.defs v) v))
    | none, some v => pure (x, v)
    | none, none => undef s!"a state without the variable {x}"

/-- The states of the first trace TLC prints in `text`, and the state its
last goes back to. -/
def readTlc (md : Model) (vars : List String) (text : String) : M (List State × Option Nat) := do
  let mut states : Array State := #[]
  let mut loopTo := none
  let mut cur : Option (List String) := none   -- the lines of the state being read
  for l in (text.splitOn "\n").map (·.trimAsciiEnd.toString) ++ [""] do
    let start := l.startsWith "State " || l.startsWith "Back to state "
    if start || l.isEmpty then
      if let some ls := cur then states := states.push (← tlcState md vars states.back? (" ".intercalate ls))
      cur := none
    if l.startsWith "Back to state " then
      loopTo := (((l.drop 14).takeWhile Char.isDigit).toString.toNat?).map (· - 1)
      break
    if l.startsWith "State " then
      if l.endsWith ": Stuttering" then loopTo := some (states.size - 1); break
      if l.startsWith "State 1:" && !states.isEmpty then break
      cur := some []
    else if !l.isEmpty then cur := cur.map (· ++ [l])
  if states.isEmpty then undef "no state of a trace as TLC prints it"
  pure (states.toList, loopTo)

/-- A trace in ITF if it is JSON, else as TLC prints it. -/
def readTraceText (md : Model) (vars : List String) (text : String) : M (List State × Option Nat) :=
  if (Lean.Json.parse text).isOk then readItf md vars text else readTlc md vars text

end Manyanlib.Ref
