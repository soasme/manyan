import Manyanlib.Ref.Spec.TypeSound

/-!
# The standard's rows that are proved

The rows of docs/standards/types.md, §6, whose operator `hasTy_sound`
covers: each its definition's text, that text as ref's parser reads it,
and the rules giving it the row's type, its parameters of theirs. A row
with an operator for a parameter is a rule of any body (`allRow`, ...).
-/
namespace Manyanlib.Ref.Spec

/-- A row: its number, its parameters and their types, its text, its
expression, and its type. -/
structure Row where
  n : Nat
  params : Tys
  src : String
  e : Expr
  ty : Ty

private abbrev a : Ty := .var "a"
private abbrev b : Ty := .var "b"
private abbrev n1 (x : String) : Expr := .name x

def rows : List Row := [
  ⟨1, [], "1", .int 1, .int⟩,
  ⟨3, [], "\"s\"", .str "s", .str⟩,
  ⟨5, [], "TRUE", .bool true, .bool⟩,
  ⟨223, [], "FALSE", .bool false, .bool⟩,
  ⟨6, [], "BOOLEAN", .name "BOOLEAN", .set .bool⟩,
  ⟨7, [], "STRING", .name "STRING", .set .str⟩,
  ⟨8, [("p", .bool)], "~p", .op "~" [n1 "p"], .bool⟩,
  ⟨9, [("p", .bool), ("q", .bool)], "p /\\ q", .op "/\\" [n1 "p", n1 "q"], .bool⟩,
  ⟨10, [("p", .bool), ("q", .bool)], "p \\/ q", .op "\\/" [n1 "p", n1 "q"], .bool⟩,
  ⟨11, [("p", .bool), ("q", .bool)], "p => q", .op "=>" [n1 "p", n1 "q"], .bool⟩,
  ⟨12, [("p", .bool), ("q", .bool)], "p <=> q", .op "<=>" [n1 "p", n1 "q"], .bool⟩,
  ⟨13, [("x", a), ("y", a)], "x = y", .op "=" [n1 "x", n1 "y"], .bool⟩,
  ⟨14, [("x", a), ("y", a)], "x /= y", .op "#" [n1 "x", n1 "y"], .bool⟩,
  ⟨21, [("p", .bool), ("x", a), ("y", a)], "IF p THEN x ELSE y", .op "IF" [n1 "p", n1 "x", n1 "y"], a⟩,
  ⟨22, [("p", .bool), ("x", a), ("q", .bool), ("y", a)], "CASE p -> x [] q -> y",
    .case [(n1 "p", n1 "x"), (n1 "q", n1 "y")] none, a⟩,
  ⟨23, [("p", .bool), ("x", a), ("y", a)], "CASE p -> x [] OTHER -> y", .case [(n1 "p", n1 "x")] (some (n1 "y")), a⟩,
  ⟨24, [], "{}", .op "{}" [], .set a⟩,
  ⟨25, [("x", a), ("y", a)], "{x, y}", .op "{}" [n1 "x", n1 "y"], .set a⟩,
  ⟨26, [("x", a), ("S", .set a)], "x \\in S", .op "\\in" [n1 "x", n1 "S"], .bool⟩,
  ⟨27, [("x", a), ("S", .set a)], "x \\notin S", .op "\\notin" [n1 "x", n1 "S"], .bool⟩,
  ⟨28, [("S", .set a), ("T", .set a)], "S \\subseteq T", .op "\\subseteq" [n1 "S", n1 "T"], .bool⟩,
  ⟨29, [("S", .set a), ("T", .set a)], "S \\union T", .op "\\cup" [n1 "S", n1 "T"], .set a⟩,
  ⟨30, [("S", .set a), ("T", .set a)], "S \\intersect T", .op "\\cap" [n1 "S", n1 "T"], .set a⟩,
  ⟨31, [("S", .set a), ("T", .set a)], "S \\ T", .op "\\" [n1 "S", n1 "T"], .set a⟩,
  ⟨32, [("S", .set a)], "SUBSET S", .op "SUBSET" [n1 "S"], .set (.set a)⟩,
  ⟨33, [("S", .set (.set a))], "UNION S", .op "UNION" [n1 "S"], .set a⟩,
  ⟨34, [("S", .set a), ("T", .set b)], "S \\X T", .op "\\X" [n1 "S", n1 "T"], .set (.tuple [a, b])⟩,
  ⟨37, [("S", .set a), ("T", .set b)], "[S -> T]", .op "->" [n1 "S", n1 "T"], .set (.fcn a b)⟩,
  ⟨38, [("S", .set a), ("T", .set b)], "[f : S, g : T]", .recordSet [("f", n1 "S"), ("g", n1 "T")],
    .set (.record [("f", a), ("g", b)] none)⟩,
  ⟨41, [("x", a), ("y", b)], "[f |-> x, g |-> y]", .record [("f", n1 "x"), ("g", n1 "y")],
    .record [("f", a), ("g", b)] none⟩,
  ⟨42, [], "<<>>", .op "<<>>" [], .seq a⟩,
  ⟨43, [("x", a), ("y", b)], "<<x, y>>", .op "<<>>" [n1 "x", n1 "y"], .tuple [a, b]⟩,
  ⟨44, [("x", a), ("y", a)], "<<x, y>>", .op "<<>>" [n1 "x", n1 "y"], .seq a⟩,
  ⟨45, [("f", .fcn a b), ("x", a)], "f[x]", .op "app" [n1 "f", n1 "x"], b⟩,
  ⟨46, [("s", .seq a), ("i", .int)], "s[i]", .op "app" [n1 "s", n1 "i"], a⟩,
  ⟨47, [("t", .tuple [a, b])], "t[2]", .op "app" [n1 "t", .int 2], b⟩,
  ⟨48, [("r", .record [("f", a)] (some "b"))], "r.f", .op "app" [n1 "r", .str "f"], a⟩,
  ⟨49, [("r", .record [("f", a)] (some "b"))], "r[\"f\"]", .op "app" [n1 "r", .str "f"], a⟩,
  ⟨50, [("f", .fcn a b)], "DOMAIN f", .op "DOMAIN" [n1 "f"], .set a⟩,
  ⟨51, [("s", .seq a)], "DOMAIN s", .op "DOMAIN" [n1 "s"], .set .int⟩,
  ⟨52, [("t", .tuple [a, b])], "DOMAIN t", .op "DOMAIN" [n1 "t"], .set .int⟩,
  ⟨53, [("r", .record [] (some "a"))], "DOMAIN r", .op "DOMAIN" [n1 "r"], .set .str⟩,
  ⟨54, [("f", .fcn a b), ("x", a), ("y", b)], "[f EXCEPT ![x] = y]", .except (n1 "f") [([n1 "x"], n1 "y")], .fcn a b⟩,
  ⟨55, [("s", .seq a), ("i", .int), ("y", a)], "[s EXCEPT ![i] = y]", .except (n1 "s") [([n1 "i"], n1 "y")], .seq a⟩,
  ⟨56, [("t", .tuple [a, b]), ("y", b)], "[t EXCEPT ![2] = y]", .except (n1 "t") [([.int 2], n1 "y")], .tuple [a, b]⟩,
  ⟨57, [("r", .record [("f", a)] (some "b")), ("y", a)], "[r EXCEPT !.f = y]", .except (n1 "r") [([.str "f"], n1 "y")],
    .record [("f", a)] (some "b")⟩,
  ⟨58, [("x", a)], "x'", .op "'" [n1 "x"], a⟩,
  ⟨59, [("x", a)], "UNCHANGED x", .op "UNCHANGED" [n1 "x"], .bool⟩,
  ⟨60, [("A", .bool)], "ENABLED A", .op "ENABLED" [n1 "A"], .bool⟩,
  ⟨61, [("A", .bool), ("x", a)], "[A]_x", .op "[A]_" [n1 "A", n1 "x"], .bool⟩,
  ⟨62, [("A", .bool), ("x", a)], "<<A>>_x", .op "<<A>>_" [n1 "A", n1 "x"], .bool⟩,
  ⟨70, [], "Nat", .name "Nat", .set .int⟩,
  ⟨71, [], "Int", .name "Int", .set .int⟩,
  ⟨74, [("i", .int)], "-i", .op "-." [n1 "i"], .int⟩,
  ⟨75, [("i", .int), ("j", .int)], "i + j", .op "+" [n1 "i", n1 "j"], .int⟩,
  ⟨76, [("i", .int), ("j", .int)], "i - j", .op "-" [n1 "i", n1 "j"], .int⟩,
  ⟨77, [("i", .int), ("j", .int)], "i * j", .op "*" [n1 "i", n1 "j"], .int⟩,
  ⟨78, [("i", .int), ("j", .int)], "i \\div j", .op "\\div" [n1 "i", n1 "j"], .int⟩,
  ⟨79, [("i", .int), ("j", .int)], "i % j", .op "%" [n1 "i", n1 "j"], .int⟩,
  ⟨80, [("i", .int), ("j", .int)], "i ^ j", .op "^" [n1 "i", n1 "j"], .int⟩,
  ⟨81, [("i", .int), ("j", .int)], "i < j", .op "<" [n1 "i", n1 "j"], .bool⟩,
  ⟨82, [("i", .int), ("j", .int)], "i > j", .op ">" [n1 "i", n1 "j"], .bool⟩,
  ⟨83, [("i", .int), ("j", .int)], "i <= j", .op "<=" [n1 "i", n1 "j"], .bool⟩,
  ⟨84, [("i", .int), ("j", .int)], "i >= j", .op ">=" [n1 "i", n1 "j"], .bool⟩,
  ⟨85, [("i", .int), ("j", .int)], "i .. j", .op ".." [n1 "i", n1 "j"], .set .int⟩,
  ⟨87, [("S", .set a)], "Seq(S)", .op "Seq" [n1 "S"], .set (.seq a)⟩,
  ⟨88, [("s", .seq a)], "Len(s)", .op "Len" [n1 "s"], .int⟩,
  ⟨89, [("s", .seq a), ("t", .seq a)], "s \\o t", .op "\\o" [n1 "s", n1 "t"], .seq a⟩,
  ⟨90, [("s", .seq a), ("x", a)], "Append(s, x)", .op "Append" [n1 "s", n1 "x"], .seq a⟩,
  ⟨91, [("s", .seq a)], "Head(s)", .op "Head" [n1 "s"], a⟩,
  ⟨92, [("s", .seq a)], "Tail(s)", .op "Tail" [n1 "s"], .seq a⟩,
  ⟨93, [("s", .seq a), ("i", .int), ("j", .int)], "SubSeq(s, i, j)", .op "SubSeq" [n1 "s", n1 "i", n1 "j"], .seq a⟩,
  ⟨95, [("S", .set a)], "IsFiniteSet(S)", .op "IsFiniteSet" [n1 "S"], .bool⟩,
  ⟨96, [("S", .set a)], "Cardinality(S)", .op "Cardinality" [n1 "S"], .int⟩,
  ⟨97, [("x", a), ("y", b)], "x :> y", .op ":>" [n1 "x", n1 "y"], .fcn a b⟩,
  ⟨98, [("f", .fcn a b), ("g", .fcn a b)], "f @@ g", .op "@@" [n1 "f", n1 "g"], .fcn a b⟩,
  ⟨99, [("x", a), ("y", b)], "Print(x, y)", .op "Print" [n1 "x", n1 "y"], b⟩,
  ⟨100, [("x", a)], "PrintT(x)", .op "PrintT" [n1 "x"], .bool⟩,
  ⟨101, [("p", .bool), ("m", .str)], "Assert(p, m)", .op "Assert" [n1 "p", n1 "m"], .bool⟩,
  ⟨110, [("x", a)], "TLCEval(x)", .op "TLCEval" [n1 "x"], a⟩]

-- Each expression is what ref's parser reads of its text.
#guard rows.all fun r => (parse r.src).toOption.map reprStr == some (reprStr r.e)

/-- A row's parameter, or a literal of its operands. -/
local macro "arg" : tactic => `(tactic| first | exact .name (by decide) rfl | exact .str (by decide) | exact .int)
/-- Its operands. -/
local macro "args" : tactic => `(tactic| repeat first | exact .nil | (refine .cons ?_ ?_; · arg))

/-- An operator of just its parameters, in order. -/
private theorem opRow {K Γ o args T} (h : OpTy o (Γ.map (·.2)) T) (t : HasTys K Γ args (Γ.map (·.2))) :
    HasTy K Γ (.op o args) T := .op h t

/-- Each row's expression has the row's type. -/
theorem rows_typed (K : String → String → Prop) : ∀ r ∈ rows, HasTy K r.params r.e r.ty := by
  intro r hr
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  repeat' (rcases hr with rfl | hr)
  all_goals try subst hr
  all_goals first
    | exact .bool | exact .int | exact .str (by decide)
    | exact .const (by constructor)
    | (refine opRow ?_ ?_; · constructor
       args; done)
    | (refine .prime ?_; arg; done)
    | (refine .enum ?_; args; done)
    | (refine .seq ?_; args; done)
    | (refine .tuple ?_; args; done)
    | (refine .times (Ts := [a, b]) ?_; args; done)
    | (refine .proj (Ts := [a, b]) (i := 1) (by decide) ?_; arg; done)
    | (refine .field (fs := [("f", a)]) (w := some "b") (.head _) ?_; arg; done)
    | (refine .domTuple (Ts := [a, b]) ?_; arg; done)
    | (refine .domRec (fs := []) (w := some "a") (by simp) ?_; arg; done)
    | exact .except (by arg) (.cons (.fcn (by arg) .nil) (by arg) .nil)
    | exact .except (by arg) (.cons (.seq (by arg) .nil) (by arg) .nil)
    | exact .except (by arg) (.cons (.tuple (Ts := [a, b]) (i := 1) (by decide) .nil) (by arg) .nil)
    | exact .except (by arg) (.cons (.record (by decide) (.head _) .nil) (by arg) .nil)
    | exact .record (by decide) (.cons (by arg) (.cons (by arg) .nil))
    | exact .recordSet (Fs := [("f", a), ("g", b)]) (.cons (by arg) (.cons (by arg) .nil))
    | exact .case (.cons (by arg) (by arg) (.cons (by arg) (by arg) .nil))
    | exact .caseOther (.cons (by arg) (by arg) .nil) (by arg)

/-- T40, `[x \in S, y \in T |-> e]`, as ref's parser reads it: a function of
the pairs of `S \X T`. -/
theorem fcn2_typed {K Γ S T e x y c} {a b : Ty} (hx : x ∉ builtins) (hy : y ∉ builtins) (hxt : x ≠ "#t")
    (hS : HasTy K Γ S (.set a)) (hT : HasTy K Γ T (.set b))
    (he : HasTy K ((y, b) :: (x, a) :: ("#t", .tuple [a, b]) :: Γ) e c) :
    HasTy K Γ (.bind .fcn "#t" (.op "\\X" [S, T]) (.letIn x [] (.op "app" [.name "#t", .int 1])
      (.letIn y [] (.op "app" [.name "#t", .int 2]) e))) (.fcn (.tuple [a, b]) c) := by
  have hb : ("#t" == x) = false := beq_eq_false_iff_ne.2 (Ne.symm hxt)
  exact .fcn (by decide) (.times (Ts := [a, b]) (.cons hS (.cons hT .nil)))
    (.letIn hx (.proj (Ts := [a, b]) (i := 0) (by simp) (.name (by decide) rfl))
      (.letIn hy (.proj (Ts := [a, b]) (i := 1) (by simp) (.name (by decide) (by simp [List.lookup, hb]))) he))

/-- `[f EXCEPT ![x].n = @ + 1, ![y] = r]`: a path, `@`, and a second update. -/
example {K} : HasTy K [("f", .fcn a (.record [("n", .int)] none)), ("x", a), ("y", a), ("r", .record [("n", .int)] none)]
    (.except (n1 "f") [([n1 "x", .str "n"], .op "+" [n1 "@", .int 1]), ([n1 "y"], n1 "r")])
    (.fcn a (.record [("n", .int)] none)) :=
  .except (by arg) (.cons (.fcn (by arg) (.record (by decide) (.head _) .nil)) (.op .add (.cons (by arg) (.cons .int .nil)))
    (.cons (.fcn (by arg) .nil) (by arg) .nil))

end Manyanlib.Ref.Spec
