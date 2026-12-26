# Writing a frontend for Manyan

A frontend is a tool with a language of its own (Quint, a DSL, a
translator from code) that checks its models with Manyan. It builds the
model in memory through the IR in `manyan.h` and checks it in process,
with no TLA⁺ text, no `.cfg` file and no `manyan` executable. Rust, Python
and JavaScript have the IR too.

The IR builds what Manyan's parser builds from text. Everything after the
parser is shared: the resolver, the level checker, the configuration's
setup, the search and the report. A model gets the same verdicts, counts,
traces and messages through the IR as through its text.
`make test-ir` holds Manyan to that. It makes every test of `tests/spec`
again through the IR, from the parser's own output, and expects the same
output.

## A first model

[`examples/ir/counter.c`](../examples/ir/counter.c) builds this module and
its configuration, and checks them:

```tla
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 3
====
```

```c
ManyanIR *ir = manyan_ir_new(MANYAN_IR_VERSION);
manyan_ir_module(ir, "Counter");
manyan_ir_extends(ir, "Naturals");
manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);

manyan_ir_locate(ir, 4, 1, 4, 13);
ManyanNode init[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)};
manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, init)), 0);

manyan_ir_locate(ir, 5, 1, 5, 18);
ManyanNode x = manyan_ir_name(ir, "x"), sum[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 1)};
ManyanNode next[] = {manyan_ir_op(ir, MANYAN_OP_PRIME, 1, &x), manyan_ir_call(ir, "+", 2, sum)};
manyan_ir_add(ir, manyan_ir_define(ir, "Next", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, next)), 0);

manyan_ir_locate(ir, 6, 1, 6, 12);
ManyanNode less[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 3)};
manyan_ir_add(ir, manyan_ir_define(ir, "Inv", 0, NULL, manyan_ir_call(ir, "<", 2, less)), 0);

manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");
manyan_ir_model(ir, MANYAN_MODEL_NEXT, "Next");
manyan_ir_model(ir, MANYAN_MODEL_INVARIANT, "Inv");

manyan_std_init();
ManyanResult r;
ManyanOptions o = {.check_deadlock = 1, .result = &r};
int status = manyan_check_ir(ir, &o);   /* 12: Inv is violated, at x = 3 */
manyan_ir_free(ir);
```

It prints TLC's report, with the frontend's locations:

```
Error: Invariant Inv is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
x = 0

State 2: <Next line 5, col 1 to line 5, col 18 of module Counter>
x = 1
...
```

## A whole frontend

[`examples/ir/guards.py`](../examples/ir/guards.py) is a frontend in 89
lines of Python: Guards, a made-up language of guarded rules. It reads a
source, builds its model, checks it, and prints the trace in the
source's own lines:

```
var small = 0
var big = 0
rule fill: small < 3 -> small := 3
rule pour: small > 0 and big < 5 -> small := small - 1, big := big + 1
rule empty: big == 5 -> big := 0
check big != 4
```

```
start                                                                  {'small': 0, 'big': 0}
rule fill: small < 3 -> small := 3                                     {'small': 3, 'big': 0}
rule pour: small > 0 and big < 5 -> small := small - 1, big := big + 1 {'small': 2, 'big': 1}
...
fails: check big != 4
```

Each rule is a definition, located at its line; `Next` is their
disjunction. A trace's actions name those definitions and their places,
so each step maps back to its rule.

[`examples/pyspec`](../examples/pyspec/README.md) is a larger one, and
experimental: a spec language with Python's syntax and TLA⁺'s meaning. It
reads a spec with Python's `ast`, builds the IR through the Python package,
and prints the trace in the spec's own names and lines. It holds ports of
[tlaplus/Examples](https://github.com/tlaplus/Examples) models, each checked
against its TLA⁺ original: the same verdict, counts, trace and state graph.

## The builder

Each `manyan_ir_` call makes a node and returns its handle, a
`ManyanNode`; 0 means none. The builder owns every node and copies every
string it is given. `manyan_ir_free` frees it, and its handles with it.

**Parts.** A node is a part of at most one other, and is made before it,
so the IR is a tree and cannot hold a cycle. To use `x` twice, make the
name twice, as the example does.

**Sorts.** Handles are of five sorts, and a call takes each part of the
sort it expects:

| Sort | Made by |
|---|---|
| expression | `bool`, `int`, `numeral`, `string`, `name`, `call`, `through`, `op`, `lambda`, `bind`, `let`, `if`, `case`, `record`, `record_set`, `field`, `except`, `at`, `label`, `fairness`, `assume_prove`, `model_value` |
| parameter | `param`: a definition's or lambda's parameter, of arity 0 or more |
| bound | `bounds`: `x, y \in S`, `<<x, y>> \in S`, or unbounded names |
| path | `path`: the `!.a[k]` of an EXCEPT |
| unit | `constant`, `variable`, `define`, `function_def`, `recursive`, `instance`, `assume`, `axiom`, `theorem` |

**Modules.** `manyan_ir_module` begins a module. The first one begun is
the root, the one checked, and messages name modules by their names.
`manyan_ir_extends` and `manyan_ir_add` apply to the module begun last.
`manyan_ir_add(ir, unit, local)` adds a unit, LOCAL where `local` is 1.
`manyan_ir_nested(ir, name)` begins a module nested in the module begun
last, after what that holds; what is added next is the nested module's,
until `manyan_ir_end(ir)`. As in text, what is made after it ends sees it.
A module can extend or instantiate another IR module, or a standard
module (Naturals, Sequences, FiniteSets, TLC, Apalache and the
CommunityModules). Their operators, natives included, work as they do
for text.

**Names.** Names follow TLA⁺'s scoping, and the resolver checks them as
it checks text, with SANY's messages. A frontend whose language allows
shadowing renames. The operators of modules are definitions, called by
name with `manyan_ir_call` from a module the IR module extends, as TLA⁺
has them: `+`, `-`, `-.` (prefix minus), `\div`, `..`, `Append`,
`Cardinality`, `@@`, `:>`. TLA⁺'s own operators are `manyan_ir_op`'s.

| TLA⁺ | Call |
|---|---|
| `TRUE`, `42`, `"s"` | `bool(1)`, `int(42)` (or `numeral("42")`, of any size), `string("s", 1)` |
| `\h2A`, `1.5` | `numeral("\\h2A")`, `numeral("1.5")`: any numeral as TLA⁺ writes it |
| `-1` | `int(-1)`, or `call("-.", 1, &one)` of `numeral("1")` (a numeral has no sign), also as a constant's value in `assign` |
| `x`, `F(a, b)`, `I!F(a)` | `name("x")`, `call("F", 2, args)`, `through(name("I"), "F", 1, args)` |
| `\in(a, S)`, by its name | `call("\\in", 2, args)`; `op(MANYAN_OP_IN, …)` is `a \in S` |
| `F(x)!2!<<`, `F!(a)` | `through(through(call("F", …), "2", 0, NULL), "<<", 0, NULL)`; `1`…, `<<`, `>>`, `:`, `@`, and `()` with its arguments |
| `lab(x) :: e` | `label("lab", 1, {"x"}, e)` |
| `a = b`, `x'`, `{a, b}`, `<<a, b>>`, `f[a]`, `[S -> T]` | `op(MANYAN_OP_EQ, …)`, `PRIME`, `SET_ENUM`, `TUPLE`, `APPLY`, `FUNCTION_SET` |
| `/\` and `\/` as bulleted lists | `op(MANYAN_OP_AND_LIST, n, …)`, `OR_LIST` |
| `[A]_v`, `<<A>>_v`, `WF_v(A)` | `op(MANYAN_OP_SQ_ACTION, 2, {A, v})`, `ANGLE_ACTION`, `fairness(0, v, A)` |
| `\A x \in S : p` | `bind(MANYAN_BIND_FORALL, 1, &b, p)`, `b = bounds(1, {"x"}, 0, S)` |
| `{x \in S : p}`, `{e : x \in S}`, `[x \in S \|-> e]`, `CHOOSE` | `MANYAN_BIND_FILTER`, `MAP`, `FUNCTION`, `CHOOSE` |
| `LAMBDA x : e` | `lambda(1, {param("x", 0)}, e)` |
| `LET D == … IN e` | `let(1, {define(…)}, e)` |
| `IF`, `CASE … [] OTHER -> o` | `if(c, t, e)`, `case(n, guards, arms, o)` |
| `[a \|-> 1]`, `[a : S]`, `r.a` | `record`, `record_set`, `field(r, "a")` |
| `[f EXCEPT ![k].a = @ + 1]` | `except(f, 1, {path(2, {k, 0}, {NULL, "a"})}, {… at() …})` |
| `F(x) == e`, `f[x \in S] == e` | `define("F", 1, {param("x", 0)}, e)`, `function_def("f", 1, {bounds(…)}, e)` |
| `I == INSTANCE M WITH c <- e` | `instance("I", 0, NULL, "M", 1, {"c"}, {e})` |
| `ASSUME p`, `AXIOM p`, `THEOREM T == p` | `assume(NULL, p)`, `axiom(NULL, p)`, `theorem("T", p)` |
| `THEOREM ASSUME a PROVE g` | `theorem(NULL, assume_prove(1, {a}, g))`, an assumption of one too |

**Locations.** `manyan_ir_locate(ir, line, col, end_line, end_col)` gives
the frontend's location of the nodes made after it, until the next call.
In Python, `with ir.located(line, col, end_line, end_col):` locates
the block's nodes and then restores what was there, so a parent made after
its children keeps its own place. `manyan_ir_locate_part` locates a name within a node: a record's field, a
bound name, an instance's target. Lines and columns count from 1, and an
unlocated node is at line 0.

**Misuse.** A call that cannot be right makes no node and returns 0: a bad
handle, a part used twice or of the wrong sort, a wrong count, a NULL or
empty name. Examples are an operator with the wrong number of parts, or a
statement given twice. `manyan_ir_error` gives the first such error and
keeps it, with the location in effect where there is one, and every call
after it returns 0. A check refuses a builder
that has one, with status `MANYAN_ERROR`, and `manyan_error` gives it.
These limits also apply: a name of at most 64 KiB, 2²⁴ parts to a node,
2²⁶ nodes, and 32 steps to a path. A string may hold NUL; a name may not.

## The model

What a `.cfg` file says, on the builder:

```c
manyan_ir_model(ir, MANYAN_MODEL_SPECIFICATION, "Spec");
manyan_ir_model(ir, MANYAN_MODEL_PROPERTY, "Liveness");   /* INVARIANT, PROPERTY, CONSTRAINT, ...: any number */
manyan_ir_model(ir, MANYAN_MODEL_CHECK_DEADLOCK, "FALSE");
manyan_ir_assign(ir, "N", manyan_ir_int(ir, 3));          /* CONSTANT N = 3 */
manyan_ir_assign(ir, "Procs", set_of_model_values);       /* model values: manyan_ir_model_value */
manyan_ir_replace(ir, "Max", "MaxImpl");                  /* CONSTANT Max <- MaxImpl */
manyan_ir_assign_in(ir, NULL, "D", 1, args, value);       /* CONSTANT D(0) = 5: a row of D */
manyan_ir_replace_in(ir, "Lib", "Limit", "Small");        /* CONSTANT Limit <- [Lib] Small */
```

INIT, NEXT, SPECIFICATION, SYMMETRY, VIEW, ALIAS and CHECK_DEADLOCK come
at most once each, as Manyan's own `_PERIODIC` and `_RL_REWARD`
(`MANYAN_MODEL_PERIODIC`, `MANYAN_MODEL_RL_REWARD`); `_POSSIBLE`
(`MANYAN_MODEL_POSSIBLE`) is a list. An assigned value, and an argument
of `assign_in`, is made of numbers, strings, Booleans, model values and
sets of them; a numeral past 64 bits is `-strict`'s integer, as in a
`.cfg` file.

## Checking

`manyan_check_ir(ir, &options)` checks the model as `manyan_check` checks
a file, and `manyan_explore_ir` loads it to step with `manyan_initial`,
`manyan_next` and `manyan_eval`. Every option applies except `spec` and
`config`, which the IR gives: workers, simulation, `-strict`, limits,
`result`, `dump_trace` and the rest. `ManyanResult` gives the
counterexample as values. What only TLA⁺ text has, an IR check leaves
out: it writes no trace exploration spec, and refuses `-fmt`, `-lint`,
`-typecheck` and `-symbolic`.

A check copies what it needs out of the builder. One builder can be
checked any number of times, and grown between checks.

A module the IR extends or instantiates and does not build is a standard
module, or one of TLC's `-DTLA-Library`, given as a Java property in
`properties` (`"TLA-Library=dir"`; directories, jars and zips separated
by `:`, `;` on Windows). A frontend that mixes its own nodes with a
hand-written `PyLib.tla`:

```python
ir.extends("PyLib")   # PyLib.tla in ./lib
run = ir.check(properties=["TLA-Library=lib"])
```

An IR run has no spec file, so it reads no module beside one, and no
`tlasm_modules/` on its own: give that directory in `TLA-Library` too.

## Errors and traces in the frontend's terms

Every message that names a location names the frontend's, as the trace
above does, in TLC's form: `line 5, col 1 to line 5, col 18 of module
Counter`. A frontend need not parse the report:

```c
const char *manyan_error(void);        /* the last check's first error message, as printed, or NULL */
ManyanLocation manyan_error_at(void);  /* where: {module, line, col, end_line, end_col}; module NULL for nowhere */
```

An error evaluating the model whose message names no place, as `The
second argument of \div is 0.`, is still located: at the innermost
expression TLC was evaluating, the last of the nested expressions TLC
prints (which Manyan's report leaves out). Through the IR that is the
innermost node the frontend located, so a frontend points at the rule
or line of its own source that failed, as
[`examples/ir/guards.py`](../examples/ir/guards.py) does.

Where TLC's text names no place for a definition that takes parameters or
an invariant that is not a state predicate, `manyan_error_at` gives the
definition's, and for a deadlock the next-state action's.

They live until the next check. In a trace, each action is a record with a
`location` field (`r.actions[i]`), so each step maps back to the
frontend's source.

## Rust, Python and JavaScript

Each binding has the same calls, as methods, with a slice, list or array
in place of each count and its array. Each comes with the counter as an
example, and its tests check it as its text is checked.

- **Rust**: `manyan::Ir`, with `Node`, `Op`, `Binder` and `Statement`
  typed, and `Ir::check(&Options)`, whose `Outcome` has `error` and `at`
  ([`crates/manyan/examples/ir_counter.rs`](../crates/manyan/examples/ir_counter.rs)).
  `let_` and `if_` stand for Rust's keywords.
- **Python**: `manyan.IR()`, with `ir.EQ`, `ir.FORALL` and `ir.INIT`, and
  `ir.check(**options)`, whose `Run` has `error` and `at`
  ([`examples/ir/counter.py`](../examples/ir/counter.py)). `if_`,
  `lambda_` and `except_` stand for Python's keywords.
- **JavaScript** (npm `@soasme/manyan`): `new IR()`, and `await
  ir.check(args)`, with the command line's options, giving `error` and
  `at` beside run's result
  ([`examples/ir/counter.mjs`](../examples/ir/counter.mjs)). It keeps the
  calls, and makes them again in a Worker of its own, so a misuse shows in
  the check's `error`.

In all three, `path` takes one list of steps, each a node or a field's
name.

The JavaScript package is WebAssembly, and has its limits:

- One worker. WebAssembly cannot fork, so `-workers N` gives the same
  answer, no faster.
- No `-jit`, which needs a C compiler when it runs.
- At most 4 GB of memory, and `-memory` counts what the heap grows by.
- Recursion holds about a thousand calls in a browser, against 5000
  natively. Node's 64 MB stack holds more.
- No `IOExec`. `-metadir`, checkpoints and `-recover` work only on files
  in memory.

A native Node addon over the C library would lift these. It is not built
yet.

## What IR version 1 leaves out

- Proofs, `USE` and `HIDE`, which only TLAPS reads. A theorem is its
  statement only, and an `ASSUME … PROVE` declares nothing with `NEW`.
- A JSON form of the IR. The builder is the one interface.

`make test-ir` counts the tests of `tests/spec` that use these, by reason,
apart from the rest.

## Stability

- `MANYAN_IR_VERSION` is 1. `manyan_ir_new(v)` refuses a version newer
  than the library's, and reads every version it has shipped.
- Within a version, calls and enum values are only added: none is
  renamed, renumbered or given a new meaning. An addition comes in a
  minor release. A change makes a new version, and the old one stays
  readable for at least two minor releases.
- What a model means is TLA⁺'s, as Manyan checks it. Where Manyan follows
  TLC's answer, an IR model gets it too, as text does.
- The IR adds no field to `ManyanOptions` or `ManyanResult`, and
  `tests/abi.c` holds their layouts, so a change to them is a deliberate
  one.
- Not promised: the text of messages, which follows TLC's.
