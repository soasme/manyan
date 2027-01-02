# Standard modules

TLC computes some operators of its modules in Java instead of from their
TLA⁺ definitions: the operators of its own standard modules and some of
CommunityModules'. Manyan computes them in C. This document lists them and
says how one is written.

## Built in

Naturals, Integers, Reals, Sequences, FiniteSets, TLC, Bags,
Randomization, RealTime, Toolbox, TLCExt and Json are built into `manyan.c`: a
spec need not supply them, and one it supplies is read in their place.
TLCExt has its operators of counterexamples, fingerprints and interaction.
As TLC since 3ebc60c, it has no `Trace`: a history variable names a
behavior's states. Of TLCExt, `TLCFP` is TLC's fingerprint of the value under `-fp`'s
polynomial, which TLC picks at random without it
([limitations](manual.md#limitations)).
`PickSuccessor(e)` asks on standard input, as TLC does, whether to take
each step to a state not yet seen where `e` is false: yes (or an empty
line), no, explored (taken, but not expanded), or print the two states or
what changes. At the end of the input Manyan stops, where TLC asks
again while it reports the error.

## Apalache and Variants

`Apalache` and `Variants` are modules of Apalache's manual. A spec that
`EXTENDS` them is checked as any other: by default, with `-simulate` and with
`-jit`, no copy beside the spec is needed. A copy the spec has, or one in
`-DTLA-Library` or `tlasm_modules/`, is read in their place. TLC has neither
module; `-backend` gives a checker both ([backends.md](backends.md#installed-modules)).
Values have no types here, so each operator is what the manual says of its value.

| operator | meaning |
|---|---|
| `x' := e` | `x' = e` |
| `Variant(tag, v)` | the record `[t \in {tag} \|-> v]`: two variants are equal when their tag and value are |
| `VariantTag(v)` | the tag |
| `VariantGetUnsafe(tag, v)` | `v[tag]`. Another tag is an error, as a record has no such field (TLC's) |
| `VariantGetOrElse(tag, v, d)` | the value under `tag`, else `d` |
| `VariantFilter(tag, S)` | the values of the elements of `S` tagged `tag`, without the tag |
| `UNIT` | the value of a variant that carries nothing |
| `MkSeq(n, F)` | `<<F(1), .., F(n)>>` |
| `FunAsSeq(f, len, cap)` | `<<f[1], .., f[len]>>`, made from `f[1..cap]`: `f` needs all of them, as in TLC with Apalache's module |
| `SetAsFun(R)` | the function over the first components of the pairs `R`, taking a second component by `CHOOSE` |
| `ApaFoldSet(Op, v, S)`, `ApaFoldSeqLeft(Op, v, s)` | the fold of `Op` from `v` over the elements of `S`, in the order of `CHOOSE`, or of `s`, first to last |
| `Repeat(F, n, x)` | `F(F(x, 1), 2)`, `n` times: `x` when `n` is 0 |
| `Guess(S)` | an element of `S`: `CHOOSE`'s, the same each time. An empty `S` is an error |
| `Skolem(e)`, `Expand(S)`, `ConstCardinality(e)` | their argument: they are hints to Apalache |
| `Gen(n)` | `{}`, with a warning: it is a value of the type its use has, and explicit state has no types. `-symbolic` gives it |

The variants' operators are a record's, and so TLC evaluates them the same way.
Apalache 0.63.0's manual does not document `VariantUnwrap`, which an earlier Apalache had, so it is not defined.

## CommunityModules

A module of [CommunityModules](https://github.com/tlaplus/CommunityModules)
is read from the spec's directory, as TLC reads it from its class path. Its
operators come from their definitions, except those below: TLC overrides
them in Java from the jar, and Manyan in `manyan-std.c`, giving what that Java
gives, error messages included.
With `-strict` they stand too, but for those that give another value than
their definitions ([strict.md](strict.md)).

| module | operators |
|---|---|
| BagsExt | `FoldBag` |
| Bitwise | `And`, `Or`, `Xor`, `Not`, `shiftR`, on Java's 32-bit ints |
| Combinatorics | `choose` |
| CSV | `CSVWrite`, `CSVWriteRecord`, `CSVRead`, `CSVRecords` (a line too short for `CSVRead`'s columns fails in `CSVRead`, where TLC fails when the record is used) |
| FiniteSetsExt | `FoldSet`, `Quantify` (not `kSubset`, a set TLC's Java keeps unevaluated: Manyan's is the definition's, the same set, but its errors are the definition's, for a first argument not a number, a second not a set, a non-set tested for membership, and a set of an infinite one printed) |
| DyadicRationals | `Reduce`, and so `Add` and `Half` |
| Functions | `FoldFunction`, `FoldFunctionOnSet`, `IsInjective`, `AntiFunction` |
| Graphs | `SimplePath`, `AreConnectedIn`, `IsStronglyConnected` |
| IOUtils | `IOEnv`, `atoi`, `IOExec`, `IOEnvExec`, `IOExecTemplate`, `IOEnvExecTemplate`, `Serialize` (format `TXT`; another format is the definition's; an error evaluating its value or file stops the check, where TLC gives `exitValue` 1 and the error's Java text, where a value, file or charset not a string gives it, as TLC, with its `ClassCastException`), `Deserialize` (format `TXT`, in UTF-8, US-ASCII, ISO-8859-1 or UTF-16; another format or charset is the definition's; an error evaluating its file stops the check); `IOSerialize`, `IODeserialize` (TLC's binary values, gzip'd by the `gzip` program; not a model value, which TLC writes as its index in the run: the check stops, saying so; a string as Java's low byte of each UTF-16 unit) |
| Json | `ToJson`, `ToJsonArray`, `ToJsonObject`, `JsonSerialize`, `ndJsonSerialize`, `JsonDeserialize`, `ndJsonDeserialize` |
| SequencesExt | `SetToSeq`, `SetToSeqs`, `Contains`, `LongestCommonPrefix`, `FoldSeq`, `FoldLeft`, `FoldRight`, `FoldLeftDomain`, `FoldRightDomain`, `ReplaceFirstSubSeq` and `ReplaceAllSubSeqs` (of strings; of other values the definitions'), `SelectInSeq`, `SelectInSubSeq`, `SelectLastInSeq`, `SelectLastInSubSeq`, `RemoveFirst`, `RemoveFirstMatch`, `Suffixes`, `AllSubSeqs`, `IsPrefix` |
| Statistics | `ChiSquare` |
| SVG | `SVGElemToString`, `NodeOfRingNetwork`, `PointOnLine` |
| UndirectedGraphs | `SimplePath`, `AreConnectedIn`, `ConnectedComponents` |
| VectorClocks | `CausalOrder` |

`VectorClocks`' `CausalOrder` leaves the order of concurrent entries
unspecified. TLC sorts them in Java by their fingerprints' hash, so its order
changes with `-fp`, which it picks at random unless given; Manyan takes the
least first, in TLC's order of values, as the definition's `CHOOSE` does, and
so may differ from it. A spec must not depend on that order: what holds of
every causal order, and the number of states, do not. As TLC, it fails on a
log that lacks events its clocks name; with `-strict`, a `VectorClocks`
module on the search path keeps its definition.

Those that run a program, read the environment, or read or write a file
work only with `-allow-io` (`ManyanOptions.allow_io`), as the
[manual](manual.md#running) says.

## Writing one

A native operator is a C function on the values of `manyan.h`. `manyan_define`
binds it to an operator of every module of that name, when the operator's
definition takes as many arguments, as TLC binds its Java by name. The last
argument is the Java method as TLC names it when the operator fails; Manyan
prints it in the same place. As TLC, Manyan casts each argument to its
parameter's class there, `tlc2.value.impl.StringValue` say, and fails as
Java's cast does on another value.

```c
#include "manyan.h"

/* SequencesExt's SetToSeq(S): S's elements, in TLC's order. */
static ManyanValue *set_to_seq(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[0]);
    if (!s) manyan_fail(call, "Attempted to enumerate a set that is not enumerable:\n%s", manyan_print(a[0]));
    ManyanValue *elems[manyan_size(s) + 1];
    for (size_t i = 0; i < manyan_size(s); i++) elems[i] = manyan_element(s, i);
    return manyan_tuple(manyan_size(s), elems);
}

manyan_define("SequencesExt", "SetToSeq", 1, set_to_seq,
           "public static tlc2.value.impl.Value tlc2.overrides.SequencesExt.SetToSeq(tlc2.value.impl.Value)");
```

Arguments arrive evaluated. With arity `MANYAN_LAZY` the operator takes any
number of them unevaluated, as TLC's evaluation methods do, and evaluates
each it needs with `manyan_arg`; returning `NULL` then leaves the call to the
definition, as `Serialize` does for a format other than `TXT`. An arity
or'ed with `MANYAN_PURE` says the operator is a function of its arguments
alone with no effect, so that the compiled form of an action or invariant
calling it can call it too; without it Manyan interprets that action or
invariant whole.

Values are made and read with the functions `manyan.h` declares. A record is a
function from strings (`manyan_record` makes one TLC's Java makes as a
`RecordValue`), a sequence a tuple, and the elements of sets and the keys
of functions come in TLC's order. Values belong to the evaluation that
made them; a native keeps none past its return. An error does not return:
`manyan_fail` for one TLC's Java raises as an `EvalException`, which TLC
prints as it is, and `manyan_throw` for another exception, which TLC prints
under the Java method that threw it, so memory a native needs across one
comes from `manyan_alloc`, which lives as values do. `manyan_format` is Java's
`String.format` on strings, `manyan_to_string` a value as TLC's
`toString` writes it, on one line, and `manyan_apply` an operator passed as
an argument, as the folds apply theirs. A native that runs a program, or
reads or writes the environment or a file, calls `manyan_io` with the
file's path first: it fails unless `-allow-io` lets it, or `-dumpTrace`
names that file.

Each new native gets a test in `tests/spec/stdlib`, its expected output
from TLC with the CommunityModules jar (`make bless`), and a stub of the
module in the test's `.files` directory with the definition TLC overrides.
