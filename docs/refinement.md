# Checking that one spec refines another

`Low` refines `High` when every behavior of `Low`, seen through a
*refinement mapping*, is a behavior of `High`. The mapping gives each of
`High`'s variables as an expression of `Low`'s, and the check is an ordinary
property:

```tla
High == INSTANCE ByOne WITH x <- y
Refines == High!Spec
```

```
SPECIFICATION Spec
PROPERTY Refines
```

A failure is a behavior of `Low` with the step `High` cannot take (exit 13).

Where no mapping exists, add a variable to `Low` that changes nothing it
could already do, and map with it. There are three kinds, after Lamport's
"Hiding, Refinement, and Auxiliary Variables". Each row is a pair of specs
under [`tests/spec/checking`](../tests/spec/checking), the mapping that
fails without the variable and the one that passes with it.

| `High` needs | Add | Example |
| --- | --- | --- |
| something `Low` has forgotten | a *history* variable, which records it | `refine_history_unmapped`, `refine_history_aux`: `High` keeps every value, `Low` only their sum |
| several steps where `Low` takes one | a *stuttering* variable, which makes `Low` wait | `refine_stuttering_unmapped`, `refine_stuttering_aux` |
| a choice `Low` makes later | a *prophecy* variable, which says it beforehand | `refine_prophecy_unmapped`, `refine_prophecy_aux` |

A history variable must only be set, never read by a guard. A stuttering
variable's own steps must leave `Low`'s variables as they were, and end. A
prophecy variable may take any value the later choice may: a guess that
rules a choice out removes behaviors, and the check would then pass for a
smaller spec than `Low`. Manyan does not check these three conditions.
