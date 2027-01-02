---- MODULE ApalacheModules ----
(***************************************************************************)
(* What the operators of Variants mean in an explicit check, and of the   *)
(* operators of Apalache that have a meaning on values. The manual gives  *)
(* a variant as a tag and a value: a pair here. The module keeps it as a   *)
(* record of one field named by the tag, so each operator is a record     *)
(* operation, and TLC, which has no types, reads it the same way. Bug     *)
(* gives a defect of an operator, for a hunt: the invariant of that        *)
(* operator must see it.                                                   *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Tags, Vals, Bug

\* The module's operators.
Variant(t, v) == [x \in {t} |-> v]
VariantTag(e) == CHOOSE t \in DOMAIN e : TRUE
VariantGetUnsafe(t, e) == e[t]
VariantGetOrElse(t, e, d) ==
    IF Bug = "else" THEN d ELSE IF t \in DOMAIN e THEN e[t] ELSE d
VariantFilter(t, S) ==
    IF Bug = "filter" THEN { e[VariantTag(e)] : e \in S }
    ELSE { f[t] : f \in { e \in S : t \in DOMAIN e } }

MkSeq(n, F(_)) == [i \in 1..n |-> F(i)]
FunAsSeq(f, len, cap) ==
    LET m == IF len < cap THEN len ELSE cap
    IN IF Bug = "cap" THEN MkSeq(cap, LAMBDA i : f[i])  \* past the function's domain
       ELSE MkSeq(m, LAMBDA i : f[i])
SetAsFun(R) ==
    LET D == { x : <<x, y>> \in R }
        U == { y : <<x, y>> \in R }
    IN [x \in D |-> CHOOSE y \in U : <<x, y>> \in R]
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(Op(_, _), v, S) ==
    IF S = {} THEN v
    ELSE LET w == CHOOSE x \in S : TRUE IN ApaFoldSet(Op, Op(v, w), S \ {w})
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(Op(_, _), v, s) ==
    IF s = <<>> THEN v ELSE ApaFoldSeqLeft(Op, Op(v, Head(s)), Tail(s))
Repeat(F(_, _), n, x) == ApaFoldSeqLeft(F, x, MkSeq(n, LAMBDA i : i))

\* The manual's meaning of each, on pairs and plain values.
Pairs == Tags \X Vals
RefFilter(t, P) == { q[2] : q \in { r \in P : r[1] = t } }
Sum(a, b) == a + b

VARIABLES S,     \* a set of variants, as pairs
          p,     \* a variant, as a pair
          t,     \* a tag
          d,     \* a default value
          n,     \* a length
          done

vars == <<S, p, t, d, n, done>>

Init == /\ S = {} /\ p = <<CHOOSE a \in Tags : TRUE, CHOOSE b \in Vals : TRUE>>
        /\ t \in Tags /\ d \in Vals /\ n \in 0..3 /\ done = FALSE

Next == /\ S' \in SUBSET Pairs /\ p' \in Pairs /\ t' \in Tags /\ d' \in Vals /\ n' \in 0..3
        /\ done' = TRUE

Spec == Init /\ [][Next]_vars

Encoded(P) == { Variant(q[1], q[2]) : q \in P }
V == Variant(p[1], p[2])

\* A variant names its tag and gives its value back, and two of them are equal exactly
\* when their tag and value are.
Roundtrip == /\ VariantTag(V) = p[1]
             /\ VariantGetUnsafe(p[1], V) = p[2]
             /\ \A q \in Pairs : (Variant(q[1], q[2]) = V) <=> (q = p)

\* The value under the tag, else the default.
OrElse == VariantGetOrElse(t, V, d) = IF p[1] = t THEN p[2] ELSE d

\* Only the elements tagged t, without their tag.
Filter == VariantFilter(t, Encoded(S)) = RefFilter(t, S)

\* MkSeq n F is <<F(1), .., F(n)>>; FunAsSeq reads the first Min(len, cap) of a function.
Sequences_ == /\ MkSeq(n, LAMBDA i : 2 * i) = [i \in 1..n |-> 2 * i]
              /\ Len(MkSeq(n, LAMBDA i : i)) = n
              /\ LET f == [i \in 1..3 |-> i * i] IN
                   \A len \in 0..3, cap \in 0..3 :
                     LET m == IF len < cap THEN len ELSE cap
                     IN FunAsSeq(f, len, cap) = [i \in 1..m |-> i * i]

\* A set of pairs becomes a function that agrees with it, over its first components.
AsFun == LET F == SetAsFun(S) IN
           /\ DOMAIN F = { q[1] : q \in S }
           /\ \A x \in DOMAIN F : <<x, F[x]>> \in S

\* Folds visit every element once; Repeat is the fold over 1..n.
Folds == /\ ApaFoldSet(LAMBDA a, b : a + 1, 0, { q[2] : q \in S }) = Cardinality({ q[2] : q \in S })
         /\ ApaFoldSet(Sum, 0, 1..n) = (n * (n + 1)) \div 2
         /\ ApaFoldSeqLeft(LAMBDA a, b : a * 10 + b, 0, <<1, 2, 3>>) = 123
         /\ Repeat(LAMBDA a, i : a + i, n, 5) = 5 + (n * (n + 1)) \div 2
         /\ Repeat(LAMBDA a, i : a + 1, 0, 7) = 7
====
