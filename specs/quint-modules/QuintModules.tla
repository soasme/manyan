---- MODULE QuintModules ----
(***************************************************************************)
(* The modules Quint's TLA+ extends, Apalache and Variants, as explicit-    *)
(* state checking reads them, with no library given.                        *)
(*                                                                          *)
(* Apalache's operators are instructions to its solver. Explicit state has  *)
(* no solver, so each is the value it stands for, or the set it ranges      *)
(* over:                                                                    *)
(*   hints, the identity   Skolem(e), Expand(S), ConstCardinality(e)        *)
(*   a choice              Guess(S), an element of S; Gen(n), a value the   *)
(*                         type alone would give, here the empty set        *)
(*   a definition          x := e, the test x = e (an assignment is        *)
(*                         recognized where Next is read, by its shape)     *)
(*   a construction        MkSeq, Repeat, SetAsFun, FunAsSeq                *)
(*   a fold                ApaFoldSet, ApaFoldSeqLeft, in the order the    *)
(*                         collection gives                                 *)
(* A variant is a record of one field, named by its tag; its typing is      *)
(* Apalache's and is checked only by -typecheck and -symbolic.              *)
(*                                                                          *)
(* A behavior picks a tag, a payload, a default and a set of variants       *)
(* once, and the invariants state what each operator gives for them. Fault  *)
(* names a misreading, which a hunt gives the spec to see it fail.          *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS Tags, Payloads,
          Fault   \* "none", or the operator read wrongly: "filter", "get", "repeat", "skolem"

Variant(t, v) == [ f \in {t} |-> v ]
Universe == { Variant(t, v) : t \in Tags, v \in Payloads }
Other(t) == CHOOSE u \in Tags : u # t

VARIABLES tag, val, dflt, bag
vars == <<tag, val, dflt, bag>>

Init == /\ tag \in Tags
        /\ val \in Payloads
        /\ dflt \in Payloads
        /\ bag \in SUBSET Universe

Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

\* Each operator as explicit state gives it.
VariantTag(x) == CHOOSE t \in DOMAIN x : TRUE
VariantGetUnsafe(t, x) == x[t]
VariantGetOrElse(t, x, d) == IF Fault = "get" \/ t \notin DOMAIN x THEN d ELSE x[t]
VariantFilter(t, S) ==
    IF Fault = "filter" THEN { y[VariantTag(y)] : y \in S }   \* every tag's payloads
    ELSE { y[t] : y \in { z \in S : t \in DOMAIN z } }
Skolem(e) == IF Fault = "skolem" THEN {e} ELSE e
Expand(S) == S
ConstCardinality(e) == e
Guess(S) == CHOOSE x \in S : TRUE
SetAsFun(S) ==
    [ x \in { a : <<a, b>> \in S } |-> CHOOSE y \in { b : <<a, b>> \in S } : <<x, y>> \in S ]
MkSeq(n, F(_)) == [ i \in 1..n |-> F(i) ]
Repeat(F(_, _), n, x) ==
    LET R[i \in 0..n] == IF i = 0 THEN x ELSE F(R[i - 1], i)
    IN IF n <= 0 THEN x ELSE R[IF Fault = "repeat" THEN n - 1 ELSE n]
RECURSIVE ApaFoldSet(_, _, _)
ApaFoldSet(F(_, _), v, S) ==
    IF S = {} THEN v ELSE LET w == CHOOSE x \in S : TRUE IN ApaFoldSet(F, F(v, w), S \ {w})
RECURSIVE ApaFoldSeqLeft(_, _, _)
ApaFoldSeqLeft(F(_, _), v, s) ==
    IF s = <<>> THEN v ELSE ApaFoldSeqLeft(F, F(v, Head(s)), Tail(s))

\* A variant says its tag, and gives its payload under it and under no other.
VariantRoundtrip ==
    /\ VariantTag(Variant(tag, val)) = tag
    /\ VariantGetUnsafe(tag, Variant(tag, val)) = val
    /\ VariantGetOrElse(tag, Variant(tag, val), dflt) = val
    /\ VariantGetOrElse(Other(tag), Variant(tag, val), dflt) = dflt
    /\ Variant(tag, val) # Variant(Other(tag), val)

\* VariantFilter gives the payloads of the variants of its tag, and of no other.
FilterGivesPayloads ==
    /\ \A v \in VariantFilter(tag, bag) : Variant(tag, v) \in bag
    /\ \A x \in bag : tag \in DOMAIN x => x[tag] \in VariantFilter(tag, bag)

\* The hints leave what they hold, and a choice stays in its set.
HintsAreIdentity ==
    /\ Skolem(bag) = bag
    /\ Expand(bag) = bag
    /\ ConstCardinality(Cardinality(bag)) = Cardinality(bag)
    /\ Guess(Payloads) \in Payloads
    /\ Guess({val}) = val

\* A set of pairs is the function it graphs.
SetAsFunInverts == SetAsFun({ <<t, val>> : t \in Tags }) = [ t \in Tags |-> val ]

\* Constructions and folds run in the order their arguments give.
ConstructionsAndFolds ==
    /\ MkSeq(2, LAMBDA i : i * 2) = <<2, 4>>
    /\ MkSeq(0, LAMBDA i : i) = <<>>
    /\ Repeat(LAMBDA a, i : a * 2 + i, 3, 1) = 19
    /\ Repeat(LAMBDA a, i : a + 1, 0, val) = val
    /\ ApaFoldSet(LAMBDA a, x : a + x, 0, {1, 2, 3}) = 6
    /\ ApaFoldSeqLeft(LAMBDA a, x : a * 2 + x, 0, <<1, 0, 1>>) = 5
    /\ ApaFoldSeqLeft(LAMBDA a, x : a * 2 + x, 0, <<1, 1, 0>>) # 5

====
