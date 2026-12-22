---- MODULE Assume ----
\* open: Wrong DefineBad_11
\* ASSUME ... PROVE, read as the claim it makes: NEW x \in S as
\* \A x \in S, NEW x as \A x, each other assumption an implication.
\* Wrong is false (S = {0}). The steps of an ASSUME's proof are of its
\* context: each claim made so, as `\A x \in S : h => claim`. OpNew (a
\* NEW operator) is not read; Unparsed's step that does not parse is left
\* open, its QED proved without it. A step's definition (DEFINE, or none) is
\* written out in the steps after it: DefineBad's Big is too small.
EXTENDS Naturals, TLAPS
THEOREM Sub == ASSUME NEW S, NEW T, S \subseteq T, NEW x \in S PROVE x \in T
  OBVIOUS
THEOREM Wrong == ASSUME NEW S, NEW x \in S PROVE x # 0
  OBVIOUS
THEOREM Nested == \A p \in {1, 2} : p # 1 => p = 2
<1>1. ASSUME NEW p \in {1, 2}, p # 1 PROVE p = 2
  <2>1. p \in {1, 2}
    OBVIOUS
  <2> QED
    BY <2>1
<1>2. ASSUME NEW p \in {1, 2}, p # 1 PROVE p = 2
  OBVIOUS
<1> QED
  BY <1>2
THEOREM Steps == ASSUME NEW S, NEW T, S \subseteq T, NEW x \in S PROVE x \in T \cup S
<1>1. x \in T
  OBVIOUS
<1>2. ASSUME NEW y \in T PROVE y \in T \cup S
  OBVIOUS
<1> QED
  BY <1>1, <1>2
THEOREM OpNew == ASSUME NEW F(_), NEW x PROVE F(x) = F(x)
  OBVIOUS
THEOREM Unparsed == \A p \in {1} : p = 1
<1>1. (1, 2)
  OBVIOUS
<1> QED
  BY <1>1
THEOREM Define == \A p \in {1, 2} : p \in {1, 2, 3}
<1> DEFINE Big == {1, 2, 3}
<1> Small(q) == q \in {1, 2}
<1>1. \A p \in {1, 2} : Small(p) => p \in Big
  OBVIOUS
<1> QED
  BY <1>1
THEOREM DefineBad == \A p \in {1, 2} : p \in {1, 2, 3}
<1> DEFINE Big == {1}
<1>1. \A p \in {1, 2} : p \in Big
  OBVIOUS
<1> QED
  BY <1>1
====
