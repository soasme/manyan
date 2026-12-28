---- MODULE empty_product_mixed_factor ----
\* A product or record set with an empty factor is empty before TLC sorts
\* another factor, which may not be comparable. (soasme/manyan#398)
EXTENDS Naturals, TLC, FiniteSets
Tags == {7, "seven"}
ASSUME PrintT((Tags \X (1..0)) = {})
ASSUME PrintT([a : Tags, b : {}] = {})
ASSUME PrintT(Cardinality(Tags \X {}))
ASSUME PrintT(IsFiniteSet(Tags \X {}))
ASSUME PrintT((Tags \X {}) \subseteq Nat)
ASSUME PrintT(\A p \in Tags \X {} : FALSE)
ASSUME PrintT({p \in Tags \X {} : TRUE} = {})
VARIABLE bag
Begin == bag \in SUBSET ({"on", 6} \X (3..2))
Move == UNCHANGED bag
Held == bag \in {bag}
====
INIT Begin
NEXT Move
CHECK_DEADLOCK FALSE
INVARIANT Held
