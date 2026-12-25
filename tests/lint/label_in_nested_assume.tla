---- MODULE label_in_nested_assume ----
\* A label on a nested ASSUME ... PROVE is where SANY allows a label: in a
\* named theorem or a step, and not after the NEW of an outer one.
LEMMA ASSUME NEW S, outer :: ASSUME NEW x \in S, inner :: ASSUME x = x PROVE TRUE PROVE TRUE
      PROVE S = S
LEMMA ASSUME NEW S, outer :: ASSUME NEW x \in S PROVE TRUE
      PROVE S = S
LEMMA ASSUME NEW S, outer :: ASSUME S = S PROVE TRUE
      PROVE S = S
LEMMA ASSUME NEW S, outer :: S = S
      PROVE S = S
LEMMA ASSUME NEW S, ASSUME NEW x \in S, inner :: ASSUME x = x PROVE TRUE PROVE TRUE
      PROVE S = S
LEMMA ASSUME NEW S, ASSUME x1 :: ASSUME S = S PROVE TRUE PROVE TRUE
      PROVE S = S
THEOREM T7 == ASSUME NEW S, outer :: ASSUME NEW x \in S, inner :: ASSUME x = x PROVE TRUE PROVE TRUE PROVE S = S
THEOREM T8 == ASSUME NEW S, outer :: ASSUME S = S PROVE TRUE PROVE S = S
THEOREM T9 == ASSUME NEW S, ASSUME inner :: ASSUME S = S PROVE TRUE PROVE TRUE PROVE S = S
THEOREM L1 == ASSUME NEW S, ASSUME l :: S = S PROVE TRUE PROVE S = S
THEOREM T10 == ASSUME NEW S, ASSUME NEW x \in S, inner :: ASSUME x = x PROVE TRUE PROVE TRUE PROVE S = S
====
