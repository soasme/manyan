---- MODULE string_split_surrogate_pair ----
\* A character outside the Basic Multilingual Plane is two of a string's
\* elements, as in TLC's Java: they can be taken apart and put together
\* again, and one alone prints as "?". (#835)
EXTENDS Naturals, Sequences, TLC
VARIABLE a
Hi == SubSeq("🙂ok", 1, 1)
Lo == SubSeq("🙂ok", 2, 2)
ASSUME PrintT(<<Len(Hi), Hi = Lo, Hi \o Lo = "🙂", Len(Lo \o Hi), Len(ToString(Lo))>>)
ASSUME PrintT(<<Hi, Tail("🙂ok"), {Hi, Lo, "z"}>>)
I == a = 0
N == a' = a
P == a = 0 /\ SubSeq("🙂", 1, 1) = SubSeq("🙂", 2, 2)
====
INIT I
NEXT N
INVARIANT P
CHECK_DEADLOCK FALSE
