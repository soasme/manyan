---- MODULE action_location_instance ----
\* An operator of an instance given a variable is one action at the call (#846).
EXTENDS Naturals
VARIABLE a
---- MODULE Lib ----
EXTENDS Naturals
Far(s, t) == t = s + 3
====
J == INSTANCE Lib
I == a = 0
Leap == J!Far(a, a')
N == Leap \/ (a > 100 /\ a' = a)
P == a < 2
====
INIT I
NEXT N
INVARIANT P
