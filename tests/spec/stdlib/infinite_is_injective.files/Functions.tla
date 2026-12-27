---- MODULE Functions ----
\* The operator the test uses: TLC and Manyan replace it by their own.
LOCAL INSTANCE Naturals
LOCAL INSTANCE Sequences
IsInjective(f) == \A a, b \in DOMAIN f : f[a] = f[b] => a = b
====
