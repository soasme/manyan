---- MODULE Functions ----
IsInjective(f) == \A a,b \in DOMAIN f : f[a] = f[b] => a = b
Injection(S,T) == { M \in [S -> T] : IsInjective(M) }
Surjection(S,T) == { M \in [S -> T] : \A t \in T : \E s \in S : M[s] = t }
Bijection(S,T) == Injection(S,T) \cap Surjection(S,T)
ExistsInjection(S,T)  == Injection(S,T) # {}
ExistsSurjection(S,T) == Surjection(S,T) # {}
ExistsBijection(S,T)  == Bijection(S,T) # {}
====
