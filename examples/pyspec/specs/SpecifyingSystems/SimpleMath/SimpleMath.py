"""Simple mathematical formulas, as assumptions TLC checks, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/SpecifyingSystems/SimpleMath/SimpleMath.tla
"""

a = Constant()
b = Constant()
c = Constant()
d = Constant()
e = Constant()
f = Constant()
g = Constant()

assume(all(implies(F, G) == (not F or G) for F in {True, False} for G in {True, False}))
assume(not all(implies(F or G, F and G) for F in {True, False} for G in {True, False}))
assume({1, 2, 2, 3, 3, 3} == {3, 1, 1, 2})
assume({1, 2} | {2, 3, 4} == {5, 4, 3, 2, 1} & {1, 2, 3, 4})
assume({1, 3}.issubset({3, 2, 1}))
assume({a, b, c}.difference({c}) == {a, b})
assume({a, b} in {{a, b}, c, {d, e}})

SomeSets = subsets({a, b, c, d, e})

assume(all(S.issubset(T) == (S == S & T) for S in SomeSets for T in SomeSets))
