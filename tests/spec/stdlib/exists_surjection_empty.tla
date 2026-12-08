---- MODULE exists_surjection_empty ----
\* (apalache-rewiring-002) CommunityModules' ExistsSurjection, which TLC
\* evaluates from its definition: no function maps {1, 2, 3} onto {}.
EXTENDS Functions, TLC, Naturals
ASSUME PrintT(<<ExistsSurjection({1, 2, 3}, {}), ExistsSurjection({}, {}),
                ExistsSurjection({}, {1}), ExistsSurjection({1, 2, 3}, {4, 5}),
                ExistsInjection({1, 2, 3}, {}), ExistsBijection({}, {})>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
