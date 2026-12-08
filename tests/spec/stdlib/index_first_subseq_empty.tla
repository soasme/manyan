---- MODULE index_first_subseq_empty ----
\* (apalache-rewiring-001) CommunityModules' IndexFirstSubSeq, which TLC
\* evaluates from its definition: the empty needle is found at 1.
EXTENDS SequencesExt, TLC, Naturals
ASSUME PrintT(<<IndexFirstSubSeq(<<>>, <<1, 2>>), IndexFirstSubSeq(<<>>, <<>>),
                IndexFirstSubSeq(<<2>>, <<1, 2>>), IndexFirstSubSeq(<<1>>, <<1, 1, 1>>),
                IndexFirstSubSeq(<<1, 2>>, <<1, 2, 1, 2>>)>>)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
INIT Init
NEXT Next
