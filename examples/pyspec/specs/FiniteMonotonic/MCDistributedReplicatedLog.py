"""The model, viewed without the prefix every log has, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/FiniteMonotonic/MCDistributedReplicatedLog.tla
"""

from DistributedReplicatedLog import *

assume(Cardinality(Servers) > 1)
assume(IsFiniteSet(Values))


# the length of the community's LongestCommonPrefix, from n on
def CommonLength(seqs, n):
    return (CommonLength(seqs, n + 1)
            if all(Len(s) > n for s in seqs) and all(s[n + 1] == t[n + 1] for s in seqs for t in seqs)
            else n)


def DropCommonPrefix():
    commonPrefixBound = CommonLength({cLogs[s] for s in Servers}, 0)
    return {s: SubSeq(cLogs[s], commonPrefixBound + 1, Len(cLogs[s])) for s in Servers}
