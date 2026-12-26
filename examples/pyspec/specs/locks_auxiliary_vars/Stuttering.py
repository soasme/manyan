"""Stuttering steps for an auxiliary variable, those LockHS takes, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/locks_auxiliary_vars/Stuttering.tla
"""

from Naturals import *

top = {"top": "top"}

s = Variable()
vars = Variable()


def NoStutter(A):
    return s == top and A and s_next == s


def PostStutter(A, actionId, context, bot, initVal, decr):
    return ((A and s_next == {"id": actionId, "ctxt": context, "val": initVal}) if s == top
            else (s.id == actionId
                  and s.ctxt == context
                  and unchanged(vars)
                  and s_next == (top if s.val == bot else {**s, "val": decr(s.val)})))
