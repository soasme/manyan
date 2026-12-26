"""Safra's termination detection with a token on a ring, without its proof's invariant, from tlaplus/Examples, ported:
https://github.com/tlaplus/Examples/blob/ca168055339d5cbcee95b7eefcb97c1ee59f9914/specifications/ewd998/EWD998.tla
"""

from Integers import *
from FiniteSets import *

N = Constant()
assume(N in Nat.difference({0}))

Node = range(0, N - 1 + 1)
Color = {"white", "black"}
Token = records(pos=Node, q=Int, color=Color)

active = Variable()  # whether each node is active
color = Variable()  # the color of each node
counter = Variable()  # messages sent minus messages received
pending = Variable()  # messages in flight to each node
token = Variable()

vars_ = (active, color, counter, pending, token)


def TypeOK():
    return (active in functions(Node, BOOLEAN)
            and color in functions(Node, Color)
            and counter in functions(Node, Int)
            and pending in functions(Node, Nat)
            and token in Token)


def Init():
    return (active in functions(Node, BOOLEAN)
            and color in functions(Node, Color)
            and counter == {i: 0 for i in Node}
            and pending == {i: 0 for i in Node}
            and token in records(pos=Node, q={0}, color={"black"}))


def InitiateProbe():
    return (token.pos == 0
            and (token.color == "black"
                 or color[0] == "black"
                 or counter[0] + token.q > 0)
            and token_next == {"pos": N - 1, "q": 0, "color": "white"}
            and color_next == {**color, 0: "white"}
            and unchanged(active, counter, pending))


def PassToken(i):
    return (not active[i]
            and token.pos == i
            and token_next == {"pos": token.pos - 1,
                               "q": token.q + counter[i],
                               "color": "black" if color[i] == "black" else token.color}
            and color_next == {**color, i: "white"}
            and unchanged(active, counter, pending))


def System():
    return InitiateProbe() or any(PassToken(i) for i in Node.difference({0}))


def SendMsg(i):
    return (active[i]
            and counter_next == {**counter, i: prior + 1}
            and any(pending_next == {**pending, j: prior + 1} for j in Node.difference({i}))
            and unchanged(active, color, token))


def RecvMsg(i):
    return (pending[i] > 0
            and pending_next == {**pending, i: prior - 1}
            and counter_next == {**counter, i: prior - 1}
            and color_next == {**color, i: "black"}
            and active_next == {**active, i: True}
            and unchanged(token))


def Deactivate(i):
    return (active[i]
            and active_next == {**active, i: False}
            and unchanged(color, counter, pending, token))


def Environment():
    return any(SendMsg(i) or RecvMsg(i) or Deactivate(i) for i in Node)


def Next():
    return System() or Environment()


def Spec():
    return Init() and always(step(Next(), vars_)) and WF(vars_, System())


def StateConstraint():
    return all(counter[i] <= 3 and pending[i] <= 3 for i in Node) and token.q <= 9


def terminationDetected():
    return (token.pos == 0
            and token.color == "white"
            and token.q + counter[0] == 0
            and color[0] == "white"
            and not active[0])


TD = instance("AsyncTerminationDetection")


# TD's properties by one name, as pyspec reads through one instance only.
def TDSafe():
    return TD.Safe()


def TDLive():
    return TD.Live()
