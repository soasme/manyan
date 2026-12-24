"""A light that blinks. Taking the door needs it green, which it is only now and then:
strong fairness takes it, weak fairness need not."""

from Naturals import *

light = Variable()
done = Variable()
vars = (light, done)


def Init():
    return light == 0 and done == False


def Blink():
    return light_next == 1 - light and unchanged(done)


def Go():
    return light == 1 and not done and done_next == True and unchanged(light)


def Next():
    return Blink() or Go()


def Weak():
    return Init() and always(step(Next(), vars)) and WF(vars, Blink()) and WF(vars, Go())


def Strong():
    return Init() and always(step(Next(), vars)) and WF(vars, Blink()) and SF(vars, Go())


def Done():
    return eventually(done == True)


def GreenLeads():
    return leads_to(light == 1, done == True)


def Blinks():
    return always(eventually(angle(Blink(), vars))) and always(step(implies(done, prime(done)), done))


def GoWhenGreen():
    return always(implies(light == 1 and not done, enabled(Go())))
