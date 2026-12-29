------------------------- MODULE TlasmGuarantees -------------------------
(* What a user of tlasm may rely on (docs/tlasm.md), as predicates on a
   project: what its manifests ask for, what tlasm.lock was made from, the
   files the lock lists and the files of tlasm_modules/.  Tlasm.tla checks
   that the design keeps them; tests/tlasm_trace.py, that the program did in
   each command tests/tlasm.py runs. *)

\* A project: [asks |-> what the manifests require, a set of <<which, spec>>,
\* lock |-> <<>> or <<[requires |-> as asks, files |-> <<name, version>>]>>,
\* dir |-> the modules, jars and listed files of tlasm_modules/, as files: a
\* user's other file there stays].

Installed(p) == p.lock # <<>> /\ p.dir = p.lock[1].files

\* A lock that asks for something and lists no file: one that lost its packages, or no command reads.
Unreadable(p) == p.lock # <<>> /\ p.lock[1].requires # {} /\ p.lock[1].files = {}

Current(p) == p.lock # <<>> /\ p.lock[1].requires = p.asks

Which(asks) == {a[1] : a \in asks}

\* No dependency is lost or gained but the one a command is given: -add changes
\* at most one, -remove drops exactly one.
Added(before, after) ==
    LET changed == Which((before \ after) \cup (after \ before))
    IN changed = {} \/ \E k \in Which(after) : changed = {k}

Removed(before, after) == \E k \in Which(before) : after = {a \in before : a[1] # k}

\* What the command op leaves, ending with status 0.
Succeeded(op, before, after) ==
    CASE op = "add" -> Added(before.asks, after.asks) /\ Current(after) /\ Installed(after)
      [] op = "remove" -> Removed(before.asks, after.asks) /\ Current(after) /\ Installed(after)
      [] op = "sync" -> after.asks = before.asks /\ Current(after) /\ Installed(after)
      [] op = "sync -locked" -> Current(before) /\ Installed(after) /\ after.lock = before.lock /\ after.asks = before.asks
      [] op = "sync -frozen" -> ~Unreadable(before) /\ Installed(after) /\ after.lock = before.lock /\ after.asks = before.asks
      [] op = "lock" -> after.asks = before.asks /\ Current(after) /\ after.dir = before.dir
      [] op = "lock -locked" -> Current(before) /\ after = before

\* One run of a command that nothing interrupted: it succeeds, or changes
\* nothing.
Allowed(op, status, before, after) ==
    IF status = 0 THEN Succeeded(op, before, after) ELSE after = before
=============================================================================
