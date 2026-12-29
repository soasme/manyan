------------------------------- MODULE Tlasm -------------------------------
(* The design of manyan's tlasm commands (manyan-cli.c: tlasm_command,
   tl_sync, tl_install), for one project or workspace.

   A command reads the manifests and the lock, fetches, writes the files of
   tlasm_modules/ one at a time, then the lock, then the manifest it edits.
   It may be killed between any two of those steps, or fail to fetch; other
   commands may run at the same time; and git may put another manifest and
   lock in place of these.  Each file is written whole (staged, then
   renamed), so a step is atomic.

   This is the intended design.  Five constants say what keeps its
   guarantees; manyan 0.38.0 has none of them, each a hunt: Tlasm_race
   (#1650), _stray (#1651), _latewrite and _halfinstall (#1654) and _link
   (#1653).  Tlasm.cfg and Tlasm_workspace.cfg check it with all five.
   Unpack.tla has the unpacking of archives.  Not modelled: path
   dependencies, conflicting requirements. *)
EXTENDS Naturals, FiniteSets, Sequences, TlasmGuarantees

CONSTANTS
    Mutex,      \* a command holds a lock of the project from its first read to its end (#1650)
    Sweep,      \* a sync removes every jar the lock does not list, as it does modules (#1651)
    StageAll,   \* every file, the lock and manifest too, is written before any is renamed (#1654)
    Confine,    \* a tlasm_modules that is a link is refused (#1653)
    Undo,       \* a failure as tlasm_modules/ is changed puts it back (#1654)
    Members,    \* the manifests: one, or a workspace's
    Direct,     \* the packages a manifest may require
    Procs,      \* commands that may run at once
    MaxRuns,    \* commands run in all
    MaxCheckouts

Op == {"add", "remove", "lock", "lock -locked", "sync", "sync -locked", "sync -frozen"}

---------------------------------------------------------------------------
(* Resolution.  "a" and "b" both require "c", "b" a newer one; "j" has a
   jar beside its module.  A package's version is the highest minimum any
   requirement gives it, so what is locked depends on the set of
   requirements alone, never on their order. *)

Needs(d) == CASE d = "a" -> {<<"a", 1>>, <<"c", 1>>}
              [] d = "b" -> {<<"b", 1>>, <<"c", 2>>}
              [] OTHER   -> {<<d, 1>>}

Reached(ds) == UNION {Needs(d) : d \in ds}

Packages(ds) == {p \in Reached(ds) : \A q \in Reached(ds) : q[1] = p[1] => q[2] <= p[2]}

FilesOf(p) == IF p[1] = "j" THEN {<<"J.tla", p[2]>>, <<"over.jar", p[2]>>} ELSE {<<p[1], p[2]>>}

Files(ds) == UNION {FilesOf(p) : p \in Packages(ds)}

IsModule(f) == f[1] # "over.jar"

\* A module of the user's, outside the project.
Precious == <<"Precious.tla", 1>>

\* Requirements are reached one at a time, in any order, and each raises the
\* version locked of its package: the lock is a function of their set.
RECURSIVE Resolve(_, _)
Resolve(todo, got) ==
    IF todo = {} THEN {got}
    ELSE UNION {Resolve(todo \ {q},
                        IF \E p \in got : p[1] = q[1] /\ p[2] >= q[2] THEN got
                        ELSE {p \in got : p[1] # q[1]} \cup {q}) : q \in todo}

ASSUME \A ds \in SUBSET Direct : Resolve(Reached(ds), {}) = {Packages(ds)}

\* What manifests r ask for.
Asked(r) == UNION {{<<<<m, d>>, 1>> : d \in r[m]} : m \in Members}

\* The lock of manifests r.
LockOf(r) == [requires |-> Asked(r), files |-> Files(UNION {r[m] : m \in Members})]

---------------------------------------------------------------------------
VARIABLES
    asks,       \* each manifest's dependencies
    lock,       \* tlasm.lock: <<>> or <<LockOf(some requirements)>>
    dir,        \* the files of tlasm_modules/
    linked,     \* tlasm_modules is a link to a directory outside the project, as a clone can bring
    cmd,        \* each process: <<>>, or <<the command it runs>>
    runs, checkouts,
    wanted,     \* dependencies a successful -add wrote and nothing removed since
    last        \* the command that ran alone and ended last, if nothing has changed since

vars == <<asks, lock, dir, linked, cmd, runs, checkouts, wanted, last>>

Project == [asks |-> Asked(asks), lock |-> lock, dir |-> dir]

Running == {p \in Procs : cmd[p] # <<>>}

Init ==
    /\ asks = [m \in Members |-> {}]
    /\ lock = <<>>
    /\ linked \in BOOLEAN
    /\ dir = IF linked THEN {Precious} ELSE {}
    /\ cmd = [p \in Procs |-> <<>>]
    /\ runs = 0 /\ checkouts = 0
    /\ wanted = [m \in Members |-> {}]
    /\ last = <<>>

\* Whether dir is what lock l lists, as tl_installed judges it: it does not
\* see a file that is no module and that l does not list.
LooksInstalled(l) ==
    IF Sweep THEN dir = l.files ELSE l.files \subseteq dir /\ {f \in dir : IsModule(f)} \subseteq l.files

\* A command starts: it reads the manifests and the lock.
Start(p, op, m, d) ==
    /\ cmd[p] = <<>> /\ runs < MaxRuns
    /\ Mutex => Running = {}
    /\ op = "add" => d \notin asks[m]
    /\ op = "remove" => d \in asks[m]
    /\ op \notin {"add", "remove"} => d = CHOOSE x \in Direct : TRUE
    /\ op = "sync -frozen" => lock # <<>>
    /\ LET new == CASE op = "add" -> [asks EXCEPT ![m] = @ \cup {d}]
                    [] op = "remove" -> [asks EXCEPT ![m] = @ \ {d}]
                    [] OTHER -> asks
           current == lock # <<>> /\ (op = "sync -frozen" \/ lock[1].requires = Asked(new))
           to == IF current THEN lock[1] ELSE LockOf(new)
           install == op \notin {"lock", "lock -locked"}
           refused == \/ Confine /\ linked /\ install
                      \/ op \in {"lock -locked", "sync -locked"} /\ ~current
       IN cmd' = [cmd EXCEPT ![p] =
              <<[op |-> op, member |-> m, dep |-> d, new |-> new, old |-> lock, to |-> to,
               current |-> current, install |-> install,
               before |-> IF Running = {} THEN <<Project>> ELSE <<>>,
               step |-> IF refused THEN "refuse"
                        ELSE IF current /\ (~install \/ LooksInstalled(to)) THEN "manifest" ELSE "fetch"]>>]
    /\ runs' = runs + 1
    /\ wanted' = IF op = "remove" THEN [wanted EXCEPT ![m] = @ \ {d}] ELSE wanted
    /\ last' = <<>>
    /\ UNCHANGED <<asks, lock, dir, linked, checkouts>>

Goto(p, step) == cmd' = [cmd EXCEPT ![p] = <<[@[1] EXCEPT !.step = step]>>]

\* Whether process p's command is at one of the steps.
At(p, steps) == cmd[p] # <<>> /\ cmd[p][1].step \in steps

Ends(p, status) ==
    /\ cmd' = [cmd EXCEPT ![p] = <<>>]
    /\ last' = IF Running = {p} /\ cmd[p][1].before # <<>>
               THEN <<[op |-> cmd[p][1].op, status |-> status, before |-> cmd[p][1].before[1]]>> ELSE <<>>

\* A command fails: a source that cannot be had, files that do not have the
\* lock's hash, a tlasm_modules refused or a full disk as the files are
\* staged, with nothing changed yet; or later, as a file of tlasm_modules/
\* cannot be renamed or removed, or, without StageAll, the lock or manifest
\* written.
Fail(p) ==
    /\ At(p, {"refuse", "fetch", "write", "remove"} \cup (IF StageAll THEN {} ELSE {"lock", "manifest"}))
    /\ dir' = IF Undo /\ At(p, {"write", "remove"}) /\ cmd[p][1].before # <<>>
              THEN cmd[p][1].before[1].dir ELSE dir
    /\ Ends(p, 255)
    /\ UNCHANGED <<asks, lock, linked, runs, checkouts, wanted>>

Fetch(p) ==
    /\ At(p, {"fetch"})
    /\ Goto(p, IF cmd[p][1].install THEN "write" ELSE "lock")
    /\ UNCHANGED <<asks, lock, dir, linked, runs, checkouts, wanted, last>>

\* One file of the new lock renamed into place.
Write(p) ==
    /\ At(p, {"write"})
    /\ LET to == cmd[p][1].to.files IN
       IF to \subseteq dir THEN Goto(p, "remove") /\ UNCHANGED dir
       ELSE \E f \in to \ dir : /\ dir' = {g \in dir : g[1] # f[1]} \cup {f}
                                /\ UNCHANGED cmd
    /\ UNCHANGED <<asks, lock, linked, runs, checkouts, wanted, last>>

\* The files the command takes out: .tla ones and the old lock's others.
Goes(c) ==
    LET listed == IF c.old = <<>> THEN {} ELSE {f[1] : f \in c.old[1].files}
    IN {f \in dir : /\ f[1] \notin {g[1] : g \in c.to.files}
                    /\ Sweep \/ IsModule(f) \/ f[1] \in listed}

Remove(p) ==
    /\ At(p, {"remove"})
    /\ IF Goes(cmd[p][1]) = {} THEN Goto(p, "lock") /\ UNCHANGED dir
       ELSE \E f \in Goes(cmd[p][1]) : dir' = dir \ {f} /\ UNCHANGED cmd
    /\ UNCHANGED <<asks, lock, linked, runs, checkouts, wanted, last>>

WriteLock(p) ==
    /\ At(p, {"lock"})
    /\ lock' = IF cmd[p][1].current THEN lock ELSE <<cmd[p][1].to>>
    /\ Goto(p, "manifest")
    /\ UNCHANGED <<asks, dir, linked, runs, checkouts, wanted, last>>

\* The manifest that -add or -remove edits is written last, and the command
\* succeeds.
WriteManifest(p) ==
    /\ At(p, {"manifest"})
    /\ LET c == cmd[p][1] IN
       /\ asks' = IF c.op \in {"add", "remove"} THEN [asks EXCEPT ![c.member] = c.new[c.member]] ELSE asks
       /\ wanted' = IF c.op = "add" THEN [wanted EXCEPT ![c.member] = @ \cup {c.dep}] ELSE wanted
    /\ Ends(p, 0)
    /\ UNCHANGED <<lock, dir, linked, runs, checkouts>>

\* Killed, or the machine stopped: what was written stays, and the project's
\* lock is free.
Crash(p) ==
    /\ cmd[p] # <<>>
    /\ cmd' = [cmd EXCEPT ![p] = <<>>]
    /\ last' = <<>>
    /\ UNCHANGED <<asks, lock, dir, linked, runs, checkouts, wanted>>

\* git checkout, pull or a revert: another committed manifest and lock, and
\* tlasm_modules/ (not committed) left as it was.
Checkout(new) ==
    /\ Running = {} /\ checkouts < MaxCheckouts
    /\ asks' = new /\ lock' = <<LockOf(new)>> /\ wanted' = new
    /\ checkouts' = checkouts + 1
    /\ last' = <<>>
    /\ UNCHANGED <<dir, linked, cmd, runs>>

Next ==
    \/ \E p \in Procs :
         \/ \E op \in Op, m \in Members, d \in Direct : Start(p, op, m, d)
         \/ Fail(p) \/ Fetch(p) \/ Write(p) \/ Remove(p) \/ WriteLock(p) \/ WriteManifest(p)
         \/ Crash(p)
    \/ \E new \in [Members -> SUBSET Direct] : Checkout(new)

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------
TypeOK ==
    /\ asks \in [Members -> SUBSET Direct]
    /\ lock = <<>> \/ \E r \in [Members -> SUBSET Direct] : lock = <<LockOf(r)>>
    /\ Cardinality({f[1] : f \in dir}) = Cardinality(dir)

(* A command that ran alone did what TlasmGuarantees says: after success the
   lock is the manifests' and tlasm_modules/ holds exactly its files, and
   after an error nothing changed.  This is also recovery: whatever a crash
   left, the next successful sync repairs. *)
Kept == last # <<>> => Allowed(last[1].op, last[1].status, last[1].before, Project)

\* No dependency is lost: what -add reported written stays in its manifest.
NothingLost == \A m \in Members : wanted[m] \subseteq asks[m]

\* Nothing outside the project is deleted.
OutsideKept == linked => Precious \in dir

=============================================================================
