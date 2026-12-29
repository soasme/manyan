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
   (#1650), _sweep, _latewrite and _halfinstall (#1654) and _link
   (#1653).  Tlasm.cfg and Tlasm_workspace.cfg check it with all five.
   Unpack.tla has the unpacking of archives.  Not modelled: path
   dependencies, conflicting requirements. *)
EXTENDS Naturals, FiniteSets, Sequences, TlasmGuarantees

CONSTANTS
    Mutex,      \* a command holds a lock of the project from its first read to its end (#1650)
    Proof,      \* a sync removes only a file it can show it put there, by the record or the old lock; without, as 0.38.0, every unlisted module
    Record,     \* tlasm_modules/.tlasm-installed lists each path a sync installed, and counts as proof (#1651)
    Adopt,      \* an up-to-date sync writes the record, listing the files it just verified against the lock's hashes
    Garbles,    \* the record may be found malformed, which reads as none: a sync warns, deletes nothing, and writes a new one
    Legacy,     \* a project may begin as an older manyan left it: installed, with no record
    Hashes,     \* the proof is the file's hash too, not its name only: an edited file stays
    StageAll,   \* every file, the lock and manifest too, is written before any is renamed (#1654)
    Confine,    \* a tlasm_modules that is a link is refused (#1653)
    Undo,       \* a failure as tlasm_modules/ is changed puts it back (#1654)
    Clean,      \* a sync removes the staged files that a killed command left (#1664)
    Reads,      \* a read error while unpacking fails the command (#1674)
    Refuse,     \* a sync -frozen on a lock it cannot read is refused, and removes nothing (#1675)
    Fold,       \* the file system folds the case of names (macOS, Windows)
    Aware,      \* a sync compares names as that file system does (#1690)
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
              [] d = "x" -> {<<"f", 1>>}
              [] d = "y" -> {<<"f", 2>>}
              [] OTHER   -> {<<d, 1>>}

Reached(ds) == UNION {Needs(d) : d \in ds}

Packages(ds) == {p \in Reached(ds) : \A q \in Reached(ds) : q[1] = p[1] => q[2] <= p[2]}

\* "f" is a module whose name changes in case from one version to the next.
FilesOf(p) == IF p[1] = "j" THEN {<<"J.tla", p[2]>>, <<"over.jar", p[2]>>}
              ELSE IF p[1] = "f" THEN {<<IF p[2] = 1 THEN "foo" ELSE "Foo", p[2]>>}
              ELSE {<<p[1], p[2]>>}

Low(n) == IF n = "Foo" THEN "foo" ELSE n

\* Whether two names are one file.
Same(a, b) == a = b \/ (Fold /\ Low(a) = Low(b))

Files(ds) == UNION {FilesOf(p) : p \in Packages(ds)}

IsModule(f) == f[1] # "over.jar"

\* A module of the user's own, which no lock lists.
Mine == <<"mine.tla", 1>>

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

\* A lock that has lost its packages, as a hand edit or a merge leaves it, and that the program reads as none.
BrokenLock == [requires |-> {<<<<"unreadable", "tlasm.lock">>, 0>>}, files |-> {}]

\* The lock of manifests r.
LockOf(r) == [requires |-> Asked(r), files |-> Files(UNION {r[m] : m \in Members})]

---------------------------------------------------------------------------
VARIABLES
    asks,       \* each manifest's dependencies
    lock,       \* tlasm.lock: <<>> or <<LockOf(some requirements)>>
    dir,        \* the files of tlasm_modules/
    made,       \* the files a sync installed, with their hashes (what is true)
    rec,        \* the record, tlasm_modules/.tlasm-installed: what a sync wrote of it
    theirs,     \* the files that are the user's: their own, and what they edited after a sync
    linked,     \* tlasm_modules is a link to a directory outside the project, as a clone can bring
    cmd,        \* each process: <<>>, or <<the command it runs>>
    runs, checkouts,
    wanted,     \* dependencies a successful -add wrote and nothing removed since
    stale,      \* a killed command left staged files in the project
    last        \* the command that ran alone and ended last, if nothing has changed since

vars == <<asks, lock, dir, made, rec, theirs, linked, cmd, runs, checkouts, wanted, stale, last>>

Project == [asks |-> Asked(asks), lock |-> lock, dir |-> dir]

\* What a command answers for in a directory: the files that a lock lists, as the lock the command began
\* with or the one it ended with, and the files it installed; another file is the user's.
Keep(d, listed) == {f \in d : f \in listed}

Running == {p \in Procs : cmd[p] # <<>>}

Init ==
    /\ linked \in BOOLEAN
    /\ \E r \in IF Legacy /\ ~linked THEN [Members -> SUBSET Direct] ELSE {[m \in Members |-> {}]} :
         LET put == IF Legacy /\ ~linked THEN Files(UNION {r[m] : m \in Members}) ELSE {}
         IN /\ asks = r
            /\ lock = IF Legacy /\ ~linked THEN <<LockOf(r)>> ELSE <<>>
            /\ dir = IF linked THEN {Precious} ELSE {Mine} \cup put
            /\ made = put
    /\ rec = {}
    /\ theirs = IF linked THEN {} ELSE {Mine}
    /\ cmd = [p \in Procs |-> <<>>]
    /\ runs = 0 /\ checkouts = 0
    /\ wanted = [m \in Members |-> {}]
    /\ stale = FALSE
    /\ last = <<>>

\* The files the command takes out.  A file is proven the command's by the old lock, which lists it with
\* its hash, or by the record; a file that is neither stays, a module of the user's too.  Without Proof, as
\* in 0.38.0, a module that the lock does not list goes, and another file if the old lock listed it.
Goes(c) ==
    LET oldf == IF c.old = <<>> THEN {} ELSE c.old[1].files
        known == oldf \cup (IF Record THEN rec ELSE {})
        names == {g[1] : g \in c.to.files}
        proven(f) == IF Hashes THEN f \in known ELSE \E g \in known : g[1] = f[1]
        listed == {f[1] : f \in oldf}
    IN IF Proof
       THEN {f \in dir : /\ proven(f)
                         /\ IF Aware THEN \A n \in names : ~Same(n, f[1])
                            ELSE \E n \in {g[1] : g \in known} : Same(n, f[1]) /\ n \notin names}
       ELSE {f \in dir : /\ IsModule(f) \/ f[1] \in listed
                         /\ IF Aware THEN \A n \in names : ~Same(n, f[1])
                            ELSE \E n \in {f[1]} \cup listed : Same(n, f[1]) /\ n \notin names}

\* Whether dir is what lock l lists, as tl_installed judges it: what it would take out is gone.
LooksInstalled(l) == l.files \subseteq dir /\ Goes([old |-> lock, to |-> l]) = {}

\* A command starts: it reads the manifests and the lock.
Start(p, op, m, d) ==
    /\ cmd[p] = <<>> /\ runs < MaxRuns
    /\ Mutex => Running = {}
    \* -lock rewrites the lock and leaves the files, as a checkout does: the same limit (see Checkout).
    /\ Adopt /\ op \in {"lock", "lock -locked"} => (made \ rec) \cap dir = {}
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
                      \/ Refuse /\ op = "sync -frozen" /\ lock = <<BrokenLock>>
                      \/ op \in {"lock -locked", "sync -locked"} /\ ~current
       IN cmd' = [cmd EXCEPT ![p] =
              <<[op |-> op, member |-> m, dep |-> d, new |-> new, old |-> lock, to |-> to,
               current |-> current, install |-> install,
               before |-> IF Running = {} THEN <<Project>> ELSE <<>>, raw |-> dir, made0 |-> made, rec0 |-> rec,
               step |-> IF refused THEN "refuse"
                        ELSE IF current /\ (~install \/ LooksInstalled(to)) THEN "manifest" ELSE "fetch"]>>]
    /\ runs' = runs + 1
    /\ wanted' = IF op = "remove" THEN [wanted EXCEPT ![m] = @ \ {d}] ELSE wanted
    /\ stale' = IF Clean /\ op \in {"sync", "sync -locked", "sync -frozen"} THEN FALSE ELSE stale
    /\ last' = <<>>
    /\ UNCHANGED <<asks, lock, dir, made, rec, theirs, linked, checkouts>>

Goto(p, step) == cmd' = [cmd EXCEPT ![p] = <<[@[1] EXCEPT !.step = step]>>]

\* Whether process p's command is at one of the steps.
At(p, steps) == cmd[p] # <<>> /\ cmd[p][1].step \in steps

Ends(p, status) ==
    /\ cmd' = [cmd EXCEPT ![p] = <<>>]
    /\ last' = IF Running = {p} /\ cmd[p][1].before # <<>>
               THEN LET listed == (IF cmd[p][1].old = <<>> THEN {} ELSE cmd[p][1].old[1].files)
                                  \cup (IF lock = <<>> THEN {} ELSE lock[1].files) \cup made \cup cmd[p][1].made0
                    IN <<[op |-> cmd[p][1].op, status |-> status, listed |-> listed,
                          before |-> [cmd[p][1].before[1] EXCEPT !.dir = Keep(cmd[p][1].raw, listed)]]>>
               ELSE <<>>

\* A command fails: a source that cannot be had, files that do not have the
\* lock's hash, a tlasm_modules refused or a full disk as the files are
\* staged, with nothing changed yet; or later, as a file of tlasm_modules/
\* cannot be renamed or removed, or, without StageAll, the lock or manifest
\* written.
Fail(p) ==
    /\ At(p, {"refuse", "fetch", "write", "remove"} \cup (IF StageAll THEN {} ELSE {"lock", "manifest"}))
    /\ dir' = IF Undo /\ At(p, {"write", "remove"}) /\ cmd[p][1].before # <<>>
              THEN cmd[p][1].raw ELSE dir
    /\ made' = IF Undo /\ At(p, {"write", "remove"}) /\ cmd[p][1].before # <<>> THEN cmd[p][1].made0 ELSE made
    /\ rec' = IF Undo /\ At(p, {"write", "remove"}) /\ cmd[p][1].before # <<>> THEN cmd[p][1].rec0 ELSE rec
    /\ Ends(p, 255)
    /\ UNCHANGED <<stale, theirs, asks, lock, linked, runs, checkouts, wanted>>

\* Without Reads, a file that cannot be read is taken for an empty one, and its hash locked (#1674).
Fetch(p) ==
    /\ At(p, {"fetch"})
    /\ \/ Goto(p, IF cmd[p][1].install THEN "write" ELSE "lock")
       \/ /\ ~Reads /\ cmd[p][1].install
          /\ cmd' = [cmd EXCEPT ![p] = <<[@[1] EXCEPT !.step = "write",
                         !.to = [@ EXCEPT !.files = {<<f[1], 0>> : f \in @}]]>>]
    /\ UNCHANGED <<stale, made, rec, theirs, asks, lock, dir, linked, runs, checkouts, wanted, last>>

\* One file of the new lock renamed into place.
Write(p) ==
    /\ At(p, {"write"})
    /\ LET to == cmd[p][1].to.files IN
       IF to \subseteq dir THEN Goto(p, "remove") /\ UNCHANGED <<dir, made, rec, theirs>>
       ELSE \E f \in to \ dir : /\ dir' = {g \in dir : ~Same(g[1], f[1])} \cup {f}
                                /\ made' = {g \in made : ~Same(g[1], f[1])} \cup {f}
                                /\ rec' = {g \in rec : ~Same(g[1], f[1])} \cup {f}
                                /\ theirs' = {t \in theirs : ~Same(t[1], f[1])}
                                /\ UNCHANGED cmd
    /\ UNCHANGED <<stale, asks, lock, linked, runs, checkouts, wanted, last>>

Remove(p) ==
    /\ At(p, {"remove"})
    /\ IF Goes(cmd[p][1]) = {} THEN Goto(p, "lock") /\ UNCHANGED <<dir, made, rec>>
       ELSE \E f \in Goes(cmd[p][1]) : dir' = dir \ {f} /\ made' = made \ {f} /\ rec' = rec \ {f} /\ UNCHANGED cmd
    /\ UNCHANGED <<stale, theirs, asks, lock, linked, runs, checkouts, wanted, last>>

WriteLock(p) ==
    /\ At(p, {"lock"})
    /\ lock' = IF cmd[p][1].current THEN lock ELSE <<cmd[p][1].to>>
    /\ Goto(p, "manifest")
    /\ UNCHANGED <<stale, made, rec, theirs, asks, dir, linked, runs, checkouts, wanted, last>>

\* The manifest that -add or -remove edits is written last, and the command
\* succeeds.
WriteManifest(p) ==
    /\ At(p, {"manifest"})
    /\ LET c == cmd[p][1] IN
       /\ asks' = IF c.op \in {"add", "remove"} THEN [asks EXCEPT ![c.member] = c.new[c.member]] ELSE asks
       /\ wanted' = IF c.op = "add" THEN [wanted EXCEPT ![c.member] = @ \cup {c.dep}] ELSE wanted
    \* The record is written last and may not be (a read-only tlasm_modules/): the command warns and succeeds, and
    \* with no record nothing more is proven, so nothing more is removed.
    /\ \/ rec' = IF Adopt /\ cmd[p][1].install THEN rec \cup {f \in dir : f \in cmd[p][1].to.files} ELSE rec
       \/ rec' = rec
    /\ Ends(p, 0)
    /\ UNCHANGED <<stale, made, theirs, lock, dir, linked, runs, checkouts>>

\* Killed, or the machine stopped: what was written stays, and the project's
\* lock is free.
Crash(p) ==
    /\ cmd[p] # <<>>
    /\ cmd' = [cmd EXCEPT ![p] = <<>>]
    /\ stale' = (stale \/ At(p, {"write", "remove", "lock", "manifest"}))
    /\ last' = <<>>
    /\ UNCHANGED <<asks, lock, dir, made, rec, theirs, linked, runs, checkouts, wanted>>

\* git checkout, pull or a revert: another committed manifest and lock, and
\* tlasm_modules/ (not committed) left as it was.
Checkout(new) ==
    /\ Running = {} /\ checkouts < MaxCheckouts
    \* Until a sync has recorded an install of an older manyan, a checkout that drops its files leaves them: tlasm
    \* cannot tell them from the user's.  That is the limit of Adopt, so a design run starts after the first sync.
    /\ Adopt => (made \ rec) \cap dir = {}
    /\ asks' = new /\ lock' \in {<<LockOf(new)>>, <<BrokenLock>>} /\ wanted' = new
    /\ checkouts' = checkouts + 1
    /\ last' = <<>>
    /\ UNCHANGED <<stale, made, rec, theirs, dir, linked, cmd, runs>>

\* The user edits a file a sync installed, so that its hash is no longer the one recorded and locked.
Edit(f) ==
    /\ Running = {} /\ ~linked /\ f \in made /\ f \in dir /\ Cardinality(theirs) < 2
    /\ dir' = (dir \ {f}) \cup {<<f[1], 99>>}
    /\ theirs' = theirs \cup {<<f[1], 99>>}
    /\ last' = <<>>
    /\ UNCHANGED <<stale, made, rec, asks, lock, linked, cmd, runs, checkouts, wanted>>

\* The record is found malformed (a bad merge, a hand edit, a full disk): it reads as none.
Garble ==
    /\ Garbles /\ Running = {} /\ rec # {}
    \* As with no record, a file the lock no longer lists and the record alone showed to be tlasm's stays once the
    \* record is lost; the run is of a record lost while the lock lists every file it had.
    /\ lock # <<>> /\ rec \cap dir \subseteq lock[1].files
    /\ rec' = {}
    /\ last' = <<>>
    /\ UNCHANGED <<stale, made, theirs, asks, lock, dir, linked, cmd, runs, checkouts, wanted>>

Next ==
    \/ Garble
    \/ \E f \in dir : Edit(f)
    \/ \E p \in Procs :
         \/ \E op \in Op, m \in Members, d \in Direct : Start(p, op, m, d)
         \/ Fail(p) \/ Fetch(p) \/ Write(p) \/ Remove(p) \/ WriteLock(p) \/ WriteManifest(p)
         \/ Crash(p)
    \/ \E new \in [Members -> SUBSET Direct] : Checkout(new)

Spec == Init /\ [][Next]_vars

---------------------------------------------------------------------------
TypeOK ==
    /\ asks \in [Members -> SUBSET Direct]
    /\ lock = <<>> \/ lock = <<BrokenLock>> \/ \E r \in [Members -> SUBSET Direct] : lock = <<LockOf(r)>>
    /\ Cardinality({f[1] : f \in dir}) = Cardinality(dir)

(* A command that ran alone did what TlasmGuarantees says: after success the
   lock is the manifests' and tlasm_modules/ holds exactly its files, and
   after an error nothing changed.  This is also recovery: whatever a crash
   left, the next successful sync repairs. *)
Kept == last # <<>> =>
    Allowed(last[1].op, last[1].status, last[1].before, [Project EXCEPT !.dir = Keep(dir, last[1].listed)])

\* No dependency is lost: what -add reported written stays in its manifest.
NothingLost == \A m \in Members : wanted[m] \subseteq asks[m]

\* A file that tlasm did not put in tlasm_modules/ stays.
MineKept == ~linked => Mine \in dir

\* What the user edited stays, unless a sync restored the file the lock lists in its place.
UserKept == Running = {} => \A f \in theirs :
    \E g \in dir : Same(g[1], f[1])

\* Nothing outside the project is deleted.
OutsideKept == linked => Precious \in dir


\* A sync that ended alone left no staged file, whatever a killed command left before it.
Tidy == last # <<>> /\ last[1].op \in {"sync", "sync -locked", "sync -frozen"} /\ last[1].status = 0 => ~stale

\* No file is installed from a source that could not be read.
NoEmpty == \A f \in dir : f[2] # 0


\* A step that adds to the record, but to put it back, adds only files that are in tlasm_modules/ now and that the lock lists, with that hash.
Verified == [][\A f \in rec' \ rec : \E p \in Procs : cmd[p] # <<>> /\
    \/ f \in dir' /\ f \in cmd[p][1].to.files
    \/ f \in cmd[p][1].rec0]_vars   \* a failed command puts back the record it began with

=============================================================================
