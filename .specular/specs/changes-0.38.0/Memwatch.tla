----------------------------- MODULE Memwatch -----------------------------
(*
 * Scenario 5: the Linux memory watcher (manyan.c 55543-55640, 55841-55858,
 * 32325-32350).  A watcher thread samples a measure (anonymous memory of the
 * search and the workers, plus a memfd's blocks) every 10 ms and sets limit_hit
 * when it reaches the budget; the search stops at its next poll with 125, kills
 * the workers (56679) and removes the run files (leave_run).  Units are MB.
 *)
EXTENDS Integers, FiniteSets

CONSTANTS
    MwProcs,     \* process ids; 0 is the search, the others forked workers
    All,         \* memory the machine or cgroup allows (memory_of_all)
    Budget,      \* memory_budget: -memory, or the default of 55846-55850
    Step,        \* memory one allocation takes (every allocation is this big)
    Lag,         \* most allocations between two watcher samples
    FsizeLimit   \* RLIMIT_FSIZE (ulimit -f) in MB; a value above All means none

DefaultBudget(a) ==     \* manyan.c:55846-55850: all - min(max(all/16, 112 MB), all/2)
    LET m == IF a \div 16 > 112 THEN a \div 16 ELSE 112
    IN a - (IF m < a \div 2 THEN m ELSE a \div 2)

VARIABLES
    mwAnon,      \* anonymous memory per process
    mwMemfd,     \* blocks of the shared memfd (map_counted)
    mwSince,     \* allocations since the last sample
    mwSampled,   \* the last measure the watcher took
    mwHit,       \* limit_hit = MANYAN_MEMORY
    mwStatus,    \* "running" "stopped" (125) "oom_killed" "sigxfsz" "ok"
    mwAlive,     \* process exists
    mwFiles      \* run files exist

mwVars == <<mwAnon, mwMemfd, mwSince, mwSampled, mwHit, mwStatus, mwAlive, mwFiles>>
Measure == mwMemfd + LET RECURSIVE Sum(_)
                         Sum(S) == IF S = {} THEN 0 ELSE LET p == CHOOSE x \in S : TRUE IN mwAnon[p] + Sum(S \ {p})
                     IN Sum(MwProcs)

MwInit ==
    /\ mwAnon = [p \in MwProcs |-> 0] /\ mwMemfd = 0 /\ mwSince = 0 /\ mwSampled = 0
    /\ mwHit = FALSE /\ mwStatus = "running" /\ mwAlive = [p \in MwProcs |-> TRUE] /\ mwFiles = TRUE

\* a process allocates n MB between samples; the kernel kills past All
MwAlloc(p, n) ==
    /\ mwStatus = "running" /\ mwAlive[p] /\ mwSince < Lag /\ n = Step
    /\ mwAnon' = [mwAnon EXCEPT ![p] = @ + n] /\ mwSince' = mwSince + 1
    /\ mwStatus' = IF Measure + n > All THEN "oom_killed" ELSE "running"
    /\ UNCHANGED <<mwMemfd, mwSampled, mwHit, mwAlive, mwFiles>>

\* 32325-32350 map_counted: ftruncate() of a memfd past RLIMIT_FSIZE raises SIGXFSZ (no handler): D-15
MwMemfdGrow(n) ==
    /\ mwStatus = "running" /\ mwSince < Lag /\ n = Step
    /\ mwSince' = mwSince + 1
    /\ IF mwMemfd + n > FsizeLimit
          THEN mwStatus' = "sigxfsz" /\ UNCHANGED mwMemfd
          ELSE mwMemfd' = mwMemfd + n /\ mwStatus' = IF Measure + n > All THEN "oom_killed" ELSE "running"
    /\ UNCHANGED <<mwAnon, mwSampled, mwHit, mwAlive, mwFiles>>

\* 55569-55600 limit_watch -> limit_sample 55612: memory_used() >= memory_budget -> MEMORY
MwSample ==
    /\ mwStatus = "running"
    /\ mwSampled' = Measure /\ mwSince' = (IF mwHit THEN mwSince ELSE 0)   \* the search polls soon after a hit
    /\ mwHit' = (mwHit \/ Measure >= Budget)
    /\ UNCHANGED <<mwAnon, mwMemfd, mwStatus, mwAlive, mwFiles>>

\* limit_poll -> limit_reached 55619: the message, counts, then stop(MANYAN_MEMORY)
MwPollStop ==
    /\ mwStatus = "running" /\ mwHit /\ mwAlive[0]
    /\ mwStatus' = "stopped"
    /\ UNCHANGED <<mwAnon, mwMemfd, mwSince, mwSampled, mwHit, mwAlive, mwFiles>>

\* 56679: kill(worker_pids[i], SIGKILL) for each worker, then stop_workers
MwKillWorker(p) ==
    /\ mwStatus = "stopped" /\ p # 0 /\ mwAlive[p]
    /\ mwAlive' = [mwAlive EXCEPT ![p] = FALSE] /\ mwAnon' = [mwAnon EXCEPT ![p] = 0]
    /\ UNCHANGED <<mwMemfd, mwSince, mwSampled, mwHit, mwStatus, mwFiles>>

\* leave_run(failed): the run files go; the checkpoint is the only file kept (not modelled)
MwLeaveRun ==
    /\ mwStatus = "stopped" /\ mwFiles /\ \A p \in MwProcs \ {0} : ~mwAlive[p]
    /\ mwFiles' = FALSE /\ mwAlive' = [mwAlive EXCEPT ![0] = FALSE]
    /\ UNCHANGED <<mwAnon, mwMemfd, mwSince, mwSampled, mwHit, mwStatus>>

\* the check ends before the limit
MwFinishOk ==
    /\ mwStatus = "running"
    /\ mwStatus' = "ok"
    /\ UNCHANGED <<mwAnon, mwMemfd, mwSince, mwSampled, mwHit, mwAlive, mwFiles>>

MwNext ==
    \/ \E p \in MwProcs : MwAlloc(p, Step)
    \/ MwMemfdGrow(Step)
    \/ MwSample \/ MwPollStop \/ MwLeaveRun \/ MwFinishOk
    \/ \E p \in MwProcs : MwKillWorker(p)

\* no stop while the watcher's last measure is under the budget
NoFalseMemoryStop == mwHit => mwSampled >= Budget \/ Measure >= Budget
\* the watcher stops the check before the kernel kills a process
NoOOMBeforeStop == mwStatus # "oom_killed"
\* no process dies silently of a signal the engine does not catch (D-15)
NoSilentKill == mwStatus # "sigxfsz"
\* after a stop no worker and no run file is left
StopLeavesNothing == (mwStatus = "stopped" /\ ~mwFiles) => \A p \in MwProcs \ {0} : ~mwAlive[p]
\* D-16 asks how much of the cgroup a healthy check may use: a stop at under 3/4 of it is
\* flagged here (the threshold stands for a choice the maintainers make)
StopOnlyNearLimit == (mwStatus = "stopped") => mwSampled * 4 >= All * 3
=============================================================================
