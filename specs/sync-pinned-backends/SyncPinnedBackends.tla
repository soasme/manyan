---- MODULE SyncPinnedBackends ----
(***************************************************************************)
(* manyan -sync installs a project's pinned backends from its lock        *)
(* (#1931). tlasm.json pins a checker by the SHA-256 of its archive for   *)
(* each system; tlasm.lock records them under "backends", each with the   *)
(* registry it came from. Sync installs exactly the pinned hash for this  *)
(* system and refuses other bytes, or another build installed under the   *)
(* name. -sync writes the lock from the manifest where the two differ,    *)
(* -locked fails there instead, and -frozen installs the lock as it is. A *)
(* Two rules, the first that applies deciding:                            *)
(*  1. A lock with no "backends" reads as before, whatever tlasm.json     *)
(*     pins: -locked and -frozen pass it and install packages only, and   *)
(*     -locked warns in one line naming the pinned checker, to be         *)
(*     recorded by -sync.                                                 *)
(*  2. A pin with no hash for this system installs nothing: never an      *)
(*     unverified build. The message names the checker, its version and   *)
(*     the system. -locked and -frozen (at least as strict) exit          *)
(*     non-zero; -sync warns and goes on with the rest.                   *)
(* 0.39.0's -backend-pin records a pin's hash and registry with no        *)
(* version: such an entry with tlasm.json's hashes is the lock here, its   *)
(* version tlasm.json's.                                                   *)
(* A failed or killed sync leaves the lock and tlasm_modules/ as they     *)
(* were.                                                                  *)
(*                                                                         *)
(* Modelled: one checker, two systems (this one is the first), two builds, *)
(* two registries, one of which may serve other bytes than it lists, and  *)
(* either may be unreachable. Packages are one version number. Not here:  *)
(* credentials and the order of registries for an unpinned install        *)
(* (backend-registry/), installs that overlap or die (backend/).          *)
(*                                                                         *)
(* The design is the constants' first value below; each hunt changes one. *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Verify,       \* "bytes": a download is checked against the pinned hash, or "none"
          Installed,    \* a build already installed is used if its "hash" is the pin's, or by its "name"
          Commit,       \* the lock is written "after" the install, or "before" it
          Old,          \* a lock with no "backends" under -locked: read as "today", or "refused"
          Keep,         \* the lock keeps "every" system's hash, or "this" one's
          Order,        \* a pinned install asks the lock's registry "first", or "last"
          Missing,      \* -locked and -frozen, a recorded pin with no hash here: "fail", or "skip"
          Say           \* the warnings are printed, "loud", or not, "quiet"

Regs == {1, 2}
Builds == {1, 2}
Bad == 3                \* bytes that are no listed build
None == 0               \* no hash, no build, no registry
Modes == {"plain", "locked", "frozen"}

VARIABLES listed,   \* the builds each registry lists
          evil,     \* the registries that serve other bytes
          up,       \* the registries reachable
          pinned,   \* tlasm.json pins the checker
          pin,      \* its hash for each system, None where it has none
          deps,     \* the version tlasm.json depends on
          lock,     \* [deps, key, hash, reg]: key, it has "backends"
          mods,     \* the version in tlasm_modules/
          cache,    \* [build, reg]: what is installed under the checker's name
          run,      \* the sync under way: [mode, before, from]
          last      \* the last sync to end: [mode, ok, before, could, from]

vars == <<listed, evil, up, pinned, pin, deps, lock, mods, cache, run, last>>

Hashes == {<<1, 1>>, <<1, 2>>, <<2, 2>>, <<None, 2>>}
NoLock == [deps |-> 0, key |-> FALSE, hash |-> <<None, None>>, reg |-> None]
Idle == [mode |-> "idle"]

Init == /\ listed \in [Regs -> SUBSET Builds] /\ evil \in {{}, {1}} /\ up = Regs
        /\ pinned \in BOOLEAN /\ pin \in Hashes
        /\ deps = 1 /\ lock = NoLock /\ mods = 0
        /\ cache = [build |-> None, reg |-> None]
        /\ run = Idle /\ last = [mode |-> "none"]

(* The world *)
\* What the last sync did is forgotten once what it read, or left, changes.
Still == last' = [mode |-> "none"] /\ UNCHANGED <<listed, evil, lock, mods, run>>
Reach == \E S \in SUBSET Regs : S # up /\ up' = S /\ Still /\ UNCHANGED <<pinned, pin, deps, cache>>
EditPin == /\ \E p \in BOOLEAN, h \in Hashes : <<p, h>> # <<pinned, pin>> /\ pinned' = p /\ pin' = h
           /\ Still /\ UNCHANGED <<up, deps, cache>>
EditDeps == /\ deps = 1 /\ deps' = 2 /\ Still /\ UNCHANGED <<up, pinned, pin, cache>>
Wipe == /\ cache.build # None /\ cache' = [build |-> None, reg |-> None]
        /\ Still /\ UNCHANGED <<up, pinned, pin, deps>>

(* A sync *)
\* The lock holds what the manifest says.
Current == /\ lock.deps = deps
           /\ lock.key => pinned /\ lock.hash = (IF Keep = "every" THEN pin ELSE <<pin[1], None>>)
UpToDate == Current /\ (pinned => lock.key)

\* The hash to install on this system, None for none.
Target(mode) == IF mode = "plain" THEN (IF pinned THEN pin[1] ELSE None)
                ELSE IF lock.key THEN lock.hash[1] ELSE None

Refused(mode) ==
  CASE mode # "plain" /\ Missing = "fail" /\ lock.key /\ lock.hash[1] = None -> TRUE
    [] mode = "locked" -> \/ ~(IF lock.key THEN Current ELSE lock.deps = deps)
                          \/ Old = "refused" /\ pinned /\ ~lock.key
    [] mode = "frozen" -> lock.deps = 0
    [] OTHER -> FALSE

\* The registries that list the build h, and those that can serve it now.
Serve(h) == {r \in up : h \in listed[r] /\ r \notin evil}
\* The lock's registry is asked first; another that is up and lists h next.
Asked(h) == {r \in up : h \in listed[r]}
From(h) == IF lock.key /\ lock.reg \in Serve(h) /\ Order = "first" THEN {lock.reg}
           ELSE IF Verify = "none" THEN Asked(h) ELSE Serve(h)
Have(h) == IF Installed = "hash" THEN cache.build = h ELSE cache.build # None
Can(mode) == ~Refused(mode) /\ (Target(mode) = None \/ Have(Target(mode))
                                \/ (cache.build = None /\ Serve(Target(mode)) # {}))

Next_lock(mode, reg) ==
  IF mode # "plain" \/ (lock.deps # 0 /\ UpToDate) THEN lock
  ELSE [deps |-> deps, key |-> pinned,
        hash |-> IF ~pinned THEN <<None, None>> ELSE IF Keep = "every" THEN pin ELSE <<pin[1], None>>,
        reg |-> IF pinned THEN reg ELSE None]

\* The warning a sync in mode prints: the pin the lock does not record, or
\* the pin with no hash for this system.
Warning(mode) ==
  IF Say = "quiet" THEN "none"
  ELSE IF mode = "locked" /\ ~lock.key /\ pinned THEN "unrecorded"
  ELSE IF Target(mode) = None /\ (IF mode = "plain" THEN pinned ELSE lock.key) THEN "nohash"
  ELSE "none"

End(ok, from, warn) == /\ run' = Idle
                       /\ last' = [mode |-> run.mode, ok |-> ok, before |-> run.before, could |-> run.could,
                                   from |-> from, warn |-> warn]

Start == /\ run = Idle
         /\ \E m \in Modes :
              /\ run' = [mode |-> m, before |-> <<lock, mods>>, could |-> Can(m)]
              /\ lock' = IF Commit = "before" /\ ~Refused(m) THEN Next_lock(m, lock.reg) ELSE lock
         /\ last' = [mode |-> "none"]
         /\ UNCHANGED <<listed, evil, up, pinned, pin, deps, mods, cache>>

\* The backend is installed and verified, then the lock and tlasm_modules/ are written.
Done(reg, from) ==
  /\ lock' = Next_lock(run.mode, reg)
  /\ mods' = lock'.deps
  /\ End(TRUE, from, Warning(run.mode))

Fail == /\ End(FALSE, None, "none") /\ UNCHANGED <<lock, mods, cache>>

Work ==
  /\ run # Idle
  /\ LET h == Target(run.mode) IN
     IF Refused(run.mode) THEN Fail
     ELSE IF h = None THEN Done(lock.reg, None) /\ UNCHANGED cache
     ELSE IF Have(h) THEN Done(cache.reg, None) /\ UNCHANGED cache
     ELSE IF cache.build # None \/ From(h) = {} THEN Fail
     ELSE \E r \in From(h) :
            IF r \in evil /\ Verify = "bytes" THEN Fail
            ELSE /\ cache' = [build |-> IF r \in evil THEN Bad ELSE h, reg |-> r]
                 /\ Done(r, r)
  /\ UNCHANGED <<listed, evil, up, pinned, pin, deps>>

\* Killed: the run is gone, what it wrote stays.
Kill == /\ run # Idle /\ run' = Idle
        /\ UNCHANGED <<listed, evil, up, pinned, pin, deps, lock, mods, cache, last>>

Next == (run = Idle /\ (Reach \/ EditPin \/ EditDeps \/ Wipe)) \/ Start \/ Work \/ Kill

Spec == Init /\ [][Next]_vars /\ WF_vars(Work)

(* Guarantees *)
Ok == last.mode # "none" /\ last.ok

\* What is installed is a listed build, verified.
Verified == cache.build \in {None} \cup Builds

\* A sync that succeeds has installed the lock's hash for this system, which
\* after a plain sync is the manifest's.
Exact == Ok /\ lock.key /\ lock.hash[1] # None => cache.build = lock.hash[1]
Pinned == Ok /\ last.mode = "plain" /\ pinned /\ pin[1] # None => lock.key /\ cache.build = pin[1]

\* A failed or killed sync changes neither the lock nor tlasm_modules/.
NoChange == run = Idle /\ ~Ok /\ last.mode # "none" => <<lock, mods>> = last.before
KillSafe == [][run # Idle /\ run' = Idle /\ last'.mode = "none" => <<lock', mods'>> = run.before]_vars

\* -sync succeeds whenever it can: the build installed, or a registry to give it.
Succeeds == last.mode # "none" /\ last.could => last.ok
\* A lock made before "backends" reads as before under -locked.
OldLock == last.mode = "locked" /\ ~last.before[1].key /\ last.before[1].deps = deps => last.ok

\* A pin that installs nothing here, or that the lock does not record, is said.
Loud == Ok =>
  /\ last.mode = "plain" /\ pinned /\ pin[1] = None => last.warn = "nohash"
  /\ last.mode = "locked" /\ ~lock.key /\ pinned => last.warn = "unrecorded"
\* -locked and -frozen do not pass a recorded pin that installs nothing here.
LockedHash == last.mode \in {"locked", "frozen"} /\ last.before[1].key /\ last.before[1].hash[1] = None => ~last.ok

\* The lock has every system's hash: a lock made here serves the other system.
Portable == Ok /\ last.mode = "plain" /\ lock.key => lock.hash = pin

\* A download is from the lock's registry when that can serve it.
LockFirst == [][\A r \in Regs :
                 (run # Idle /\ run' = Idle /\ last'.mode # "none" /\ last'.from = r
                  /\ lock.key /\ lock.reg \in Serve(Target(run.mode))) => r = lock.reg]_vars

Ends == [](run # Idle => <>(run = Idle))

====
