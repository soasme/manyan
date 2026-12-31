---- MODULE Backend ----
(***************************************************************************)
(* -backend reads the registry of tlaplus-mc-standalone (#1756): one file  *)
(* that lists every build of every checker, which only grows, and where a  *)
(* version may have more than one build. A build is chosen by the pin's    *)
(* SHA-256; with none, the latest index's build of the version, else the   *)
(* last listed of our own, else the last of an upstream's, which may lack  *)
(* licenses and what we bundle. An install downloads the   *)
(* archive, checks its hash, and only then puts a directory with           *)
(* installed.json in the cache; a run uses an installed directory, and     *)
(* refuses one that is not the build the pin names. Installs and runs can  *)
(* overlap, and a process can die at any step.                             *)
(*                                                                         *)
(* One checker, one system. A version is a number, a build is a number     *)
(* too and its hash is that number: a download that is not the build's own *)
(* (a re-uploaded or tampered asset) has hash 0.                           *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Builds,        \* builds, in the order they are listed
          Version,       \* a function from a build to its version
          Late,          \* builds the registry does not list at first, and then adds
          Upstream,      \* builds that are an upstream's own file
          Index,         \* a function from a version to the latest index's build of it, or 0
          Prefer,        \* with no hash, the index's build and then our own, not the last listed
          Procs,
          CheckHash,     \* an install compares the archive's hash with the registry's
          CheckPin,      \* a run compares the installed build with the pin's hash
          JsonFirst,     \* an install writes installed.json before the rename
          KeepFirst,     \* of two installs of one version, the first is kept
          KeepHash       \* pinning again from the same version never changes its hash

VARIABLES reg,      \* the builds the registry lists
          pin,      \* the project's pin: <<>>, or <<version, hash>>; hash 0 is a pin by hand
          inst,     \* the cache: version to <<build, hash it was verified as, complete>>, or <<>>
          proc,     \* each process: its phase, the build it chose, the hash it downloaded
          ran,      \* what runs used: <<build, the pin's hash at the time>>
          refused   \* runs that were refused

vars == <<reg, pin, inst, proc, ran, refused>>

VersionOf == [b \in 1..3 |-> IF b <= 2 THEN 1 ELSE 2]   \* the configs' Version: builds 1 and 2 are versions 1
IndexOf == [v \in 1..2 |-> IF v = 1 THEN 1 ELSE 0]   \* the configs' Index
Versions == {Version[b] : b \in Builds}
Idle == [phase |-> "idle", b |-> 0, got |-> 0]

Init == /\ reg = Builds \ Late /\ pin = <<>>
        /\ inst = [v \in Versions |-> <<>>] /\ proc = [p \in Procs |-> Idle]
        /\ ran = {} /\ refused = {}

\* The registry only grows: a late build is added, after the others.
Publish == /\ \E b \in Late \ reg : reg' = reg \cup {b}
           /\ UNCHANGED <<pin, inst, proc, ran, refused>>

Listed(v) == {b \in reg : Version[b] = v}
Last(v) == CHOOSE b \in Listed(v) : \A c \in Listed(v) : c <= b
Ours(v) == Listed(v) \ Upstream
Preferred(v) == IF ~Prefer THEN Last(v)
                ELSE IF Index[v] \in reg THEN Index[v]
                ELSE IF Ours(v) # {} THEN CHOOSE b \in Ours(v) : \A c \in Ours(v) : c <= b
                ELSE Last(v)
PinHash(v) == IF pin # <<>> /\ pin[1] = v THEN pin[2] ELSE 0

\* The build a command means: the pin's hash picks one; without, the preferred.
Choose(p, v) == /\ proc[p].phase = "idle" /\ Listed(v) # {}
                /\ LET h == PinHash(v)
                   IN \/ h # 0 /\ h \in reg /\ Version[h] = v
                         /\ proc' = [proc EXCEPT ![p] = [phase |-> "chosen", b |-> h, got |-> 0]]
                      \/ h = 0
                         /\ proc' = [proc EXCEPT ![p] = [phase |-> "chosen", b |-> Preferred(v), got |-> 0]]
                /\ UNCHANGED <<reg, pin, inst, ran, refused>>

\* The download gives the build, or something else that has another hash.
Download(p) == /\ proc[p].phase = "chosen"
               /\ \E h \in {proc[p].b, 0} :
                    proc' = [proc EXCEPT ![p] = [@ EXCEPT !.phase = "downloaded", !.got = h]]
               /\ UNCHANGED <<reg, pin, inst, ran, refused>>

Verify(p) == /\ proc[p].phase = "downloaded"
             /\ IF CheckHash /\ proc[p].got # proc[p].b
                THEN proc' = [proc EXCEPT ![p] = Idle]
                ELSE proc' = [proc EXCEPT ![p] = [@ EXCEPT !.phase = "verified"]]
             /\ UNCHANGED <<reg, pin, inst, ran, refused>>

\* The checker's directory goes under its name in one rename. With JsonFirst it
\* holds installed.json by then; without, the rename comes first and the file after.
Rename(p) == /\ proc[p].phase = "verified"
             /\ LET v == Version[proc[p].b]
                IN /\ IF inst[v] = <<>> \/ ~KeepFirst
                      THEN inst' = [inst EXCEPT ![v] = <<proc[p].b, proc[p].got, JsonFirst>>]
                      ELSE inst' = inst
                   /\ proc' = [proc EXCEPT ![p] = IF JsonFirst THEN Idle ELSE [@ EXCEPT !.phase = "renamed"]]
             /\ UNCHANGED <<reg, pin, ran, refused>>

WriteJson(p) == /\ proc[p].phase = "renamed"
                /\ LET v == Version[proc[p].b]
                   IN inst' = IF inst[v] # <<>> /\ inst[v][1] = proc[p].b /\ inst[v][3] = FALSE
                              THEN [inst EXCEPT ![v] = <<inst[v][1], inst[v][2], TRUE>>] ELSE inst
                /\ proc' = [proc EXCEPT ![p] = Idle]
                /\ UNCHANGED <<reg, pin, ran, refused>>

\* A process dies at any step: its scratch directory goes with it, the cache is as it was.
Die(p) == /\ proc[p].phase # "idle"
          /\ proc' = [proc EXCEPT ![p] = Idle]
          /\ UNCHANGED <<reg, pin, inst, ran, refused>>

\* A run uses the installed version; where a pin has a hash, only that build.
\* A directory without installed.json is not an install and is never run.
Run(v) == /\ inst[v] # <<>> /\ inst[v][3]
          /\ LET h == PinHash(v)
             IN IF CheckPin /\ h # 0 /\ inst[v][1] # h
                THEN /\ refused' = refused \cup {v} /\ UNCHANGED ran
                ELSE /\ ran' = ran \cup {<<inst[v][1], h, inst[v][2]>>} /\ UNCHANGED refused
          /\ UNCHANGED <<reg, pin, inst, proc>>

\* -backend-pin: the hash of the build the version has, kept if the pin has one for it.
Pin(v) == /\ Listed(v) # {}
          /\ LET h == IF pin # <<>> /\ pin[1] = v /\ pin[2] # 0 /\ KeepHash THEN pin[2] ELSE Preferred(v)
             IN pin' = <<v, h>>
          /\ UNCHANGED <<reg, inst, proc, ran, refused>>

\* A pin by hand, or from another machine or day: a version alone, with no hash,
\* or with the hash of any build listed for it.
HandPin(v) == /\ \E h \in {0} \cup Listed(v) : pin' = <<v, h>>
              /\ UNCHANGED <<reg, inst, proc, ran, refused>>

Next == \/ Publish
        \/ \E p \in Procs, v \in Versions : Choose(p, v)
        \/ \E p \in Procs : Download(p) \/ Verify(p) \/ Rename(p) \/ WriteJson(p) \/ Die(p)
        \/ \E v \in Versions : Run(v) \/ Pin(v) \/ HandPin(v)

Spec == Init /\ [][Next]_vars

TypeOK == /\ reg \subseteq Builds /\ pin \in {<<>>} \cup (Versions \X (Builds \cup {0}))
          /\ \A v \in Versions : inst[v] = <<>> \/ (inst[v][1] \in Builds /\ Version[inst[v][1]] = v)

\* What is installed is the build it says, verified: no directory holds a download
\* that was not that build's.
Verified == \A v \in Versions : inst[v] # <<>> => inst[v][2] = inst[v][1]

\* A run used what it was meant to: the pin's hash, where the pin had one.
RunsPinned == \A r \in ran : r[2] # 0 => r[1] = r[2]

\* A run used what was verified: the build it was told it was.
RunsVerified == \A r \in ran : r[3] = r[1]

\* A failed or interrupted install leaves nothing under a checker's name: no
\* directory is there without its installed.json, unless an install is still at it.
NothingHalf == \A v \in Versions : inst[v] = <<>> \/ inst[v][3]
                 \/ \E p \in Procs : proc[p].phase = "renamed" /\ Version[proc[p].b] = v

\* With no hash to go by, a command means the index's build where it has one, and
\* an upstream's only where no build of ours is listed.
ChoosesOurs == [][\A p \in Procs :
                    (proc[p].phase = "idle" /\ proc'[p].phase = "chosen" /\ PinHash(Version[proc'[p].b]) = 0)
                    => LET b == proc'[p].b
                           v == Version[b]
                       IN /\ Index[v] \in reg => b = Index[v]
                          /\ Ours(v) # {} => b \notin Upstream]_vars

\* The registry only grows.
Grows == [][reg \subseteq reg']_vars

\* Of two installs of one version, the first stays.
FirstStays == [][\A v \in Versions : (inst[v] # <<>> /\ inst[v][3]) => inst'[v] = inst[v]]_vars

\* Pinning again (-backend-pin) never changes a hash the pin has for that version. A
\* hand edit may do anything: only the command is held to it.
PinStable == [][\A v \in Versions : Pin(v) =>
                  (pin # <<>> /\ pin[1] = v /\ pin[2] # 0 => pin'[2] = pin[2])]_vars
====
