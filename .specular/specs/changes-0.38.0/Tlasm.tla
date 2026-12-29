------------------------------ MODULE Tlasm ------------------------------
(*
 * Scenario 6: tlasm's concurrent install and lock protocol (manyan-cli.c
 * 1397-1413 save, 1950-2070 install, 2145-2227 tl_sync, 2442-2520 command).
 * Three artifacts: the manifest M (tlasm.json), the lock L (tlasm.lock) and the
 * modules directory D, written by independent processes with per-file atomic
 * renames, no lock file, no flock, no O_EXCL, no fsync.
 *)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    TlProcs,     \* concurrent tlasm processes
    Task,        \* Task[p] = [kind |-> "add"|"sync", dep |-> d]
    Deps,        \* dependencies a manifest can list
    NameSeq,     \* every module file name, in the order tlasm sorts them
    FilesOf,     \* FilesOf[d]: module files of dependency d at its commit (git's tree)
    FileDep,     \* FileDep[n]: the dependency whose content file n has
    HasAttr,     \* HasAttr[d]: the repository has a .gitattributes
    ExportIgnored, \* ExportIgnored[d] \subseteq FilesOf[d] \cup {"attr"}: git archive leaves these out
    DirInTheWay, \* names a non-empty directory sits on (rename fails, not .tla): D-19
    CaseFold,    \* a case-insensitive file system (D-25)
    Fold,        \* Fold[n]: the entry n names (n itself when case-sensitive)
    IsTla,       \* IsTla[n]
    InitD        \* names present in D at the start (a stray file): set of [spell, dep]

NoLock == [none |-> TRUE]

VARIABLES
    tlM,         \* tlasm.json: set of dependencies
    tlL,         \* tlasm.lock: [deps, files] or NoLock
    tlD,         \* directory: Fold-name -> [spell, dep]  (absent: not in DOMAIN)
    tlTmp,       \* stale F.tmp<pid> files: set of <<name, p>>
    tlPc, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlTouched, tlAdded

tlVars == <<tlM, tlL, tlD, tlTmp, tlPc, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlTouched, tlAdded>>

\* 1138-1152 tl_rewrites sees only attributes present in the unpacked archive; if the archive
\* shows .gitattributes with export rules it is not trusted and git's tree is used
ArchiveView(d) == (FilesOf[d] \cup (IF HasAttr[d] THEN {"attr"} ELSE {})) \ ExportIgnored[d]
Distrust(d) == "attr" \in ArchiveView(d) /\ ExportIgnored[d] # {}
FetchedFiles(d) == IF Distrust(d) THEN FilesOf[d] ELSE ArchiveView(d) \cap FilesOf[d]
LockFiles(deps) == UNION {FetchedFiles(d) : d \in deps}
FilesSeq(S) == SelectSeq(NameSeq, LAMBDA n : n \in S)
Spelled(n) == IF Fold[n] \in DOMAIN tlD THEN tlD[Fold[n]].spell ELSE n

\* tl_installed 1950: every listed file present with its content, no unlisted .tla
Installed(D, L) ==
    /\ \A n \in L.files : Fold[n] \in DOMAIN D /\ D[Fold[n]].spell = n /\ D[Fold[n]].dep = FileDep[n]
    /\ \A k \in DOMAIN D : D[k].spell \in L.files \/ ~IsTla[D[k].spell]

TlInit ==
    /\ tlM = {} /\ tlL = NoLock /\ tlTmp = {}
    /\ tlD = [k \in {Fold[x.spell] : x \in InitD} |-> CHOOSE x \in InitD : Fold[x.spell] = k]
    /\ tlPc = [p \in TlProcs |-> "read"] /\ tlSnapM = [p \in TlProcs |-> {}]
    /\ tlSnapL = [p \in TlProcs |-> NoLock] /\ tlEdit = [p \in TlProcs |-> {}]
    /\ tlNewL = [p \in TlProcs |-> NoLock] /\ tlIdx = [p \in TlProcs |-> 0]
    /\ tlStat = [p \in TlProcs |-> "running"] /\ tlTouched = [p \in TlProcs |-> FALSE]
    /\ tlAdded = {}

\* 2145-2148: the manifest and the lock are read into memory once
TlRead(p) ==
    /\ tlPc[p] = "read"
    /\ tlSnapM' = [tlSnapM EXCEPT ![p] = tlM] /\ tlSnapL' = [tlSnapL EXCEPT ![p] = tlL]
    /\ tlPc' = [tlPc EXCEPT ![p] = "edit"]
    /\ UNCHANGED <<tlM, tlL, tlD, tlTmp, tlEdit, tlNewL, tlIdx, tlStat, tlTouched, tlAdded>>

\* 2460-2470: -add edits the manifest in memory; -sync leaves it
TlEdit(p) ==
    /\ tlPc[p] = "edit"
    /\ tlEdit' = [tlEdit EXCEPT ![p] = IF Task[p].kind = "add" THEN tlSnapM[p] \cup {Task[p].dep} ELSE tlSnapM[p]]
    /\ tlPc' = [tlPc EXCEPT ![p] = "resolve"]
    /\ UNCHANGED <<tlM, tlL, tlD, tlTmp, tlSnapM, tlSnapL, tlNewL, tlIdx, tlStat, tlTouched, tlAdded>>

\* 2151-2178: a lock current for the manifest is reused (installed from if D is not as it
\* says: tl_installed reads D NOW); otherwise the dependencies are resolved and every file
\* fetched and verified before any write (2181-2182)
TlResolve(p) ==
    /\ tlPc[p] = "resolve"
    /\ LET cur == tlSnapL[p] # NoLock /\ tlSnapL[p].deps = tlEdit[p]
           newL == IF cur THEN tlSnapL[p] ELSE [deps |-> tlEdit[p], files |-> LockFiles(tlEdit[p])]
       IN /\ tlNewL' = [tlNewL EXCEPT ![p] = newL]
          /\ IF cur /\ Installed(tlD, tlSnapL[p])
                THEN tlPc' = [tlPc EXCEPT ![p] = "man_tmp"]              \* 2166-2170: up to date
                ELSE tlPc' = [tlPc EXCEPT ![p] = "stage"]
    /\ tlIdx' = [tlIdx EXCEPT ![p] = 0]
    /\ UNCHANGED <<tlM, tlL, tlD, tlTmp, tlSnapM, tlSnapL, tlEdit, tlStat, tlTouched, tlAdded>>

\* 2038-2050: stage F.tmp<pid> for every file; a failure removes what was staged (fails, changes nothing)
TlStage(p) ==
    /\ tlPc[p] = "stage"
    /\ LET fs == FilesSeq(tlNewL[p].files) IN
       IF tlIdx[p] < Len(fs)
          THEN /\ tlTmp' = tlTmp \cup {<<fs[tlIdx[p] + 1], p>>}
               /\ tlIdx' = [tlIdx EXCEPT ![p] = @ + 1] /\ UNCHANGED tlPc
          ELSE /\ tlPc' = [tlPc EXCEPT ![p] = "rename"] /\ tlIdx' = [tlIdx EXCEPT ![p] = 0]
               /\ UNCHANGED tlTmp
    /\ UNCHANGED <<tlM, tlL, tlD, tlSnapM, tlSnapL, tlEdit, tlNewL, tlStat, tlTouched, tlAdded>>

\* 2055-2056: rename(F.tmp<pid>, F), one file at a time; a directory in the way (non-.tla,
\* not checked beforehand) makes it fail: tl_die, with the earlier renames done and the
\* temp left (D-19)
TlRename(p) ==
    /\ tlPc[p] = "rename"
    /\ LET fs == FilesSeq(tlNewL[p].files) IN
       IF tlIdx[p] < Len(fs)
          THEN LET n == fs[tlIdx[p] + 1] IN
               IF n \in DirInTheWay
                  THEN /\ tlStat' = [tlStat EXCEPT ![p] = "failed"] /\ tlPc' = [tlPc EXCEPT ![p] = "dead"]
                       /\ UNCHANGED <<tlD, tlTmp, tlIdx, tlTouched>>
                  ELSE /\ tlD' = [k \in (DOMAIN tlD) \cup {Fold[n]} |->
                                    IF k = Fold[n] THEN [spell |-> Spelled(n), dep |-> FileDep[n]] ELSE tlD[k]]
                       /\ tlTmp' = tlTmp \ {<<n, p>>}
                       /\ tlIdx' = [tlIdx EXCEPT ![p] = @ + 1]
                       /\ tlTouched' = [tlTouched EXCEPT ![p] = TRUE]
                       /\ UNCHANGED <<tlStat, tlPc>>
          ELSE /\ tlPc' = [tlPc EXCEPT ![p] = "remove"] /\ UNCHANGED <<tlD, tlTmp, tlIdx, tlStat, tlTouched>>
    /\ UNCHANGED <<tlM, tlL, tlSnapM, tlSnapL, tlEdit, tlNewL, tlAdded>>

\* 2058-2071: files the OLD lock (of the snapshot) listed that the new one does not, and
\* every unlisted .tla in the directory, are removed.  Names compare case-sensitively (D-25).
TlRemove(p) ==
    /\ tlPc[p] = "remove"
    /\ LET old == IF tlSnapL[p] = NoLock THEN {} ELSE tlSnapL[p].files
           new == tlNewL[p].files
           gone(k) == \/ (tlD[k].spell \in old /\ ~IsTla[tlD[k].spell] /\ tlD[k].spell \notin new)
                      \/ (IsTla[tlD[k].spell] /\ tlD[k].spell \notin new)
       IN tlD' = [k \in {x \in DOMAIN tlD : ~gone(x)} |-> tlD[k]]
    /\ tlPc' = [tlPc EXCEPT ![p] = IF tlSnapL[p] # NoLock /\ tlNewL[p] = tlSnapL[p] THEN "man_tmp" ELSE "lock_tmp"]
    /\ tlTouched' = [tlTouched EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<tlM, tlL, tlTmp, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlAdded>>

\* 1397-1413 tl_save_json: tlasm.lock.tmp<pid> written, then rename
TlLockTmp(p) ==
    /\ tlPc[p] = "lock_tmp"
    /\ tlTmp' = tlTmp \cup {<<"lock", p>>} /\ tlPc' = [tlPc EXCEPT ![p] = "lock_rename"]
    /\ UNCHANGED <<tlM, tlL, tlD, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlTouched, tlAdded>>
TlLockRename(p) ==
    /\ tlPc[p] = "lock_rename"
    /\ tlL' = tlNewL[p] /\ tlTmp' = tlTmp \ {<<"lock", p>>} /\ tlPc' = [tlPc EXCEPT ![p] = "man_tmp"]
    /\ tlTouched' = [tlTouched EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<tlM, tlD, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlAdded>>

\* 2222: the manifest the process edited (from ITS snapshot) is saved: tmp then rename
TlManifestTmp(p) ==
    /\ tlPc[p] = "man_tmp"
    /\ tlTmp' = tlTmp \cup {<<"manifest", p>>} /\ tlPc' = [tlPc EXCEPT ![p] = "man_rename"]
    /\ UNCHANGED <<tlM, tlL, tlD, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlStat, tlTouched, tlAdded>>
TlManifestRename(p) ==
    /\ tlPc[p] = "man_rename"
    /\ tlM' = IF Task[p].kind = "add" THEN tlEdit[p] ELSE tlM
    /\ tlTmp' = tlTmp \ {<<"manifest", p>>}
    /\ tlPc' = [tlPc EXCEPT ![p] = "dead"] /\ tlStat' = [tlStat EXCEPT ![p] = "ok"]
    /\ tlAdded' = IF Task[p].kind = "add" THEN tlAdded \cup {Task[p].dep} ELSE tlAdded
    /\ tlTouched' = [tlTouched EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<tlL, tlD, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx>>

\* SIGKILL at any step: the temps stay, L, M and D are as the last rename left them
TlCrash(p) ==
    /\ tlPc[p] \notin {"dead"}
    /\ tlPc' = [tlPc EXCEPT ![p] = "dead"] /\ tlStat' = [tlStat EXCEPT ![p] = "crashed"]
    /\ UNCHANGED <<tlM, tlL, tlD, tlTmp, tlSnapM, tlSnapL, tlEdit, tlNewL, tlIdx, tlTouched, tlAdded>>

TlProc(p) == TlRead(p) \/ TlEdit(p) \/ TlResolve(p) \/ TlStage(p) \/ TlRename(p) \/ TlRemove(p)
             \/ TlLockTmp(p) \/ TlLockRename(p) \/ TlManifestTmp(p) \/ TlManifestRename(p)
TlNext == \E p \in TlProcs : TlProc(p)

Quiescent == \A p \in TlProcs : tlPc[p] = "dead"
AllOk == \A p \in TlProcs : tlStat[p] = "ok"

\* two concurrent successful -add: both dependencies end in the manifest (D-18)
NoLostUpdate == Quiescent => tlAdded \subseteq tlM
\* a command that fails changes nothing: no earlier rename stays, no temp stays (D-19, D-35)
FailureChangesNothing ==
    \A p \in TlProcs : tlStat[p] = "failed" => (~tlTouched[p] /\ \A t \in tlTmp : t[2] # p)
\* after success, D is what L lists (a crash between the writes leaves what tl_installed rejects)
InstalledMatchesLock == (Quiescent /\ AllOk /\ tlL # NoLock) => Installed(tlD, tlL)
\* the lock is the same whichever way the files were fetched (D-17)
LockIsTransportIndependent == \A d \in Deps : FetchedFiles(d) = FilesOf[d]
\* the removal loop never removes a file the new lock lists (D-25)
NoSelfDelete ==
    \A p \in TlProcs : (tlStat[p] = "ok" /\ tlPc[p] = "dead" /\ tlNewL[p] # NoLock /\ tlL = tlNewL[p])
        => \A n \in tlL.files : Fold[n] \in DOMAIN tlD \/ \E q \in TlProcs : tlStat[q] # "ok"
=============================================================================
