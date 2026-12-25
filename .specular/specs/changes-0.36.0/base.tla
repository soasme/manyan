------------------------------- MODULE base -------------------------------
(***************************************************************************)
(* Manyan 0.36.0 (6a7b2c25), fourth Specular scan.  Category A: the parts  *)
(* of the checker that carry state and ordering across processes and the   *)
(* file system.  One module, five components with disjoint variables;      *)
(* `Components` chooses which ones a model runs, the others are "off".     *)
(*                                                                         *)
(*   join   Scenario 1  -join worker file protocol        manyan.c:30646-30701 *)
(*   view   Scenario 2  liveness under a VIEW             manyan.c:37374-37398,37703,37791 *)
(*   ckpt   Scenario 3  level parts, checkpoint, recover  manyan.c:29916-29931,30961-31200,31843-31863 *)
(*   tlasm  Scenario 4  tlasm -sync file writes, 2 procs  manyan.c:50972-50983,51331-51436 *)
(*   bk     Scenario 4  -backend install / rm, 2 procs    manyan.c:51604-51610,51701-51772 *)
(*                                                                         *)
(* The model follows the CURRENT code, defects included (D-1, D-3, D-17,   *)
(* D-18, D-24 of the brief).  A constant that selects a repair is off by   *)
(* default and exists only so that a hunt can show the invariant is not    *)
(* vacuous.                                                                *)
(***************************************************************************)
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC, ViewQuotient

CONSTANTS
    Components,        \* subset of {"join", "view", "ckpt", "tlasm", "bk"}
    \* ---- join
    NameBytes,         \* bytes of a file name; 0 is NUL, 1 is '/', 3 is '.'
    MaxNameLen, MaxFrameNames,
    Victims,           \* set of byte strings with a '/': files outside the worker's directory
    AllowMalformed,    \* the coordinator may send a record cut short
    CountedCheck,      \* repair: refuse a name whose C-string is shorter than its length
    \* ---- view
    NS, FormSel, LassoMax,
    \* ---- ckpt
    Initials, NLevels, NewPer, GenPer,   \* NewPer, GenPer: level -> Nat (new states, successors per state)
    MaxClaims, N0, ParallelMin, Batch, NWorkers, ShiftBits, IntMax, SeqPeriod, CpChunks, UseWorkers,
    \* ---- tlasm and bk
    Procs, TlWant, UniqueTmp, Undeletable, MaxInodes, BkWant, BkInit

NUL == 0
SLASH == 1
DOT == 3

(***************************************************************************)
(*                                 VARIABLES                               *)
(***************************************************************************)
VARIABLES
    jpc, jframe, jidx, jok, jnames, jwritten, jfs, jouter, jtouched, jcur, jover,
    vph, vinst, vres,
    ckpc, ck, pt, cw, dtmp, dfile, dfresh,
    tfs, tino, tnext, tfd, tst, tip, tdied,
    bkd, bkst, bktries, bkseen

joinVars  == <<jpc, jframe, jidx, jok, jnames, jwritten, jfs, jouter, jtouched, jcur, jover>>
viewVars  == <<vph, vinst, vres>>
ckptVars  == <<ckpc, ck, pt, cw, dtmp, dfile, dfresh>>
tlVars    == <<tfs, tino, tnext, tfd, tst, tip, tdied>>
bkVars    == <<bkd, bkst, bktries, bkseen>>
vars == <<joinVars, viewVars, ckptVars, tlVars, bkVars>>

(***************************************************************************)
(* JOIN: a -join worker receives a model from the coordinator           *)
(* (manyan.c:30646-30701).  A name is checked as a C string and kept as    *)
(* counted bytes; cleanup walks the kept bytes by NUL.                     *)
(***************************************************************************)
Names == UNION {[1..n -> NameBytes] : n \in 0..MaxNameLen}

\* A record of the file list: a name, or a record cut short (dist_get32 has
\* no bound check, manyan.c:30052).
Rec(n) == [bad |-> FALSE, name |-> n]
BadRec == [bad |-> TRUE, name |-> <<>>]
JoinFrames ==
    LET good == UNION {[1..k -> {Rec(n) : n \in Names}] : k \in 0..MaxFrameNames}
    IN good \cup (IF AllowMalformed
                  THEN {Append(f, BadRec) : f \in {g \in good : Len(g) < MaxFrameNames}}
                  ELSE {})

FirstNul(b) ==
    IF \E i \in 1..Len(b) : b[i] = NUL
    THEN CHOOSE i \in 1..Len(b) : b[i] = NUL /\ \A j \in 1..(i - 1) : b[j] /= NUL
    ELSE Len(b) + 1
CStr(b) == SubSeq(b, 1, FirstNul(b) - 1)                \* what strlen / fopen / strcmp see
HasSlash(s) == \E i \in 1..Len(s) : s[i] = SLASH        \* last_slash, manyan.c:138

RECURSIVE ParseNames(_)
\* The names of the kept bytes, as the cleanup loop reads them (30701):
\* q += strlen(q) + 1.
ParseNames(b) ==
    IF b = <<>> THEN <<>>
    ELSE <<CStr(b)>> \o ParseNames(SubSeq(b, FirstNul(b) + 1, Len(b)))

\* 30646-30654: the S message arrives, mkdtemp made the directory.
JoinRecvSpecFrame(fr) ==
    /\ jpc = "recv"
    /\ jframe' = fr
    /\ jpc' = "loop"
    /\ UNCHANGED <<jidx, jok, jnames, jwritten, jfs, jouter, jtouched, jcur, jover>>
    /\ UNCHANGED <<viewVars, ckptVars, tlVars, bkVars>>
JoinRecvSpec == \E fr \in JoinFrames : JoinRecvSpecFrame(fr)

\* The check of 30676.  fopen on "." fails: it is a directory.
JoinAccepts(nm) ==
    LET cs == CStr(nm)
    IN /\ cs /= <<>>                                       \* *name
       /\ ~HasSlash(cs)                                    \* !last_slash(name)
       /\ cs /= <<DOT, DOT>>                               \* strcmp(name, "..")
       /\ cs /= <<DOT>>                                    \* fopen(".", "wb") fails
       /\ (~CountedCheck \/ Len(cs) = Len(nm))            \* repair only

\* 30672-30681: one turn of `while (ok && p < end)`.  writeOk is the result
\* of fwrite and fclose.  A record cut short reads its length and size from
\* beyond the buffer (jover): what the loop takes for a name is whatever the
\* heap holds there, so the model lets it be any name and goes on as for a
\* good record (a name fopen refuses ends the loading, as `name` empty does).
JoinWriteName(writeOk) ==
    /\ jpc = "loop"
    /\ jok
    /\ jidx <= Len(jframe)                                 \* p < end
    /\ LET e == jframe[jidx] IN
       \E nm \in (IF e.bad THEN Names ELSE {e.name}) :
         LET cs == CStr(nm)
             f == JoinAccepts(nm)
         IN /\ jidx' = jidx + 1
            /\ jok' = (f /\ writeOk)                       \* ok = f && fwrite == size && !fclose
            /\ IF f
               THEN /\ jfs' = jfs \cup {cs}                \* fopen(name, "wb") made the file
                    /\ jtouched' = jtouched \cup {cs}
                    /\ jnames' = jnames \o nm \o <<NUL>>      \* buf_add(&names, name, len + 1)
                    /\ jwritten' = Append(jwritten, nm)
               ELSE UNCHANGED <<jfs, jtouched, jnames, jwritten>>
            /\ jover' = (jover \/ e.bad)                   \* dist_get32 past the buffer
    /\ UNCHANGED <<jpc, jframe, jouter, jcur>>
    /\ UNCHANGED <<viewVars, ckptVars, tlVars, bkVars>>

\* 30688-30696 (command_options and the check) are the worker's own business
\* and write no file named by the coordinator; the loop ends the loading.
JoinLoadDone ==
    /\ jpc = "loop"
    /\ (~jok \/ jidx > Len(jframe))
    /\ jpc' = "clean"
    /\ UNCHANGED <<jframe, jidx, jok, jnames, jwritten, jfs, jouter, jtouched, jcur, jover>>
    /\ UNCHANGED <<viewVars, ckptVars, tlVars, bkVars>>

\* 30701: for (q = names.s; q < names.s + names.n; q += strlen(q) + 1) remove(q);
JoinCleanupRemove ==
    /\ jpc = "clean"
    /\ jcur <= Len(jnames)
    /\ LET seg == CStr(SubSeq(jnames, jcur, Len(jnames))) IN
       /\ jcur' = jcur + Len(seg) + 1
       /\ IF seg = <<>>
          THEN UNCHANGED <<jtouched, jfs, jouter>>        \* remove("") finds nothing
          ELSE /\ jtouched' = jtouched \cup {seg}
               /\ IF HasSlash(seg)
                  THEN /\ jouter' = jouter \ {seg}         \* a path: any file the user can remove
                       /\ UNCHANGED jfs
                  ELSE /\ jfs' = jfs \ {seg}
                       /\ UNCHANGED jouter
    /\ UNCHANGED <<jpc, jframe, jidx, jok, jnames, jwritten, jover>>
    /\ UNCHANGED <<viewVars, ckptVars, tlVars, bkVars>>

\* 30702: chdir("/"); rmdir(dir).
JoinCleanupDone ==
    /\ jpc = "clean"
    /\ jcur > Len(jnames)
    /\ jpc' = "done"
    /\ UNCHANGED <<jframe, jidx, jok, jnames, jwritten, jfs, jouter, jtouched, jcur, jover>>
    /\ UNCHANGED <<viewVars, ckptVars, tlVars, bkVars>>

JoinNext ==
    \/ JoinRecvSpec
    \/ JoinWriteName(TRUE)
    \/ JoinWriteName(FALSE)         \* fault: disk full, bounded by MC
    \/ JoinLoadDone
    \/ JoinCleanupRemove
    \/ JoinCleanupDone

JoinInit ==
    /\ jpc = IF "join" \in Components THEN "recv" ELSE "off"
    /\ jframe = <<>>
    /\ jidx = 1
    /\ jok = TRUE
    /\ jnames = <<>>
    /\ jwritten = <<>>
    /\ jfs = {}
    /\ jouter = Victims
    /\ jtouched = {}
    /\ jcur = 1
    /\ jover = FALSE

(***************************************************************************)
(* VIEW: ViewQuotient.tla holds the operators.  One instance (a graph, a   *)
(* VIEW, a negated property, the fairness, the representatives) is picked  *)
(* and the three verdicts computed.                                        *)
(***************************************************************************)
ViewPickInst(inst) ==
    /\ vph = "pick"
    /\ ValidRep(inst)
    /\ vinst' = inst
    /\ vph' = "picked"
    /\ UNCHANGED vres
    /\ UNCHANGED <<joinVars, ckptVars, tlVars, bkVars>>
ViewPick == \E inst \in Instances(NS, FormSel) : ViewPickInst(inst)

\* live_setup (39093) collects view_always; live_violated runs the product.
ViewDecide ==
    /\ vph = "picked"
    /\ vres' = [code |-> CodeViolation(vinst, vinst.phi, LassoMax),
                real |-> RealViolation(vinst, vinst.phi, LassoMax)]
    /\ vph' = "decided"
    /\ UNCHANGED vinst
    /\ UNCHANGED <<joinVars, ckptVars, tlVars, bkVars>>

ViewNext == ViewPick \/ ViewDecide

ViewInit ==
    /\ vph = IF "view" \in Components THEN "pick" ELSE "off"
    /\ vinst = "none"
    /\ vres = [code |-> FALSE, real |-> FALSE]

(***************************************************************************)
(* CKPT: the levels of a breadth-first search, their expansion in parts by *)
(* workers, the checkpoint file and its recovery.  The graph is abstract:  *)
(* every state of level k has NewPer[k] new successors and GenPer[k]       *)
(* successors; level 0 has Initials states.                                *)
(***************************************************************************)
RECURSIVE Size(_)
Size(k) == IF k = 0 THEN Initials ELSE Size(k - 1) * NewPer[k - 1]

RECURSIVE Start(_)
Start(k) == IF k = 0 THEN 0 ELSE Start(k - 1) + Size(k - 1)

LevelOf(i) == CHOOSE k \in 0..(NLevels - 1) : Start(k) <= i /\ i < Start(k) + Size(k)
NewOf(i) == NewPer[LevelOf(i)]
GenOf(i) == GenPer[LevelOf(i)]

RECURSIVE SumNew(_)
SumNew(S) == IF S = {} THEN 0 ELSE LET i == CHOOSE x \in S : TRUE IN NewOf(i) + SumNew(S \ {i})
RECURSIVE SumGen(_)
SumGen(S) == IF S = {} THEN 0 ELSE LET i == CHOOSE x \in S : TRUE IN GenOf(i) + SumGen(S \ {i})

TotalDistinct == Start(NLevels)
NstAt(e) == Initials + SumNew(0..(e - 1))
GenAt(e) == Initials + SumGen(0..(e - 1))
TotalGen == GenAt(TotalDistinct)

\* The sizes and counts of an expansion (manyan.c:29916-29931).
GrowthOne == [n |-> 1, d |-> 1]
GOf(gr) == IF gr.n > gr.d THEN gr ELSE GrowthOne        \* g = growth > 1 ? growth : 1

PartSize(gr, lo, hi, halved) ==
    LET g == GOf(gr)
        raw == IF MaxClaims * g.d < 4 * g.n * (hi - lo)         \* max_claims / (4 g) < hi - lo
               THEN (MaxClaims * g.d) \div (4 * g.n)
               ELSE hi - lo
        shifted == raw \div (2 ^ halved)                          \* part >>= halved
    IN IF shifted < 1 THEN 1 ELSE shifted

RECURSIVE GrowN(_, _, _)
GrowN(n, want, lim) == IF n < want /\ n < MaxClaims /\ n < 16 * lim THEN GrowN(2 * n, want, lim) ELSE n

TheClaims(gr, at, end, lo, hi) ==
    GrowN(N0, (4 * (end - at) * GOf(gr).n) \div GOf(gr).d, hi - lo)

SnapOf(c) == [nst |-> c.nst, exp |-> c.exp, gen |-> c.gen, gr |-> c.gr]

NoDisk == [none |-> TRUE]
Whole(f) == f.n = CpChunks /\ f.sums /\ ~f.bad

\* 31843-31846: top of `for (int lo = start; lo < nstates;)`.
CkBoundary ==
    /\ ckpc = "boundary"
    /\ IF ck.exp >= ck.nst
       THEN /\ ckpc' = "done"
            /\ UNCHANGED <<ck, pt>>
       ELSE
         LET k == LevelOf(ck.exp)
             hi == Start(k) + Size(k)
         IN /\ ck' = [ck EXCEPT !.gbefore = ck.gen, !.lo0 = ck.exp]   \* generated_before = generated (31845)
            /\ IF UseWorkers /\ NWorkers > 1 /\ hi - ck.exp >= ParallelMin
               THEN /\ ckpc' = "part_begin"                   \* expand_level (31848)
                    /\ pt' = [pt EXCEPT !.lo = ck.exp, !.hi = hi, !.at = ck.exp,
                                        !.halved = 0, !.gr = ck.gr]
               ELSE /\ ckpc' = "seq"                          \* the loop at 31849
                    /\ UNCHANGED pt
    /\ UNCHANGED <<cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31849-31853: expand_state(idx); every SeqPeriod states let_go and
\* checkpoint_due(idx + 1).
CkSeqExpand ==
    /\ ckpc = "seq"
    /\ LET i == ck.exp
           k == LevelOf(i)
           hi == Start(k) + Size(k)
       IN /\ i < hi
          /\ ck' = [ck EXCEPT !.nst = ck.nst + NewPer[k], !.gen = ck.gen + GenPer[k], !.exp = i + 1]
          /\ ckpc' = IF i % SeqPeriod = SeqPeriod - 1 THEN "seq_due"
                     ELSE IF i + 1 = hi THEN "level_end"
                     ELSE "seq"
    /\ UNCHANGED <<pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31850-31852: checkpoint_due(idx + 1): the timer is due, or it is not.
CkSeqDue ==
    /\ ckpc = "seq_due"
    /\ LET k == LevelOf(ck.exp - 1)
           resume == IF ck.exp = Start(k) + Size(k) THEN "level_end" ELSE "seq"
       IN \/ /\ ckpc' = resume
             /\ UNCHANGED cw
          \/ /\ ckpc' = "cp_open"
             /\ cw' = [snap |-> SnapOf(ck), resume |-> resume]
    /\ UNCHANGED <<ck, pt, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31857-31861: growth, lo = hi, let_go, checkpoint_due(lo).
CkLevelEnd ==
    /\ ckpc = "level_end"
    /\ LET k == LevelOf(ck.exp - 1)
           hi == Start(k) + Size(k)
           newck == [ck EXCEPT !.gr = [n |-> ck.gen - ck.gbefore, d |-> hi - ck.lo0]]
       IN /\ ck' = newck
          /\ \/ /\ ckpc' = "boundary"
                /\ UNCHANGED cw
             \/ /\ ckpc' = "cp_open"
                /\ cw' = [snap |-> SnapOf(newck), resume |-> "boundary"]
    /\ UNCHANGED <<pt, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

(* ---- expand_level (29916-29931) ---- *)
CkPartBegin ==
    /\ ckpc = "part_begin"
    /\ LET part == PartSize(pt.gr, pt.lo, pt.hi, pt.halved)
           end == IF pt.hi - pt.at > part THEN pt.at + part ELSE pt.hi
       IN pt' = [pt EXCEPT !.end = end,
                           !.n = TheClaims(pt.gr, pt.at, end, pt.lo, pt.hi),
                           !.claims = 0, !.starved = FALSE, !.before = ck.gen,
                           !.st = [i \in 0..(TotalDistinct - 1) |->
                                    IF i \in pt.at..(end - 1) THEN "todo" ELSE "none"]]
    /\ ckpc' = "part_work"
    /\ UNCHANGED <<ck, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* A worker takes a state of the part (any, in any order) and claims its
\* new successors in the table; what does not fit is given back.
CkWorkerExpand(i) ==
    /\ ckpc = "part_work"
    /\ pt.st[i] = "todo"
    /\ IF pt.claims + NewOf(i) <= pt.n
       THEN pt' = [pt EXCEPT !.claims = pt.claims + NewOf(i), !.st[i] = "claimed"]
       ELSE pt' = [pt EXCEPT !.starved = TRUE, !.st[i] = "given"]
    /\ UNCHANGED <<ckpc, ck, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* merge_level: the claimed states' successors enter the search.
CkPartMerge ==
    /\ ckpc = "part_work"
    /\ \A i \in 0..(TotalDistinct - 1) : pt.st[i] /= "todo"
    /\ LET cl == {i \in 0..(TotalDistinct - 1) : pt.st[i] = "claimed"}
       IN ck' = [ck EXCEPT !.nst = ck.nst + SumNew(cl), !.gen = ck.gen + SumGen(cl)]
    /\ ckpc' = "part_give"
    /\ UNCHANGED <<pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* The search expands a state a worker gave back, alone.
CkGivenExpand(i) ==
    /\ ckpc = "part_give"
    /\ pt.st[i] = "given"
    /\ ck' = [ck EXCEPT !.nst = ck.nst + NewOf(i), !.gen = ck.gen + GenOf(i)]
    /\ pt' = [pt EXCEPT !.st[i] = "claimed"]
    /\ UNCHANGED <<ckpc, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 29928-29931: halved, g, at = end.
CkPartEnd ==
    /\ ckpc = "part_give"
    /\ \A i \in 0..(TotalDistinct - 1) : pt.st[i] /= "given"
    /\ LET starved == pt.starved /\ PartSize(pt.gr, pt.lo, pt.hi, pt.halved) > Batch * NWorkers   \* 29928
           newg == [n |-> ck.gen - pt.before, d |-> pt.end - pt.at]
       IN /\ pt' = [pt EXCEPT !.halved = IF starved THEN pt.halved + 1 ELSE pt.halved,
                              !.gr = IF newg.n < newg.d THEN GrowthOne ELSE newg,
                              !.at = pt.end]
          /\ ck' = [ck EXCEPT !.exp = pt.end]
          /\ ckpc' = IF pt.end = pt.hi THEN "level_end_parts" ELSE "part_begin"
    /\ UNCHANGED <<cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* The search's growth after a level (31857), as the parts leave it.
CkLevelEndParts ==
    /\ ckpc = "level_end_parts"
    /\ ck' = [ck EXCEPT !.gr = [n |-> ck.gen - ck.gbefore, d |-> pt.hi - pt.lo]]
    /\ ckpc' = "level_end_ck"
    /\ UNCHANGED <<pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

CkLevelEndCheckpoint ==
    /\ ckpc = "level_end_ck"
    /\ \/ /\ ckpc' = "boundary"
          /\ UNCHANGED cw
       \/ /\ ckpc' = "cp_open"
          /\ cw' = [snap |-> SnapOf(ck), resume |-> "boundary"]
    /\ UNCHANGED <<ck, pt, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

(* ---- checkpoint_write (30961-31019) ---- *)
\* fopen(tmp, "wb"): the file is made or emptied.
CkCpOpen ==
    /\ ckpc = "cp_open"
    /\ dtmp' = [snap |-> cw.snap, n |-> 0, sums |-> FALSE, bad |-> FALSE]
    /\ ckpc' = "cp_body"
    /\ UNCHANGED <<ck, pt, cw, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* cp_fwrite of a part of the body (header, strings, states, store, ...).
CkCpWriteBody ==
    /\ ckpc = "cp_body"
    /\ dtmp.n < CpChunks
    /\ dtmp' = [dtmp EXCEPT !.n = dtmp.n + 1]
    /\ UNCHANGED <<ckpc, ck, pt, cw, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31014-31015: the sums, written last, by fwrite (not cp_fwrite).
CkCpWriteSums ==
    /\ ckpc = "cp_body"
    /\ dtmp.n = CpChunks
    /\ dtmp' = [dtmp EXCEPT !.sums = TRUE]
    /\ ckpc' = "cp_close"
    /\ UNCHANGED <<ck, pt, cw, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31016: fclose, or pclose, which waits for gzip.
CkCpClose ==
    /\ ckpc = "cp_close"
    /\ ckpc' = "cp_rename"
    /\ UNCHANGED <<ck, pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31021: rename(tmp, path); no fsync before it.
CkCpRename ==
    /\ ckpc = "cp_rename"
    /\ dfile' = dtmp
    /\ dtmp' = NoDisk
    /\ dfresh' = TRUE
    /\ ckpc' = cw.resume
    /\ UNCHANGED <<ck, pt, cw>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* Fault: a write fails (disk full, a gzip that stopped): "cannot write",
\* exit 255; the tmp file stays, the last checkpoint is kept (31021).
CkCpWriteFails ==
    /\ ckpc \in {"cp_body", "cp_close"}
    /\ ckpc' = "failed"
    /\ UNCHANGED <<ck, pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* Fault: kill -9, OOM kill, a power cut of the process, at any step.
CkCrash ==
    /\ ckpc \notin {"off", "done", "dead", "failed", "refused"}
    /\ ckpc' = "dead"
    /\ UNCHANGED <<ck, pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* Fault: the machine stops before the file system wrote the renamed file's
\* data back.  The name is durable, a part of the data is not.
CkPowerLossTo(nf) ==
    /\ dfile /= NoDisk /\ dfresh
    /\ nf \in {[dfile EXCEPT !.n = k, !.sums = FALSE] : k \in 0..(CpChunks - 1)}
              \cup {[dfile EXCEPT !.sums = FALSE], [dfile EXCEPT !.bad = TRUE]}
    /\ dfile' = nf
    /\ dfresh' = FALSE
    /\ UNCHANGED <<ckpc, ck, pt, cw, dtmp>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

CkPowerLoss ==
    /\ dfile /= NoDisk /\ dfresh
    /\ \E nf \in {[dfile EXCEPT !.n = k, !.sums = FALSE] : k \in 0..(CpChunks - 1)}
                \cup {[dfile EXCEPT !.sums = FALSE], [dfile EXCEPT !.bad = TRUE]} :
           CkPowerLossTo(nf)

\* The file system writes data back, some time after the rename.
CkWriteback ==
    /\ dfresh
    /\ dfresh' = FALSE
    /\ UNCHANGED <<ckpc, ck, pt, cw, dtmp, dfile>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

\* 31089-31195: -recover in a new process.  checkpoint_verify checks the
\* sums before anything is read (31066-31082); recover calls it at 31102.
CkRecover ==
    /\ ckpc \in {"dead", "failed"}
    /\ IF dfile /= NoDisk /\ Whole(dfile)
       THEN /\ ck' = [nst |-> dfile.snap.nst, exp |-> dfile.snap.exp, gen |-> dfile.snap.gen,
                      gr |-> dfile.snap.gr, gbefore |-> dfile.snap.gen, lo0 |-> dfile.snap.exp]
            /\ ckpc' = "boundary"
       ELSE /\ ckpc' = "refused"
            /\ UNCHANGED ck
    /\ UNCHANGED <<pt, cw, dtmp, dfile, dfresh>>
    /\ UNCHANGED <<joinVars, viewVars, tlVars, bkVars>>

CkptNext ==
    \/ CkBoundary
    \/ CkSeqExpand
    \/ CkSeqDue
    \/ CkLevelEnd
    \/ CkPartBegin
    \/ \E i \in 0..(TotalDistinct - 1) : CkWorkerExpand(i)
    \/ CkPartMerge
    \/ \E i \in 0..(TotalDistinct - 1) : CkGivenExpand(i)
    \/ CkPartEnd
    \/ CkLevelEndParts
    \/ CkLevelEndCheckpoint
    \/ CkCpOpen
    \/ CkCpWriteBody
    \/ CkCpWriteSums
    \/ CkCpClose
    \/ CkCpRename
    \/ CkCpWriteFails
    \/ CkCrash
    \/ CkPowerLoss
    \/ CkWriteback
    \/ CkRecover

CkptInit ==
    /\ ckpc = IF "ckpt" \in Components THEN "boundary" ELSE "off"
    /\ ck = [nst |-> Initials, exp |-> 0, gen |-> Initials, gr |-> GrowthOne,
             gbefore |-> Initials, lo0 |-> 0]
    /\ pt = [lo |-> 0, hi |-> 0, at |-> 0, end |-> 0, halved |-> 0, gr |-> GrowthOne,
             n |-> 0, claims |-> 0, starved |-> FALSE, before |-> 0,
             st |-> [i \in 0..(TotalDistinct - 1) |-> "none"]]
    /\ cw = [snap |-> [nst |-> 0, exp |-> 0, gen |-> 0, gr |-> GrowthOne], resume |-> "boundary"]
    /\ dtmp = NoDisk
    /\ dfile = NoDisk
    /\ dfresh = FALSE

(***************************************************************************)
(* TLASM: `manyan -sync` of two processes in one project directory         *)
(* (tl_sync, tl_install, tl_stage, tl_save: manyan.c:50972-50983,          *)
(* 51331-51436).  One module file M that the new lock changes, one file    *)
(* Old that it drops, the lock L and the manifest J.  Paths are names,     *)
(* files are inodes: a rename moves the inode a process may still write.   *)
(***************************************************************************)
TNames == {"M", "Old", "L", "J"}
FinalPath(n) == <<n, "final", "">>
\* tl_stage writes `path.tmp`: one name for every process (50972).
TmpPath(n, p) == IF UniqueTmp THEN <<n, "tmp", p>> ELSE <<n, "tmp", "shared">>
TPaths == {FinalPath(n) : n \in TNames} \cup {TmpPath(n, p) : n \in {"M", "L", "J"}, p \in Procs}
TContents == {"none", "empty", "old", "g1", "g2"}
InoOf(n) == CASE n = "M" -> 1 [] n = "Old" -> 2 [] n = "L" -> 3 [] n = "J" -> 4

Prog == <<[op |-> "read",   f |-> "M"],
          [op |-> "open",   f |-> "M"], [op |-> "write", f |-> "M"], [op |-> "rename", f |-> "M"],
          [op |-> "remove", f |-> "Old"],
          [op |-> "open",   f |-> "L"], [op |-> "write", f |-> "L"], [op |-> "rename", f |-> "L"],
          [op |-> "open",   f |-> "J"], [op |-> "write", f |-> "J"], [op |-> "rename", f |-> "J"]>>
RemoveAt == 5

Cur(p) == Prog[tip[p]]
TRun(p) == tst[p] = "run" /\ tip[p] <= Len(Prog)

TlExit(p, how, why) ==
    /\ tst' = [tst EXCEPT ![p] = how]
    /\ tdied' = [tdied EXCEPT ![p] = why]

\* 51339-51340: had = read_file(path); the same contents are not staged again.
TlRead(p) ==
    /\ TRun(p) /\ Cur(p).op = "read"
    /\ tip' = [tip EXCEPT ![p] = IF tino[tfs[FinalPath("M")]] = TlWant[p] THEN RemoveAt ELSE tip[p] + 1]
    /\ UNCHANGED <<tfs, tino, tnext, tfd, tst, tdied>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* 50973-50974: fopen(path.tmp, "wb") makes the file, or truncates it.
TlOpen(p) ==
    /\ TRun(p) /\ Cur(p).op = "open"
    /\ LET t == TmpPath(Cur(p).f, p) IN
       IF tfs[t] /= 0
       THEN /\ tino' = [tino EXCEPT ![tfs[t]] = "empty"]
            /\ tfd' = [tfd EXCEPT ![p] = tfs[t]]
            /\ UNCHANGED <<tfs, tnext>>
       ELSE /\ tnext < MaxInodes
            /\ tfs' = [tfs EXCEPT ![t] = tnext + 1]
            /\ tino' = [tino EXCEPT ![tnext + 1] = "empty"]
            /\ tfd' = [tfd EXCEPT ![p] = tnext + 1]
            /\ tnext' = tnext + 1
    /\ tip' = [tip EXCEPT ![p] = tip[p] + 1]
    /\ UNCHANGED <<tst, tdied>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* 50975-50976: fwrite and fclose, into the inode the process opened.
TlWrite(p) ==
    /\ TRun(p) /\ Cur(p).op = "write"
    /\ tino' = [tino EXCEPT ![tfd[p]] = TlWant[p]]
    /\ tip' = [tip EXCEPT ![p] = tip[p] + 1]
    /\ UNCHANGED <<tfs, tnext, tfd, tst, tdied>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* Fault: fopen or fwrite fails (50977: remove(tmp), by name; tl_die).
TlStageFails(p) ==
    /\ TRun(p) /\ Cur(p).op \in {"open", "write"}
    /\ tfs' = [tfs EXCEPT ![TmpPath(Cur(p).f, p)] = 0]
    /\ TlExit(p, "died", "write")
    /\ UNCHANGED <<tino, tnext, tfd, tip>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* 51350 (tl_install), 50981-50983 (tl_save): rename(path.tmp, path); a
\* failure is tl_die.
TlRename(p) ==
    /\ TRun(p) /\ Cur(p).op = "rename"
    /\ LET t == TmpPath(Cur(p).f, p)
           fin == FinalPath(Cur(p).f)
       IN IF tfs[t] = 0
          THEN /\ TlExit(p, "died", "write")                 \* ENOENT: "cannot write"
               /\ UNCHANGED <<tfs, tip>>
          ELSE /\ tfs' = [tfs EXCEPT ![fin] = tfs[t], ![t] = 0]
               /\ tip' = [tip EXCEPT ![p] = tip[p] + 1]
               /\ tst' = [tst EXCEPT ![p] = IF tip[p] = Len(Prog) THEN "done" ELSE "run"]
               /\ UNCHANGED tdied
    /\ UNCHANGED <<tino, tnext, tfd>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* 51353-51356: a file the lock does not list is removed, after the rename;
\* a failure is tl_die.
TlRemove(p) ==
    /\ TRun(p) /\ Cur(p).op = "remove"
    /\ IF tfs[FinalPath("Old")] = 0
       THEN /\ tip' = [tip EXCEPT ![p] = tip[p] + 1]
            /\ UNCHANGED <<tfs, tst, tdied>>
       ELSE IF Undeletable
            THEN /\ TlExit(p, "died", "remove")
                 /\ UNCHANGED <<tfs, tip>>
            ELSE /\ tfs' = [tfs EXCEPT ![FinalPath("Old")] = 0]
                 /\ tip' = [tip EXCEPT ![p] = tip[p] + 1]
                 /\ UNCHANGED <<tst, tdied>>
    /\ UNCHANGED <<tino, tnext, tfd>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

\* Fault: SIGKILL, SIGINT, a power cut of the process.
TlCrash(p) ==
    /\ TRun(p)
    /\ TlExit(p, "killed", "none")
    /\ UNCHANGED <<tfs, tino, tnext, tfd, tip>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, bkVars>>

TlNext ==
    \E p \in Procs :
        \/ TlRead(p) \/ TlOpen(p) \/ TlWrite(p) \/ TlStageFails(p)
        \/ TlRename(p) \/ TlRemove(p) \/ TlCrash(p)

TlInit ==
    /\ tfs = [x \in TPaths |-> IF x[2] = "final" THEN InoOf(x[1]) ELSE 0]
    /\ tino = [i \in 1..MaxInodes |-> IF i <= 4 THEN "old" ELSE "none"]
    /\ tnext = 4
    /\ tfd = [p \in Procs |-> 0]
    /\ tst = [p \in Procs |-> IF "tlasm" \in Components THEN "run" ELSE "off"]
    /\ tip = [p \in Procs |-> 1]
    /\ tdied = [p \in Procs |-> "none"]

(***************************************************************************)
(* BK: `-backend` installs of one checker version, two processes           *)
(* (bk_install, bk_have, bk_rm: manyan.c:51604-51610, 51701-51772).        *)
(* The install directory is NONE or [gen, ents]; the install is whole when *)
(* ents = AllEntries.  bk_have reads installed.json: the "marker" entry.   *)
(***************************************************************************)
AllEntries == {"marker", "bin"}
NoInstall == [none |-> TRUE]
BkHave(g) == bkd /= NoInstall /\ "marker" \in bkd.ents /\ bkd.gen = g
BkRun(p) == bkst[p] \in {"start", "prepare", "rename", "have", "ret", "rm"}

\* 51746 and 51764: `if (bk_have(c)) return *bk_have(c);`  The test.
BkTest(p) ==
    /\ bkst[p] \in {"start", "have"}
    /\ IF BkHave(BkWant[p])
       THEN bkst' = [bkst EXCEPT ![p] = "ret"]
       ELSE IF bkst[p] = "start"
            THEN bkst' = [bkst EXCEPT ![p] = "prepare"]
            ELSE IF bktries[p] = 1                           \* 51765: if (tries || ...) bk_die
                 THEN bkst' = [bkst EXCEPT ![p] = "died"]
                 ELSE bkst' = [bkst EXCEPT ![p] = "rm"]
    /\ UNCHANGED <<bkd, bktries, bkseen>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

\* The second bk_have call, dereferenced: NULL if the install is gone since.
BkReturn(p) ==
    /\ bkst[p] = "ret"
    /\ IF BkHave(BkWant[p])
       THEN /\ bkst' = [bkst EXCEPT ![p] = "done"]
            /\ bkseen' = [bkseen EXCEPT ![p] = bkd]
       ELSE /\ bkst' = [bkst EXCEPT ![p] = "segv"]
            /\ UNCHANGED bkseen
    /\ UNCHANGED <<bkd, bktries>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

\* 51747-51761: scratch directory, fetch, sha, unpack, the marker, mkdirs.
BkPrepare(p) ==
    /\ bkst[p] = "prepare"
    /\ bkst' = [bkst EXCEPT ![p] = "rename"]
    /\ UNCHANGED <<bkd, bktries, bkseen>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

\* 51762: rename(x, where): atomic; it fails if where is a directory with
\* entries (ENOTEMPTY).
BkRename(p) ==
    /\ bkst[p] = "rename"
    /\ IF bkd = NoInstall \/ bkd.ents = {}
       THEN /\ bkd' = [gen |-> BkWant[p], ents |-> AllEntries]
            /\ bkst' = [bkst EXCEPT ![p] = "done"]
            /\ bkseen' = [bkseen EXCEPT ![p] = [gen |-> BkWant[p], ents |-> AllEntries]]
       ELSE /\ bkst' = [bkst EXCEPT ![p] = "have"]
            /\ UNCHANGED <<bkd, bkseen>>
    /\ UNCHANGED bktries
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

\* 51605-51608, 51766: bk_rm: chmod, then rm -rf, which deletes entry by entry, in
\* an order the model leaves open.
BkRmEntry(p) ==
    /\ bkst[p] = "rm"
    /\ bkd /= NoInstall
    /\ \E e \in bkd.ents : bkd' = [bkd EXCEPT !.ents = bkd.ents \ {e}]
    /\ UNCHANGED <<bkst, bktries, bkseen>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

BkRmDir(p) ==
    /\ bkst[p] = "rm"
    /\ (bkd = NoInstall \/ bkd.ents = {})
    /\ bkd' = NoInstall
    /\ bkst' = [bkst EXCEPT ![p] = "rename"]
    /\ bktries' = [bktries EXCEPT ![p] = 1]
    /\ UNCHANGED bkseen
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

\* Fault: SIGINT / SIGTERM at any step (#343).
BkSignal(p) ==
    /\ BkRun(p)
    /\ bkst' = [bkst EXCEPT ![p] = "killed"]
    /\ UNCHANGED <<bkd, bktries, bkseen>>
    /\ UNCHANGED <<joinVars, viewVars, ckptVars, tlVars>>

BkNext ==
    \E p \in Procs :
        \/ BkTest(p) \/ BkReturn(p) \/ BkPrepare(p) \/ BkRename(p)
        \/ BkRmEntry(p) \/ BkRmDir(p) \/ BkSignal(p)

BkInitState ==
    /\ bkd = IF BkInit = "none" THEN NoInstall ELSE [gen |-> BkInit, ents |-> AllEntries]
    /\ bkst = [p \in Procs |-> IF "bk" \in Components THEN "start" ELSE "off"]
    /\ bktries = [p \in Procs |-> 0]
    /\ bkseen = [p \in Procs |-> NoInstall]

(***************************************************************************)
(*                           INIT AND NEXT                                 *)
(***************************************************************************)
Init ==
    /\ JoinInit
    /\ ViewInit
    /\ CkptInit
    /\ TlInit
    /\ BkInitState

Next ==
    \/ JoinNext
    \/ ViewNext
    \/ CkptNext
    \/ TlNext
    \/ BkNext

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(*                              INVARIANTS                                 *)
(***************************************************************************)
TypeOK ==
    /\ jpc \in {"off", "recv", "loop", "clean", "done"}
    /\ jfs \subseteq {CStr(n) : n \in Names}
    /\ jidx \in Nat /\ jcur \in Nat
    /\ vph \in {"off", "pick", "picked", "decided"}
    /\ ckpc \in {"off", "boundary", "seq", "seq_due", "level_end", "part_begin", "part_work",
                 "part_give", "level_end_parts", "level_end_ck", "cp_open", "cp_body",
                 "cp_close", "cp_rename", "failed", "dead", "refused", "done"}
    /\ ck.nst \in Nat /\ ck.exp \in Nat /\ ck.gen \in Nat
    /\ tst \in [Procs -> {"off", "run", "done", "died", "killed"}]
    /\ tdied \in [Procs -> {"none", "write", "remove"}]
    /\ bkst \in [Procs -> {"off", "start", "prepare", "rename", "have", "ret", "rm",
                           "done", "died", "killed", "segv"}]

\* ---- Scenario 1 (brief section 5) ----
\* Every path a -join worker opens or removes is a plain name in its directory.
OnlyOwnDir ==
    \A x \in jtouched : x /= <<>> /\ ~HasSlash(x)
\* The kept bytes read back as the names that were written.
NamesRoundTrip ==
    jpc \in {"clean", "done"} => ParseNames(jnames) = jwritten
\* A file outside the worker's directory is still there.
VictimsIntact == jouter = Victims
\* No record is read past the end of the frame.
NoOverread == ~jover
\* The directory is empty when the worker removes it.
DirRemoved == jpc = "done" => jfs = {}

\* ---- Scenario 2 ----
\* A violation the code reports is a violation of a real behaviour.
ViewVerdictSound == vph = "decided" => (vres.code => vres.real)
\* A VIEW that merges no two states changes nothing: the code finds every
\* real violation.  (A VIEW that merges states may hide one, by contract.)
ViewVerdictComplete ==
    vph = "decided" =>
        ((\A s, t \in vinst.S : vinst.V[s] = vinst.V[t] => s = t) => (vres.real => vres.code))

\* ---- Scenario 3 ----
SnapConsistent(s) ==
    /\ s.nst = NstAt(s.exp)
    /\ s.gen = GenAt(s.exp)
    /\ s.exp <= s.nst
\* A checkpoint on disk is a prefix of the search.
CheckpointPrefix ==
    /\ dtmp = NoDisk \/ (dtmp.n >= 0 /\ SnapConsistent(dtmp.snap))
    /\ dfile = NoDisk \/ SnapConsistent(dfile.snap)
\* After a crash, `checkpoint` is the last one or a whole new one.
CheckpointAtomic == dfile = NoDisk \/ Whole(dfile)
\* A recover ends with the counts of a run nobody interrupted, or is refused.
RecoverIsPrefix ==
    ckpc = "done" => (ck.nst = TotalDistinct /\ ck.gen = TotalGen /\ ck.exp = TotalDistinct)
\* The part is sized by the table: 4 claims a state, 4 * states fits an int,
\* the table is not larger than its limit, a shift is within an int.
PartsSized ==
    ckpc \in {"part_work", "part_give"} =>
        /\ pt.end > pt.at
        /\ pt.end <= pt.hi
        /\ 4 * (pt.end - pt.at) <= IntMax
        /\ pt.n <= MaxClaims
        /\ (pt.end - pt.at = 1 \/ 4 * (pt.end - pt.at) * GOf(pt.gr).n <= MaxClaims * GOf(pt.gr).d)
        /\ pt.halved < ShiftBits
\* Each state of a part is expanded once, by a worker or by the search.
PartsCover ==
    ckpc = "part_give" => \A i \in pt.at..(pt.end - 1) : pt.st[i] \in {"claimed", "given"}
\* After a part the counts are those of the expansion of its states: the
\* same for any number of workers.
WorkersAgree ==
    ckpc = "part_begin" => (ck.gen = GenAt(ck.exp) /\ ck.nst = NstAt(ck.exp))

\* ---- Scenario 4: tlasm ----
TlTmps == {TmpPath(n, p) : n \in {"M", "L", "J"}, p \in Procs}
Quiescent == \A p \in Procs : tst[p] /= "run"
LockGen == tino[tfs[FinalPath("L")]]
Ok(n, c) == tfs[FinalPath(n)] /= 0 /\ tino[tfs[FinalPath(n)]] = c
\* After runs that all ended on their own, done or failed with tl_die, the
\* modules are the old lock's or the new lock's, and lock and manifest agree
\* (a process killed mid-way leaves what it did; a later run repairs it).
\* Processes that want different locks race file by file with no lock between
\* them (tl_install, manyan.c:51331-51363; docs/tlasm.md promises nothing for
\* them), so the promise is for processes that want the same content.
AllOrNothing ==
    (Quiescent /\ "tlasm" \in Components /\ (\A p \in Procs : tst[p] /= "killed")
     /\ (\A p, q \in Procs : TlWant[p] = TlWant[q])) =>
        \/ (LockGen = "old" /\ Ok("M", "old") /\ Ok("Old", "old") /\ Ok("J", "old"))
        \/ (LockGen \in {"g1", "g2"} /\ Ok("M", LockGen) /\ tfs[FinalPath("Old")] = 0 /\ Ok("J", LockGen))
\* The file whose temp file a process has open (after fopen, before the rename).
HeldFile(p) ==
    IF tst[p] /= "run" THEN "-"
    ELSE IF tip[p] \in {3, 4} THEN "M"
    ELSE IF tip[p] \in {7, 8} THEN "L"
    ELSE IF tip[p] \in {10, 11} THEN "J"
    ELSE "-"
\* Two processes never hold the same temp file.
NoLostTemp ==
    \A p, q \in Procs :
        (p /= q /\ HeldFile(p) /= "-" /\ HeldFile(p) = HeldFile(q))
            => TmpPath(HeldFile(p), p) /= TmpPath(HeldFile(q), q)
\* No temp file stays after processes that all ended on their own.
NoTempLeft ==
    (Quiescent /\ \A p \in Procs : tst[p] /= "killed") => \A x \in TlTmps : tfs[x] = 0

\* ---- Scenario 4: backend ----
\* A directory whose installed.json is there is a whole install.
\* While a process removes the install it replaces, rm -rf passes through
\* half installs (BkRmEntry); once no process removes, a marker means a whole install.
InstalledIsWhole ==
    (\A p \in Procs : bkst[p] /= "rm") =>
        (bkd /= NoInstall /\ "marker" \in bkd.ents => bkd.ents = AllEntries)
\* What bk_install returned was whole when it did.
ReturnedIsWhole == \A p \in Procs : bkst[p] = "done" => bkseen[p].ents = AllEntries
\* No process dereferences the NULL of a bk_have that lost the install.
NoNullDeref == \A p \in Procs : bkst[p] /= "segv"

=============================================================================
