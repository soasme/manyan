------------------------------ MODULE DistMachine ------------------------------
(***************************************************************************)
(* Manyan 0.37.0: the coordinator (-coordinator) and the workers that      *)
(* -join it, over TCP. Brief Scenario 3; Priority Question 2; MC-5, MC-6,  *)
(* MC-15 (reports as one level's merge, not the printing of -continue).   *)
(* Category A. One level of DB batches; the coordinator hands a batch to a *)
(* ready peer (at most DHeld each), merges the batches strictly in order   *)
(* (dist_level C:32414-32457), expands a batch itself when no peer is      *)
(* ready, drops a peer that holds batches and is silent (C:32323), takes   *)
(* a checkpoint after each merged batch while later ones are in flight     *)
(* (C:32451) and ends by END + close (dist_stop C:32223-32234) or without  *)
(* END (stop() C:205-208, D-11).                                           *)
(* A TCP stream is modelled as a FIFO of whole frames: dist_recv/dist_poll *)
(* parse a frame only once all its bytes arrived (C:32312-32317), so a     *)
(* prefix of a frame is never acted on; a reset (unread data at close)     *)
(* discards what the peer had not read. Not modelled: the HELLO/SPEC/READY *)
(* bytes (one Handshake action), the per-level serial (one level), strings *)
(* and fingerprints catch-up, byte order (S1-D-18), NUL in file names      *)
(* (#621), short records (#666): fixed, with tests.                        *)
(* "C:n" is manyan.c line n at 7f5bcfa80.                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    NJ,         \* workers that may join, 1..NJ
    DB,         \* batches of the level (C:32415 nb)
    DHeld       \* DIST_HELD, batches held per peer

Peers == 1..NJ
Batches == 1..DB
Unsent == -1    \* dist_batches[b].peer == -1 (C:32253)
DoneB == -2     \* -2: its result is in, or the batch is not in this level
LvlCounts == 100   \* the counters at the level's start: what a worker reads (C:32424-32427)

VARIABLES
    dsp,        \* the coordinator: "level", "ended", "killed"
    endKind,    \* how it ended: "none", "normal" (dist_stop sent END), "stop" (no END)
    db,         \* each batch: Unsent, DoneB, or the peer that holds it
    held,       \* peers[i].held
    ps,         \* peers[i] as the coordinator has it: "none", "ready"
    c2w, w2c,   \* the stream each way: a sequence of frames
    conn,       \* "off", "up", "coordClosed" (orderly close), "rst", "down"
    wst,        \* the joined worker's process: "off", "up", "exit0", "exit255"
    wq,         \* the batches a joined worker holds (received, not answered)
    stalled,    \* a state that takes > 60 s, or a machine that went silent
    mergeNext,  \* the batch the coordinator merges next
    mc,         \* how many times each batch has been merged in this run of the search
    ck,         \* the last checkpoint: [next, mc, counts]
    needCk,     \* checkpoint_due is called after the batch just merged
    dcounts,    \* dist_counts, which BATCH frames carry (C:32424-32427, 33027)
    atEnd       \* the peers that were connected when the check ended

distVars == <<dsp, endKind, db, held, ps, c2w, w2c, conn, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

DistInit ==
    /\ dsp = "level" /\ endKind = "none"
    /\ db = [b \in Batches |-> Unsent]
    /\ held = [i \in Peers |-> 0]
    /\ ps = [i \in Peers |-> "none"]
    /\ c2w = [i \in Peers |-> <<>>] /\ w2c = [i \in Peers |-> <<>>]
    /\ conn = [i \in Peers |-> "off"]
    /\ wst = [i \in Peers |-> "off"]
    /\ wq = [i \in Peers |-> {}]
    /\ stalled = [i \in Peers |-> FALSE]
    /\ mergeNext = 1
    /\ mc = [b \in Batches |-> 0]
    /\ ck = [next |-> 1, mc |-> [b \in Batches |-> 0], counts |-> LvlCounts]
    /\ needCk = FALSE
    /\ dcounts = LvlCounts
    /\ atEnd = {}

MinUnsent == LET S == {b \in Batches : b >= mergeNext /\ db[b] = Unsent} IN
             IF S = {} THEN 0 ELSE CHOOSE b \in S : \A d \in S : b <= d
AnyReady == \E i \in Peers : ps[i] = "ready"

-----------------------------------------------------------------------------
(* ---- a worker joins (dist_join C:32662-32790) and the handshake (dist_handle C:32237-32250) ---- *)

\* Any time, also mid-level: a late join is served (S1-D-11), catching up from zero.
Join(i) ==
    /\ dsp = "level" /\ wst[i] = "off" /\ conn[i] = "off"
    /\ wst' = [wst EXCEPT ![i] = "up"] /\ conn' = [conn EXCEPT ![i] = "up"]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* HELLO, SPEC, the worker's load of the model, READY with its string count and hash
Handshake(i) ==
    /\ dsp = "level" /\ conn[i] = "up" /\ wst[i] = "up" /\ ps[i] = "none"
    /\ ps' = [ps EXCEPT ![i] = "ready"]
    /\ UNCHANGED <<dsp, endKind, db, held, c2w, w2c, conn, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

-----------------------------------------------------------------------------
(* ---- dist_level (C:32414-32457) ---- *)

\* dist_send of the first unsent batch from the one being merged, to a ready peer holding fewer than DIST_HELD (C:32432-32439)
DistSend(i) ==
    /\ dsp = "level" /\ mergeNext <= DB /\ ps[i] = "ready" /\ held[i] < DHeld /\ MinUnsent # 0
    /\ LET b == MinUnsent IN
       /\ db' = [db EXCEPT ![b] = i]
       /\ c2w' = [c2w EXCEPT ![i] = Append(@, [t |-> "BATCH", b |-> b, cnt |-> dcounts])]
    /\ held' = [held EXCEPT ![i] = @ + 1]
    /\ UNCHANGED <<dsp, endKind, ps, w2c, conn, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* dist_handle DONE (C:32253-32263): held-- always; the result is taken only from the peer that holds the batch
HandleDone(i) ==
    /\ dsp = "level" /\ ps[i] = "ready" /\ w2c[i] # <<>> /\ Head(w2c[i]).t = "DONE"
    /\ LET b == Head(w2c[i]).b IN
       db' = IF b \in Batches /\ db[b] = i THEN [db EXCEPT ![b] = DoneB] ELSE db
    /\ held' = [held EXCEPT ![i] = @ - 1]
    /\ w2c' = [w2c EXCEPT ![i] = Tail(@)]
    /\ UNCHANGED <<dsp, endKind, ps, c2w, conn, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* dist_merge of batch b: its states are added once, in order (C:32373-32448); then checkpoint_due may run (C:32451)
DistMerge ==
    /\ dsp = "level" /\ mergeNext <= DB /\ db[mergeNext] = DoneB
    /\ mc' = [mc EXCEPT ![mergeNext] = @ + 1]
    /\ mergeNext' = mergeNext + 1
    /\ needCk' = TRUE
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, conn, wst, wq, stalled, ck, dcounts, atEnd>>

\* with no ready peer the search expands the batch itself (C:32441-32444)
SelfExpand ==
    /\ dsp = "level" /\ mergeNext <= DB /\ db[mergeNext] = Unsent /\ ~AnyReady
    /\ mc' = [mc EXCEPT ![mergeNext] = @ + 1]
    /\ db' = [db EXCEPT ![mergeNext] = DoneB]
    /\ mergeNext' = mergeNext + 1
    /\ needCk' = TRUE
    /\ UNCHANGED <<dsp, endKind, held, ps, c2w, w2c, conn, wst, wq, stalled, ck, dcounts, atEnd>>

\* checkpoint_due -> checkpoint_write: tmp, then rename: the file is whole or not there (C:33066-33120)
DistCheckpoint ==
    /\ dsp = "level" /\ needCk
    /\ ck' = [next |-> mergeNext, mc |-> mc, counts |-> dcounts]
    /\ needCk' = FALSE
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, conn, wst, wq, stalled, mergeNext, mc, dcounts, atEnd>>

\* dist_drop (C:32212-32220): the socket is closed, buffered frames are lost, its batches go to be sent again
DropPeer(i) ==
    /\ ps' = [ps EXCEPT ![i] = "none"]
    /\ held' = [held EXCEPT ![i] = 0]
    /\ db' = [b \in Batches |-> IF db[b] = i THEN Unsent ELSE db[b]]
    /\ c2w' = [c2w EXCEPT ![i] = <<>>] /\ w2c' = [w2c EXCEPT ![i] = <<>>]
    /\ conn' = [conn EXCEPT ![i] = "down"]

\* a peer that holds batches and has been silent for DIST_SILENCE (C:32323)
DropSilent(i) ==
    /\ dsp = "level" /\ ps[i] = "ready" /\ held[i] > 0 /\ stalled[i]
    /\ DropPeer(i)
    /\ UNCHANGED <<dsp, endKind, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* read() returns 0 or an error (C:32299-32302)
DropOnEof(i) ==
    /\ dsp = "level" /\ ps[i] # "none" /\ conn[i] = "down"
    /\ DropPeer(i)
    /\ UNCHANGED <<dsp, endKind, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

-----------------------------------------------------------------------------
(* ---- the joined worker (dist_serve C:32600-32660) ---- *)

\* a BATCH is read, or END; a closed connection with nothing left to read is "the coordinator is gone" (C:32648)
WorkerRecv(i) ==
    /\ wst[i] = "up" /\ ~stalled[i]
    /\ \/ /\ c2w[i] # <<>>
          /\ LET f == Head(c2w[i]) IN
             IF f.t = "BATCH"
             THEN /\ wq' = [wq EXCEPT ![i] = @ \cup {f.b}]
                  /\ wst' = wst
             ELSE /\ wst' = [wst EXCEPT ![i] = "exit0"]   \* END: exits 0 as the check ends (docs/manual.md:725)
                  /\ wq' = wq
          /\ c2w' = [c2w EXCEPT ![i] = Tail(@)]
          /\ UNCHANGED conn
       \/ /\ c2w[i] = <<>> /\ conn[i] \in {"coordClosed", "rst", "down"}
          /\ wst' = [wst EXCEPT ![i] = "exit255"]
          /\ UNCHANGED <<wq, c2w, conn>>
    /\ UNCHANGED <<dsp, endKind, db, held, ps, w2c, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* the answer of a batch it holds (dist_serve DONE)
WorkerDone(i) ==
    /\ wst[i] = "up" /\ ~stalled[i] /\ conn[i] = "up" /\ wq[i] # {}
    /\ \E b \in wq[i] :
         /\ w2c' = [w2c EXCEPT ![i] = Append(@, [t |-> "DONE", b |-> b])]
         /\ wq' = [wq EXCEPT ![i] = @ \ {b}]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, conn, wst, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

-----------------------------------------------------------------------------
(* ---- how a check ends: dist_stop (C:32223-32234) or stop() without it (C:205-208, C:54288-54292) ---- *)

EndCheck(kind) ==
    /\ dsp = "level"
    /\ dsp' = "ended" /\ endKind' = kind
    /\ atEnd' = {i \in Peers : ps[i] # "none"}
    /\ c2w' = [i \in Peers |-> IF ps[i] = "none" THEN c2w[i]
                               ELSE IF kind = "normal" /\ w2c[i] = <<>> THEN Append(c2w[i], [t |-> "END"])
                               ELSE IF kind = "normal" THEN <<>>     \* END written, then the close is a reset (D-11)
                               ELSE c2w[i]]
    /\ conn' = [i \in Peers |-> IF ps[i] = "none" THEN conn[i]
                                ELSE IF w2c[i] # <<>> THEN "rst" ELSE "coordClosed"]
    /\ ps' = [i \in Peers |-> "none"]
    /\ UNCHANGED <<db, held, w2c, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts>>

-----------------------------------------------------------------------------
(* ---- faults ---- *)

Stall(i) ==
    /\ wst[i] = "up" /\ ~stalled[i]
    /\ stalled' = [stalled EXCEPT ![i] = TRUE]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, conn, wst, wq, mergeNext, mc, ck, needCk, dcounts, atEnd>>

Unstall(i) ==
    /\ stalled[i]
    /\ stalled' = [stalled EXCEPT ![i] = FALSE]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, conn, wst, wq, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* the worker process dies, or the connection is reset by the network
PeerLeaves(i) ==
    /\ wst[i] = "up" /\ conn[i] = "up"
    /\ wst' = [wst EXCEPT ![i] = "exit255"] /\ conn' = [conn EXCEPT ![i] = "down"]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, w2c, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* a DONE for a batch the peer does not hold, or twice (D-14); the frame is well formed
SpuriousDone(i) ==
    /\ wst[i] = "up" /\ conn[i] = "up"
    /\ \E b \in Batches : w2c' = [w2c EXCEPT ![i] = Append(@, [t |-> "DONE", b |-> b])]
    /\ UNCHANGED <<dsp, endKind, db, held, ps, c2w, conn, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* the coordinator process dies at any point: everything it held is lost, its connections close
CoordKill ==
    /\ dsp = "level"
    /\ dsp' = "killed"
    /\ ps' = [i \in Peers |-> "none"]
    /\ conn' = [i \in Peers |-> IF conn[i] = "off" THEN "off" ELSE "down"]
    /\ c2w' = [i \in Peers |-> <<>>] /\ w2c' = [i \in Peers |-> <<>>]
    /\ UNCHANGED <<endKind, db, held, wst, wq, stalled, mergeNext, mc, ck, needCk, dcounts, atEnd>>

\* -recover (C:33194+ and C:32421-32427): the level goes on from the checkpoint's batch with its counts;
\* the joined workers of the dead run have exited and must join again.
CoordRecover ==
    /\ dsp = "killed"
    /\ dsp' = "level"
    /\ mergeNext' = ck.next
    /\ mc' = ck.mc
    /\ dcounts' = ck.counts
    /\ db' = [b \in Batches |-> IF b < ck.next THEN DoneB ELSE Unsent]
    /\ held' = [i \in Peers |-> 0]
    /\ conn' = [i \in Peers |-> "off"]
    /\ wst' = [i \in Peers |-> "off"]
    /\ wq' = [i \in Peers |-> {}]
    /\ stalled' = [i \in Peers |-> FALSE]
    /\ needCk' = FALSE
    /\ UNCHANGED <<endKind, ps, c2w, w2c, ck, atEnd>>

LevelEnd == mergeNext > DB /\ EndCheck("normal")

DistExited == dsp = "ended" /\ UNCHANGED distVars

DistReact ==
    \/ \E i \in Peers : Join(i) \/ Handshake(i) \/ DistSend(i) \/ HandleDone(i) \/ DropSilent(i) \/ DropOnEof(i)
                        \/ WorkerRecv(i) \/ WorkerDone(i) \/ Unstall(i)
    \/ DistMerge \/ SelfExpand \/ DistCheckpoint \/ CoordRecover
    \/ EndCheck("normal") \/ EndCheck("stop")
    \/ DistExited
DistFaults == \E i \in Peers : Stall(i) \/ PeerLeaves(i) \/ SpuriousDone(i)

-----------------------------------------------------------------------------
(* ---- invariants (brief section 5) ---- *)

\* a batch is merged once (S1: dist_merge guards); a killed run's merges are lost with it
MergedOnce == \A b \in Batches : mc[b] <= 1
\* the level's merges are in order and complete
InOrder == \A b \in Batches : mc[b] = 1 => b < mergeNext
\* no batch is left with a peer the coordinator no longer has
NoOrphanBatch == dsp = "level" => \A b \in Batches : db[b] \in Peers => ps[db[b]] # "none"
\* the peer holds at most DIST_HELD (D-14: a DONE for a batch not held takes held below zero)
HeldBound == \A i \in Peers : held[i] >= 0 /\ held[i] <= DHeld
\* the workers read the counters of the level's start in every frame, also after -recover mid-level
CountsSame == \A i \in Peers : \A j \in DOMAIN c2w[i] : c2w[i][j].t = "BATCH" => c2w[i][j].cnt = LvlCounts
\* a normal end with the level merged has merged every batch once (DistSame)
DistSame == (dsp = "ended" /\ mergeNext > DB) => \A b \in Batches : mc[b] = 1
\* a joined worker that was connected as the coordinator ended the check exits 0 (docs/manual.md:725)
JoinedExit == dsp = "ended" => \A i \in atEnd : wst[i] # "exit255"
DistTypeOK == /\ dsp \in {"level", "ended", "killed"}
              /\ \A i \in Peers : conn[i] \in {"off", "up", "coordClosed", "rst", "down"} /\ wst[i] \in {"off", "up", "exit0", "exit255"}
              /\ \A b \in Batches : db[b] \in {Unsent, DoneB} \cup Peers
DistEnds == <>(dsp = "ended")
DistNeverEnds == dsp # "ended"        \* premise of DistEnds
DistFair == WF_distVars(LevelEnd) /\ WF_distVars(DistMerge) /\ WF_distVars(SelfExpand) /\ (\A i \in Peers : WF_distVars(DistSend(i)) /\ WF_distVars(WorkerRecv(i)) /\ WF_distVars(WorkerDone(i)) /\ WF_distVars(HandleDone(i)) /\ WF_distVars(DropSilent(i))
                                              \* dist_poll reads every socket each time round, so an EOF is seen (C:32299-32302)
                                              /\ WF_distVars(DropOnEof(i)))
================================================================================
