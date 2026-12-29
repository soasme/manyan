---------------------------- MODULE Partitions ----------------------------
(*
 * Scenario 1: -partitions N with -coordinator / -join (manyan.c 33158-34660).
 *
 * The coordinator ("search", part_search 34525) and N partition workers
 * (part_serve 34205) exchange NEXT / OUT / ADD / CLOSE / COUNT / END over
 * per-connection FIFO channels; partition workers also exchange ADD / MARK
 * over direct links (part_direct).  One action per message send and per
 * message receive; link_close's wait loop is its own steps (D-4).
 *
 * Node ids: 0 is the coordinator, k \in Parts a partition worker.
 * Time is abstract: the 60 s "stopped answering" rule (33498) is
 * CoordDropStalled; the 5 s poll in link_close is LinkCloseLostRead/Stop.
 *)
EXTENDS Integers, Sequences, FiniteSets, Graph

CONSTANTS
    Parts,        \* partition ids, 1..N  (-partitions N)
    Owner,        \* Owner[s] \in Parts: part_of(fp), manyan.c:33769
    Unclean,      \* states a worker cannot expand cleanly (error, new string...) 34169
    Violating,    \* subset of Unclean whose coordinator expansion reports an error
    Direct,       \* TRUE: part_direct (links); FALSE: relay through the coordinator
    MaxChunk,     \* PART_CHUNK, states per NEXT answer (34141)
    PartMax       \* part_max: states a partition's table holds before part_full

Coord == 0
Nodes == {Coord} \cup Parts

VARIABLES
    \* ---- coordinator (statics 34296-34303, part_started 33303)
    cPc,          \* "setup" "routing" "routed" "closing" "level" "behavior" "ended"
    cStatus,      \* "running" "ok" "error" "lost" "limit" "fpfull"
    cLevel,       \* level: loop counter of part_search 34549 (max_depth)
    cHeld,        \* held[k]: a request is out to partition k (Peer.held)
    cMore,        \* more[k] 34546
    cTotal,       \* total 34540
    cNew,         \* level_new
    cGen,         \* generated
    cAdds,        \* part_adds[k]: ADD entries being built <<state, parent>>
    cCounts,      \* COUNT received from k in part_close: -1 none, else states added
    cUnc,         \* part_unclean list of the level
    cPrinted,     \* lines written per state (what the user sees)
    cSet,         \* part_states set (34596 .. 34619, and at the end)
    cReported,    \* counts printed at a limit stop
    cOpen,        \* coordinator's sockets open (before dist_let_go / exit)
    cNextSent,    \* a NEXT was sent in the current level
    cLate,        \* late or surplus HELLOs dropped
    \* ---- partition workers (statics 33770-33800)
    wProc,        \* "run" "stalled" "dead" "exited"
    wPc,          \* "idle" "expanding" "closing" "link_wait" "turn"
    wPar,         \* part_set: state -> parent, NoSt if absent
    wNext,        \* part_next_fps
    wNow,         \* part_now
    wDone,        \* part_at: expanded prefix of part_now
    wChunk,       \* states expanded for the current NEXT
    wGenC, wPrintC, wUncC, wRelay,   \* what the OUT reply will carry
    wAdds,        \* links[j].adds pending <<state, parent>>
    wLinkUp,      \* links[j].fd >= 0
    wMarked,      \* links[j].marked
    wSent,        \* MARK already queued to these links (link_close first loop)
    chan,         \* chan[<<a,b>>]: FIFO from a to b
    gExp          \* ghost: states expanded (cleanly, or by the coordinator)

ptVars == <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts,
            cUnc, cPrinted, cSet, cReported, cOpen, cNextSent, cLate,
            wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
            wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

NoReport == [distinct |-> -1, queue |-> -1]
Wset(k) == {s \in St : wPar[k][s] # NoSt}
Held(k) == Cardinality(Wset(k))
Others(k) == Parts \ {k}

RECURSIVE SumCounts(_)
SumCounts(f) == LET RECURSIVE Go(_)
                    Go(S) == IF S = {} THEN 0
                             ELSE LET k == CHOOSE x \in S : TRUE IN f[k] + Go(S \ {k})
                IN Go(DOMAIN f)
Readable(k) == chan[<<Coord, k>>] # <<>> \/ ~cOpen        \* poll(dist_fd) POLLIN or EOF
ParentOf == [s \in St |-> IF s \in UNION {Wset(k) : k \in Parts} THEN wPar[Owner[s]][s] ELSE NoSt]

PtInit ==
    /\ cPc = "setup" /\ cStatus = "running" /\ cLevel = 0
    /\ cHeld = [k \in Parts |-> FALSE] /\ cMore = [k \in Parts |-> TRUE]
    /\ cTotal = 0 /\ cNew = 0 /\ cGen = Cardinality(Init0)
    /\ cAdds = [k \in Parts |-> {}] /\ cCounts = [k \in Parts |-> -1]
    /\ cUnc = {} /\ cPrinted = [s \in St |-> 0] /\ cSet = FALSE
    /\ cReported = NoReport /\ cOpen = TRUE /\ cNextSent = FALSE /\ cLate = 0
    /\ wProc = [k \in Parts |-> "run"] /\ wPc = [k \in Parts |-> "idle"]
    /\ wPar = [k \in Parts |-> [s \in St |-> NoSt]]
    /\ wNext = [k \in Parts |-> {}] /\ wNow = [k \in Parts |-> {}] /\ wDone = [k \in Parts |-> {}]
    /\ wChunk = [k \in Parts |-> 0] /\ wGenC = [k \in Parts |-> 0]
    /\ wPrintC = [k \in Parts |-> {}] /\ wUncC = [k \in Parts |-> {}] /\ wRelay = [k \in Parts |-> {}]
    /\ wAdds = [k \in Parts |-> [j \in Parts |-> {}]]
    /\ wLinkUp = [k \in Parts |-> [j \in Parts |-> TRUE]]
    /\ wMarked = [k \in Parts |-> {}] /\ wSent = [k \in Parts |-> {}]
    /\ chan = [c \in Nodes \X Nodes |-> <<>>]
    /\ gExp = {}

\* ---------------------------------------------------------------------------
\* Helpers: insertion into a partition's set (part_insert / part_take 33952)
\* ---------------------------------------------------------------------------
\* Entries are <<state, parent>>.  A state already held is not new; a full
\* table (part_max) keeps the state out (cannot be re-found) and sets part_full.
FreshStates(k, es) == {e[1] : e \in {x \in es : wPar[k][x[1]] = NoSt}}
Taken(k, es) ==                         \* the states actually inserted
    LET fresh == FreshStates(k, es)
    IN IF Held(k) + Cardinality(fresh) <= PartMax THEN fresh
       ELSE CHOOSE sub \in SUBSET fresh : Held(k) + Cardinality(sub) = PartMax
ParentIn(es, s) == (CHOOSE e \in es : e[1] = s)[2]
InsertEntries(k, es) ==
    LET t == Taken(k, es)
    IN /\ wPar' = [wPar EXCEPT ![k] = [s \in St |->
                      IF s \in t THEN ParentIn(es, s) ELSE wPar[k][s]]]
       /\ wNext' = [wNext EXCEPT ![k] = @ \cup t]

PopMsg(a, b) == chan' = [chan EXCEPT ![<<a, b>>] = Tail(@)]
Push(a, b, m, ch) == [ch EXCEPT ![<<a, b>>] = Append(@, m)]

ExitWorker(k) ==    \* process ends: its sockets close, the others see EOF
    wProc' = [wProc EXCEPT ![k] = "exited"]

\* ---------------------------------------------------------------------------
\* Coordinator: part_search 34525-34625
\* ---------------------------------------------------------------------------
\* 34527-34542: the first N ready peers become partitions, part_started = 1
CoordHandshake ==
    /\ cPc = "setup" /\ cStatus = "running"
    /\ cPc' = "routing"
    /\ UNCHANGED <<cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* 34543: part_route_new(0) routes the coordinator's initial states, parent 0
CoordRouteInitial ==
    /\ cPc = "routing"
    /\ cAdds' = [k \in Parts |-> {<<s, Root>> : s \in {x \in Init0 : Owner[x] = k}}]
    /\ cGen' = Cardinality(Init0)              \* initial states count as generated
    /\ cPc' = "routed"
    /\ UNCHANGED <<cStatus, cLevel, cHeld, cMore, cTotal, cNew, cCounts, cUnc, cPrinted, cSet,
                   cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* part_close 34415-34417: part_add(k) for every k (an ADD with what was routed),
\* then part_ask(k, CLOSE) for every k: held[k] = 1, 34321.  cSet := 0 first (34619).
CoordCloseSend ==
    /\ (cPc = "routed" \/ (cPc = "behavior" /\ cUnc = {})) /\ cStatus = "running"
    /\ chan' = [c \in DOMAIN chan |->
          IF c[1] = Coord /\ c[2] \in Parts
          THEN chan[c] \o (IF cAdds[c[2]] # {} THEN <<[t |-> "ADD", e |-> cAdds[c[2]]]>> ELSE <<>>)
                       \o <<[t |-> "CLOSE"]>>
          ELSE chan[c]]
    /\ cAdds' = [k \in Parts |-> {}]
    /\ cHeld' = [k \in Parts |-> TRUE]
    /\ cCounts' = [k \in Parts |-> -1]
    /\ cSet' = FALSE
    /\ cPc' = "closing"
    /\ UNCHANGED <<cStatus, cLevel, cMore, cTotal, cNew, cGen, cUnc, cPrinted, cReported, cOpen,
                   cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* part_close 34418-34428: part_await(k) for each k: COUNT = (added, held, full)
CoordRecvCount(k) ==
    /\ cPc = "closing" /\ cStatus = "running" /\ cCounts[k] = -1
    /\ chan[<<k, Coord>>] # <<>> /\ Head(chan[<<k, Coord>>]).t = "COUNT"
    /\ LET m == Head(chan[<<k, Coord>>]) IN
       /\ PopMsg(k, Coord)
       /\ cCounts' = [cCounts EXCEPT ![k] = m.added]
       /\ cHeld' = [cHeld EXCEPT ![k] = FALSE]
       \* 34422-34426: a full partition stops the check with 123, no counts printed
       /\ IF m.full
             THEN /\ cStatus' = "fpfull" /\ cPc' = "ended"
             ELSE /\ cStatus' = cStatus /\ cPc' = cPc
    /\ UNCHANGED <<cLevel, cMore, cTotal, cNew, cGen, cAdds, cUnc, cPrinted, cSet, cReported, cOpen,
                   cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* 34545 / 34619-34620: level_new = part_close(); total += level_new; the loop
\* ends when level_new = 0 (34548) and prints counts (34634-34640)
CoordCloseDone ==
    /\ cPc = "closing" /\ cStatus = "running" /\ \A k \in Parts : cCounts[k] >= 0
    /\ LET added == SumCounts(cCounts) IN
       /\ cNew' = added
       /\ cTotal' = cTotal + added
       /\ IF added = 0
             THEN /\ cPc' = "ended" /\ cStatus' = "ok" /\ cSet' = TRUE
                  /\ cLevel' = cLevel
                  /\ cMore' = cMore
             ELSE /\ cPc' = "level" /\ cStatus' = cStatus /\ cSet' = cSet
                  /\ cLevel' = cLevel + 1
                  /\ cMore' = [k \in Parts |-> TRUE]
    /\ cNextSent' = FALSE
    /\ cHeld' = [k \in Parts |-> FALSE]
    /\ cUnc' = {}
    /\ UNCHANGED <<cGen, cAdds, cCounts, cPrinted, cReported, cOpen, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* 34554-34560: every partition with more[k] and not held is sent NEXT(level, counts)
CoordSendNext(k) ==
    /\ cPc = "level" /\ cStatus = "running" /\ cMore[k] /\ ~cHeld[k]
    /\ chan' = Push(Coord, k, [t |-> "NEXT", level |-> cLevel], chan)
    /\ cHeld' = [cHeld EXCEPT ![k] = TRUE]
    /\ cNextSent' = TRUE
    /\ UNCHANGED <<cPc, cStatus, cLevel, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc, cPrinted,
                   cSet, cReported, cOpen, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* 34562-34585: the OUT reply: more, generated count, printed bytes, unclean fps,
\* and (relay) the successors, which part_route() into part_adds (34583)
CoordRecvOut(k) ==
    /\ cPc = "level" /\ cStatus = "running"
    /\ chan[<<k, Coord>>] # <<>> /\ Head(chan[<<k, Coord>>]).t = "OUT"
    /\ LET m == Head(chan[<<k, Coord>>]) IN
       /\ PopMsg(k, Coord)
       /\ cHeld' = [cHeld EXCEPT ![k] = FALSE]
       /\ cMore' = [cMore EXCEPT ![k] = m.more]
       /\ cGen' = cGen + m.count
       \* the printed bytes are written at the level end (34591); kept per state here
       /\ cUnc' = cUnc \cup m.unclean
       /\ cAdds' = [j \in Parts |-> cAdds[j] \cup {e \in m.succs : Owner[e[1]] = j}]
       /\ cPrinted' = [s \in St |-> cPrinted[s] + (IF s \in m.printed THEN 1 ELSE 0)]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cTotal, cNew, cCounts, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* 34559 `while (left)`: left = 0 once every partition answered more = 0.
\* 34590-34596: sort the unclean fps, part_states = total, part_left = level_new
CoordLevelEnd ==
    /\ cPc = "level" /\ cStatus = "running" /\ cNextSent
    /\ \A k \in Parts : ~cMore[k] /\ ~cHeld[k]
    /\ cSet' = TRUE
    /\ cPc' = "behavior"
    /\ UNCHANGED <<cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc, cPrinted,
                   cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* 34597-34610: for one unclean state u: part_behavior (34453-34510) asks the owning
\* partitions for the parents and re-expands every ancestor in the coordinator through
\* dist_expand, where print_line is neither in_worker nor `reprinting` (16990-17004):
\* each ancestor's Print is written again (D-1).  Then expand_state(idx): an error is
\* the verdict (status returned, 34609); else the successors are routed (part_route_new).
CoordBehavior ==
    /\ cPc = "behavior" /\ cStatus = "running" /\ cUnc # {}
    /\ \E u \in cUnc :
         LET anc == Ancestors(ParentOf, ParentOf[u])
         IN /\ cUnc' = cUnc \ {u}
            /\ cPrinted' = [s \in St |-> cPrinted[s] + (IF s \in anc THEN 1 ELSE 0)
                                                     + (IF s = u /\ u \notin Violating THEN 1 ELSE 0)]
            /\ gExp' = gExp \cup {u}
            /\ IF u \in Violating
                  THEN /\ cStatus' = "error" /\ cPc' = "ended"
                       /\ UNCHANGED cAdds /\ cGen' \in cGen..(cGen + Cardinality(Succ[u]))
                  ELSE /\ cStatus' = cStatus /\ cPc' = cPc
                       /\ cAdds' = [j \in Parts |-> cAdds[j] \cup {<<t, u>> : t \in {x \in Succ[u] : Owner[x] = j}}]
                       /\ cGen' = cGen + Cardinality(Succ[u])
    /\ UNCHANGED <<cLevel, cHeld, cMore, cTotal, cNew, cCounts, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan>>

\* 34613-34619: all unclean states handled, the level ends with part_close (CoordCloseSend)

\* dist_let_go 33358: END to every partition, then the coordinator process exits
\* and closes every socket (workers see EOF afterwards)
CoordEnd ==
    /\ cPc = "ended" /\ cOpen
    /\ chan' = [c \in DOMAIN chan |->
          IF c[1] = Coord /\ c[2] \in Parts THEN Append(chan[c], [t |-> "END"]) ELSE chan[c]]
    /\ cOpen' = FALSE
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* A stop (a lost partition, a limit, a full partition) leaves manyan_check by stop()'s jump: dist_stop does not run,
\* no END is sent, and the process exits, closing its sockets (manyan.c:56355, 56349).
CoordExit ==
    /\ cPc = "ended" /\ cOpen
    /\ cOpen' = FALSE
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* dist_drop 33342-33498 with part_started: "partition k of N is lost", stop(255).
\* Reasons: EOF / read error (33480), or held and silent for 60 s (33498).
CoordDropDead(k) ==
    /\ cStatus = "running" /\ cPc \in {"closing", "level", "behavior"}
    /\ wProc[k] \in {"dead", "exited"} /\ chan[<<k, Coord>>] = <<>>
    /\ cStatus' = "lost" /\ cPc' = "ended"
    /\ UNCHANGED <<cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc, cPrinted, cSet,
                   cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

CoordDropStalled(k) ==
    /\ cStatus = "running" /\ cPc \in {"closing", "level", "behavior"}
    /\ cHeld[k] /\ wProc[k] = "stalled"
    /\ cStatus' = "lost" /\ cPc' = "ended"
    /\ UNCHANGED <<cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc, cPrinted, cSet,
                   cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* 33397: a HELLO after part_started, or a surplus peer, is dropped without stopping
CoordDropLateHello ==
    /\ cPc # "setup" /\ cOpen
    /\ cLate' = cLate + 1
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* limit_reached 55619-55640 (timeout, memory, manyan_cancel) at any limit_poll:
\* print_counts(nstates - expanded) reads part_states only if set (23363); it is set
\* only between 34596 and 34619 and at the end, so elsewhere the coordinator's OWN
\* store is printed: its initial states, and one left on the queue (D-3).
CoordLimit ==
    /\ cStatus = "running" /\ cPc \in {"closing", "level", "behavior"}
    /\ cStatus' = "limit" /\ cPc' = "ended"
    /\ cReported' = IF cSet THEN [distinct |-> cTotal, queue |-> cNew]
                    ELSE [distinct |-> Cardinality(Init0), queue |-> Cardinality(Init0)]
    /\ UNCHANGED <<cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc, cPrinted, cSet,
                   cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC,
                   wRelay, wAdds, wLinkUp, wMarked, wSent, chan, gExp>>

\* 34583 / part_route: in relay mode a batch is also flushed at 64 KB, before CLOSE
\* (no separate step: all of cAdds goes out in CoordCloseSend; FIFO is the same).

\* ---------------------------------------------------------------------------
\* Partition worker: part_serve 34205-34285, part_expand 34141, link_close 33987
\* ---------------------------------------------------------------------------
\* 34219 dist_recv returned NEXT: expand the next chunk (34276-34285)
WorkerRecvNext(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "idle"
    /\ chan[<<Coord, k>>] # <<>> /\ Head(chan[<<Coord, k>>]).t = "NEXT"
    /\ PopMsg(Coord, k)
    /\ wPc' = [wPc EXCEPT ![k] = "expanding"]
    /\ wChunk' = [wChunk EXCEPT ![k] = 0]
    /\ wGenC' = [wGenC EXCEPT ![k] = 0]
    /\ wPrintC' = [wPrintC EXCEPT ![k] = {}]
    /\ wUncC' = [wUncC EXCEPT ![k] = {}]
    /\ wRelay' = [wRelay EXCEPT ![k] = {}]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* 34231-34233: an ADD from the coordinator (relay, and the initial states): part_take
WorkerTakeAdd(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "idle"
    /\ chan[<<Coord, k>>] # <<>> /\ Head(chan[<<Coord, k>>]).t = "ADD"
    /\ PopMsg(Coord, k)
    /\ InsertEntries(k, Head(chan[<<Coord, k>>]).e)
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds, wLinkUp,
                   wMarked, wSent, gExp>>

\* 34140-34170 part_expand: one state of the chunk, dist_expand 33718
PartExpand(k, s) ==
    /\ wProc[k] = "run" /\ wPc[k] = "expanding"
    /\ s \in wNow[k] \ wDone[k] /\ wChunk[k] < MaxChunk
    /\ wDone' = [wDone EXCEPT ![k] = @ \cup {s}]
    /\ wChunk' = [wChunk EXCEPT ![k] = @ + 1]
    /\ IF s \in Unclean
          THEN \* 34158-34162: not clean: its output and successors are dropped, its fp reported
               /\ wUncC' = [wUncC EXCEPT ![k] = @ \cup {s}]
               /\ UNCHANGED <<wGenC, wPrintC, wPar, wNext, wAdds, wRelay, gExp>>
          ELSE \* 34163-34181: count, keep the printed bytes, pass each new successor
               /\ wGenC' = [wGenC EXCEPT ![k] = @ + Cardinality(Succ[s])]
               /\ wPrintC' = [wPrintC EXCEPT ![k] = @ \cup {s}]
               /\ gExp' = gExp \cup {s}
               /\ LET own == {<<t, s>> : t \in {x \in Succ[s] : Owner[x] = k}}   \* part_pass 34128-34129
                      oth == {<<t, s>> : t \in {x \in Succ[s] : Owner[x] # k}}
                  IN /\ InsertEntries(k, IF Direct THEN own ELSE {})
                     /\ IF Direct
                           THEN /\ wAdds' = [wAdds EXCEPT ![k] = [j \in Parts |->
                                         @[j] \cup {e \in oth : Owner[e[1]] = j}]]   \* 34131-34137
                                /\ UNCHANGED wRelay
                           ELSE /\ wRelay' = [wRelay EXCEPT ![k] = @ \cup (own \cup oth)]       \* 34174-34178
                                /\ UNCHANGED wAdds
               /\ UNCHANGED wUncC
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wNow, wLinkUp, wMarked, wSent, chan>>

\* 34133-34137 / 33973-33984: link_adds(j): the queued ADD to partition j goes out
\* on the link (flush at 64 KB).  A dead link silently discards (link_flush 33911).
LinkAddsFlush(k, j) ==
    /\ wProc[k] = "run" /\ wPc[k] = "expanding" /\ Direct /\ j # k /\ wAdds[k][j] # {}
    /\ chan' = IF wLinkUp[k][j] THEN Push(k, j, [t |-> "ADD", e |-> wAdds[k][j]], chan) ELSE chan
    /\ wAdds' = [wAdds EXCEPT ![k][j] = {}]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay,
                   wLinkUp, wMarked, wSent, gExp>>

\* 34184-34198 after the chunk loop: link_adds for every link (34185), then OUT
\* (more = part_at < part_now.n, count, printed, unclean, successors)
WorkerSendOut(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "expanding"
    /\ (wChunk[k] >= 1 \/ wNow[k] = wDone[k])        \* chunk full, rest empty, or the 15 s cut
    /\ \A j \in Parts : wAdds[k][j] = {}
    /\ chan' = Push(k, Coord, [t |-> "OUT", more |-> (wNow[k] \ wDone[k] # {}), count |-> wGenC[k],
                               printed |-> wPrintC[k], unclean |-> wUncC[k], succs |-> wRelay[k]], chan)
    /\ wPc' = [wPc EXCEPT ![k] = "idle"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, gExp>>

\* 33936-33950 link_poll: ADD and MARK from another partition, taken while the worker
\* waits for the coordinator (34218: link_poll(1,1000)) or inside link_close (34010)
WorkerRecvLink(k, j) ==
    /\ wProc[k] = "run" /\ wPc[k] \in {"idle", "link_wait"} /\ Direct /\ j # k
    /\ chan[<<j, k>>] # <<>> /\ wLinkUp[k][j]
    /\ LET m == Head(chan[<<j, k>>]) IN
       /\ PopMsg(j, k)
       /\ IF m.t = "ADD"
             THEN /\ InsertEntries(k, m.e)
                  /\ UNCHANGED wMarked
             ELSE /\ wMarked' = [wMarked EXCEPT ![k] = @ \cup {j}]       \* DIST_MARK: l->marked = 1
                  /\ UNCHANGED <<wPar, wNext>>
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds, wLinkUp,
                   wSent, gExp>>

\* link_poll: a link its other end closed (EOF after what it sent) is dead: link_dead 33905
LinkNoticeDead(k, j) ==
    /\ wProc[k] = "run" /\ Direct /\ j # k /\ wLinkUp[k][j]
    /\ wProc[j] \in {"dead", "exited"} /\ chan[<<j, k>>] = <<>>
    /\ wLinkUp' = [wLinkUp EXCEPT ![k][j] = FALSE]
    /\ wAdds' = [wAdds EXCEPT ![k][j] = {}]                \* l->out.n = 0, 33905
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay,
                   wMarked, wSent, chan, gExp>>

\* 34246 DIST_CLOSE -> link_close 33987-34017.  Without links (relay) it returns at once.
WorkerRecvClose(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "idle"
    /\ chan[<<Coord, k>>] # <<>> /\ Head(chan[<<Coord, k>>]).t = "CLOSE"
    /\ PopMsg(Coord, k)
    /\ wPc' = [wPc EXCEPT ![k] = IF Direct THEN "closing" ELSE "turn"]    \* 33988
    /\ wSent' = [wSent EXCEPT ![k] = {}]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, gExp>>

\* 33989-33995 first loop of link_close, one link j: link_adds(j) then a MARK, link_flush
LinkCloseSendMark(k, j) ==
    /\ wProc[k] = "run" /\ wPc[k] = "closing" /\ j \in Others(k) /\ j \notin wSent[k]
    /\ chan' = IF wLinkUp[k][j]
                  THEN Push(k, j, [t |-> "MARK"],
                            IF wAdds[k][j] # {} THEN Push(k, j, [t |-> "ADD", e |-> wAdds[k][j]], chan) ELSE chan)
                  ELSE chan
    /\ wAdds' = [wAdds EXCEPT ![k][j] = {}]
    /\ wSent' = [wSent EXCEPT ![k] = @ \cup {j}]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay,
                   wLinkUp, wMarked, gExp>>

LinkCloseEnterWait(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "closing" /\ wSent[k] = Others(k)
    /\ wPc' = [wPc EXCEPT ![k] = "link_wait"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, chan, gExp>>

\* 33996-34003: waiting = some link not marked; if none is waiting, the loop ends (34003)
LinkCloseWaitDone(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "link_wait"
    /\ \A j \in Others(k) : j \in wMarked[k]
    /\ wMarked' = [wMarked EXCEPT ![k] = {}]               \* 34016
    /\ wPc' = [wPc EXCEPT ![k] = "turn"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wSent, chan, gExp>>

\* 34004-34008: a link lost before its MARK: look at the coordinator's socket for 5 s;
\* if it says anything (an END, or EOF) leave the loop.  This is the ONLY place the
\* coordinator socket is read in link_close: a live-but-silent peer never reaches it (D-4).
LostLinkWaiting(k) == \E j \in Others(k) : j \notin wMarked[k] /\ ~wLinkUp[k][j]
LinkCloseLostRead(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "link_wait" /\ LostLinkWaiting(k) /\ Readable(k)
    /\ wMarked' = [wMarked EXCEPT ![k] = {}]
    /\ wPc' = [wPc EXCEPT ![k] = "turn"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wProc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wSent, chan, gExp>>

\* 34009-34010: nothing in 5 s: "a link to another partition is lost", stop(255)
LinkCloseLostStop(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "link_wait" /\ LostLinkWaiting(k) /\ ~Readable(k)
    /\ ExitWorker(k)
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, chan, gExp>>

\* 34246-34249: after link_close, part_turn (33867-33892): the next level becomes the
\* one expanded; COUNT(added, held, full) to the coordinator (a failed write: gone)
WorkerPartTurn(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "turn"
    /\ \E ok \in {TRUE, FALSE} : (ok \/ ~cOpen) /\ IF ok
          THEN /\ chan' = Push(k, Coord, [t |-> "COUNT", added |-> Cardinality(wNext[k]),
                                          held |-> Held(k), full |-> (Held(k) >= PartMax)], chan)
               /\ wNow' = [wNow EXCEPT ![k] = wNext[k]]
               /\ wNext' = [wNext EXCEPT ![k] = {}]
               /\ wDone' = [wDone EXCEPT ![k] = {}]
               /\ wPc' = [wPc EXCEPT ![k] = "idle"]
               /\ UNCHANGED wProc
          ELSE /\ ExitWorker(k)      \* dist_write fails: "the coordinator is gone" 34273-34278
               /\ wNow' = [wNow EXCEPT ![k] = wNext[k]] /\ wNext' = [wNext EXCEPT ![k] = {}]   \* part_turn ran before the write
               /\ wDone' = [wDone EXCEPT ![k] = {}]
               /\ UNCHANGED <<chan, wPc>>
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPar, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds, wLinkUp, wMarked, wSent, gExp>>

\* 34219: type == DIST_END: the worker leaves, "this worker expanded N states" (0)
WorkerRecvEnd(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "idle"
    /\ chan[<<Coord, k>>] # <<>> /\ Head(chan[<<Coord, k>>]).t = "END"
    /\ PopMsg(Coord, k)
    /\ ExitWorker(k)
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, gExp>>

\* 34219 dist_recv returns 0 at EOF: "the coordinator is gone" (34273), exit 255
WorkerCoordinatorGone(k) ==
    /\ wProc[k] = "run" /\ wPc[k] = "idle"
    /\ chan[<<Coord, k>>] = <<>> /\ ~cOpen
    /\ ExitWorker(k)
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, chan, gExp>>

\* ---------------------------------------------------------------------------
\* Faults (bounded in MC.tla)
\* ---------------------------------------------------------------------------
\* SIGSTOP / hung host: no reads, no writes, no ALIVE; sockets stay open
WorkerStall(k) ==
    /\ wProc[k] = "run"
    /\ wProc' = [wProc EXCEPT ![k] = "stalled"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, chan, gExp>>

\* SIGKILL / OOM kill at any pc: the kernel closes every socket
WorkerCrash(k) ==
    /\ wProc[k] \in {"run", "stalled"}
    /\ wProc' = [wProc EXCEPT ![k] = "dead"]
    /\ UNCHANGED <<cPc, cStatus, cLevel, cHeld, cMore, cTotal, cNew, cGen, cAdds, cCounts, cUnc,
                   cPrinted, cSet, cReported, cOpen, cNextSent, cLate>>
    /\ UNCHANGED <<wPc, wPar, wNext, wNow, wDone, wChunk, wGenC, wPrintC, wUncC, wRelay, wAdds,
                   wLinkUp, wMarked, wSent, chan, gExp>>

\* ---------------------------------------------------------------------------
\* Next, invariants
\* ---------------------------------------------------------------------------
PtCoordinator ==
    \/ CoordHandshake \/ CoordRouteInitial \/ CoordCloseSend \/ CoordCloseDone
    \/ CoordLevelEnd \/ CoordBehavior \/ CoordEnd \/ CoordExit
    \/ \E k \in Parts : CoordRecvCount(k) \/ CoordSendNext(k) \/ CoordRecvOut(k)
                        \/ CoordDropDead(k) \/ CoordDropStalled(k)
PtWorker(k) ==
    \/ WorkerRecvNext(k) \/ WorkerTakeAdd(k) \/ WorkerSendOut(k) \/ LinkCloseEnterWait(k)
    \/ LinkCloseWaitDone(k) \/ LinkCloseLostRead(k) \/ LinkCloseLostStop(k)
    \/ WorkerPartTurn(k) \/ WorkerRecvEnd(k) \/ WorkerCoordinatorGone(k) \/ WorkerRecvClose(k)
    \/ \E s \in St : PartExpand(k, s)
    \/ \E j \in Parts : LinkAddsFlush(k, j) \/ WorkerRecvLink(k, j) \/ LinkNoticeDead(k, j)
                        \/ LinkCloseSendMark(k, j)
PtFault == \/ CoordLimit \/ CoordDropLateHello
           \/ \E k \in Parts : WorkerStall(k) \/ WorkerCrash(k)
PtNext == PtCoordinator \/ (\E k \in Parts : PtWorker(k)) \/ PtFault

PtTypeOK ==
    /\ cStatus \in {"running", "ok", "error", "lost", "limit", "fpfull"}
    /\ cPc \in {"setup", "routing", "routed", "closing", "level", "behavior", "ended"}
    /\ \A k \in Parts : wProc[k] \in {"run", "stalled", "dead", "exited"}
    /\ \A k \in Parts : wPc[k] \in {"idle", "expanding", "closing", "link_wait", "turn"}
    /\ \A k \in Parts : wDone[k] \subseteq wNow[k]

\* manyan.c:33769: a partition holds only the states whose fingerprints are its range
PartitionOwnership == \A k \in Parts : \A s \in Wset(k) : Owner[s] = k

\* Between part_close and the first NEXT of the level every successor routed by an
\* expansion is held by its owner (FIFO: ADD before MARK/CLOSE, all COUNTs before NEXT).
NoLostSuccessor ==
    (cPc = "level" /\ ~cNextSent /\ \A k \in Parts : wProc[k] = "run")
      => \A s \in gExp : \A t \in Succ[s] :
            t \in Wset(Owner[t]) \/ Held(Owner[t]) >= PartMax

\* Normal completion reports what a plain run does (docs: counts of the levels expanded
\* only differ at an error).
PartitionedReportMatchesPlain ==
    (cStatus = "ok" /\ cUnc = {})
      => /\ cTotal = Cardinality(Reach)
         /\ cGen = PlainGenerated
         /\ cLevel = PlainDepth

\* A stop with a limit prints the totals the partitions hold (D-3).
StopReportsPartitionTotals ==
    (cStatus = "limit" /\ cLevel >= 1) => cReported = [distinct |-> cTotal, queue |-> cNew]

\* The 123 stop of a full partition prints counts as -fpstop does (34425 prints none).
FullStopReportsCounts == cStatus = "fpfull" => cReported # NoReport

\* Each state's Print is written once, as a plain run does (D-1).
NoOutputDuplication == \A s \in St : cPrinted[s] <= 1

\* Liveness (brief 5, MC-1, D-4): once the coordinator has ended, a worker that is not
\* itself stalled eventually leaves.
CoordinatorEnded == cPc = "ended" /\ ~cOpen
WorkersEndWithCoordinator ==
    \A k \in Parts : (CoordinatorEnded /\ wProc[k] # "stalled") ~> (wProc[k] \in {"exited", "dead"})
=============================================================================
