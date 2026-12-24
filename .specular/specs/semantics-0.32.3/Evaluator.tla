----------------------------- MODULE Evaluator -----------------------------
(***************************************************************************)
(* Manyan's evaluator where order matters: bindings, closures, caches and  *)
(* reused memory (Scenarios 1 and 2 of the modeling brief).                *)
(*                                                                         *)
(* All line numbers are of manyan.c at 2cfff049 (0.32.3).                  *)
(*                                                                         *)
(* One thread runs. An expression is evaluated in small steps by a machine *)
(* with an explicit stack (stk): one frame for each C function that has    *)
(* something to do after a nested evaluation returns. So an error, a       *)
(* region or a cache is met at the point where the C code meets it.        *)
(*                                                                         *)
(* Counters are abstracted exactly. scratch_resets, value_frees,           *)
(* region_closes and fast_stamp only grow and are only compared with an    *)
(* earlier value of themselves, so "equal to the value kept" is one bit,   *)
(* cleared when the counter moves. state_reads and moving_reads are        *)
(* compared by force() with their value when it began: two bits in its     *)
(* frame.                                                                  *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC

CONSTANTS
    Vars,             \* the specification's variables (strings)
    Vals,             \* the values they take (a set of naturals)
    Bindings,         \* names bound by one LET or operator call (strings)
    BodyOf,           \* [Bindings -> expression]
    PermBindings,     \* those made while arena == &perm_arena (lasting(), :169)
    InfiniteDomain,   \* the functions' domain is infinite (never realized, §6.6)
    Coverage,         \* -coverage N: no compiled code, no lambda_memo
    Simulating,       \* -simulate: Init in sim_init_arena (:31339), made_in always
    Repairs           \* {}: the code as it is. Else candidate repairs, so that
                      \* what a known defect hides can be looked for:
                      \*   "closure"  mk_lambda counts as reading what its body reads (D-1)
                      \*   "inplace"  a closure is applied in the state being read (D-1)
                      \*   "hit"      force's hit of a value of the state counts a read (CR-2)
                      \*   "fast"     compiled reads are counted (CR-1)
                      \*   "memo"     a hit of lambda_memo counts a read
                      \*   "prime"    eval_primed_in moves fast_stamp (repro/model-1)
                      \*   "assign"   gen_assign moves fast_stamp (repro/model-4)
                      \*   "error"    a handler moves fast_stamp (repro/model-2)
                      \*   "region"   region_close voids fp_last (repro/model-3)

VARIABLES
    mem,      \* [scr, perm]: the arenas, bump allocated (:156-300)
    arr,      \* the state arrays, each var -> address, 0 for NULL
    reg,      \* the registers eval_save copies (:16343-16347)
    bind,     \* the bindings (Env) in scope
    cache,    \* state_def, substitution_value, lambda_memo, fr_kept, fp_last
    ctl,      \* what the machine does next
    stk,      \* the C stack: frames of nested evaluation and generation
    phase,    \* which loop runs: idle, init, next, live, dead
    obs       \* what the last step observed, for the invariants

evars == <<mem, arr, reg, bind, cache, ctl, stk, phase, obs>>

-----------------------------------------------------------------------------
(* Expressions. A binding's body or a formula's part. *)

Var(x)     == [op |-> "var", x |-> x]      \* the value in the state array
New(x)     == [op |-> "new", x |-> x]      \* x + 0: reads x, makes a value
Bnd(b)     == [op |-> "bind", x |-> b]     \* a bound name
App(b)     == [op |-> "app", x |-> b]      \* b[1]
Whole(b)   == [op |-> "whole", x |-> b]    \* b compared or assigned as a value
Def(x)     == [op |-> "def", x |-> x]      \* D == x, a definition of the spec
Sub(x)     == [op |-> "sub", x |-> x]      \* a variable an INSTANCE substitutes
Const      == [op |-> "const", x |-> ""]   \* reads no state
Prime(e)   == [op |-> "prime", e |-> e]
Lit(e)     == [op |-> "lit", e |-> e]      \* [n \in S |-> e][1]
Fcn(e)     == [op |-> "fcn", e |-> e]      \* [n \in S |-> e]

(* Pointers to state arrays, as values of cur_state and next_state. *)
Nil      == <<"nil", 0>>
At(a)    == <<a, 0>>
Made(f)  == <<"made", f>>                  \* the copies in closure f's MadeIn,
MadeN(f) == <<"maden", f>>                 \* of the current and the next state

NoCells == [x \in Vars |-> 0]
Arrays  == {"exp", "succ", "st", "dec"}

(* Addresses: n > 0 is the n-th cell of the scratch arena, n < 0 the -n-th
   of a lasting one, 0 is NULL. Truncating mem.scr is what arena_reset and
   region_close do, so the next allocation reuses the address, as it does in
   the C code: both only move the arena's `used` back. *)
Cell(a) == IF a > 0 THEN mem.scr[a] ELSE mem.perm[-a]

LiveAddr(a) == IF a > 0 THEN a <= Len(mem.scr) ELSE a < 0 /\ -a <= Len(mem.perm)

AllocIn(m, arena, cell) ==    \* alloc_raw, :280-303
    IF arena = "scr" THEN [m EXCEPT !.scr = Append(@, cell)]
                     ELSE [m EXCEPT !.perm = Append(@, cell)]
NextAddr(m, arena) == IF arena = "scr" THEN Len(m.scr) + 1 ELSE -(Len(m.perm) + 1)

(* The numbers and booleans made once (mk_int's small_ints, TRUEV): lasting. *)
RECURSIVE Statics(_)
Statics(n) == IF n < 0 THEN <<>> ELSE Append(Statics(n - 1), [k |-> "val", v |-> n])
MaxVal    == CHOOSE m \in Vals : \A v \in Vals : v <= m
StaticOf(v) == -(v + 1)

CellsAt(p) == IF p[1] = "nil" THEN NoCells
              ELSE IF p[1] = "made" THEN Cell(p[2]).cur
              ELSE IF p[1] = "maden" THEN Cell(p[2]).next
              ELSE arr[p[1]]

RECURSIVE Deref(_)
Deref(a) == IF Cell(a).k = "val" THEN Cell(a).v ELSE Deref(Cell(a).v)

-----------------------------------------------------------------------------
(* The denotation: what expression e means where cur and next hold cells c
   and n. -1 where TLC would report an unassigned variable. *)

RECURSIVE Den(_, _, _)
Den(e, c, n) ==
    CASE e.op \in {"var", "new", "def", "sub"} ->
            IF c[e.x] = 0 THEN -1 ELSE Deref(c[e.x])
      [] e.op = "const" -> 0
      [] e.op \in {"bind", "app", "whole"} -> Den(BodyOf[e.x], c, n)
      [] e.op = "prime" -> Den(e.e, n, NoCells)
      [] e.op \in {"fcn", "lit"} -> Den(e.e, c, n)

DenNow(e) == Den(e, CellsAt(reg.cur), CellsAt(reg.next))

RECURSIVE ReadsState(_)
ReadsState(e) ==
    CASE e.op \in {"var", "new", "def", "sub"} -> TRUE
      [] e.op = "const" -> FALSE
      [] e.op \in {"bind", "app", "whole"} -> ReadsState(BodyOf[e.x])
      [] e.op \in {"prime", "fcn", "lit"} -> ReadsState(e.e)

RECURSIVE ReadsPrimed(_)
ReadsPrimed(e) ==
    CASE e.op \in {"var", "new", "def", "sub", "const"} -> FALSE
      [] e.op \in {"bind", "app", "whole"} -> ReadsPrimed(BodyOf[e.x])
      [] e.op = "prime" -> ReadsState(e.e)
      [] e.op \in {"fcn", "lit"} -> ReadsPrimed(e.e)

RECURSIVE IsFcn(_)
IsFcn(b) == \/ BodyOf[b].op = "fcn"
            \/ BodyOf[b].op = "bind" /\ IsFcn(BodyOf[b].x)

-----------------------------------------------------------------------------
(* Helpers over the stack and the caches. *)

Top == stk[Len(stk)]
Pop == SubSeq(stk, 1, Len(stk) - 1)
TopIs(f) == Len(stk) > 0 /\ Top.f = f

NoObs == [kind |-> "none", ok |-> TRUE, got |-> 0, want |-> 0]
Saw(kind, got, want) == [kind |-> kind, ok |-> got = want, got |-> got, want |-> want]

ToTop      == [m |-> "top"]
Eval(e)    == [m |-> "eval", e |-> e]
Ret(a)     == [m |-> "ret", a |-> a]          \* 0: compiled code cannot tell
Apply(f)   == [m |-> "apply", a |-> f]        \* lambda_apply(f, 1)
Body(f)    == [m |-> "body", a |-> f]         \* lambda_body(f, 1)

(* A variable read: state_reads++ and, primed or in a copy, moving_reads++
   (:12584-12585). Every force() that has begun sees both move. *)
Marked(s) ==
    [i \in 1..Len(s) |->
        IF s[i].f = "force"
        THEN [s[i] EXCEPT !.rd = TRUE, !.mv = @ \/ reg.shifted > 0]
        ELSE s[i]]

(* What reading all of e would mark; only repairs use it. *)
MarkedFor(e, s) ==
    [i \in 1..Len(s) |->
        IF s[i].f = "force" /\ ReadsState(e)
        THEN [s[i] EXCEPT !.rd = TRUE, !.mv = @ \/ reg.shifted > 0 \/ ReadsPrimed(e)]
        ELSE s[i]]

Regions(s) == {i \in 1..Len(s) : s[i].f = "region"}
NRegions   == Cardinality(Regions(stk))

(* held_by(holder), :379-381: every open region the holder is not in is kept.
   at is the holder's address; 0, or a lasting one, is in no region. *)
HeldBy(s, at) ==
    [i \in 1..Len(s) |->
        IF s[i].f = "region" /\ ~(at > s[i].mark) THEN [s[i] EXCEPT !.kept = TRUE]
        ELSE s[i]]

(* gen_emits moved, :12678: a subset binding that emitted a state is kept. *)
EmitKept(s) ==
    [i \in 1..Len(s) |->
        IF s[i].f = "region" /\ s[i].kind = "bind" THEN [s[i] EXCEPT !.kept = TRUE]
        ELSE s[i]]

NoSlot == [ok |-> FALSE, state |-> NoCells, v |-> 0]
NoStamp == [x \in Vars |-> [ok |-> FALSE, v |-> 0]]
(* def and sub: one definition, and one substitution, for each variable; 0
   for the state, 1 for the state primed (kept_at) *)
NoCache == [def |-> [x \in Vars |-> [i \in 0..1 |-> NoSlot]],
            sub |-> [x \in Vars |-> [i \in 0..1 |-> NoSlot]],
            memo |-> {},
            fr |-> [x \in Vars |-> [ok |-> TRUE, v |-> -1]],
            fp |-> [x \in Vars |-> [ok |-> FALSE, addr |-> 0, h |-> 0]]]

(* fr: the stamps begin equal, both 0, so until fast_stamp first moves each
   definition is found kept, with no value: no answer. *)

(* scratch_resets and value_frees moved: every key that has them is void. *)
Dropped(c) == [NoCache EXCEPT !.fr = c.fr]

(* fast_stamp++ *)
Stamped(c) == [c EXCEPT !.fr = NoStamp]

NoBind(at) == [at |-> at, v |-> 0, stateful |-> 0, has |-> FALSE, state |-> NoCells]

Compiled == ~Coverage      \* `coverage >= 0` refuses compiled code and memos

-----------------------------------------------------------------------------
(* force(): the value of a binding (:12296-12330). *)

(* holds(), :12299-12304 *)
Holds(b) ==
    LET r == bind[b] IN
    /\ r.v # 0
    /\ \/ r.stateful = 0                              \* :12300
       \/ /\ ~(reg.shifted >= r.stateful)             \* :12301
          /\ \/ ~r.has                                \* :12302 !b->state
             \/ reg.cur # Nil /\ r.state = CellsAt(reg.cur)   \* by address

EvalIs(op) == ctl.m = "eval" /\ ctl.e.op = op

(* :12310 returns b->v and counts no read: a binding computed from this one
   alone looks as if it read no state (CR-2). *)
ForceHit ==
    /\ EvalIs("bind")
    /\ Holds(ctl.e.x)
    /\ LET v == bind[ctl.e.x].v IN
       /\ ctl' = Ret(v)
       /\ obs' = NoObs
    /\ stk' = IF "hit" \in Repairs /\ bind[ctl.e.x].stateful # 0 THEN Marked(stk) ELSE stk
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

(* :12311-12314; fr_envref (:20239) calls it from compiled code, which it
   leaves meanwhile. *)
ForceBegin ==
    /\ EvalIs("bind")
    /\ ~Holds(ctl.e.x)
    /\ LET b == ctl.e.x
           perm == b \in PermBindings IN
       /\ stk' = Append(stk, [f |-> "force", b |-> b, rd |-> FALSE, mv |-> FALSE,
                              arena |-> reg.arena, fast |-> reg.fast])
       /\ reg' = [reg EXCEPT !.arena = IF perm /\ @ # "scr" THEN "perm" ELSE @,   \* keeping(), :1342
                             !.fast = FALSE]
       /\ ctl' = Eval(BodyOf[b])
       /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* :12315-12326 *)
ForceEnd ==
    /\ ctl.m = "ret"
    /\ TopIs("force")
    /\ LET fr == Top
           b == fr.b
           perm == b \in PermBindings
           mine == perm = (reg.arena = "perm")                 \* :12315
           stateless == ~fr.rd                                 \* :12317
           current == ~fr.mv /\ reg.shifted = 0 /\ reg.cur # Nil   \* :12318
           keeps == perm \/ reg.genInit                        \* :12321
       IN
       /\ bind' = IF ~mine THEN bind
                  ELSE IF stateless
                  THEN [bind EXCEPT ![b].v = ctl.a, ![b].stateful = 0]
                  ELSE IF current
                  THEN [bind EXCEPT ![b].v = ctl.a, ![b].stateful = 1,
                                    ![b].has = keeps,
                                    ![b].state = IF keeps THEN CellsAt(reg.cur) ELSE NoCells]
                  ELSE bind
       /\ stk' = IF mine THEN HeldBy(Pop, bind[b].at) ELSE Pop   \* :12316
       /\ reg' = [reg EXCEPT !.arena = fr.arena, !.fast = fr.fast]
       /\ ctl' = ctl
       /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, cache, phase>>

-----------------------------------------------------------------------------
(* Reading a variable. *)

(* decl_value, :12583-12594. "new" is x + 0 and makes a value where the
   evaluation is. An unassigned variable is an error, which this module only
   takes where EvalError says so: ReadBegin starts no read that would meet
   one, compiled code apart. *)
DeclValue ==
    /\ ctl.m = "eval" /\ ctl.e.op \in {"var", "new"}
    /\ ~reg.fast
    /\ CellsAt(reg.cur)[ctl.e.x] # 0
    /\ LET a == CellsAt(reg.cur)[ctl.e.x] IN
       /\ IF ctl.e.op = "var"
          THEN mem' = mem /\ ctl' = Ret(a)
          ELSE /\ mem' = AllocIn(mem, reg.arena, [k |-> "val", v |-> Deref(a)])
               /\ ctl' = Ret(NextAddr(mem, reg.arena))
       /\ stk' = Marked(stk)
       /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind, cache, phase>>

(* fr_var, :20237: compiled code reads the state and counts nothing (CR-1).
   NULL, unassigned, is no answer. *)
FrVar ==
    /\ ctl.m = "eval" /\ ctl.e.op \in {"var", "new"}
    /\ reg.fast
    /\ LET a == CellsAt(reg.cur)[ctl.e.x] IN
       IF ctl.e.op = "var" \/ a = 0
       THEN mem' = mem /\ ctl' = Ret(a)
       ELSE /\ mem' = AllocIn(mem, reg.arena, [k |-> "val", v |-> Deref(a)])
            /\ ctl' = Ret(NextAddr(mem, reg.arena))
    /\ obs' = NoObs
    /\ stk' = IF "fast" \in Repairs THEN Marked(stk) ELSE stk
    /\ UNCHANGED <<arr, reg, bind, cache, phase>>

EvConst ==
    /\ EvalIs("const")
    /\ ctl' = Ret(StaticOf(0))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, stk, phase>>

-----------------------------------------------------------------------------
(* Closures: a function kept as its definition. *)

(* made_in(), :12052-12062. NULL where the function is made to be applied at
   once in the state it is made in. *)
MadeIn ==
    IF ~Simulating /\ reg.shifted = 0 /\ (reg.keep \/ (reg.cur = Nil /\ reg.next = Nil))
    THEN [has |-> FALSE, cur |-> NoCells, next |-> NoCells, hasCur |-> FALSE,
          hasNext |-> FALSE, level |-> 0]
    ELSE [has |-> TRUE, cur |-> CellsAt(reg.cur), next |-> CellsAt(reg.next),
          hasCur |-> reg.cur # Nil, hasNext |-> reg.next # Nil, level |-> reg.level]

(* ev_fcn, :13726-13730, and mk_lambda, :12080-12095: evaluating the
   constructor reads no variable. *)
MkLambda ==
    /\ EvalIs("fcn")
    /\ reg.keep \/ InfiniteDomain
    /\ LET m == MadeIn IN
       mem' = AllocIn(mem, reg.arena,
                      [k |-> "clo", e |-> ctl.e.e, has |-> m.has, cur |-> m.cur, next |-> m.next,
                       hasCur |-> m.hasCur, hasNext |-> m.hasNext, level |-> m.level,
                       keep |-> reg.keep, perm |-> reg.arena = "perm"])
    /\ ctl' = Ret(NextAddr(mem, reg.arena))
    /\ stk' = IF "closure" \in Repairs THEN MarkedFor(ctl.e.e, stk) ELSE stk
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind, cache, phase>>

(* fcn_in_full, :12856-12878: every value computed at once *)
FcnInFull ==
    /\ EvalIs("fcn")
    /\ ~(reg.keep \/ InfiniteDomain)
    /\ stk' = Append(stk, [f |-> "full"])
    /\ ctl' = Eval(ctl.e.e)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

FcnInFullEnd ==
    /\ ctl.m = "ret" /\ TopIs("full")
    /\ mem' = AllocIn(mem, reg.arena, [k |-> "fcn", v |-> ctl.a])
    /\ ctl' = Ret(NextAddr(mem, reg.arena))
    /\ stk' = Pop
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind, cache, phase>>

(* made_here and made_elsewhere, :12065-12080: whether closure cell c is read
   in other states than it was made in, by the addresses of their values *)
MadeElsewhere(c) ==
    /\ c.has
    /\ "inplace" \notin Repairs
    /\ ~ /\ c.level = reg.level
         /\ c.hasCur = (reg.cur # Nil)
         /\ c.hasCur => c.cur = CellsAt(reg.cur)
         /\ c.hasNext = (reg.next # Nil)
         /\ c.hasNext => c.next = CellsAt(reg.next)

(* apply_parts, :13736-13758: the function is evaluated with keep_lazy set *)
ApplyParts ==
    /\ ctl.m = "eval" /\ ctl.e.op \in {"app", "lit"} /\ ~reg.fast
    /\ stk' = Append(stk, [f |-> "parts", keep |-> reg.keep])
    /\ reg' = [reg EXCEPT !.keep = TRUE]
    /\ ctl' = Eval(IF ctl.e.op = "app" THEN Bnd(ctl.e.x) ELSE Fcn(ctl.e.e))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* fr_interp, :20964: what compiled code leaves to the interpreter, here a
   function applied where it is written, or a LET's (:21667-21668) *)
FastInterp ==
    /\ ctl.m = "eval" /\ ctl.e.op \in {"app", "lit"} /\ reg.fast
    /\ stk' = Append(stk, [f |-> "interp"])
    /\ reg' = [reg EXCEPT !.fast = FALSE]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

FastInterpEnd ==
    /\ ctl.m = "ret" /\ TopIs("interp")
    /\ stk' = Pop
    /\ reg' = [reg EXCEPT !.fast = TRUE]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* fr_apply, :20389: an operator's argument applied. keep_lazy is not set, so
   the argument is written out if it is not infinite. *)
FastApply ==
    /\ EvalIs("app") /\ reg.fast
    /\ stk' = Append(stk, [f |-> "fapply"])
    /\ ctl' = Eval(Bnd(ctl.e.x))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

FastApplyEnd ==
    /\ ctl.m = "ret" /\ TopIs("fapply")
    /\ stk' = Pop
    /\ ctl' = IF Cell(ctl.a).k = "clo" THEN Apply(ctl.a) ELSE Ret(Cell(ctl.a).v)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

ApplyPartsEnd ==       \* :13746, then fcn_apply, :3131-3135
    /\ ctl.m = "ret" /\ TopIs("parts")
    /\ stk' = Pop
    /\ reg' = [reg EXCEPT !.keep = Top.keep]
    /\ ctl' = IF Cell(ctl.a).k = "clo" THEN Apply(ctl.a) ELSE Ret(Cell(ctl.a).v)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* :12118: f, value_frees, depth, the addresses of the two arrays (not what
   they hold) and keep_lazy; then the regions closed below its depth. An
   entry void by value_frees or a close is taken out where that happens. *)
MemoOf(f) == {m \in cache.memo : /\ m.f = f
                                 /\ m.depth <= NRegions
                                 /\ m.cur = reg.cur /\ m.next = reg.next
                                 /\ m.keep = reg.keep}

(* What lambda_apply would compute now, in the states it would read: a hit is
   wrong only if it differs from that. Reading the wrong states is another
   matter, which ReadIsDenotation judges. *)
Recomputed(f) == LET c == Cell(f) IN
                 IF MadeElsewhere(c) THEN Den(c.e, c.cur, c.next) ELSE DenNow(c.e)

LambdaMemoHit ==       \* :12121, which counts no read
    /\ ctl.m = "apply"
    /\ Compiled
    /\ \E m \in MemoOf(ctl.a) :
         /\ ctl' = Ret(m.v)
         /\ obs' = IF LiveAddr(m.v) THEN Saw("lambda_memo", Deref(m.v), Recomputed(ctl.a))
                                    ELSE Saw("lambda_memo", -2, 0)
    /\ stk' = IF "memo" \in Repairs THEN MarkedFor(Cell(ctl.a).e, stk) ELSE stk
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

LambdaApply ==         \* :12127-12141
    /\ ctl.m = "apply"
    /\ ~Compiled \/ MemoOf(ctl.a) = {}
    /\ LET c == Cell(ctl.a)
           away == MadeElsewhere(c) IN
       /\ stk' = Append(stk, [f |-> "lambda", clo |-> ctl.a, cur |-> reg.cur, next |-> reg.next,
                              level |-> reg.level, shifted |-> reg.shifted, fast |-> reg.fast])
       /\ reg' = IF ~away THEN reg
                 ELSE [reg EXCEPT !.cur = IF c.hasCur THEN Made(ctl.a) ELSE Nil,
                                  !.next = IF c.hasNext THEN MadeN(ctl.a) ELSE Nil,
                                  !.level = c.level,
                                  !.shifted = @ + 1]
    /\ ctl' = Body(ctl.a)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* lambda_body and lambda_fast, :12164-12173 and :21439-21461: compiled where
   it can be, with a handler of its own *)
LambdaFast ==
    /\ ctl.m = "body"
    /\ Compiled /\ ~reg.keep /\ reg.cur # Nil
    /\ stk' = Append(stk, [f |-> "lamfast", clo |-> ctl.a, saved |-> reg])
    /\ reg' = [reg EXCEPT !.fast = TRUE]
    /\ ctl' = Eval(Cell(ctl.a).e)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

LambdaFastEnd ==       \* no answer: the interpreter finds it
    /\ ctl.m = "ret" /\ TopIs("lamfast")
    /\ stk' = Pop
    /\ reg' = IF ctl.a # 0 THEN Top.saved ELSE [Top.saved EXCEPT !.fast = FALSE]
    /\ ctl' = IF ctl.a # 0 THEN ctl ELSE Eval(Cell(Top.clo).e)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

(* lambda_fast answers NULL before it begins for a function made where a name
   is bound, unless it is a function definition's (:21443), and for a body
   fast_fcn cannot compile. That is the expression's matter: here any may be
   interpreted. *)
LambdaInterp ==
    /\ ctl.m = "body"
    /\ ctl' = Eval(Cell(ctl.a).e)
    /\ reg' = [reg EXCEPT !.fast = FALSE]
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, stk, phase>>

LambdaEnd ==           \* :12135-12146
    /\ ctl.m = "ret" /\ TopIs("lambda")
    /\ LET fr == Top
           r == [reg EXCEPT !.cur = fr.cur, !.next = fr.next, !.level = fr.level,
                            !.shifted = fr.shifted, !.fast = fr.fast] IN
       /\ reg' = r
       /\ stk' = Pop
       /\ cache' = IF ~Compiled THEN cache
                   ELSE [cache EXCEPT !.memo =
                          {m \in @ : m.f # fr.clo} \cup
                          {[f |-> fr.clo, v |-> ctl.a, cur |-> r.cur, next |-> r.next,
                            keep |-> r.keep, depth |-> NRegions]}]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

(* A function used whole: compared, fingerprinted or printed. It becomes in
   place the function it is, where the arenas allow (realize_lambda,
   :12183-12203; may_keep, :1349). *)
WholeBegin ==
    /\ EvalIs("whole")
    /\ stk' = Append(stk, [f |-> "whole"])
    /\ ctl' = Eval(Bnd(ctl.e.x))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

WholeIsMade ==         \* already a function written out
    /\ ctl.m = "ret" /\ TopIs("whole")
    /\ Cell(ctl.a).k # "clo"
    /\ stk' = Pop
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

RealizeLambda ==
    /\ ctl.m = "ret" /\ TopIs("whole")
    /\ Cell(ctl.a).k = "clo"
    /\ stk' = [stk EXCEPT ![Len(stk)] = [f |-> "realize", clo |-> ctl.a, keep |-> reg.keep]]
    /\ reg' = [reg EXCEPT !.keep = Cell(ctl.a).keep]
    /\ ctl' = Apply(ctl.a)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

RealizeLambdaEnd ==
    /\ ctl.m = "ret" /\ TopIs("realize")
    /\ LET fr == Top
           a == fr.clo
           mayKeep == ~(Cell(a).perm /\ reg.arena # "perm")
           g == [k |-> "fcn", v |-> ctl.a] IN
       /\ reg' = [reg EXCEPT !.keep = fr.keep]
       /\ IF mayKeep                                            \* *f = *g, :12201
          THEN /\ mem' = IF a > 0 THEN [mem EXCEPT !.scr[a] = g] ELSE [mem EXCEPT !.perm[-a] = g]
               /\ stk' = HeldBy(Pop, a)
               /\ ctl' = Ret(a)
          ELSE /\ mem' = AllocIn(mem, reg.arena, g)
               /\ stk' = Pop
               /\ ctl' = Ret(NextAddr(mem, reg.arena))
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, bind, cache, phase>>

-----------------------------------------------------------------------------
(* Primes: eval_primed_in, :13553-13567, and fast_primed, :20537-20545 *)

PrimedReg == [reg EXCEPT !.cur = reg.next, !.next = Nil,
                         !.level = @ + 1, !.shifted = @ + 1]

(* The interpreter's prime does not move fast_stamp, where fast_primed does
   (:20541): what fr_kept kept unprimed is still current for lambda_fast
   under the prime. repro/model-1 *)
EvalPrimed ==
    /\ EvalIs("prime") /\ ~reg.fast
    /\ stk' = Append(stk, [f |-> "prime", cur |-> reg.cur, next |-> reg.next, level |-> reg.level])
    /\ reg' = PrimedReg
    /\ cache' = IF "prime" \in Repairs THEN Stamped(cache) ELSE cache
    /\ ctl' = Eval(ctl.e.e)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

EvalPrimedEnd ==
    /\ ctl.m = "ret" /\ TopIs("prime")
    /\ stk' = Pop
    /\ reg' = [reg EXCEPT !.cur = Top.cur, !.next = Top.next, !.level = Top.level,
                          !.shifted = @ - 1]
    /\ cache' = IF "prime" \in Repairs THEN Stamped(cache) ELSE cache
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

FastPrimed ==
    /\ EvalIs("prime") /\ reg.fast
    /\ IF reg.next = Nil \/ \E x \in Vars : CellsAt(reg.next)[x] = 0
       THEN ctl' = Ret(0) /\ UNCHANGED <<stk, reg, cache>>          \* :20538-20539
       ELSE /\ stk' = Append(stk, [f |-> "fprime", cur |-> reg.cur, next |-> reg.next,
                                   level |-> reg.level])
            /\ reg' = PrimedReg
            /\ cache' = Stamped(cache)                               \* :20541
            /\ ctl' = Eval(ctl.e.e)
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

FastPrimedEnd ==       \* :20543; skipped by an error's siglongjmp
    /\ ctl.m = "ret" /\ TopIs("fprime")
    /\ stk' = Pop
    /\ reg' = [reg EXCEPT !.cur = Top.cur, !.next = Top.next, !.level = Top.level,
                          !.shifted = @ - 1]
    /\ cache' = Stamped(cache)
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

-----------------------------------------------------------------------------
(* A definition of state level: state_def, :14211-14231 *)

DefBypass == reg.shifted > 1 \/ reg.genInit \/ reg.cur = Nil \/ reg.arena # "scr"
             \/ Coverage \/ reg.keep

SlotHit(s) == s.ok /\ s.state = CellsAt(reg.cur)      \* resets, then by address

HitObs(kind, a, e) == IF LiveAddr(a) THEN Saw(kind, Deref(a), DenNow(e)) ELSE Saw(kind, -2, 0)

StateDefHit ==         \* :14219-14223, counted as a read
    /\ EvalIs("def") /\ ~reg.fast /\ ~DefBypass
    /\ SlotHit(cache.def[ctl.e.x][reg.shifted])
    /\ LET v == cache.def[ctl.e.x][reg.shifted].v IN
       /\ ctl' = Ret(v)
       /\ obs' = HitObs("state_def", v, ctl.e)
    /\ stk' = Marked(stk)
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

StateDefMiss ==
    /\ EvalIs("def") /\ ~reg.fast
    /\ IF DefBypass THEN stk' = stk                              \* :14214-14215
       ELSE /\ ~SlotHit(cache.def[ctl.e.x][reg.shifted])
            /\ stk' = Append(stk, [f |-> "def", x |-> ctl.e.x])
    /\ ctl' = Eval(New(ctl.e.x))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

StateDefEnd ==         \* :14226-14230
    /\ ctl.m = "ret" /\ TopIs("def")
    /\ stk' = HeldBy(Pop, 0)
    /\ cache' = [cache EXCEPT !.def[Top.x][reg.shifted] =
                   [ok |-> TRUE, state |-> CellsAt(reg.cur), v |-> ctl.a]]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, phase>>

(* The same definition in compiled code: fr_kept, :20471-20478. It keeps
   TRUEV or FALSEV, which are lasting. *)
FrKeptHit ==
    /\ EvalIs("def") /\ reg.fast /\ cache.fr[ctl.e.x].ok
    /\ LET v == cache.fr[ctl.e.x].v IN
       IF v = -1 THEN ctl' = Ret(0) /\ obs' = NoObs
       ELSE ctl' = Ret(StaticOf(v)) /\ obs' = Saw("fr_kept", v, DenNow(ctl.e))
    /\ stk' = IF "fast" \in Repairs THEN Marked(stk) ELSE stk
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

FrKeptMiss ==
    /\ EvalIs("def") /\ reg.fast /\ ~cache.fr[ctl.e.x].ok
    /\ stk' = Append(stk, [f |-> "frkept", x |-> ctl.e.x])
    /\ ctl' = Eval(Var(ctl.e.x))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

FrKeptEnd ==
    /\ ctl.m = "ret" /\ TopIs("frkept")
    /\ stk' = Pop
    /\ IF ctl.a = 0 THEN ctl' = ctl /\ cache' = cache
       ELSE /\ ctl' = Ret(StaticOf(Deref(ctl.a)))
            /\ cache' = [cache EXCEPT !.fr[Top.x] = [ok |-> TRUE, v |-> Deref(ctl.a)]]
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, phase>>

-----------------------------------------------------------------------------
(* An instance's substitution, substitution_value, :12488-12539. holder is
   the instance's definition (no context). subst_memos, keyed by the
   successor's fingerprint, is not modeled: a fingerprint is its content. *)

SubBypass == reg.shifted > 1 \/ reg.genInit \/ reg.cur = Nil \/ reg.arena # "scr"

SubstitutionHit ==     \* :12507-12511
    /\ EvalIs("sub") /\ ~SubBypass
    /\ SlotHit(cache.sub[ctl.e.x][reg.shifted])
    /\ LET v == cache.sub[ctl.e.x][reg.shifted].v IN
       /\ ctl' = Ret(v)
       /\ obs' = HitObs("substitution", v, ctl.e)
    /\ stk' = Marked(stk)
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

SubstitutionMiss ==    \* :12523-12528: compiled first, between two stamps
    /\ EvalIs("sub")
    /\ IF SubBypass THEN stk' = stk /\ reg' = reg /\ cache' = cache
       ELSE /\ ~SlotHit(cache.sub[ctl.e.x][reg.shifted])
            /\ stk' = Append(stk, [f |-> "sub", x |-> ctl.e.x, try |-> Compiled, saved |-> reg])
            /\ reg' = [reg EXCEPT !.fast = Compiled]
            /\ cache' = IF Compiled THEN Stamped(cache) ELSE cache
    /\ ctl' = Eval(New(ctl.e.x))
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

SubstitutionEnd ==
    /\ ctl.m = "ret" /\ TopIs("sub")
    /\ reg' = IF ctl.a = 0 THEN [Top.saved EXCEPT !.fast = FALSE] ELSE Top.saved
    /\ IF ctl.a = 0                                    \* compiled code has none: eval
       THEN /\ stk' = [stk EXCEPT ![Len(stk)].try = FALSE]       \* reg.fast is off again
            /\ ctl' = Eval(New(Top.x))
            /\ cache' = Stamped(cache)
       ELSE /\ stk' = HeldBy(Pop, 0)                   \* :12538
            /\ ctl' = ctl
            /\ cache' = [(IF Top.try THEN Stamped(cache) ELSE cache) EXCEPT
                           !.sub[Top.x][reg.shifted] = [ok |-> TRUE, state |-> CellsAt(reg.cur), v |-> ctl.a]]
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

-----------------------------------------------------------------------------
(* Formulas: a sequence of reads, by the compiled form first or by the
   interpreter. The specification decides which reads; here any does. *)

TopLevel == ctl.m = "top" /\ phase # "dead"     \* a reported error ends the run
Tries == {i \in 1..Len(stk) : stk[i].f = "try"}

(* What compiled formulas are made of here *)
RECURSIVE FastForm(_)
FastForm(e) == \/ e.op \in {"var", "def", "sub", "bind", "lit", "app"}
               \/ e.op = "prime" /\ FastForm(e.e)

WellFormed(e) ==       \* functions applied or used whole, others read
    LET r == IF e.op = "prime" THEN e.e ELSE e IN
    /\ r.op \in {"app", "whole"} => IsFcn(r.x)
    /\ r.op = "whole" => ~InfiniteDomain
    /\ r.op = "bind" => ~IsFcn(r.x)

Playing == TopIs("replay")

BeginRead(e, s) ==
    /\ stk' = Append(s, [f |-> "obs", e |-> e, want |-> DenNow(e)])
    /\ ctl' = Eval(e)
    /\ obs' = NoObs

ReadBegin(e) ==
    /\ TopLevel /\ ~Playing /\ phase # "idle"
    /\ WellFormed(e)
    /\ reg.fast => FastForm(e)
    /\ DenNow(e) # -1
    /\ (LET r == IF e.op = "prime" THEN e.e ELSE e IN
        r.op \in {"bind", "app", "whole"} => bind[r.x].at # 0)      \* in scope
    /\ BeginRead(e, stk)
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

(* region_close, :389-402: what it made is freed, region_closes moves at its
   depth, scratch_resets does not. s without its last frame, the region, and
   then more *)
Voided(c) == IF "error" \in Repairs THEN Stamped(c) ELSE c   \* a formula left
CloseTop(s, more) ==
    LET r == s[Len(s)]
        rest == SubSeq(s, 1, Len(s) - 1)
        c == IF r.kind = "holds" THEN Voided(cache) ELSE cache IN
    /\ stk' = rest \o more
    /\ IF r.kept THEN mem' = mem /\ cache' = c
       ELSE /\ mem' = [mem EXCEPT !.scr = SubSeq(@, 1, r.mark)]
            /\ cache' = [c EXCEPT !.memo = {m \in @ : m.depth <= Cardinality(Regions(rest))},
                            !.fp = IF "region" \in Repairs THEN NoCache.fp ELSE @]

(* Compiled code is left: s, and then more. fast_holds closes its region
   last (:21914), after an error too. *)
InHoldsRegion(s) == s # <<>> /\ s[Len(s)].f = "region" /\ s[Len(s)].kind = "holds"
LeaveFast(s, more) ==
    IF InHoldsRegion(s) THEN CloseTop(s, more)
    ELSE stk' = s \o more /\ mem' = mem /\ cache' = Voided(cache)

(* A value returned to the formula that reads it. *)
ReadEnd ==
    /\ ctl.m = "ret" /\ TopIs("obs")
    /\ LET e == Top.e
           s == Pop IN
       IF ctl.a = 0
       THEN \* compiled code cannot tell: fast_holds and fast_formula return,
            \* and the interpreter takes the formula from its start
            LET i == CHOOSE i \in Tries : \A j \in Tries : j <= i IN
            /\ reg' = stk[i].saved
            /\ LeaveFast(SubSeq(s, 1, i - 1),
                         <<[f |-> "replay", left |-> Append(stk[i].script, e), err |-> FALSE]>>)
            /\ obs' = NoObs
       ELSE /\ reg' = reg
            /\ stk' = [i \in 1..Len(s) |->
                         IF i = Len(s) /\ s[i].f = "try" THEN [s[i] EXCEPT !.script = Append(@, e)] ELSE s[i]]
            /\ obs' = IF LiveAddr(ctl.a) THEN Saw("read", Deref(ctl.a), Top.want)
                                         ELSE Saw("read", -2, Top.want)
            /\ UNCHANGED <<mem, cache>>
    /\ ctl' = ToTop
    /\ UNCHANGED <<arr, bind, phase>>

(* fast_holds (:21888), fast_formula (:21955) and the rest: eval_save, a
   handler, then compiled code. While Init is generated only fast_holds runs,
   for check_list (:26442): the others refuse gen_init (:12491, :21999). It
   runs in a region of its own (:21894). *)
InList == TopIs("check") /\ Top.list
FastBegin ==
    /\ TopLevel /\ ~Playing /\ phase # "idle"
    /\ Compiled /\ ~reg.fast /\ (reg.genInit => InList)
    /\ LET opens == InList /\ reg.arena = "scr"                  \* :384
           s == IF ~opens THEN stk
                ELSE Append(stk, [f |-> "region", kind |-> "holds", mark |-> Len(mem.scr), kept |-> FALSE]) IN
       stk' = Append(s, [f |-> "try", saved |-> reg, script |-> <<>>, nregions |-> Cardinality(Regions(s))])
    /\ reg' = [reg EXCEPT !.fast = TRUE]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, cache, phase>>

FastEnd ==
    /\ TopLevel /\ TopIs("try") /\ Top.script # <<>>
    /\ LeaveFast(Pop, <<>>)
    /\ reg' = Top.saved
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, bind, phase>>

(* An evaluation error in compiled code: siglongjmp to the handler, then
   eval_restore (:16349-16358). What it kept stays, and so does fast_stamp,
   which EvalState has not. The interpreter then evaluates the same formula
   and meets the same error, which ends the run. The error is in the
   expression being evaluated, or after the last one read. lambda_fast and
   fast_value have handlers of their own: an error in them is met again by the
   interpreter. *)
EvalError ==
    /\ Tries # {}
    /\ ctl.m \in {"ret", "top"}
    /\ LET i == CHOOSE i \in Tries : \A j \in Tries : j <= i IN
       /\ \A j \in (i + 1)..Len(stk) :
                stk[j].f \in {"obs", "fprime", "interp", "fapply", "parts", "lambda", "force", "prime", "def"}
       /\ LeaveFast(SubSeq(stk, 1, i - 1),
                    <<[f |-> "replay", left |-> stk[i].script, err |-> TRUE]>>)
       /\ reg' = stk[i].saved
       /\ obs' = [kind |-> "abort", ok |-> NRegions = stk[i].nregions, got |-> 0, want |-> 0]
    /\ ctl' = ToTop
    /\ UNCHANGED <<arr, bind, phase>>

(* The interpreter on the formula compiled code gave up. *)
ReplayRead ==
    /\ TopLevel /\ Playing /\ Top.left # <<>>
    /\ BeginRead(Head(Top.left), [stk EXCEPT ![Len(stk)].left = Tail(@)])
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

ReplayEnd ==
    /\ TopLevel /\ Playing /\ Top.left = <<>>
    /\ stk' = Pop
    /\ phase' = IF Top.err THEN "dead" ELSE phase       \* the error, reported
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache>>

(* let_env, or a call's mk_arg: the bindings are thunks (:12205-12210) *)
LetEnter ==
    /\ TopLevel /\ ~Playing /\ ~reg.fast /\ phase # "idle"
    /\ \A b \in Bindings \ PermBindings : bind[b].at = 0
    /\ Bindings \ PermBindings # {}
    /\ LET a == NextAddr(mem, reg.arena) IN          \* one cell for them all
       /\ mem' = AllocIn(mem, reg.arena, [k |-> "env"])
       /\ bind' = [b \in Bindings |-> IF b \in PermBindings THEN bind[b] ELSE NoBind(a)]
    /\ stk' = Append(stk, [f |-> "let"])
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, cache, phase>>

LetExit ==
    /\ TopLevel /\ TopIs("let")
    /\ stk' = Pop
    /\ bind' = [b \in Bindings |-> IF b \in PermBindings THEN bind[b] ELSE NoBind(0)]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, cache, phase>>

-----------------------------------------------------------------------------
(* Generation: one array holds the state being made, assigned in place *)

Target == IF phase = "live" THEN "st" ELSE "succ"
Generating == \A i \in 1..Len(stk) : stk[i].f \in {"let", "assign", "region"} /\
                                     (stk[i].f = "region" => stk[i].kind # "quant")

GenAssign(x, v) ==     \* gen_assign, :16648-16653
    /\ TopLevel /\ ~reg.fast /\ phase \in {"init", "next", "live"} /\ Generating
    /\ arr[Target][x] = 0
    /\ mem' = AllocIn(mem, reg.arena, [k |-> "val", v |-> v])
    /\ arr' = [arr EXCEPT ![Target][x] = NextAddr(mem, reg.arena)]
    /\ stk' = Append(stk, [f |-> "assign", x |-> x])
    /\ cache' = IF "assign" \in Repairs THEN Stamped(cache) ELSE cache
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<reg, bind, phase>>

GenUnassign ==
    /\ TopLevel /\ TopIs("assign")
    /\ arr' = [arr EXCEPT ![Target][Top.x] = 0]
    /\ stk' = Pop
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, reg, bind, cache, phase>>

(* subset_bind_fn (:12673), quant_holds (:12752) *)
RegionOpen(kind) ==
    /\ TopLevel /\ ~Playing /\ ~reg.fast
    /\ phase \in {"init", "next", "live"}
    /\ kind = "bind" => Generating
    /\ reg.arena = "scr"                              \* :384
    /\ stk' = Append(stk, [f |-> "region", kind |-> kind, mark |-> Len(mem.scr), kept |-> FALSE])
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

RegionClose ==
    /\ TopLevel /\ TopIs("region") /\ Top.kind # "live"
    /\ CloseTop(stk, <<>>)
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind, phase>>

-----------------------------------------------------------------------------
(* A state emitted: init_emit (:26750) and next_emit (:27075) copy it and
   check it, inside the generation that made it *)

Complete(a) == \A x \in Vars : arr[a][x] # 0

Emit ==
    /\ TopLevel /\ phase \in {"init", "next"} /\ Generating /\ Complete("succ")
    /\ arr' = [arr EXCEPT !.st = arr.succ]
    /\ stk' = Append(EmitKept(stk), [f |-> "emit", bind |-> bind])
    /\ bind' = [b \in Bindings |-> IF b \in PermBindings THEN bind[b] ELSE NoBind(0)]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, reg, cache, phase>>

EmitEnd ==
    /\ TopLevel /\ TopIs("emit")
    /\ stk' = Pop
    /\ bind' = [b \in Bindings |-> IF b \in PermBindings THEN bind[b] ELSE Top.bind[b]]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, cache, phase>>

(* check_list, :26427-26459: invariants and constraints *)
CheckList ==
    /\ TopLevel /\ TopIs("emit")
    /\ stk' = Append(stk, [f |-> "check", saved |-> reg, list |-> TRUE])
    /\ reg' = [reg EXCEPT !.cur = At("st"), !.level = @ + 1]
    /\ cache' = Stamped(cache)
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

(* check_actions, :26461-26481: action constraints and action properties *)
CheckActions ==
    /\ TopLevel /\ TopIs("emit") /\ phase = "next"
    /\ stk' = Append(stk, [f |-> "check", saved |-> reg, list |-> FALSE])
    /\ reg' = [reg EXCEPT !.next = At("st")]
    /\ cache' = Stamped(cache)
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

CheckEnd ==
    /\ TopLevel /\ TopIs("check")
    /\ stk' = Pop
    /\ reg' = Top.saved
    /\ cache' = Stamped(cache)
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, bind, phase>>

(* fingerprint, :19005-19045, under symmetry: each variable's hashes are
   those kept if its value is at the address the last was, since the last
   scratch reset. A region closing is not asked. real_successors takes it of
   each successor it found, once all are generated (:34201). *)
LiveFound == phase = "live" /\ Len(stk) = 1 /\ reg.cur = Nil
ToHash == IF TopIs("emit") THEN arr.st ELSE Top.found[Top.k + 1]
Fingerprint ==
    /\ TopLevel
    /\ \/ TopIs("emit")
       \/ LiveFound /\ Top.k < Len(Top.found)
    /\ LET st == ToHash
           hit(x) == cache.fp[x].ok /\ cache.fp[x].addr = st[x]
           want == [x \in Vars |-> Deref(st[x])]
           h == [x \in Vars |-> IF hit(x) THEN cache.fp[x].h ELSE want[x]] IN
       /\ cache' = [cache EXCEPT !.fp = [x \in Vars |-> [ok |-> TRUE, addr |-> st[x], h |-> h[x]]]]
       /\ obs' = [kind |-> "fp_last", ok |-> h = want, got |-> h, want |-> want]
    /\ stk' = IF LiveFound THEN [stk EXCEPT ![1].k = @ + 1] ELSE stk
    /\ ctl' = ctl
    /\ UNCHANGED <<mem, arr, reg, bind, phase>>

-----------------------------------------------------------------------------
(* The search's loop *)

Idle == phase = "idle" /\ stk = <<>> /\ TopLevel

(* expand_one, :28231-28258: the state decoded, its successor empty. A
   simulation goes on from the initial state itself (:31413). *)
ExpandOne(vals) ==
    /\ Idle /\ arr.dec = NoCells
    /\ LET n == Len(mem.scr)
           order == CHOOSE s \in [1..Cardinality(Vars) -> Vars] : \A i, j \in DOMAIN s : s[i] = s[j] => i = j
           pos(x) == CHOOSE i \in DOMAIN order : order[i] = x IN
       IF Simulating
       THEN /\ arr.st # NoCells
            /\ arr' = [arr EXCEPT !.exp = arr.st, !.succ = NoCells]
            /\ vals = [x \in Vars |-> Deref(arr.st[x])]
            /\ mem' = mem
       ELSE /\ mem' = [mem EXCEPT !.scr = @ \o [i \in 1..Cardinality(Vars) |-> [k |-> "val", v |-> vals[order[i]]]]]
            /\ arr' = [arr EXCEPT !.exp = [x \in Vars |-> n + pos(x)], !.succ = NoCells]
    /\ reg' = [reg EXCEPT !.cur = At("exp"), !.next = At("succ"), !.level = 0, !.genInit = FALSE,
                          !.arena = "scr"]
    /\ cache' = Stamped(cache)                        \* :28240
    /\ phase' = "next"
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<bind, stk>>

(* arena_reset(&scratch_arena), :28302 and :30763: at the end of a state's
   expansion and of the initial states *)
ArenaReset ==
    /\ phase \in {"init", "next"} /\ stk = <<>> /\ TopLevel
    /\ mem' = [mem EXCEPT !.scr = <<>>]
    /\ cache' = Dropped(cache)
    /\ arr' = [arr EXCEPT !.exp = NoCells, !.succ = NoCells,
                          !.st = IF Simulating /\ phase = "init" THEN @ ELSE NoCells]
    /\ reg' = [reg EXCEPT !.cur = Nil, !.next = Nil, !.level = 0, !.genInit = FALSE]
    /\ phase' = "idle"
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<bind, stk>>

(* real_successors, :34187-34212: after the search, a state's successors made
   again in a region of the scratch arena, fingerprinted there and dropped. The
   state's own values are decoded_arena's, which nothing here resets. *)
RealSuccessors(vals) ==
    /\ Idle /\ ~Simulating
    /\ LET order == CHOOSE s \in [1..Cardinality(Vars) -> Vars] : \A i, j \in DOMAIN s : s[i] = s[j] => i = j
           pos(x) == CHOOSE i \in DOMAIN order : order[i] = x IN
       arr' = [arr EXCEPT !.dec = [x \in Vars |-> StaticOf(vals[x])], !.st = NoCells]
    /\ stk' = <<[f |-> "region", kind |-> "live", mark |-> Len(mem.scr), kept |-> FALSE,
                 found |-> <<>>, k |-> 0]>>
    /\ reg' = [reg EXCEPT !.cur = At("dec"), !.next = At("st"), !.arena = "scr"]
    /\ phase' = "live"
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, bind, cache>>

RealEmit ==            \* real_emit, :34162-34166
    /\ TopLevel /\ phase = "live" /\ Generating /\ Complete("st")
    /\ stk' = [EmitKept(stk) EXCEPT ![1].found = Append(@, arr.st)]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, arr, reg, bind, cache, phase>>

GeneratedAgain ==      \* :34184, the registers as before
    /\ TopLevel /\ phase = "live" /\ Len(stk) = 1 /\ reg.cur # Nil
    /\ reg' = [reg EXCEPT !.cur = Nil, !.next = Nil]
    /\ arr' = [arr EXCEPT !.st = NoCells]
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<mem, bind, cache, stk, phase>>

RealSuccessorsEnd ==   \* :34209-34212
    /\ TopLevel /\ LiveFound /\ Top.k = Len(Top.found)
    /\ CloseTop(stk, <<>>)
    /\ phase' = "idle"
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind>>

(* holds_in called from the permanent arena resets the scratch one after it
   (:34077): between two real_successors, where the tableau has an atom of a
   state to evaluate. *)
HoldsInReset ==
    /\ Idle /\ arr.dec # NoCells
    /\ mem' = [mem EXCEPT !.scr = <<>>]
    /\ cache' = Dropped(Stamped(cache))
    /\ ctl' = ctl
    /\ obs' = NoObs
    /\ UNCHANGED <<arr, reg, bind, stk, phase>>

-----------------------------------------------------------------------------
EvalInit ==
    /\ mem = [scr |-> <<>>,
              perm |-> Statics(MaxVal) \o (IF PermBindings = {} THEN <<>> ELSE <<[k |-> "env"]>>)]
    /\ arr = [a \in Arrays |-> NoCells]
    \* :30750-30757: cur_state = succ, gen_init, the scratch arena; or, in a
    \* simulation, sim_init_arena (:31339-31343)
    /\ reg = [cur |-> At("succ"), next |-> Nil, shifted |-> 0, level |-> 0, genInit |-> TRUE,
              keep |-> FALSE, fast |-> FALSE,
              arena |-> IF Simulating THEN "perm" ELSE "scr"]
    /\ bind = [b \in Bindings |-> NoBind(IF b \in PermBindings THEN -(MaxVal + 2) ELSE 0)]
    /\ cache = NoCache
    /\ ctl = ToTop
    /\ stk = <<>>
    /\ phase = "init"
    /\ obs = NoObs

(* Steps the code takes by itself once an evaluation has begun. *)
EvalStep ==
    \/ ForceHit \/ ForceBegin \/ ForceEnd
    \/ DeclValue \/ FrVar \/ EvConst
    \/ MkLambda \/ FcnInFull \/ FcnInFullEnd
    \/ ApplyParts \/ FastInterp \/ FastInterpEnd \/ FastApply \/ FastApplyEnd \/ ApplyPartsEnd
    \/ LambdaMemoHit \/ LambdaApply \/ LambdaFast \/ LambdaFastEnd \/ LambdaInterp \/ LambdaEnd
    \/ WholeBegin \/ WholeIsMade \/ RealizeLambda \/ RealizeLambdaEnd
    \/ EvalPrimed \/ EvalPrimedEnd \/ FastPrimed \/ FastPrimedEnd
    \/ StateDefHit \/ StateDefMiss \/ StateDefEnd
    \/ FrKeptHit \/ FrKeptMiss \/ FrKeptEnd
    \/ SubstitutionHit \/ SubstitutionMiss \/ SubstitutionEnd
    \/ ReadEnd \/ ReplayRead \/ ReplayEnd

(* Steps that end what the specification began. *)
UnwindStep ==
    \/ FastEnd \/ LetExit \/ GenUnassign \/ RegionClose \/ EmitEnd \/ CheckEnd
    \/ ArenaReset \/ GeneratedAgain \/ RealSuccessorsEnd

Forms ==               \* what a formula may read
    LET plain == {Var(x) : x \in Vars} \cup {Def(x) : x \in Vars} \cup {Sub(x) : x \in Vars}
                 \cup {Lit(Def(x)) : x \in Vars}
                 \cup {Bnd(b) : b \in Bindings} \cup {App(b) : b \in Bindings}
                 \cup {Whole(b) : b \in Bindings} IN
    plain \cup {Prime(e) : e \in plain}

EvalNext ==
    \/ EvalStep \/ UnwindStep
    \/ \E e \in Forms : ReadBegin(e)
    \/ FastBegin \/ EvalError \/ LetEnter
    \/ \E x \in Vars, v \in Vals : GenAssign(x, v)
    \/ \E k \in {"bind", "quant"} : RegionOpen(k)
    \/ Emit \/ CheckList \/ CheckActions \/ Fingerprint
    \/ \E s \in [Vars -> Vals] : ExpandOne(s) \/ RealSuccessors(s)
    \/ RealEmit \/ HoldsInReset

-----------------------------------------------------------------------------
(* Invariants *)

(* Scenario 1: each read gives what the expression means in the state read. *)
ReadIsDenotation == obs.kind = "read" => obs.ok

(* Scenario 1: a binding kept as stateless depends on no state. *)
KeptOnlyIfConstant ==
    \A b \in Bindings : (bind[b].v # 0 /\ bind[b].stateful = 0) => ~ReadsState(BodyOf[b])

(* Scenario 2: a hit is what computing it now would give. *)
CacheKinds == {"lambda_memo", "state_def", "substitution", "fr_kept", "fp_last"}
HitIsRecompute == obs.kind \in CacheKinds => obs.ok

(* Scenario 2, MC-3: a lasting binding that holds has the value it would be
   given now. *)
PermHoldIsRecompute ==
    \A b \in PermBindings :
        (TopLevel /\ Holds(b) /\ reg.cur # Nil /\ ~IsFcn(b) /\ DenNow(Bnd(b)) # -1 /\ LiveAddr(bind[b].v))
            => Deref(bind[b].v) = DenNow(Bnd(b))

(* Scenario 2: nothing live points into freed memory. An entry deeper than
   the regions open is not looked at by the code either. *)
CellLive(a) == a = 0 \/ (/\ LiveAddr(a)
                         /\ Cell(a).k = "fcn" => LiveAddr(Cell(a).v))
NoDanglingValue ==
    /\ \A b \in Bindings : bind[b].at # 0 => CellLive(bind[b].v)
    /\ \A x \in Vars, i \in 0..1 :
          /\ cache.def[x][i].ok => CellLive(cache.def[x][i].v)
          /\ cache.sub[x][i].ok => CellLive(cache.sub[x][i].v)
    /\ \A m \in cache.memo : CellLive(m.f) /\ CellLive(m.v)
    /\ \A a \in Arrays, x \in Vars : CellLive(arr[a][x])

(* § 3.3: after an error the registers and regions are the handler's. *)
AbortRestores ==
    /\ obs.kind = "abort" => obs.ok /\ ~reg.fast /\ reg.shifted = 0 /\ ~reg.keep
    /\ TopLevel /\ ~reg.fast => reg.shifted = 0 /\ ~reg.keep

(* Structure *)
EvalTypeOK ==
    /\ phase \in {"idle", "init", "next", "live", "dead"}
    /\ ctl.m \in {"top", "eval", "ret", "apply", "body"}
    /\ reg.shifted \in 0..3
    /\ reg.level \in 0..3
    /\ reg.arena \in {"scr", "perm"}
    /\ DOMAIN bind = Bindings

RegionsNest ==
    \A i, j \in Regions(stk) : i < j => stk[i].mark <= stk[j].mark

IdleIsClean ==
    phase = "idle" => /\ stk = <<>> /\ reg.shifted = 0 /\ ~reg.keep /\ ~reg.fast
                      /\ \A b \in Bindings \ PermBindings : bind[b].at = 0
=============================================================================
