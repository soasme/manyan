/* manyan: a TLA+ model checker. See docs/manual.md. */
#ifndef MANYAN_H
#define MANYAN_H

#include <stddef.h>
#include <stdint.h>

#define MANYAN_VERSION "0.40.3"

/* Exit statuses, as TLC reports them (docs/standards/tla2.md, 11.3). */
enum {
    MANYAN_OK = 0,
    MANYAN_ERROR_SYSTEM = 1,
    MANYAN_VIOLATION_ASSUMPTION = 10,
    MANYAN_VIOLATION_DEADLOCK = 11,
    MANYAN_VIOLATION_SAFETY = 12,
    MANYAN_VIOLATION_LIVENESS = 13,
    MANYAN_VIOLATION_ASSERT = 14,
    MANYAN_FAILURE_EVAL = 75,
    MANYAN_FAILURE_SAFETY_EVAL = 76,
    MANYAN_FAILURE_LIVENESS_EVAL = 77,
    MANYAN_FPSET_FULL = 123,   /* the fingerprint set full, under -fpstop or in a partition: no verdict. Not TLC's */
    MANYAN_TIMEOUT = 124,   /* out of the time ManyanOptions.timeout gave: no verdict. Not TLC's; timeout(1)'s */
    MANYAN_MEMORY = 125,    /* out of the memory ManyanOptions.memory gave: no verdict. Not TLC's */
    MANYAN_CANCELLED = 130, /* manyan_cancel stopped it: no verdict. Not TLC's; a shell's for SIGINT */
    MANYAN_ERROR_PARSE = 150,
    MANYAN_ERROR_CONFIG = 151,
    MANYAN_ERROR = 255
};

/* What a check found, as values (below): manyan_check fills it in where
   ManyanOptions.result points. The values live until the next check. */
typedef struct ManyanValue ManyanValue;
typedef struct {
    size_t length;                /* the states of the first counterexample TLC reports, 0 for none */
    ManyanValue *const *states;   /* each a record of the variables that have a value */
    ManyanValue *const *actions;  /* the step into each state, as TLCGet("action") gives it, the
                                     initial predicate's for the first; with a loop, actions[length] steps back */
    size_t loop;                  /* the state, from 1, the last steps back to: its own where it stutters; 0 for none */
    const char *const *violated;  /* the invariants and properties TLC names violated, NULL-terminated */
    int64_t generated, distinct, left, depth;   /* the counts TLC reports last, -1 where it reports none */
} ManyanResult;

/* TLC's -dump dot options, or'ed in ManyanOptions.dump_actions: steps labelled
   with their actions, coloured by action with a legend, the successors a
   constraint discards drawn too, and the graph copied to NAME_snapshot.dot. */
#define MANYAN_DUMP_ACTIONLABELS 1
#define MANYAN_DUMP_COLORIZE 2
#define MANYAN_DUMP_CONSTRAINED 4
#define MANYAN_DUMP_SNAPSHOT 8

typedef struct {
    const char *spec;    /* path of the root module, with or without .tla */
    const char *config;  /* path of the model configuration; NULL for SPEC.cfg */
    int check_deadlock;  /* 0 turns deadlock checking off, as -deadlock does */
    int lncheck_end;     /* check liveness once the search ends, but for finite counterexamples (-lncheck final) */
    const char *dump;    /* write the state graph in dot format to this file, or NULL */
    int dump_actions;    /* the dot dump's MANYAN_DUMP_* options (-dump dot,actionlabels,...); 1 is actionlabels */
    int dump_text;       /* write the dump's states as a trace prints them instead, as -dump FILE */
    int nowarning;       /* TLC's warnings off, as -nowarning */
    int difftrace;       /* print only what each step of a trace changes, as -difftrace */
    int view;            /* a trace shows each state as the VIEW's value, as -view */
    int keep_going;      /* report each violated invariant and action property, and go on (-continue) */
    int stack;           /* expressions nest and calls go at most this deep, then TLC's StackOverflowError; 0 for calls 5000 deep (-stack) */
    const char *user_file;   /* write Print's output to this file instead, or NULL (-userFile) */
    int workers;         /* processes expanding states; 0 or 1 for one */
    int simulate;        /* random behaviors instead of the state graph, as -simulate */
    int generate;        /* simulation: each successor built by random choices, as -generate */
    int action_stats;    /* simulation: write SPEC_actions.dot, the steps between actions (-simulate stats=basic) */
    long traces;         /* simulation: behaviors to make, 0 for no end (-simulate num=N) */
    long depth;          /* simulation: the steps of a behavior when depth_given, else 100; -1 for no bound, past 0 none (-depth) */
    int depth_given;
    long long seed;      /* the seed, when seed_given (-seed): a simulation's, and model checking's for RandomElement */
    int seed_given;
    int fp;              /* TLC's fingerprint polynomial, 0 to 130 (-fp): 0 for the first, where TLC picks one at random */
    long long aril;      /* simulation: draws to skip after seeding (-aril) */
    const char *trace_file;  /* simulation: write behavior N to FILE_0_N, or NULL (-simulate file=FILE) */
    const char *const *properties;  /* Java system properties, "k=v" each, NULL-terminated (-Dk=v) */
    int symbolic;        /* check behaviors of up to length steps with a solver, as Apalache does (-symbolic) */
    long length;         /* the steps of the behaviors searched: with symbolic, those in a behavior, 0 for 10 unless length_given; else, when length_given, the bound of the search, 1 or more (-length) */
    int length_given;
    const char *cinit;   /* symbolic checking: the operator that chooses the constants the configuration leaves, as Apalache's --cinit (-cinit) */
    long max_error;      /* symbolic checking: the invariant violations to find, 0 for 1, which the configuration's VIEW tells apart, as Apalache's --max-error (-max-error) */
    const char *run_dir; /* the directory each counterexample is written to in ITF, as Apalache's --run-dir (-run-dir) */
    int typecheck;       /* type the specification as Apalache's type checker does, and check nothing else (-typecheck) */
    int lint;            /* check syntax, semantics, levels and lint as SANY does, without checking a model (-lint) */
    int fmt;             /* format the module to standard output, its meaning unchanged (-fmt) */
    const char *const *invariants;      /* expressions checked as invariants after the configuration's, NULL-terminated (-inv) */
    const char *const *postconditions;  /* "Module!Operator" each, checked before the configuration's postconditions, NULL-terminated (-postCondition) */
    const char *dump_trace;  /* write a counterexample to this file in TLC's JSON, or NULL (-dumpTrace json) */
    const char *const *dump_traces;  /* after dump_trace, FORMAT and FILE in turn, NULL-terminated: write a counterexample to each FILE, as -dumpTrace FORMAT FILE in order; FORMAT json or tla, each once */
    int no_te_spec;      /* write no trace exploration spec of a behavior found, as TLC sets up none, which shows in the order of CounterExample's fields (-noGenerateSpecTE); one is written unless -continue or the spec's file name has _TTrace */
    int te_spec;         /* write a trace exploration spec even so (-generateSpecTE) */
    int no_te_json;      /* write no JSON of the behavior beside the trace spec, as TLC writes no .bin (-noGenerateSpecTEBin) */
    const char *te_spec_out;  /* the directory to write the trace spec in, or its PATH.tla, or NULL for the spec's (-teSpecOutDir) */
    const char *load_trace;   /* a behavior's JSON, as -dumpTrace json writes it, that the states found must follow, or NULL (-loadTrace json) */
    const char *metadir;  /* the directory of runs' files; the states found are mapped onto files of the run's, which the system pages out as memory fills, or NULL (-metadir) */
    double fpmem;         /* with metadir, the memory of the fingerprint set, past which its older fingerprints go to a file: a fraction of the memory, 0 for 0.25, or bytes past 1 (-fpmem) */
    double checkpoint;    /* minutes between checkpoints of the search, in the run's directory, of metadir or else states; 0 for none (-checkpoint) */
    const char *recover;  /* a run's directory, to go on from its checkpoint, or NULL (-recover) */
    int gzip;             /* checkpoints are compressed by gzip (-gzip) */
    const char *messages_as_errors;  /* TLC's and SANY's message codes, comma-separated, whose warnings are errors, or NULL (-messagesAsErrors) */
    const char *suppress_messages;   /* TLC's and SANY's message codes, comma-separated, whose warnings are not printed, or NULL (-suppressMessages) */
    int allow_io;         /* the spec may run programs, read the environment, and read and write files, as CommunityModules' IOUtils, Json and CSV do (-allow-io) */
    long long max_set_size;  /* TLC's bound on the elements of a set it builds, when max_set_size_given; else its 1000000 (-maxSetSize) */
    int max_set_size_given;
    long dfid;            /* when dfid_given: search depth-first, deepening to this depth, as TLC's iterative deepening (-dfid) */
    int dfid_given;
    int terse;            /* print a value TLC keeps unevaluated as it is written, as TLC does (-terse) */
    int coverage;         /* minutes between TLC's coverage statistics, which it prints also as it ends, when coverage_given (-coverage) */
    int coverage_given;
    int tool;             /* each message framed with its code and class, as TLC prints for its Toolbox (-tool) */
    int integers;         /* the bits of an integer: 32, or 0 for 32, as TLC's, or 64; past them is TLC's overflow error (-integers) */
    const char *validate_trace;  /* a trace, ndJSON or ITF (.itf.json), each state a record of variables, some or all: check that the spec has a behavior with those states, or NULL (-validateTrace) */
    int strict;           /* where TLC's answer is not TLA+'s, TLA+'s, as manyan-sem decides it; else TLC's (-strict) */
    int minimize;         /* a shortest liveness counterexample, its fairness explained; else TLC's (-minimize) */
    double timeout;       /* seconds the check may take, then it ends with MANYAN_TIMEOUT; 0 for no end (-timeout) */
    long long memory;     /* bytes the check and its workers may hold, not counting files' pages, then it ends with MANYAN_MEMORY; 0 for no end (-memory) */
    ManyanResult *result;  /* filled in with what the check found, or NULL */
} ManyanOptions;

/* Check the model and print TLC's report to standard output. Returns an
   exit status. Each check is as the first in a process; one runs at a
   time, and frees what the last made as it starts. */
int manyan_check(const ManyanOptions *options);
/* The first counterexample in output, the text TLC prints for one, written to
   dir as ITF: violation1.itf.json and violation.itf.json, or violation0 for
   a deadlock, as run_dir of a check writes them. Values are read by their
   shape, with no types. 1 if written; 0 if output has no counterexample; -1
   if it has one that cannot be read, and *why says what is in the way. */
int manyan_itf_from_text(const char *output, const char *dir, const char **why);
/* Stops the check running in another thread, which returns MANYAN_CANCELLED
   with the counts so far; with none running, does nothing. Safe to call
   from any thread and from a signal handler. */
void manyan_cancel(void);
/* As manyan_cancel, for a signal that ends the process: the check reports
   nothing more, and only ManyanOptions.result has its counts. */
void manyan_interrupt(void);

/* == Exploration ==
   Step a model, as a test generated from it does (model-based testing).
   manyan_explore loads the model as manyan_check would, checking nothing:
   0, or the exit status of a model that does not load. Then
   manyan_initial gives its initial states and manyan_next the successors
   of state ID, each found anew, as a JSON array of
   {"id": ID, "action": NAME, "parameters": {NAME: VALUE...}, "state": {VAR: VALUE...},
    "violated": [INVARIANT...]}
   ("action" and "parameters", the values of the action's parameters, of
   a successor; "violated" where the configuration's invariants or the
   options' do not hold). A state outside the CONSTRAINT has none. Values
   are as manyan.h's in JSON: a record an object, another function
   {"#map": [[KEY, VALUE]...]}, a set {"#set": [...]}, a tuple an array,
   a number, string or Boolean itself, any other {"#tla": TLC's text}.
   manyan_eval gives the value of EXPR, an expression of the root module,
   in state ID. Each answer is {"error": TEXT} where evaluating fails,
   NULL with no model loaded, and the library's until the next call; the
   model is until the next manyan_check or manyan_explore. */
int manyan_explore(const ManyanOptions *options);
const char *manyan_initial(void);
const char *manyan_next(long id);
const char *manyan_eval(long id, const char *expr);

/* == IR ==
   A model built in memory, as a frontend for another language builds it,
   with no TLA+ text: the modules the parser would make of it, and the
   configuration (docs/frontend.md). A builder owns every node; a node is
   a handle, 0 for none, used at most once as a part of another, which it
   is made before. Strings are copied. A call that misuses the builder (a
   bad handle, count or name, a node used twice) returns 0 and keeps its
   first error, and a check of the builder fails with it. Definitions and
   declarations are made, then added to the module last begun with
   manyan_ir_add, or to a LET. Names are TLA+'s: an operator's symbol, as
   "+", "\\cup" or "-." (prefix minus), calls it. */
#define MANYAN_IR_VERSION 1
typedef struct ManyanIR ManyanIR;
typedef uint32_t ManyanNode;
/* TLA+'s own operators, with the parts each takes. */
typedef enum {
    MANYAN_OP_AND, MANYAN_OP_OR, MANYAN_OP_NOT, MANYAN_OP_IMPLIES, MANYAN_OP_EQUIV, MANYAN_OP_EQ, MANYAN_OP_NEQ,   /* 2, 2, 1, 2, 2, 2, 2 */
    MANYAN_OP_IN, MANYAN_OP_NOTIN, MANYAN_OP_CUP, MANYAN_OP_CAP, MANYAN_OP_SETMINUS, MANYAN_OP_SUBSETEQ,      /* 2 each */
    MANYAN_OP_SUBSET, MANYAN_OP_UNION, MANYAN_OP_DOMAIN, MANYAN_OP_PRIME, MANYAN_OP_UNCHANGED, MANYAN_OP_ENABLED,   /* 1 each */
    MANYAN_OP_ALWAYS, MANYAN_OP_EVENTUALLY, MANYAN_OP_LEADSTO, MANYAN_OP_TIMES, MANYAN_OP_CDOT, MANYAN_OP_WHILE,   /* 1, 1, 2, 2 or more, 2, 2 */
    MANYAN_OP_BOOLEAN, MANYAN_OP_STRING,   /* 0 */
    MANYAN_OP_AND_LIST, MANYAN_OP_OR_LIST,   /* a bulleted /\ or \/ list: 1 or more */
    MANYAN_OP_SET_ENUM, MANYAN_OP_TUPLE,     /* {a, b}, <<a, b>>: any */
    MANYAN_OP_APPLY,                      /* f[a, b]: the function, then 1 or more */
    MANYAN_OP_FUNCTION_SET,               /* [S -> T] */
    MANYAN_OP_SQ_ACTION, MANYAN_OP_ANGLE_ACTION   /* [A]_v, <<A>>_v: the action, then v */
} ManyanOp;
typedef enum {
    MANYAN_BIND_FORALL, MANYAN_BIND_EXISTS, MANYAN_BIND_CHOOSE,   /* \A, \E, CHOOSE: CHOOSE one bound */
    MANYAN_BIND_FILTER,     /* {x \in S : p}: one bound */
    MANYAN_BIND_MAP,        /* {e : x \in S} */
    MANYAN_BIND_FUNCTION,   /* [x \in S |-> e] */
    MANYAN_BIND_TFORALL, MANYAN_BIND_TEXISTS   /* \AA, \EE: unbounded */
} ManyanBinder;
/* The configuration's statements, by name; CHECK_DEADLOCK's "TRUE" or "FALSE";
   then Manyan's own, _POSSIBLE, _PERIODIC and _RL_REWARD (docs/manual.md). */
typedef enum {
    MANYAN_MODEL_INIT, MANYAN_MODEL_NEXT, MANYAN_MODEL_SPECIFICATION, MANYAN_MODEL_INVARIANT,
    MANYAN_MODEL_PROPERTY, MANYAN_MODEL_CONSTRAINT, MANYAN_MODEL_ACTION_CONSTRAINT, MANYAN_MODEL_SYMMETRY,
    MANYAN_MODEL_VIEW, MANYAN_MODEL_ALIAS, MANYAN_MODEL_POSTCONDITION, MANYAN_MODEL_CHECK_DEADLOCK,
    MANYAN_MODEL_POSSIBLE, MANYAN_MODEL_PERIODIC, MANYAN_MODEL_RL_REWARD
} ManyanModel;
ManyanIR *manyan_ir_new(int version);   /* NULL for a version this library cannot read, or out of memory */
void manyan_ir_free(ManyanIR *);
const char *manyan_ir_error(const ManyanIR *);   /* the first misuse, or NULL */
/* Where the nodes made next are, in the frontend's source: lines and columns from 1. */
void manyan_ir_locate(ManyanIR *, int line, int col, int end_line, int end_col);
/* Where part i of node is, of its names: a record's field, a bound name,
   an instance's target, a segment of a name; else where the node is. A
   module node's names have no location: an error. */
void manyan_ir_locate_part(ManyanIR *, ManyanNode node, size_t part, int line, int col, int end_line, int end_col);
/* Modules: the first begun is the root, which messages name as its name. */
ManyanNode manyan_ir_module(ManyanIR *, const char *name);
ManyanNode manyan_ir_extends(ManyanIR *, const char *module);
ManyanNode manyan_ir_add(ManyanIR *, ManyanNode unit, int local);   /* local: LOCAL, of a definition or instance */
/* A module nested in the module last begun, after what it holds: what is
   added next is its, until manyan_ir_end, after which what is made sees it. */
ManyanNode manyan_ir_nested(ManyanIR *, const char *name);
ManyanNode manyan_ir_end(ManyanIR *);
/* What a module holds, or a LET (definitions, instances, RECURSIVE). */
ManyanNode manyan_ir_constant(ManyanIR *, const char *name, int arity);
ManyanNode manyan_ir_variable(ManyanIR *, const char *name);
ManyanNode manyan_ir_param(ManyanIR *, const char *name, int arity);
ManyanNode manyan_ir_define(ManyanIR *, const char *name, size_t n, const ManyanNode *params, ManyanNode body);
ManyanNode manyan_ir_function_def(ManyanIR *, const char *name, size_t n, const ManyanNode *bounds, ManyanNode body);   /* f[x \in S] == body */
ManyanNode manyan_ir_recursive(ManyanIR *, const char *name, int arity);
/* name == INSTANCE module WITH targets[i] <- exprs[i]: name NULL for an unnamed one, params its own */
ManyanNode manyan_ir_instance(ManyanIR *, const char *name, size_t np, const ManyanNode *params, const char *module,
                              size_t n, const char *const *targets, const ManyanNode *exprs);
ManyanNode manyan_ir_assume(ManyanIR *, const char *name, ManyanNode e);    /* name NULL for none */
ManyanNode manyan_ir_axiom(ManyanIR *, const char *name, ManyanNode e);     /* an assumption TLC does not evaluate */
ManyanNode manyan_ir_theorem(ManyanIR *, const char *name, ManyanNode e);   /* without a proof */
/* ASSUME assumptions PROVE goal: a theorem's statement, or an assumption of one */
ManyanNode manyan_ir_assume_prove(ManyanIR *, size_t n, const ManyanNode *assumptions, ManyanNode goal);
/* Expressions */
ManyanNode manyan_ir_bool(ManyanIR *, int);
ManyanNode manyan_ir_int(ManyanIR *, int64_t);   /* a negative one is -. of its numeral */
ManyanNode manyan_ir_numeral(ManyanIR *, const char *numeral);   /* as TLA+ writes it: 42, \h2A, 4.2; any size, as -strict reads it */
ManyanNode manyan_ir_string(ManyanIR *, const char *, size_t);
ManyanNode manyan_ir_name(ManyanIR *, const char *name);   /* a name in scope, or an operator passed as an argument */
ManyanNode manyan_ir_call(ManyanIR *, const char *name, size_t n, const ManyanNode *args);
/* prefix!name(args): prefix a name, call or through; name may be a
   subexpression selector, 1, 2, ..., <<, >>, :, @, or () for !(args) */
ManyanNode manyan_ir_through(ManyanIR *, ManyanNode prefix, const char *name, size_t n, const ManyanNode *args);
ManyanNode manyan_ir_op(ManyanIR *, ManyanOp, size_t n, const ManyanNode *args);
ManyanNode manyan_ir_lambda(ManyanIR *, size_t n, const ManyanNode *params, ManyanNode body);
ManyanNode manyan_ir_bounds(ManyanIR *, size_t n, const char *const *names, int tuple, ManyanNode set);   /* x, y \in S, or <<x, y>> \in S; set 0: unbounded */
ManyanNode manyan_ir_bind(ManyanIR *, ManyanBinder, size_t n, const ManyanNode *bounds, ManyanNode body);
ManyanNode manyan_ir_let(ManyanIR *, size_t n, const ManyanNode *defs, ManyanNode body);
ManyanNode manyan_ir_if(ManyanIR *, ManyanNode cond, ManyanNode then, ManyanNode other);
ManyanNode manyan_ir_case(ManyanIR *, size_t n, const ManyanNode *guards, const ManyanNode *arms, ManyanNode other);   /* other 0: no OTHER */
ManyanNode manyan_ir_record(ManyanIR *, size_t n, const char *const *fields, const ManyanNode *values);
ManyanNode manyan_ir_record_set(ManyanIR *, size_t n, const char *const *fields, const ManyanNode *sets);
ManyanNode manyan_ir_field(ManyanIR *, ManyanNode record, const char *field);
/* [f EXCEPT !path = value, ...]; a path's step a key, or a field where fields[i] is not NULL */
ManyanNode manyan_ir_path(ManyanIR *, size_t n, const ManyanNode *keys, const char *const *fields);
ManyanNode manyan_ir_except(ManyanIR *, ManyanNode f, size_t n, const ManyanNode *paths, const ManyanNode *values);
ManyanNode manyan_ir_at(ManyanIR *);   /* @ in an EXCEPT value */
ManyanNode manyan_ir_label(ManyanIR *, const char *name, size_t n, const char *const *params, ManyanNode body);   /* name(params) :: body */
ManyanNode manyan_ir_fairness(ManyanIR *, int strong, ManyanNode vars, ManyanNode action);   /* WF_vars(A), SF_vars(A) */
ManyanNode manyan_ir_model_value(ManyanIR *, const char *name);   /* in a value of manyan_ir_assign */
/* The model: what a configuration file says. */
ManyanNode manyan_ir_model(ManyanIR *, ManyanModel, const char *name);
ManyanNode manyan_ir_assign(ManyanIR *, const char *constant, ManyanNode value);   /* CONSTANT c = v: v of numbers, strings, Booleans, model values and sets of them */
ManyanNode manyan_ir_replace(ManyanIR *, const char *constant, const char *definition);   /* CONSTANT c <- d */
/* CONSTANT c(args) = [module] v, and c <- [module] d: module NULL for none; args values as v */
ManyanNode manyan_ir_assign_in(ManyanIR *, const char *module, const char *constant, size_t n, const ManyanNode *args, ManyanNode value);
ManyanNode manyan_ir_replace_in(ManyanIR *, const char *module, const char *constant, const char *definition);
/* Check it, or load it to step, as manyan_check and manyan_explore do,
   with its root module and model for options' spec and config. */
int manyan_check_ir(const ManyanIR *, const ManyanOptions *);
int manyan_explore_ir(const ManyanIR *, const ManyanOptions *);
/* manyan_check_ir with a command line's arguments, SPEC any name; manyan-cli.c's,
   not the library's. */
int manyan_check_ir_args(const ManyanIR *, int argc, char **argv);
/* The last check's error: its message as printed, and where it is (the
   first location the message names, else the innermost expression TLC
   was evaluating), or NULL and a location of NULL module. They live
   until the next check. */
typedef struct { const char *module; int line, col, end_line, end_col; } ManyanLocation;
const char *manyan_error(void);
ManyanLocation manyan_error_at(void);
/* == Native operators ==
   TLC computes some operators of its modules in Java instead of from
   their definitions. A native operator is that Java in C: manyan_define
   binds it to the operator NAME of every module named MODULE that a spec
   loads, by name, as TLC binds its Java, and only when the definition
   takes ARITY arguments. JAVA is the method as TLC names it in an error
   in it. ARITY MANYAN_LAZY makes it take its arguments unevaluated, as TLC's
   evaluation methods do, with manyan_arg; it may then give NULL, which
   leaves the call to the definition. manyan-std.c defines TLC's own modules
   and CommunityModules' with these (docs/std.md). Define before
   manyan_check; returns 0, or -1 when out of memory. */
typedef struct ManyanCall ManyanCall;   /* the call being evaluated */
typedef ManyanValue *(*ManyanNative)(ManyanCall *call, ManyanValue **args);
#define MANYAN_LAZY (-1)
/* ARITY | MANYAN_PURE: the operator is a function of its arguments alone
   and has no effect, so Manyan may compute it in the compiled form of an
   action or invariant that calls it; without it, Manyan leaves that whole
   form to its interpreter. */
#define MANYAN_PURE (1 << 16)
int manyan_define(const char *module, const char *name, int arity, ManyanNative fn, const char *java);

/* == Modules ==
   manyan_module gives the text of the module NAME, which a spec loads when
   no file beside it has that name, as TLC loads one from its class path.
   manyan-std.c gives Apalache's (docs/std.md). Give before manyan_check;
   returns 0, or -1 when out of memory. */
int manyan_module(const char *name, const char *text);

/* Values live until the evaluation that made them ends; a native's
   arguments, as they are given, and what it makes. Sets and functions are
   given in TLC's order: sorted. */
typedef enum { MANYAN_BOOL, MANYAN_INT, MANYAN_STRING, MANYAN_MODEL, MANYAN_TUPLE, MANYAN_FUNCTION, MANYAN_SET, MANYAN_OTHER } ManyanKind;
ManyanKind manyan_kind(ManyanValue *);   /* a record is a function, from strings; a tuple a function on 1..n */
ManyanValue *manyan_bool(int);
ManyanValue *manyan_int(int64_t);
ManyanValue *manyan_string(const char *, size_t);
ManyanValue *manyan_tuple(size_t n, ManyanValue *const *elems);
ManyanValue *manyan_function(size_t n, ManyanValue *const *keys, ManyanValue *const *values);   /* keys distinct, any order */
ManyanValue *manyan_record(size_t n, ManyanValue *const *names, ManyanValue *const *values);   /* names strings, as manyan_function's keys */
ManyanValue *manyan_set(size_t n, ManyanValue *const *elems);   /* any order, duplicates too */
int manyan_is_true(ManyanValue *);
int64_t manyan_int_value(ManyanValue *);
const char *manyan_string_value(ManyanValue *, size_t *len);
/* A tuple's or function's size, keys and values; a set's elements, which
   manyan_elements gives it. */
size_t manyan_size(ManyanValue *);
ManyanValue *manyan_key(ManyanValue *, size_t);
ManyanValue *manyan_value(ManyanValue *, size_t);
ManyanValue *manyan_field(ManyanValue *record, const char *name);   /* NULL when it has none */
ManyanValue *manyan_elements(ManyanValue *set);   /* enumerated, as TLC's toSetEnum; NULL for a set it cannot enumerate, or another value */
ManyanValue *manyan_element(ManyanValue *elements, size_t);
int manyan_compare(ManyanValue *, ManyanValue *);   /* TLC's order of values: <0, 0 or >0 */
int manyan_equal(ManyanValue *, ManyanValue *);     /* TLC's equals: 1 or 0, or its error for values it cannot compare */
const char *manyan_print(ManyanValue *);         /* as TLC prints it */
const char *manyan_to_string(ManyanValue *);     /* as TLC's toString gives it: on one line */
const char *manyan_class(ManyanValue *);         /* the Java class TLC keeps it in, as "IntValue" */
size_t manyan_kept(ManyanValue *record, size_t i);   /* the index of field i as TLC's Java sees a record or an @@ function it has not normalized: as written */
void *manyan_alloc(size_t);   /* zeroed memory that lives as values do: freed by the next check, so a failing native loses none */
/* Java's String.format(fmt, args...), each arg a string; its exception
   the native's, as manyan_throw. */
ManyanValue *manyan_format(ManyanCall *, const char *fmt, size_t n, const char *const *args);
ManyanValue *manyan_arg(ManyanCall *, int i);       /* a MANYAN_LAZY native's argument i, evaluated */
/* A native whose value is not a function of its arguments, or that changes
   anything, such as a file, calls this as it is called: Manyan then keeps
   nothing it computed with it, and computes it again where TLC would. */
void manyan_effect(ManyanCall *);
/* A native that runs a program, or reads or writes the environment or a
   file, calls this as it is called, with the file's path or NULL: unless
   ManyanOptions.allow_io, or the path is a file the options name to write,
   it fails as an exception of its Java. It is an effect, as manyan_effect. */
void manyan_io(ManyanCall *, const char *path);
/* op, an operator argument (MANYAN_OTHER), applied to n values, as TLC's OpValue.eval. */
ManyanValue *manyan_apply(ManyanCall *, ManyanValue *op, size_t n, ManyanValue *const *args);
/* An error in the native: manyan_fail one TLC reports as its own, as an
   EvalException; manyan_throw another exception of its Java, which TLC
   reports with the method that threw it. */
#if defined(__GNUC__)
__attribute__((noreturn, format(printf, 2, 3)))
#endif
void manyan_fail(ManyanCall *, const char *fmt, ...);
#if defined(__GNUC__)
__attribute__((noreturn, format(printf, 2, 3)))
#endif
void manyan_throw(ManyanCall *, const char *fmt, ...);

/* == The command line's ==
   What manyan-cli.c, the manyan command, reaches beyond the above. */
void manyan_set_vacuity(int on);                     /* -vacuity, until set again */
void manyan_set_fp_width(int bits);                  /* -fpwidth: 96 or 128, or 0 for 64 */
void manyan_set_fp_stop(int on);                      /* -fpstop: 1 until set again */
void manyan_set_partitions(int n);                    /* -partitions, until set again */
void manyan_set_memory_default(int on);              /* on Linux, a check without -memory takes one (#1518) */
void manyan_set_validate_report(const char *path);   /* -validateReport's file, or NULL; not copied */
void manyan_set_ir_roundtrip(void);                  /* -ir-roundtrip, a test */
void manyan_set_jit(long after);                     /* -jit (docs/jit.md); after >= 0 builds after that many expansions */
void manyan_set_jit_check(void);                     /* -jit-check: -jit, each step also run by the interpreter; a difference stops the check (docs/jit.md) */
void manyan_set_comp(void);                          /* deprecated: manyan_set_jit(-1), -comp being -jit */
/* -coordinator PORT with its command line, which workers of other machines
   are sent; not copied. manyan_join runs one of those, as -join, options
   reading that command line into ManyanOptions, -1 when it has. */
void manyan_set_coordinator(const char *port, int argc, char **argv);
int manyan_join(int argc, char **argv, int (*options)(int, char **, ManyanOptions *));
/* On SIGINT, SIGTERM, SIGHUP or SIGPIPE: clean is called, and the process pid
   is ended first, 0 for none. */
void manyan_scratch_on_signal(void (*clean)(void));
void manyan_child_on_signal(long pid);
/* Ends the process by the signal sig, what would outlive it stopped and
   removed first, for a program that took the signal itself. */
void manyan_end_by(int sig);
/* The tlasm project dir is in: the directory, ending in /, with a tlasm.json,
   or NULL. The caller frees it. */
char *manyan_tlasm_root(const char *dir);
/* v in JSON, as -result writes it. The caller frees it. */
char *manyan_value_json(ManyanValue *v);

#endif
