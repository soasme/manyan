/* manyan-comp: Manyan's compiler. The checker gives it C it generated for
   a spec (-jit); it builds the C with the system's C compiler into
   a library, in the background, and loads it. See docs/jit.md. */
#ifndef MANYAN_COMP_H
#define MANYAN_COMP_H

#include <stddef.h>
#include "manyan-safec.h"

/* A build cc is making. */
typedef struct ManyanCompBuild ManyanCompBuild;

/* Starts cc on the n bytes of src, in a directory of its own; NULL if it
   cannot (no fork here, a file not written). The build runs in a process
   group of its own, which manyan_comp_stop ends whole. */
ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n);

/* As manyan_comp_build, the source in nparts parts (at most 64) that cc compiles at once, each to an object of its own, and links into the
   library: the parts declare what they share, which none of them makes static. */
ManyanCompBuild *_Owned _Nullable manyan_comp_build_parts(const char *const *__counted_by(nparts) src, const size_t *__counted_by(nparts) n, int nparts);

/* How many processors a build may use: cc runs beside the check, so with more than one the build costs it no time. */
int manyan_comp_cpus(void);

/* Whether cc is done with b (wait: until it is). */
int manyan_comp_done(ManyanCompBuild *b, int wait);

/* The library b built, loaded; NULL if it was not built or loaded. Once
   cc is done; b is freed. */
void *_Owned _Nullable manyan_comp_load(ManyanCompBuild *_Owned b);

/* Stops a build not loaded, removes its files and frees it: only in the
   process that started it, which a forked worker is not. */
void manyan_comp_abandon(ManyanCompBuild *_Owned b);

/* As manyan_comp_abandon, from a signal handler: nothing freed. */
void manyan_comp_stop(ManyanCompBuild *_Nullable b);

/* The symbol name of a library loaded. */
void *_Nullable manyan_comp_symbol(void *lib, const char *__null_terminated name);

/* ---- lowered actions as C

   The checker lowers an action to a tree on packed states (docs/layout.md),
   and gives it here as ManyanCompNodes; this writes the C that runs it, as
   the checker's interpreter of the tree (ly_gen) does, in its order. What
   it does not write itself, the code asks of the checker through
   ManyanCompApi, by the node: so any node can stay the interpreter's. */

#include <stdint.h>

/* A node's type: a Boolean, an integer, an id (an interned value), a place
   (a part of a state's packed words). */
enum { LT_B, LT_I, LT_ID, LT_P };
/* Expressions, and places. */
enum {
    LN_CONST, LN_SLOT, LN_VAR, LN_APPLY, LN_FIELD, LN_READ, LN_DOT, LN_TOINT,
    LN_NOT, LN_AND, LN_OR, LN_IMPLIES, LN_EQ, LN_NEQ, LN_INT, LN_IN, LN_INSET,
    LN_EXISTS, LN_FORALL, LN_IF, LN_EVAL,
    /* what SN_ASSIGN gives its variable, other than a place of its layout
       or an id: an EXCEPT of a place (the place, then each clause's path in
       the successor, from LN_TARGET, and its value), a subset with ids added
       (LN_WITH, and LN_WITHOUT at the end: removed) */
    LN_EXCEPT, LN_WITH, LN_TARGET,
    LN_TOBOOL,   /* an id's Boolean */
    LN_KEPT,     /* a[0], a definition without parameters that checks share: its value for the state, kept */
    LN_RANK,     /* a[1], an LN_EQ or LN_INSET of a[0], an atom read, and a constant: by a[0]'s rank, kept in tab */
    LN_ELEMS,    /* the elements of the set a[0], an id, as a domain */
    LN_SAME,     /* variables dom[0..ndom) have equal values in the state and the successor */
    LN_EQUIV,
    LN_FILTER,   /* {m \in a[0] : a[1]}, a[0] a subset's place, m in slot: a place of its layout, in words of its own */
    LN_IMAGE,    /* {f : m \in a[0]}, a[0] a subset's place: a place of a subset of f's values, by tab from a[0]'s ranks */
    LN_EMPTY,    /* a[0], a subset's place, has no element */
    LN_CHOOSE,   /* CHOOSE m \in a[0] : a[1], m in slot: an id */
    LN_SEQLEN,   /* Len(a[0]), a[0] a sequence's place: an integer */
    LN_SEQAT,    /* a[0][a[1]], a[0] a sequence's place, a[1] an integer (none: 1): the element's place */
    LN_APPEND,   /* Append(a[0], a[1]), a[0] a sequence's place: only what an x' = writes */
    LN_TAIL,     /* Tail(a[0]), a[0] a sequence's place: only what an x' = writes */
    LN_WITHOUT   /* a[0] \ {a[1..]}, a[0] a subset's place or LN_WITH or LN_WITHOUT of one: the elements' bits cleared in place */
};
/* Statements: the generator's ways (gen_untracked), in its order. */
enum { SN_AND = 64, SN_OR, SN_EXISTS, SN_FORALL, SN_IF, SN_IMPLIES, SN_GUARD, SN_ASSIGN, SN_UNCHANGED };

typedef struct ManyanCompNode ManyanCompNode;
struct ManyanCompNode {
    short op, t;
    char intop, next;          /* LN_INT: the operator; LN_VAR: of the successor */
    char atom, plain, nfilt;   /* an atom layout's (LN_READ: of the value read); SN_FORALL: its body only tests (1) or assigns nothing (2); LN_FILTER: of the successor; a filter */
    int n;
    int *_Owned _Nullable __counted_by(n) a;   /* its operands, by index in the action's nodes; -1, none */
    int64_t k;                 /* LN_CONST: the value; LN_SLOT: its slot; LN_VAR: the variable; LN_FIELD: its offset */
    int slot;                  /* LN_EXISTS, LN_FORALL, SN_EXISTS, SN_FORALL: the bound slot */
    int64_t bits;              /* a place's layout's width; LN_READ: the value's; LN_APPLY: a slot's */
    int nelems;                /* a subset place's universe */
    int ndom;
    int *_Owned _Nullable __counted_by(ndom) dom;   /* SN_UNCHANGED: its variables */
    /* The checker's, for the code: LN_DOT, LN_TOINT, LN_RANK: where it keeps
       its int * table of what it found, and the table's int length; LN_TOINT:
       its int64_t * of each rank's integer. LN_KEPT: its int value, its
       unsigned stamp and the checker's (tab, ntab, ival). Its node; a place's layout,
       LN_READ's; a subset's elements'. */
    void *_Unchecked tab, *_Unchecked ntab, *_Unchecked ival, *_Unchecked ln, *_Unchecked _Nullable layout, *_Unchecked _Nullable sub;
    void *_Unchecked _Nullable ids;   /* an atom layout's: where the checker keeps its ranks of ids, which the code reads in place */
};

/* What the code reads and calls in the checker. One list, for the checker
   and, as text, for the code. */
#define MANYAN_COMP_API_FIELDS \
    uint64_t ***cur, ***next; int64_t **frame; char **assigned; int *nassigned; int **cls; int *wide; \
    void (*fail)(void); int64_t (*id)(void *ln); int (*b)(void *ln); int (*ids_equal)(int a, int b); \
    int (*rid)(void *layout, int r); int (*value_id)(void *ln); int (*slot_of)(void *layout, int id); \
    int (*dom_list)(void *ln, int **ids); int (*elements)(void *ln, int64_t *ids); \
    int (*next_passing)(void *ln, uint64_t *w, int64_t at, int r); void (*found)(void); \
    void (*assign_to)(void *ln, uint64_t *w); int (*assign_holds)(void *ln); int (*formula)(void *ln, int by_gen); \
    int (*bool_id)(int b); int (*int_id)(int64_t v); int64_t (*dot)(void *ln, int id); int64_t (*toint_rank)(void *ln, int k); \
    int (*rank_id)(void *layout, int id); int (*rank_put)(void *layout, int id); \
    void (*write)(void *layout, uint64_t *w, int64_t at, int id); void (*write_int)(void *layout, uint64_t *w, int64_t at, int64_t v); \
    void (*place)(void *ln, uint64_t **w, int64_t *at); void (*gen)(void *ln, int nk, void *const *ks, const int *is); \
    int64_t (*count)(void *ln); int64_t (*eval)(void *ln, const int64_t *key); int64_t (*read)(void *ln, uint64_t *w, int64_t at); \
    void (*begin)(void); void (*init_pass)(uint64_t h, const int64_t *ix); int64_t (*toint)(int64_t id);\
    uint64_t (*fp_var)(int i, const uint64_t *w);

typedef struct ManyanCompUnit ManyanCompUnit;   /* C being written */

ManyanCompUnit *_Owned _Nullable manyan_comp_unit(int nvars, const int64_t *__counted_by(nvars) var_bits);   /* each variable's packed bits */
size_t manyan_comp_unit_size(const ManyanCompUnit *u);   /* the bytes of C written, which cc's time follows */
void manyan_comp_unit_free(ManyanCompUnit *_Owned _Nullable u);   /* one not built */
/* Writes the code of the action of the n nodes, the root first, as the
   function name(void), returning 1; 0, writing nothing, out of memory. A
   statement it does not write is the checker's, through the api's gen. */
int manyan_comp_action(ManyanCompUnit *u, const ManyanCompNode *__counted_by(n) node, int n, const char *__null_terminated name);
int manyan_comp_formula(ManyanCompUnit *u, const ManyanCompNode *__counted_by(n) node, int n, const char *__null_terminated name);
/* A table of Init's packed values for one variable (specs/init-enum): n
   values, each nw words. */
typedef struct { int var; int64_t n, nw; } ManyanCompInitTab;
/* Writes the function name(from, W, H), W[k] and H[k] the table k's words and
   hashes, as int64_t name(int64_t from, uint64_t *const *W, uint64_t *const *H): it counts Init's candidates from the
   from-th on, the first table's index outermost, running the checks check[0 .. nfilt) (the filters: a false one drops the
   candidate) and the rest (an invariant: false is the checker's to say) of
   each on the words of the tables' values, as functions inv<i> written before; for a candidate
   that passes it calls the api's init_pass with its fingerprint, the fold of its variables' hashes in
   the order they are declared, and the tables' indexes. It returns the candidates
   counted. 1; 0, writing nothing, out of memory or tables that do not fit. */
int manyan_comp_init(ManyanCompUnit *u, const ManyanCompInitTab *__counted_by(ntab) tab, int ntab, const int *__counted_by(ncheck) check, int ncheck, int nfilt, const char *__null_terminated name);
/* A variable's hash in a state's words, as the checker finds it (fingerprint's, of its layout): an atom's by its rank, where the checker
   keeps them in eh (its address); else, of a variable of few bits, by its bits, in wh where made (whas marks them). */
typedef struct { int woff; int64_t bits; void *_Unchecked eh, *_Unchecked wh, *_Unchecked whas; } ManyanCompFpVar;
/* Writes the function name(w), a state's words in, its fingerprint's hash out: the fold of each variable's hash, in the order they are
   declared, each read in place where it is known, else the api's fp_var. 1; 0, writing nothing, out of memory. */
int manyan_comp_fingerprint(ManyanCompUnit *u, const ManyanCompFpVar *__counted_by(nvars) v, int nvars, const char *__null_terminated name);
/* T, the checker's nodes the code names, as integers (uintptr_t): at least n. */
typedef struct { size_t n; uintptr_t *_Owned _Nullable __counted_by(n) t; } ManyanCompTable;

/* Starts cc on the unit's C, as manyan_comp_build does, freeing the unit;
   NULL if out of memory or not started. The C has comp_init(const
   ManyanCompApi *, void *const *t), t the table this gives *t (freeing the
   one there), as pointers. */
ManyanCompBuild *_Owned _Nullable manyan_comp_build_unit(ManyanCompUnit *_Owned u, ManyanCompTable *t);

#endif
