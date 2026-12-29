/* manyan-comp: building and loading the C the checker generates
   (manyan-comp.h). */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include "manyan-comp.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) || SIZE_MAX <= UINT32_MAX   /* no fork: as manyan.c's FORKS */

ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n) { (void)src, (void)n; return NULL; }
int manyan_comp_done(ManyanCompBuild *b, int wait) { (void)b, (void)wait; return 1; }
void *_Owned _Nullable manyan_comp_load(ManyanCompBuild *_Owned b) { free(b); return NULL; }
void manyan_comp_abandon(ManyanCompBuild *_Owned b) { free(b); }
void manyan_comp_stop(ManyanCompBuild *_Nullable b) { (void)b; }
void *_Nullable manyan_comp_symbol(void *lib, const char *__null_terminated name) { (void)lib, (void)name; return NULL; }

#else
#include <dlfcn.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

struct ManyanCompBuild {
    pid_t pid, owner;
    int status, done;
    char dir[4096], src[4200], lib[4200];
};

/* What safecc takes on trust of libc: a path snprintf or mkdtemp wrote in
   a buffer of n bytes; cc's command line; a library or symbol looked up. */
__unsafe static const char *__null_terminated path(const char *__counted_by(n) p, size_t n) { (void)n; return __unsafe_forge_null_terminated(const char *, p); }
#define PATH(b) path(b, sizeof b)
__unsafe static int made_dir(char *__counted_by(n) dir, size_t n) { (void)n; return mkdtemp(dir) != NULL; }
__unsafe static void run_cc(const char *__null_terminated cc, const char *__null_terminated lib, const char *__null_terminated src) {
#ifdef __linux__   /* no libc of its own, nor its headers: a static Manyan's glibc loads no other (#146) */
    execlp(cc, cc, "-O1", "-fPIC", "-shared", "-nostdlib", "-ffreestanding", "-w", "-o", lib, src, (char *)NULL);
#else
    execlp(cc, cc, "-O1", "-fPIC", "-shared", "-w", "-o", lib, src, (char *)NULL);
#endif
}
__unsafe static void *__single _Owned _Nullable library(const char *__null_terminated lib) { return dlopen(lib, RTLD_NOW | RTLD_LOCAL); }
__unsafe static void *_Nullable symbol(void *lib, const char *__null_terminated name) { return dlsym(lib, name); }

static void files_gone(ManyanCompBuild *b) {
    if (!getenv("MANYAN_JIT_KEEP")) unlink(PATH(b->src)), unlink(PATH(b->lib)), rmdir(PATH(b->dir));
}

ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n) {
    ManyanCompBuild *_Owned _Nullable b = calloc(1, sizeof *b);
    if (!b) return NULL;
    const char *_Nullable tmp = getenv("TMPDIR");
    snprintf(b->dir, sizeof b->dir, "%s/manyan-jit-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    if (!made_dir(b->dir, sizeof b->dir)) { free(b); return NULL; }
    const char *__null_terminated dir = PATH(b->dir);
    snprintf(b->src, sizeof b->src, "%s/jit.c", dir);
    snprintf(b->lib, sizeof b->lib, "%s/jit.so", dir);
    FILE *_Nullable fp = fopen(PATH(b->src), "w");
    int ok = fp && fwrite(src, 1, n, fp) == n;
    if (fp && fclose(fp)) ok = 0;   /* closed even when its flush fails, as on a full disk */
    pid_t pid = ok ? fork() : -1;
    if (pid == 0) {
        setpgid(0, 0);
        const char *__null_terminated lib = PATH(b->lib), *__null_terminated c = PATH(b->src);
        const char *_Nullable cc = getenv("MANYAN_JIT_CC");
        run_cc(cc && *cc ? cc : "cc", lib, c);
        _exit(127);
    }
    if (pid < 0) { files_gone(b); free(b); return NULL; }
    setpgid(pid, pid);
    b->pid = pid, b->owner = getpid();
    return b;
}

int manyan_comp_done(ManyanCompBuild *b, int wait) {
    if (!b->done) b->done = waitpid(b->pid, &b->status, wait ? 0 : WNOHANG) == b->pid;
    return b->done;
}

void *_Owned _Nullable manyan_comp_load(ManyanCompBuild *_Owned b) {
    void *__single _Owned _Nullable lib = NULL;
    if (manyan_comp_done(b, 1) && WIFEXITED(b->status) && !WEXITSTATUS(b->status)) lib = library(PATH(b->lib));
    files_gone(b);
    free(b);
    return lib;
}

void manyan_comp_stop(ManyanCompBuild *_Nullable b) {
    if (!b || b->owner != getpid() || b->done) return;   /* a worker's copy, or one cc is done with */
    if (kill(-b->pid, SIGTERM)) kill(b->pid, SIGTERM);   /* cc's own, which remove their files */
    waitpid(b->pid, NULL, 0);
    b->done = 1;
    files_gone(b);
}

void manyan_comp_abandon(ManyanCompBuild *_Owned b) {
    if (b->owner == getpid()) manyan_comp_stop(b);   /* else a worker's copy */
    free(b);
}

void *_Nullable manyan_comp_symbol(void *lib, const char *__null_terminated name) { return symbol(lib, name); }
#endif

/* ---- lowered actions as C (manyan-comp.h) */

#include <stdarg.h>

typedef struct { char *s; size_t n, cap; int oom; } Text;

static void put(Text *t, const char *fmt, ...) {
    va_list ap;
    for (;;) {
        size_t room = t->cap - t->n;
        va_start(ap, fmt);
        int k = vsnprintf(t->s ? t->s + t->n : NULL, room, fmt, ap);
        va_end(ap);
        if (k < 0) { t->oom = 1; return; }
        if ((size_t)k < room) { t->n += (size_t)k; return; }
        size_t cap = t->cap ? 2 * t->cap : 4096;
        while (cap - t->n <= (size_t)k) cap *= 2;
        char *s = realloc(t->s, cap);
        if (!s) { t->oom = 1; return; }
        t->s = s, t->cap = cap;
    }
}

/* What is left of a statement's generation: conjuncts s->a[i..] of each,
   innermost first. */
typedef struct { const ManyanCompNode *s; int i; } Kont;

typedef struct { char *key; size_t n; int fn; } Made;

struct ManyanCompUnit {
    int nvars;
    int64_t *var_bits;
    Text code, protos;
    void **ln;          /* T */
    int nln, capln;
    Made *made;         /* each function written, by what it runs */
    int nmade, capmade;
    int nfn;
};

ManyanCompUnit *manyan_comp_unit(int nvars, const int64_t *var_bits) {
    ManyanCompUnit *u = calloc(1, sizeof *u);
    if (!u) return NULL;
    u->nvars = nvars;
    u->var_bits = malloc(sizeof(int64_t) * (size_t)(nvars ? nvars : 1));
    if (!u->var_bits) { free(u); return NULL; }
    memcpy(u->var_bits, var_bits, sizeof(int64_t) * (size_t)nvars);
    return u;
}

/* p's index in T. */
static int tnum(ManyanCompUnit *u, void *p) {
    for (int i = u->nln - 1; i >= 0 && i >= u->nln - 64; i--) if (u->ln[i] == p) return i;   /* the recent: most are */
    for (int i = 0; i < u->nln; i++) if (u->ln[i] == p) return i;
    if (u->nln == u->capln) {
        int cap = u->capln ? 2 * u->capln : 256;
        void **ln = realloc(u->ln, sizeof *ln * (size_t)cap);
        if (!ln) { u->code.oom = 1; return 0; }
        u->ln = ln, u->capln = cap;
    }
    u->ln[u->nln] = p;
    return u->nln++;
}

static int nassigned(ManyanCompUnit *u, const char *as) {
    int n = 0;
    for (int i = 0; i < u->nvars; i++) n += as[i];
    return n;
}

/* The function made for key, or -1, a new one numbered in *fn. */
static int made(ManyanCompUnit *u, Text *key, int *fn) {
    for (int i = 0; i < u->nmade; i++)
        if (u->made[i].n == key->n && !memcmp(u->made[i].key, key->s, key->n)) { free(key->s); return u->made[i].fn; }
    if (u->nmade == u->capmade) {
        int cap = u->capmade ? 2 * u->capmade : 64;
        Made *m = realloc(u->made, sizeof *m * (size_t)cap);
        if (!m) { u->code.oom = 1; free(key->s); *fn = u->nfn++; return -1; }
        u->made = m, u->capmade = cap;
    }
    *fn = u->nfn++;
    u->made[u->nmade++] = (Made){key->s, key->n, *fn};
    return -1;
}

static void key_of(Text *key, char kind, const ManyanCompNode *s, int by_gen, const Kont *k, int nk, const char *as, int nvars) {
    put(key, "%c%p.%d|", kind, s ? s->ln : NULL, by_gen);   /* the checker's nodes, which last */
    for (int i = 0; i < nk; i++) put(key, "%p.%d,", k[i].s->ln, k[i].i);
    for (int i = 0; i < nvars; i++) put(key, "%c", as[i] ? '1' : '0');
}

static void expr_b(ManyanCompUnit *u, Text *t, const ManyanCompNode *x);
static void expr_id(ManyanCompUnit *u, Text *t, const ManyanCompNode *x);
static void value_id(ManyanCompUnit *u, Text *t, const ManyanCompNode *x);
static int gen_fn(ManyanCompUnit *u, const ManyanCompNode *s, const Kont *k, int nk, const char *as);
static int cont_fn(ManyanCompUnit *u, const Kont *k, int nk, const char *as);
static int formula_fn(ManyanCompUnit *u, const ManyanCompNode *s, int by_gen, const char *as);

/* A function of its own: its prototype, and its body in body, put once whole. */
static void fn_start(ManyanCompUnit *u, Text *body, const char *type, char kind, int fn) {
    put(&u->protos, "static %s %c%d(void);\n", type, kind, fn);
    put(body, "static %s %c%d(void) {\n", type, kind, fn);
}

static void fn_end(ManyanCompUnit *u, Text *body) {
    put(body, "}\n");
    put(&u->code, "%.*s", (int)body->n, body->s ? body->s : "");
    u->code.oom |= body->oom;
    free(body->s);
}

/* An expression, as a function of its own: for an order the C does not
   fix, or a loop. */
static void helper(ManyanCompUnit *u, Text *t, const char *type, void (*write)(ManyanCompUnit *, Text *, const ManyanCompNode *), const ManyanCompNode *x) {
    int fn = u->nfn++;
    Text body = {0};
    fn_start(u, &body, type, 'e', fn);
    write(u, &body, x);
    fn_end(u, &body);
    put(t, "e%d()", fn);
}

/* x's place, in w and at. */
static void place(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_VAR:
        if (x->next) put(t, "if (!ASG[%lld]) A->fail();\nw = NXT(%lld), at = 0;\n", (long long)x->k, (long long)x->k);
        else put(t, "w = CUR(%lld), at = 0;\n", (long long)x->k);
        return;
    case LN_FIELD:
        place(u, t, x->a[0]);
        put(t, "at += %lld;\n", (long long)x->k);
        return;
    case LN_APPLY:
        place(u, t, x->a[0]);
        put(t, "{ int key = ");
        value_id(u, t, x->a[1]);
        put(t, ";\nat += 2 + (int64_t)A->slot_of(T[%d], key) * %lld; }\n", tnum(u, x->a[0]->layout), (long long)x->bits);
        return;
    case LN_TARGET:
        put(t, "w = NXT(%lld), at = 0;\n", (long long)x->k);
        return;
    }
    put(t, "A->place(T[%d], &w, &at);\n", tnum(u, x->ln));
}

static void w_read(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, t, x->a[0]);
    put(t, "return A->rid(T[%d], (int)GET(w, at, %lld));\n", tnum(u, x->layout), (long long)x->bits);
}

static void w_int(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "int64_t a = ");
    expr_id(u, t, x->a[0]);
    put(t, ";\nint64_t b = ");
    expr_id(u, t, x->a[1]);
    put(t, ";\nint64_t v = 0;\n(void)v;\n");
    switch (x->intop) {
    case '<': put(t, "return a < b;\n"); return;
    case 'l': put(t, "return a <= b;\n"); return;
    case '>': put(t, "return a > b;\n"); return;
    case 'g': put(t, "return a >= b;\n"); return;
    case '+': put(t, "if (__builtin_add_overflow(a, b, &v) || !FITS(v)) A->fail();\nreturn v;\n"); return;
    case '-': put(t, "if (__builtin_sub_overflow(a, b, &v) || !FITS(v)) A->fail();\nreturn v;\n"); return;
    case '*': put(t, "if (__builtin_mul_overflow(a, b, &v) || !FITS(v)) A->fail();\nreturn v;\n"); return;
    case '%': put(t, "if (b <= 0) A->fail();\nv = a %% b;\nreturn v < 0 ? v + b : v;\n"); return;
    case '/': put(t, "if (b <= 0) A->fail();\nv = a / b;\nif (a %% b != 0 && (a < 0) != (b < 0)) v--;\nif (!FITS(v)) A->fail();\nreturn v;\n"); return;
    }
    put(t, "A->fail();\nreturn 0;\n");
}

static void w_eq(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "int64_t a = ");
    expr_id(u, t, x->a[0]);
    put(t, ";\nint64_t b = ");
    expr_id(u, t, x->a[1]);
    if (x->a[0]->t == LT_ID) put(t, ";\nint eq = CLS[a] == CLS[b] || A->ids_equal((int)a, (int)b);\n");
    else put(t, ";\nint eq = a == b;\n");
    put(t, "return %seq;\n", x->op == LN_EQ ? "" : "!");
}

static void w_equiv(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "int a = ");
    expr_b(u, t, x->a[0]);
    put(t, ";\nreturn a == ");
    expr_b(u, t, x->a[1]);
    put(t, ";\n");
}

/* \E, \A over a subset's bits or a domain's ids: as ly_b. */
static void w_quant(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    int any = x->op == LN_EXISTS;
    const ManyanCompNode *d = x->a[0];
    if (d->t == LT_P) {
        put(t, "uint64_t *w; int64_t at;\n");
        place(u, t, d);
        put(t, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
        if (x->nfilt) put(t, "for (int r = A->next_passing(T[%d], w, at, -1); r >= 0; r = A->next_passing(T[%d], w, at, r)) {\n", tnum(u, x->ln), tnum(u, x->ln));
        else put(t, "for (int r = NEXTR(w, at, %d, -1); r >= 0; r = NEXTR(w, at, %d, r)) {\n", d->nelems, d->nelems);
        put(t, "F[%d] = A->rid(T[%d], r);\n", x->slot, tnum(u, d->sub));
    } else {
        put(t, "int *ids, n = A->dom_list(T[%d], &ids);\nfor (int i = 0; i < n; i++) {\nF[%d] = ids[i];\n", tnum(u, d->ln), x->slot);
    }
    put(t, "if (");
    expr_b(u, t, x->a[1]);
    put(t, " == %d) return %d;\n}\nreturn %d;\n", any, any, !any);
}

/* x's value's id, whatever its type (ly_value_id). */
static void value_id(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    if (x->t == LT_ID) expr_id(u, t, x);
    else if (x->t == LT_B) { put(t, "A->bool_id("); expr_b(u, t, x); put(t, ")"); }
    else { put(t, "A->int_id("); expr_id(u, t, x); put(t, ")"); }
}

static void w_dot(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "int id = (int)");
    expr_id(u, t, x->a[0]);
    put(t, ";\nint *tb = *(int **)T[%d];\nreturn id < *(int *)T[%d] && tb[id] ? tb[id] - 1 : A->dot(T[%d], id);\n", tnum(u, x->tab), tnum(u, x->ntab), tnum(u, x->ln));
}

/* LN_TOINT of an atom read: each rank's integer, kept by the checker */
static void w_toint(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    const ManyanCompNode *r = x->a[0];
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, t, r->a[0]);
    put(t, "int k = (int)GET(w, at, %lld);\nint64_t *iv = *(int64_t **)T[%d];\n"
           "return iv && k < *(int *)T[%d] && (*(int **)T[%d])[k] ? iv[k] : A->toint_rank(T[%d], k);\n",
        (long long)r->bits, tnum(u, x->ival), tnum(u, x->ntab), tnum(u, x->tab), tnum(u, x->ln));
}

static void w_in(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "int id = ");
    value_id(u, t, x->a[0]);
    put(t, ";\nint r = A->rank_id(T[%d], id);\nif (r < 0) A->fail();\nuint64_t *w; int64_t at;\n", tnum(u, x->a[1]->sub));
    place(u, t, x->a[1]);
    put(t, "at += 1 + r;\nreturn (int)(w[at >> 6] >> (at & 63) & 1);\n");
}

/* LN_RANK: by an atom read's rank, each answer kept once found */
static void w_rank(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, t, x->a[0]->a[0]);   /* a[0] is the atom read */
    put(t, "int r = (int)GET(w, at, %lld);\nif (r >= *(int *)T[%d]) A->fail();\n"
           "if (!(*(int **)T[%d])[r]) { int v = 1 + ", (long long)x->bits, tnum(u, x->ntab), tnum(u, x->tab));
    expr_b(u, t, x->a[1]);
    put(t, "; (*(int **)T[%d])[r] = v; }\nreturn (*(int **)T[%d])[r] - 1;\n", tnum(u, x->tab), tnum(u, x->tab));
}

static void expr_b(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_IN: helper(u, t, "int", w_in, x); return;
    case LN_RANK: helper(u, t, "int", w_rank, x); return;
    case LN_CONST: put(t, "%d", (int)x->k); return;
    case LN_NOT: put(t, "!"); expr_b(u, t, x->a[0]); return;
    case LN_AND: case LN_OR:
        put(t, "(");
        for (int i = 0; i < x->n; i++) {
            if (i) put(t, x->op == LN_AND ? " && " : " || ");
            expr_b(u, t, x->a[i]);
        }
        put(t, x->n ? ")" : "%d)", x->op == LN_AND);
        return;
    case LN_IMPLIES: put(t, "(!"); expr_b(u, t, x->a[0]); put(t, " || "); expr_b(u, t, x->a[1]); put(t, ")"); return;
    case LN_EQUIV: helper(u, t, "int", w_equiv, x); return;
    case LN_EQ: case LN_NEQ: helper(u, t, "int", w_eq, x); return;
    case LN_EXISTS: case LN_FORALL: helper(u, t, "int", w_quant, x); return;
    case LN_IF: put(t, "("); expr_b(u, t, x->a[0]); put(t, " ? "); expr_b(u, t, x->a[1]); put(t, " : "); expr_b(u, t, x->a[2]); put(t, ")"); return;
    case LN_INT: put(t, "(int)"); expr_id(u, t, x); return;
    }
    put(t, "A->b(T[%d] /* %d */)", tnum(u, x->ln), x->op);
}

static void expr_id(ManyanCompUnit *u, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_CONST: put(t, "(int64_t)%lldLL", (long long)x->k); return;
    case LN_SLOT: put(t, "F[%lld]", (long long)x->k); return;
    case LN_READ:
        if (x->atom) { put(t, "(int64_t)"); helper(u, t, "int", w_read, x); return; }
        break;
    case LN_INT: helper(u, t, "int64_t", w_int, x); return;
    case LN_IF: put(t, "("); expr_b(u, t, x->a[0]); put(t, " ? "); expr_id(u, t, x->a[1]); put(t, " : "); expr_id(u, t, x->a[2]); put(t, ")"); return;
    case LN_DOT: helper(u, t, "int64_t", w_dot, x); return;
    case LN_TOINT:
        if (x->a[0]->op == LN_READ && x->a[0]->atom) { helper(u, t, "int64_t", w_toint, x); return; }
        break;
    case LN_EVAL: break;
    default: put(t, "(int64_t)"); expr_b(u, t, x); return;
    }
    put(t, "A->id(T[%d] /* %d */)", tnum(u, x->ln), x->op);
}

/* x written at w + at, of layout l (ly_write_value). */
static void write_value(ManyanCompUnit *u, Text *t, const ManyanCompNode *l, const char *w, const char *at, const ManyanCompNode *x) {
    if (x->t == LT_I && l->atom) {
        put(t, "A->write_int(T[%d], %s, %s, ", tnum(u, l->layout), w, at);
        expr_id(u, t, x);
    } else {
        put(t, "A->write(T[%d], %s, %s, ", tnum(u, l->layout), w, at);
        value_id(u, t, x);
    }
    put(t, ");\n");
}

/* s's x' = e written at d (ly_assign_to), as a function of its own. */
static int assign_fn(ManyanCompUnit *u, const ManyanCompNode *s) {
    const ManyanCompNode *r = s->a[0];
    long long nw = (s->bits + 63) / 64;
    int fn = u->nfn++;
    Text b = {0};
    put(&u->protos, "static void a%d(uint64_t *d);\n", fn);
    put(&b, "static void a%d(uint64_t *d) {\n", fn);
    if (r->op == LN_EXCEPT || r->op == LN_WITH || r->t == LT_P) {
        put(&b, "uint64_t *w; int64_t at;\n");
        place(u, &b, r->op == LN_EXCEPT || r->op == LN_WITH ? r->a[0] : r);
        put(&b, "if (at) { for (int j = 0; j < %lld; j++) d[j] = 0; COPY(d, 0, w, at, %lld); }\nelse for (int j = 0; j < %lld; j++) d[j] = w[j];\n",
            nw, (long long)s->bits, nw);
        if (r->op == LN_EXCEPT)
            for (int i = 1; i < r->n; i += 2) {
                const ManyanCompNode *v = r->a[i + 1];
                put(&b, "{\n");
                place(u, &b, r->a[i]);
                if (v->op == LN_WITH) {   /* @ \cup {...} */
                    put(&b, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
                    for (int k = 1; k < v->n; k++) {
                        put(&b, "{ int rk = A->rank_put(T[%d], ", tnum(u, v->sub));
                        value_id(u, &b, v->a[k]);
                        put(&b, ");\nif (rk < 0) A->fail();\nint64_t q = at + 1 + rk;\nw[q >> 6] |= (uint64_t)1 << (q & 63); }\n");
                    }
                } else write_value(u, &b, r->a[i], "w", "at", v);
                put(&b, "}\n");
            }
        else if (r->op == LN_WITH) {
            put(&b, "if (d[0] & 1) A->fail();\n");
            for (int i = 1; i < r->n; i++) {
                put(&b, "{ int rk = A->rank_put(T[%d], ", tnum(u, s->sub));
                value_id(u, &b, r->a[i]);
                put(&b, ");\nif (rk < 0) A->fail();\nd[(1 + rk) >> 6] |= (uint64_t)1 << ((1 + rk) & 63); }\n");
            }
        }
    } else {
        put(&b, "for (int j = 0; j < %lld; j++) d[j] = 0;\n", nw);
        write_value(u, &b, s, "d", "0", r);
    }
    fn_end(u, &b);
    return fn;
}

/* ly_cont: k's rest, every variable being assigned or not. */
static void cont_body(ManyanCompUnit *u, Text *t, const Kont *k, int nk, const char *as);

/* ly_and: s's conjuncts from i, then k. */
static void and_body(ManyanCompUnit *u, Text *t, const ManyanCompNode *s, int i, const Kont *k, int nk, const char *as) {
    int from = i;
    for (; i < s->n && s->a[i]->op == SN_GUARD; i++) {
        put(t, "if (!");
        expr_b(u, t, s->a[i]->a[0]);
        put(t, ") return;\n");
    }
    if (i > from && nassigned(u, as) == u->nvars) {
        for (; i < s->n; i++) put(t, "if (!f%d()) return;\n", formula_fn(u, s->a[i], 0, as));
        cont_body(u, t, k, nk, as);
        return;
    }
    if (i == s->n) { cont_body(u, t, k, nk, as); return; }
    if (i + 1 == s->n) { put(t, "g%d();\n", gen_fn(u, s->a[i], k, nk, as)); return; }
    Kont *rest = malloc(sizeof *rest * (size_t)(nk + 1));
    if (!rest) { u->code.oom = 1; return; }
    rest[0] = (Kont){s, i + 1};
    memcpy(rest + 1, k, sizeof *k * (size_t)nk);
    put(t, "g%d();\n", gen_fn(u, s->a[i], rest, nk + 1, as));
    free(rest);
}

static void cont_body(ManyanCompUnit *u, Text *t, const Kont *k, int nk, const char *as) {
    if (!nk) {
        put(t, nassigned(u, as) == u->nvars ? "A->found();\n" : "A->fail();\n");
        return;
    }
    if (nassigned(u, as) < u->nvars) { and_body(u, t, k[0].s, k[0].i, k + 1, nk - 1, as); return; }
    for (int i = k[0].i; i < k[0].s->n; i++) put(t, "if (!f%d()) return;\n", formula_fn(u, k[0].s->a[i], 0, as));
    cont_body(u, t, k + 1, nk - 1, as);
}

static int cont_fn(ManyanCompUnit *u, const Kont *k, int nk, const char *as) {
    Text key = {0};
    int fn, was;
    key_of(&key, 'k', NULL, 0, k, nk, as, u->nvars);
    if ((was = made(u, &key, &fn)) >= 0) return was;
    Text body = {0};
    fn_start(u, &body, "void", 'g', fn);
    cont_body(u, &body, k, nk, as);
    fn_end(u, &body);
    return fn;
}

/* s, then k, by the interpreter (ly_gen), k its chain of LyK. */
static void interpreted(ManyanCompUnit *u, Text *t, const ManyanCompNode *s, const Kont *k, int nk) {
    put(t, "void *ks[%d]; int is[%d];\n", nk + 1, nk + 1);
    for (int i = 0; i < nk; i++) put(t, "ks[%d] = T[%d], is[%d] = %d;\n", i, tnum(u, k[i].s->ln), i, k[i].i);
    put(t, "A->gen(T[%d], %d, ks, is);\n", tnum(u, s->ln), nk);
}

/* ly_gen: s, then k. */
static void gen_body(ManyanCompUnit *u, Text *t, const ManyanCompNode *s, const Kont *k, int nk, const char *as) {
    switch (s->op) {
    case SN_AND: and_body(u, t, s, 0, k, nk, as); return;
    case SN_OR:
        for (int i = 0; i < s->n; i++) put(t, "g%d();\n", gen_fn(u, s->a[i], k, nk, as));
        return;
    case SN_EXISTS: {
        const ManyanCompNode *d = s->a[0];
        int body = gen_fn(u, s->a[1], k, nk, as);
        if (d->t == LT_P) {
            put(t, "uint64_t *w; int64_t at;\n");
            place(u, t, d);
            put(t, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
            if (s->nfilt) put(t, "for (int r = A->next_passing(T[%d], w, at, -1); r >= 0; r = A->next_passing(T[%d], w, at, r)) {\n", tnum(u, s->ln), tnum(u, s->ln));
            else put(t, "for (int r = NEXTR(w, at, %d, -1); r >= 0; r = NEXTR(w, at, %d, r)) {\n", d->nelems, d->nelems);
            put(t, "F[%d] = A->rid(T[%d], r);\ng%d();\n}\n", s->slot, tnum(u, d->sub), body);
        } else
            put(t, "int *ids, n = A->dom_list(T[%d], &ids);\nfor (int i = 0; i < n; i++) {\nF[%d] = ids[i];\ng%d();\n}\n", tnum(u, d->ln), s->slot, body);
        return;
    }
    case SN_FORALL:
        if (!s->plain) { interpreted(u, t, s, k, nk); return; }   /* a body that generates */
        put(t, "if (!f%d()) return;\n", formula_fn(u, s, 1, as));
        cont_body(u, t, k, nk, as);
        return;
    case SN_IF:
        put(t, "if (");
        expr_b(u, t, s->a[0]);
        put(t, ") g%d();\nelse g%d();\n", gen_fn(u, s->a[1], k, nk, as), gen_fn(u, s->a[2], k, nk, as));
        return;
    case SN_IMPLIES:
        put(t, "if (");
        expr_b(u, t, s->a[0]);
        put(t, ") g%d();\nelse g%d();\n", gen_fn(u, s->a[1], k, nk, as), cont_fn(u, k, nk, as));
        return;
    case SN_GUARD:
        put(t, "if (!");
        expr_b(u, t, s->a[0]);
        put(t, ") return;\n");
        cont_body(u, t, k, nk, as);
        return;
    case SN_ASSIGN: {
        int v = (int)s->k;
        if (as[v]) {   /* a formula, x' = e */
            put(t, "if (!A->assign_holds(T[%d])) return;\n", tnum(u, s->ln));
            cont_body(u, t, k, nk, as);
            return;
        }
        char *now = malloc((size_t)u->nvars);
        if (!now) { u->code.oom = 1; return; }
        memcpy(now, as, (size_t)u->nvars);
        now[v] = 1;
        put(t, "a%d(NXT(%d));\nASG[%d] = 1, (*A->nassigned)++;\ng%d();\nASG[%d] = 0, (*A->nassigned)--;\n",
            assign_fn(u, s), v, v, cont_fn(u, k, nk, now), v);
        free(now);
        return;
    }
    case SN_UNCHANGED: {
        for (int i = 0; i < s->ndom; i++)
            if (as[s->dom[i]]) { put(t, "A->fail();\n"); return; }   /* x' = x of an x assigned: the engine's */
        char *now = malloc((size_t)u->nvars);
        if (!now) { u->code.oom = 1; return; }
        memcpy(now, as, (size_t)u->nvars);
        for (int i = 0; i < s->ndom; i++) {
            int v = s->dom[i];
            now[v] = 1;
            put(t, "for (int j = 0; j < %lld; j++) NXT(%d)[j] = CUR(%d)[j];\nASG[%d] = 1;\n", (long long)((u->var_bits[v] + 63) / 64), v, v, v);
        }
        put(t, "*A->nassigned += %d;\ng%d();\n*A->nassigned -= %d;\n", s->ndom, cont_fn(u, k, nk, now), s->ndom);
        for (int i = 0; i < s->ndom; i++) put(t, "ASG[%d] = 0;\n", s->dom[i]);
        free(now);
        return;
    }
    }
    interpreted(u, t, s, k, nk);
}

static int gen_fn(ManyanCompUnit *u, const ManyanCompNode *s, const Kont *k, int nk, const char *as) {
    Text key = {0};
    int fn, was;
    key_of(&key, 'g', s, 0, k, nk, as, u->nvars);
    if ((was = made(u, &key, &fn)) >= 0) return was;
    Text body = {0};
    fn_start(u, &body, "void", 'g', fn);
    gen_body(u, &body, s, k, nk, as);
    fn_end(u, &body);
    return fn;
}

/* ly_formula_by: s as a formula, every variable assigned or not as as says. */
static void formula_body(ManyanCompUnit *u, Text *t, const ManyanCompNode *s, int by_gen, const char *as) {
    switch (s->op) {
    case SN_GUARD: put(t, "return "); expr_b(u, t, s->a[0]); put(t, ";\n"); return;
    case SN_AND: case SN_OR:
        for (int i = 0; i < s->n; i++) put(t, s->op == SN_AND ? "if (!f%d()) return 0;\n" : "if (f%d()) return 1;\n", formula_fn(u, s->a[i], by_gen, as));
        put(t, "return %d;\n", s->op == SN_AND);
        return;
    case SN_IF:
        put(t, "return ");
        expr_b(u, t, s->a[0]);
        put(t, " ? f%d() : f%d();\n", formula_fn(u, s->a[1], by_gen, as), formula_fn(u, s->a[2], by_gen, as));
        return;
    case SN_IMPLIES:
        put(t, "return !");
        expr_b(u, t, s->a[0]);
        put(t, " || f%d();\n", formula_fn(u, s->a[1], by_gen, as));
        return;
    case SN_FORALL:
        put(t, "int64_t ids[4096];\nint n = A->elements(T[%d], ids);\nfor (int t = 0; t < n; t++) {\nF[%d] = ids[%s];\nif (!f%d()) return 0;\n}\nreturn 1;\n",
            tnum(u, s->a[0]->ln), s->slot, by_gen ? "!t ? 0 : n - t" : "t", formula_fn(u, s->a[1], by_gen, as));
        return;
    case SN_ASSIGN:
        if (!as[s->k]) { put(t, "A->fail();\nreturn 0;\n"); return; }
        put(t, "return A->assign_holds(T[%d]);\n", tnum(u, s->ln));
        return;
    }
    put(t, "A->fail();\nreturn 0;\n");   /* \E as a formula: the engine's */
}

static int formula_fn(ManyanCompUnit *u, const ManyanCompNode *s, int by_gen, const char *as) {
    Text key = {0};
    int fn, was;
    key_of(&key, 'f', s, by_gen, NULL, 0, as, u->nvars);
    if ((was = made(u, &key, &fn)) >= 0) return was;
    Text body = {0};
    fn_start(u, &body, "int", 'f', fn);
    formula_body(u, &body, s, by_gen, as);
    fn_end(u, &body);
    return fn;
}

int manyan_comp_action(ManyanCompUnit *u, const ManyanCompNode *root, const char *name) {
    Text code = u->code, protos = u->protos;
    int nfn = u->nfn, nmade = u->nmade, nln = u->nln;
    u->code = (Text){0}, u->protos = (Text){0};
    char *none = calloc(1, (size_t)u->nvars + 1);
    if (!none) return 0;
    int fn = gen_fn(u, root, NULL, 0, none);
    free(none);
    if (u->code.oom || u->protos.oom) {   /* as before it */
        free(u->code.s), free(u->protos.s);
        for (int i = nmade; i < u->nmade; i++) free(u->made[i].key);
        u->code = code, u->protos = protos, u->nfn = nfn, u->nmade = nmade, u->nln = nln;
        return 0;
    }
    put(&protos, "%.*s", (int)u->protos.n, u->protos.s ? u->protos.s : "");
    put(&code, "%.*svoid %s(void) { g%d(); }\n", (int)u->code.n, u->code.s ? u->code.s : "", name, fn);
    free(u->code.s), free(u->protos.s);
    u->code = code, u->protos = protos;
    return 1;
}

#define STR_(...) #__VA_ARGS__
#define STR(...) STR_(__VA_ARGS__)

char *manyan_comp_source(ManyanCompUnit *u, size_t *n, void ***ln, int *nln) {
    Text t = {0};
    put(&t, "#include <stdint.h>\ntypedef struct { %s } Api;\n", STR(MANYAN_COMP_API_FIELDS));
    put(&t, "static const Api *A;\nstatic void *const *T;\nvoid comp_init(const Api *a, void *const *t) { A = a, T = t; }\n"
            "#define CUR(v) ((*A->cur)[v])\n#define NXT(v) ((*A->next)[v])\n#define F (*A->frame)\n#define ASG (*A->assigned)\n#define CLS (*A->cls)\n"
            "#define FITS(v) (*A->wide || (v) == (int32_t)(v))\n"
            "static inline uint64_t GET(const uint64_t *w, int64_t at, int64_t width) {\n"
            "if (!width) return 0;\nint64_t i = at >> 6, s = at & 63;\nuint64_t v = w[i] >> s;\n"
            "if (s && s + width > 64) v |= w[i + 1] << (64 - s);\nreturn width < 64 ? v & (((uint64_t)1 << width) - 1) : v;\n}\n"
            "static inline void PUT(uint64_t *w, int64_t at, int64_t width, uint64_t v) {\n"
            "if (!width) return;\nif (width < 64) v &= ((uint64_t)1 << width) - 1;\nint64_t i = at >> 6, s = at & 63;\n"
            "w[i] |= v << s;\nif (s && s + width > 64) w[i + 1] |= v >> (64 - s);\n}\n"
            "static inline void CLEAR(uint64_t *w, int64_t at, int64_t n) {\n"
            "while (n > 0) { int64_t i = at >> 6, s = at & 63, m = n < 64 - s ? n : 64 - s;\n"
            "w[i] &= ~((m == 64 ? ~(uint64_t)0 : ((uint64_t)1 << m) - 1) << s); at += m, n -= m; }\n}\n"
            "static inline void COPY(uint64_t *dw, int64_t dat, const uint64_t *sw, int64_t sat, int64_t n) {\n"
            "CLEAR(dw, dat, n);\nwhile (n > 0) { int64_t m = n < 64 ? n : 64; PUT(dw, dat, m, GET(sw, sat, m)); dat += m, sat += m, n -= m; }\n}\n"
            "static inline int NEXTR(const uint64_t *w, int64_t at, int n, int r) {\n"
            "for (int64_t q = at + 1 + r + 1, end = at + 1 + n; q < end;) {\nint64_t s = q & 63;\nuint64_t word = w[q >> 6] >> s;\n"
            "if (word) { int64_t b = q + __builtin_ctzll(word); return b < end ? (int)(b - at - 1) : -1; }\nq += 64 - s;\n}\nreturn -1;\n}\n");
    put(&t, "%.*s%.*s", (int)u->protos.n, u->protos.s ? u->protos.s : "", (int)u->code.n, u->code.s ? u->code.s : "");
    int oom = t.oom || u->code.oom || u->protos.oom;
    *ln = u->ln, *nln = u->nln;
    for (int i = 0; i < u->nmade; i++) free(u->made[i].key);
    free(u->made), free(u->code.s), free(u->protos.s), free(u->var_bits), free(u);
    if (oom) { free(t.s), free(*ln); *ln = NULL, *nln = 0; return NULL; }
    *n = t.n;
    return t.s;
}
