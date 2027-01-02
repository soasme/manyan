/* manyan-comp: building and loading the C the checker generates
   (manyan-comp.h). */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include "manyan-comp.h"

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) || SIZE_MAX <= UINT32_MAX   /* no fork: as manyan.c's FORKS */

ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n) { (void)src, (void)n; return NULL; }
__unsafe ManyanCompBuild *_Owned _Nullable manyan_comp_build_parts(const char *__unsafe_indexable const *__unsafe_indexable src, const size_t *__unsafe_indexable n, int nparts) { (void)src, (void)n, (void)nparts; return NULL; }
int manyan_comp_done(ManyanCompBuild *b, int wait) { (void)b, (void)wait; return 1; }
void *_Owned _Nullable manyan_comp_load(ManyanCompBuild *_Owned b) { free(b); return NULL; }
void manyan_comp_abandon(ManyanCompBuild *_Owned b) { free(b); }
void manyan_comp_stop(ManyanCompBuild *_Nullable b) { (void)b; }
void *_Nullable manyan_comp_symbol(void *lib, const char *__null_terminated name) { (void)lib, (void)name; return NULL; }
static int ncpus(void) { return 1; }

#else
#include <dlfcn.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

struct ManyanCompBuild {
    pid_t pid, owner;
    int status, done, nparts;
    char dir[4096], lib[4200];
};

/* What safecc takes on trust of libc: a path snprintf or mkdtemp wrote in
   a buffer of n bytes; cc's command line; a library or symbol looked up. */
__unsafe static const char *__null_terminated path(const char *__counted_by(n) p, size_t n) { (void)n; return __unsafe_forge_null_terminated(const char *, p); }
#define PATH(b) path(b, sizeof b)
__unsafe static int made_dir(char *__counted_by(n) dir, size_t n) { (void)n; return mkdtemp(dir) != NULL; }

/* Part i of the code (ext 'c') and what cc makes of it (ext 'o'), in the build's directory. */
__unsafe static void part_path(const ManyanCompBuild *b, int i, char ext, char *out, size_t n) {
    if (b->nparts == 1) snprintf(out, n, "%s/jit.%c", b->dir, ext);
    else snprintf(out, n, "%s/jit-%d.%c", b->dir, i, ext);
}

#ifdef __linux__   /* no libc of its own, nor its headers: a static Manyan's glibc loads no other (#146) */
#define FREESTANDING "-nostdlib", "-ffreestanding",
#else
#define FREESTANDING
#endif
__unsafe static void run_cc(const char *__null_terminated cc, const char *__null_terminated lib, const char *__null_terminated src) {
    execlp(cc, cc, "-O1", "-fPIC", "-shared", FREESTANDING "-w", "-o", lib, src, (char *)NULL);
}
__unsafe static void run_cc_part(const char *__null_terminated cc, const char *__null_terminated obj, const char *__null_terminated src) {
    execlp(cc, cc, "-O1", "-fPIC", "-c", FREESTANDING "-w", "-o", obj, src, (char *)NULL);
}
__unsafe static void run_link(const char *__null_terminated cc, const char *__null_terminated lib, const char *__unsafe_indexable *__unsafe_indexable objs, int n) {
    const char *argv[64 + 8];
    int k = 0;
    argv[k++] = cc, argv[k++] = "-shared";
#ifdef __linux__
    argv[k++] = "-nostdlib";
#endif
    argv[k++] = "-o", argv[k++] = lib;
    for (int i = 0; i < n; i++) argv[k++] = objs[i];
    argv[k] = NULL;
    execvp(cc, (char *const *)argv);
}
static int ncpus(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return n < 1 ? 1 : n > 64 ? 64 : (int)n;
}
__unsafe static void *__single _Owned _Nullable library(const char *__null_terminated lib) { return dlopen(lib, RTLD_NOW | RTLD_LOCAL); }
__unsafe static void *_Nullable symbol(void *lib, const char *__null_terminated name) { return dlsym(lib, name); }

static void files_gone(ManyanCompBuild *b) {
    if (getenv("MANYAN_JIT_KEEP")) return;
    char f[4200];
    for (int i = 0; i < b->nparts; i++) {
        part_path(b, i, 'c', f, sizeof f), unlink(PATH(f));
        if (b->nparts > 1) part_path(b, i, 'o', f, sizeof f), unlink(PATH(f));
    }
    unlink(PATH(b->lib)), rmdir(PATH(b->dir));
}

/* What a build of several parts does in its child: cc on each in turn at once, then the library from their objects. */
__unsafe static _Noreturn void build_parts(const ManyanCompBuild *b) {
    const char *_Nullable cc = getenv("MANYAN_JIT_CC");
    const char *__null_terminated c = cc && *cc ? cc : "cc";
    char src[64][4200], obj[64][4200];
    const char *__unsafe_indexable objs[64];
    for (int i = 0; i < b->nparts; i++) {
        part_path(b, i, 'c', src[i], sizeof src[i]), part_path(b, i, 'o', obj[i], sizeof obj[i]);
        objs[i] = PATH(obj[i]);
        if (fork() == 0) run_cc_part(c, objs[i], PATH(src[i])), _exit(127);
    }
    int bad = 0, status;
    for (int i = 0; i < b->nparts; i++)
        if (wait(&status) < 0 || !WIFEXITED(status) || WEXITSTATUS(status)) bad = 1;
    if (!bad) run_link(c, PATH(b->lib), objs, b->nparts);
    _exit(127);
}

/* Starts cc on the n parts of the code, which are one library. */
__unsafe ManyanCompBuild *_Owned _Nullable manyan_comp_build_parts(const char *__unsafe_indexable const *__unsafe_indexable src, const size_t *__unsafe_indexable n, int nparts) {
    if (nparts < 1 || nparts > 64) return NULL;
    ManyanCompBuild *_Owned _Nullable b = calloc(1, sizeof *b);
    if (!b) return NULL;
    const char *_Nullable tmp = getenv("TMPDIR");
    snprintf(b->dir, sizeof b->dir, "%s/manyan-jit-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    if (!made_dir(b->dir, sizeof b->dir)) { free(b); return NULL; }
    b->nparts = nparts;
    snprintf(b->lib, sizeof b->lib, "%s/jit.so", PATH(b->dir));
    int ok = 1;
    for (int i = 0; i < nparts && ok; i++) {
        char f[4200];
        part_path(b, i, 'c', f, sizeof f);
        FILE *_Nullable fp = fopen(PATH(f), "w");
        ok = fp && fwrite(__unsafe_forge_bidi_indexable(const char *, src[i], n[i]), 1, n[i], fp) == n[i];
        if (fp && fclose(fp)) ok = 0;   /* closed even when its flush fails, as on a full disk */
    }
    pid_t pid = ok ? fork() : -1;
    if (pid == 0) {
        setpgid(0, 0);
        if (nparts > 1) build_parts(b);
        char f[4200];
        part_path(b, 0, 'c', f, sizeof f);
        const char *_Nullable cc = getenv("MANYAN_JIT_CC");
        run_cc(cc && *cc ? cc : "cc", PATH(b->lib), PATH(f));
        _exit(127);
    }
    if (pid < 0) { files_gone(b); free(b); return NULL; }
    setpgid(pid, pid);
    b->pid = pid, b->owner = getpid();
    return b;
}

__unsafe ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n) {
    const char *__unsafe_indexable one = src;
    size_t len = n;
    ManyanCompBuild *_Owned _Nullable b = NULL;
    __unsafe { b = manyan_comp_build_parts(&one, &len, 1); }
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

typedef struct { size_t cap; char *_Owned _Nullable __counted_by(cap) s; size_t n; int oom; } Text;

/* n bytes more of t. */
static void add(Text *t, const char *__counted_by(n) s, size_t n) {
    if (t->n > t->cap || n > SIZE_MAX / 4 - t->n) { t->oom = 1; return; }
    if (!t->s || n > t->cap - t->n) {
        size_t cap = t->cap ? 2 * t->cap : 4096;
        while (cap - t->n < n) cap *= 2;
        char *_Owned _Nullable more = malloc(cap);
        if (!more) { t->oom = 1; return; }
        if (t->s && t->n <= cap) memcpy(more, t->s, t->n);
        free(_Take(t->s));
        t->s = more;
        t->cap = cap;
    }
    if (t->s && t->n <= t->cap && n <= t->cap - t->n) memcpy(&t->s[t->n], s, n), t->n += n;
    else t->oom = 1;
}

static void add_text(Text *t, const Text *from) {
    if (from->s && from->n <= from->cap) add(t, from->s, from->n);
}

/* What safecc takes on trust of libc: a format, checked by the compiler, and its arguments. */
#if defined(__GNUC__)
__attribute__((format(printf, 2, 3)))
#endif
__unsafe static void put(Text *t, const char *fmt, ...) {
    char b[4096];   /* more than any one put writes: the long texts are add's */
    va_list ap;
    va_start(ap, fmt);
    int k = vsnprintf(b, sizeof b, fmt, ap);
    va_end(ap);
    if (k < 0 || (size_t)k >= sizeof b) t->oom = 1;
    else add(t, b, (size_t)k);
}

/* An action's nodes, the root first (manyan_comp_action). */
typedef struct _View { const ManyanCompNode *__counted_by(n) node; int n; } Tree;

static const ManyanCompNode *node(const Tree *tr, int k) {
    if (k < 0 || k >= tr->n) abort();
    return &tr->node[k];
}

/* x's operand i, which the op it is has: its index. */
static int operand(const ManyanCompNode *x, int i) {
    if (!x->a || i < 0 || i >= x->n) abort();
    return x->a[i];
}

static const ManyanCompNode *arg(const Tree *tr, const ManyanCompNode *x, int i) { return node(tr, operand(x, i)); }

/* What is left of a statement's generation: node s's conjuncts from i, of
   each, innermost first. */
typedef struct { int s, i; } Kont;

typedef struct { size_t at, n; int fn; } Made;   /* a function written, by its key in keys */
typedef struct { size_t at, n, hash; int fn; } Body;   /* a function's text in code, by what it does: its number apart */
typedef struct { int64_t bits; char assigned; } Var;   /* assigned where the code being written is */

struct ManyanCompUnit {
    int nvars;
    Var *_Owned _Nullable __counted_by(nvars) vars;
    Text code, protos, keys;
    ManyanCompTable ln;   /* T */
    size_t nln;
    size_t capmade, nmade;
    Made *_Owned _Nullable __counted_by(capmade) made;
    size_t capbody, nbody;
    Body *_Owned _Nullable __counted_by(capbody) bodies;
    size_t capentry, nentry;
    Body *_Owned _Nullable __counted_by(capentry) entries;   /* the functions the library exports, in code */
    int nfn;
};

ManyanCompUnit *_Owned _Nullable manyan_comp_unit(int nvars, const int64_t *__counted_by(nvars) var_bits) {
    if (nvars < 0) return NULL;
    Var *_Owned _Nullable vars = calloc((size_t)nvars + 1, sizeof *vars);
    if (!vars) return NULL;
    ManyanCompUnit *_Owned _Nullable u = calloc(1, sizeof *u);
    if (!u) { free(vars); return NULL; }
    for (int i = 0; i < nvars; i++) vars[i].bits = var_bits[i];
    u->vars = vars;
    u->nvars = nvars;
    return u;
}

size_t manyan_comp_unit_size(const ManyanCompUnit *u) { return u->code.n + u->protos.n + u->keys.n; }

void manyan_comp_unit_free(ManyanCompUnit *_Owned _Nullable u) {
    if (!u) return;
    free(_Take(u->ln.t)), free(_Take(u->keys.s)), free(_Take(u->made)), free(_Take(u->bodies)), free(_Take(u->entries)), free(_Take(u->code.s)), free(_Take(u->protos.s)), free(_Take(u->vars));
    free(u);
}

static Var *var(ManyanCompUnit *u, int64_t v) {
    if (!u->vars || v < 0 || v >= u->nvars) abort();
    return &u->vars[v];
}

/* p's index in T. */
static int tnum(ManyanCompUnit *u, const void *_Unchecked _Nullable p) {
    ManyanCompTable *t = &u->ln;
    uintptr_t v = (uintptr_t)p;
    for (size_t i = u->nln; t->t && i-- > 0;) if (i < t->n && t->t[i] == v) return (int)i;   /* the recent first: most are */
    if (!t->t || u->nln >= t->n) {
        if (t->n > INT_MAX / 2) { u->code.oom = 1; return 0; }
        int cap = t->n ? 2 * (int)t->n : 256;   /* an int, which calloc's size cannot overflow: safecc's */
        uintptr_t *_Owned _Nullable ln = calloc((size_t)cap, sizeof *ln);
        if (!ln) { u->code.oom = 1; return 0; }
        for (int i = 0; i < cap; i++) {
            if (!t->t || (size_t)i >= t->n || (size_t)i >= u->nln) break;
            ln[i] = t->t[i];
        }
        free(_Take(t->t));
        t->n = (size_t)cap;
        t->t = ln;
    }
    if (!t->t || u->nln >= t->n) abort();
    t->t[u->nln] = v;
    return (int)u->nln++;
}

static int nassigned(ManyanCompUnit *u) {
    int n = 0;
    for (int i = 0; u->vars && i < u->nvars; i++) n += u->vars[i].assigned;
    return n;
}

/* Whether the n bytes of keys from a are those from b. */
static int same(const Text *keys, size_t a, size_t b, size_t n) {
    if (!keys->s || keys->n > keys->cap || a > keys->n || n > keys->n - a || b > keys->n || n > keys->n - b) return 0;
    return !memcmp(&keys->s[a], &keys->s[b], n);
}

/* The function made for the key put in keys from at, or -1, a new one numbered in *fn. */
static int made(ManyanCompUnit *u, size_t at, int *fn) {
    size_t n = u->keys.n - at;
    for (size_t i = 0; u->made && i < u->nmade && i < u->capmade; i++) {
        Made m = u->made[i];
        if (m.n == n && same(&u->keys, m.at, at, n)) { u->keys.n = at; return m.fn; }
    }
    *fn = u->nfn++;
    if (!u->made || u->nmade >= u->capmade) {
        if (u->capmade > INT_MAX / 2) { u->code.oom = 1; return -1; }
        int cap = u->capmade ? 2 * (int)u->capmade : 64;
        Made *_Owned _Nullable m = calloc((size_t)cap, sizeof *m);
        if (!m) { u->code.oom = 1; return -1; }
        for (int i = 0; i < cap; i++) {
            if (!u->made || (size_t)i >= u->capmade || (size_t)i >= u->nmade) break;
            m[i] = u->made[i];
        }
        free(_Take(u->made));
        u->capmade = (size_t)cap;
        u->made = m;
    }
    if (!u->made || u->nmade >= u->capmade) abort();
    u->made[u->nmade++] = (Made){at, n, *fn};
    return -1;
}

/* The function the key's entry, the one made before its body, stands for: the one its text was found to be. */
static int made_as(ManyanCompUnit *u, size_t entry, int fn) {
    if (!u->code.oom && u->made && entry < u->nmade && entry < u->capmade) u->made[entry].fn = fn;
    return fn;
}

/* The key of what a function runs, put at the end of keys: where it starts. */
static size_t key_of(ManyanCompUnit *u, const Tree *tr, char kind, const ManyanCompNode *_Nullable s, int by_gen, const Kont *__counted_by(nk) k, int nk) {
    size_t at = u->keys.n;
    put(&u->keys, "%c%jx.%d|", kind, s ? (uintmax_t)(uintptr_t)s->ln : 0, by_gen);   /* the checker's nodes, which last */
    for (int i = 0; i < nk; i++) put(&u->keys, "%jx.%d,", (uintmax_t)(uintptr_t)node(tr, k[i].s)->ln, k[i].i);
    for (int i = 0; u->vars && i < u->nvars; i++) put(&u->keys, "%c", u->vars[i].assigned ? '1' : '0');
    return at;
}

static void expr_b(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x);
static void expr_id(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x);
static void value_id(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x);
static int gen_fn(ManyanCompUnit *u, const Tree *tr, int s, const Kont *__counted_by(nk) k, int nk);
static int cont_fn(ManyanCompUnit *u, const Tree *tr, const Kont *__counted_by(nk) k, int nk);
static int formula_fn(ManyanCompUnit *u, const Tree *tr, const ManyanCompNode *s, int by_gen);

/* A function of its own: its header, then its body in body, put once whole. */
static void fn_start(Text *body, const char *type, char kind, int fn) {
    put(body, "static %s %c%d(void) {\n", type, kind, fn);
}

/* Byte i of t's text, or -1 past it. */
static int ch(const Text *t, size_t i) { return t->s && i < t->n && i < t->cap ? (unsigned char)t->s[i] : -1; }

/* The bytes of the n of t's from at, a function's text, before its number, and from its parameters on: from and to. */
static void number_of(const Text *t, size_t at, size_t n, size_t *from, size_t *to) {
    size_t p = 0;
    while (p < n && ch(t, at + p) != '(' && ch(t, at + p) >= 0) p++;
    size_t d = p;
    while (d > 0 && ch(t, at + d - 1) >= '0' && ch(t, at + d - 1) <= '9') d--;
    *from = d, *to = p;
}

/* Whether t's text is only a call of a g, which the call can be of: its number, or -1. */
static int forwards(const Text *t) {
    size_t at = 0;
    while (at < t->n && ch(t, at) != '\n' && ch(t, at) >= 0) at++;
    if (ch(t, at + 1) != 'g') return -1;
    long fn = 0;
    size_t i = at + 2;
    for (; ch(t, i) >= '0' && ch(t, i) <= '9' && fn < INT_MAX / 10; i++) fn = fn * 10 + (ch(t, i) - '0');
    if (i == at + 2 || t->n - i != 6 || ch(t, i) != '(' || ch(t, i + 1) != ')' || ch(t, i + 2) != ';' || ch(t, i + 3) != '\n' || ch(t, i + 4) != '}' || ch(t, i + 5) != '\n') return -1;
    return (int)fn;
}

/* Whether the n bytes of a from at are those of b from from. */
static int equal_at(const Text *a, size_t at, const Text *b, size_t from, size_t n) {
    if (!a->s || a->n > a->cap || at > a->n || n > a->n - at) return 0;
    if (!b->s || b->n > b->cap || from > b->n || n > b->n - from) return 0;
    return !memcmp(&a->s[at], &b->s[from], n);
}

/* The function written before, of the text body is but for its number (from to to) and its hash, or -1. */
static int written(const ManyanCompUnit *u, const Text *body, size_t from, size_t to, size_t hash) {
    for (size_t i = 0; u->bodies && i < u->nbody && i < u->capbody; i++) {
        Body b = u->bodies[i];
        if (b.hash != hash || b.n != body->n || b.at > u->code.n || b.n > u->code.n - b.at || !u->code.s) continue;
        size_t bfrom, bto;
        number_of(&u->code, b.at, b.n, &bfrom, &bto);
        if (bfrom == from && bto == to && equal_at(&u->code, b.at, body, 0, from) && equal_at(&u->code, b.at + to, body, to, body->n - to)) return b.fn;
    }
    return -1;
}

/* body's text written as function fn, its header first in protos, and kept by its hash. */
static void write_fn(ManyanCompUnit *u, const Text *body, int fn, size_t hash) {
    if (!u->bodies || u->nbody >= u->capbody) {
        if (u->capbody > INT_MAX / 2) { u->code.oom = 1; return; }
        int cap = u->capbody ? 2 * (int)u->capbody : 64;
        Body *_Owned _Nullable more = calloc((size_t)cap, sizeof *more);
        if (!more) { u->code.oom = 1; return; }
        for (int i = 0; i < cap; i++) {
            if (!u->bodies || (size_t)i >= u->capbody || (size_t)i >= u->nbody) break;
            more[i] = u->bodies[i];
        }
        free(_Take(u->bodies));
        u->capbody = (size_t)cap;
        u->bodies = more;
    }
    size_t head = 0;   /* the header's line, its brace and the line's end not in the prototype */
    while (ch(body, head) != '\n' && ch(body, head) >= 0) head++;
    if (head < 2 || head > body->cap || !body->s) { u->code.oom = 1; return; }
    add(&u->protos, body->s, head - 2);
    add(&u->protos, ";\n", 2);
    size_t i = u->nbody;
    if (!u->bodies || i >= u->capbody) { u->code.oom = 1; return; }
    u->bodies[i] = (Body){u->code.n, body->n, hash, fn};
    u->nbody = i + 1;
    add_text(&u->code, body);
}

/* The function whose text is body's: the one written before with the same text (but for its number), the one a text that only calls another is, else fn, now written. */
static int fn_end(ManyanCompUnit *u, Text *_Empties body, int fn) {
    int found = -1;
    put(body, "}\n");
    if (!body->oom && body->s && body->n <= body->cap) {
        size_t from, to;
        number_of(body, 0, body->n, &from, &to);
        if (from > 0 && ch(body, from - 1) == 'g' && ch(body, 7) == 'v') found = forwards(body);   /* "static void g" */
        size_t hash = 14695981039346656037u;
        for (size_t i = 0; i < body->n; i++)
            if (i < from || i >= to) hash = (hash ^ (unsigned)ch(body, i)) * 1099511628211u;
        if (found < 0) found = written(u, body, from, to, hash);
        if (found < 0) write_fn(u, body, fn, hash), found = fn;
    }
    u->code.oom |= body->oom;
    free(_Take(body->s));
    return found < 0 ? fn : found;
}

/* x's place, in w and at. */
static void place(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_VAR:
        if (x->next) put(t, "if (!ASG[%lld]) A->fail();\nw = NXT(%lld), at = 0;\n", (long long)x->k, (long long)x->k);
        else put(t, "w = CUR(%lld), at = 0;\n", (long long)x->k);
        return;
    case LN_FIELD:
        place(u, tr, t, arg(tr, x, 0));
        put(t, "at += %lld;\n", (long long)x->k);
        return;
    case LN_APPLY:
        place(u, tr, t, arg(tr, x, 0));
        put(t, "{ int key = ");
        value_id(u, tr, t, arg(tr, x, 1));
        put(t, ";\nint cls = CLS[key], sl = cls < *(int *)T[%d] ? (*(int **)T[%d])[cls] : 0;\n"
               "at += 2 + (int64_t)(sl > 0 ? sl - 1 : A->slot_of(T[%d], key)) * %lld; }\n",
            tnum(u, x->ntab), tnum(u, x->tab), tnum(u, arg(tr, x, 0)->layout), (long long)x->bits);
        return;
    case LN_TARGET:
        put(t, "w = NXT(%lld), at = 0;\n", (long long)x->k);
        return;
    case LN_FILTER: {   /* of the successor: a[0]'s bits whose element passes a[1], in words of the node's own; its elements' ids kept by rank */
        if (!x->plain) break;   /* else the checker's, which keeps them while the state and the slots it reads are the same */
        int k = tnum(u, x->ln), n = x->nelems;
        place(u, tr, t, arg(tr, x, 0));
        put(t, "{ static uint64_t fw%d[%lld]; static int fr%d[%d];\nconst uint64_t *sw = w; int64_t sat = at;\n", k, (long long)(x->bits + 63) / 64, k, n + 1);
        put(t, "for (int i = 0; i < %lld; i++) fw%d[i] = 0;\n", (long long)(x->bits + 63) / 64, k);
        put(t, "for (int r = NEXTR(sw, sat, %d, -1); r >= 0; r = NEXTR(sw, sat, %d, r)) {\n", n, n);
        put(t, "if (!fr%d[r]) fr%d[r] = 1 + A->rid(T[%d], r);\nF[%d] = fr%d[r] - 1;\nif (", k, k, tnum(u, x->sub), x->slot, k);
        expr_b(u, tr, t, arg(tr, x, 1));
        put(t, ") fw%d[(1 + r) >> 6] |= (uint64_t)1 << ((1 + r) & 63);\n}\nw = fw%d, at = 0; }\n", k, k);
        return;
    }
    }
    put(t, "A->place(T[%d], &w, &at);\n", tnum(u, x->ln));
}

static void w_read(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, tr, t, arg(tr, x, 0));
    if (x->atom) put(t, "return A->rid(T[%d], (int)GET(w, at, %lld));\n", tnum(u, x->layout), (long long)x->bits);
    else put(t, "return A->read(T[%d], w, at);\n", tnum(u, x->ln));   /* the value of the words, interned */
}

/* LN_EVAL: its inputs' keys, then the checker's value of them, kept */
static void w_eval(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int64_t key[%d];\n", x->n + 1);
    for (int i = 0; i < x->n; i++) {
        const ManyanCompNode *y = arg(tr, x, i);
        put(t, "key[%d] = ", i);
        expr_id(u, tr, t, y);   /* as ly_eval_generic: ly_id's, of any type */
        put(t, ";\n");
    }
    put(t, "return A->eval(T[%d], key);\n", tnum(u, x->ln));
}

static void w_int(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int64_t a = ");
    expr_id(u, tr, t, arg(tr, x, 0));
    put(t, ";\nint64_t b = ");
    expr_id(u, tr, t, arg(tr, x, 1));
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

static void w_eq(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int64_t a = ");
    expr_id(u, tr, t, arg(tr, x, 0));
    put(t, ";\nint64_t b = ");
    expr_id(u, tr, t, arg(tr, x, 1));
    if (arg(tr, x, 0)->t == LT_ID) put(t, ";\nint eq = CLS[a] == CLS[b] || A->ids_equal((int)a, (int)b);\n");
    else put(t, ";\nint eq = a == b;\n");
    if (x->op == LN_EQ) put(t, "return eq;\n");
    else put(t, "return !eq;\n");
}

static void w_equiv(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int a = ");
    expr_b(u, tr, t, arg(tr, x, 0));
    put(t, ";\nreturn a == ");
    expr_b(u, tr, t, arg(tr, x, 1));
    put(t, ";\n");
}

/* \E, \A over a subset's bits or a domain's ids: as ly_b. */
static void w_quant(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    int any = x->op == LN_EXISTS;
    const ManyanCompNode *d = arg(tr, x, 0);
    if (d->t == LT_P) {
        put(t, "uint64_t *w; int64_t at;\n");
        place(u, tr, t, d);
        put(t, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
        if (x->nfilt) put(t, "for (int r = A->next_passing(T[%d], w, at, -1); r >= 0; r = A->next_passing(T[%d], w, at, r)) {\n", tnum(u, x->ln), tnum(u, x->ln));
        else put(t, "for (int r = NEXTR(w, at, %d, -1); r >= 0; r = NEXTR(w, at, %d, r)) {\n", d->nelems, d->nelems);
        put(t, "F[%d] = A->rid(T[%d], r);\n", x->slot, tnum(u, d->sub));
    } else {
        put(t, "int *ids, n = A->dom_list(T[%d], &ids);\nfor (int i = 0; i < n; i++) {\nF[%d] = ids[i];\n", tnum(u, d->ln), x->slot);
    }
    put(t, "if (");
    expr_b(u, tr, t, arg(tr, x, 1));
    put(t, " == %d) return %d;\n}\nreturn %d;\n", any, any, !any);
}

/* x's value's id, whatever its type (ly_value_id). */
static void value_id(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    if (x->t == LT_ID) expr_id(u, tr, t, x);
    else if (x->t == LT_B) { put(t, "A->bool_id("); expr_b(u, tr, t, x); put(t, ")"); }
    else { put(t, "A->int_id("); expr_id(u, tr, t, x); put(t, ")"); }
}

static void w_dot(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int id = (int)");
    expr_id(u, tr, t, arg(tr, x, 0));
    put(t, ";\nint *tb = *(int **)T[%d];\nreturn id < *(int *)T[%d] && tb[id] ? tb[id] - 1 : A->dot(T[%d], id);\n", tnum(u, x->tab), tnum(u, x->ntab), tnum(u, x->ln));
}

/* LN_TOINT of an atom read: each rank's integer, kept by the checker */
static void w_toint(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    const ManyanCompNode *r = arg(tr, x, 0);
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, tr, t, arg(tr, r, 0));
    put(t, "int k = (int)GET(w, at, %lld);\nint64_t *iv = *(int64_t **)T[%d];\n"
           "return iv && k < *(int *)T[%d] && (*(int **)T[%d])[k] ? iv[k] : A->toint_rank(T[%d], k);\n",
        (long long)r->bits, tnum(u, x->ival), tnum(u, x->ntab), tnum(u, x->tab), tnum(u, x->ln));
}

static void w_in(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "int id = ");
    value_id(u, tr, t, arg(tr, x, 0));
    put(t, ";\nint r = A->rank_id(T[%d], id);\nif (r == -3) return 0;\nif (r < 0) A->fail();\nuint64_t *w; int64_t at;\n", tnum(u, arg(tr, x, 1)->sub));
    place(u, tr, t, arg(tr, x, 1));
    put(t, "at += 1 + r;\nreturn (int)(w[at >> 6] >> (at & 63) & 1);\n");
}

/* LN_RANK: by an atom read's rank, each answer kept once found */
static void w_rank(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "uint64_t *w; int64_t at;\n");
    place(u, tr, t, arg(tr, arg(tr, x, 0), 0));   /* a[0] is the atom read */
    put(t, "int r = (int)GET(w, at, %lld);\nif (r >= *(int *)T[%d]) A->fail();\n"
           "if (!(*(int **)T[%d])[r]) { int v = 1 + ", (long long)x->bits, tnum(u, x->ntab), tnum(u, x->tab));
    expr_b(u, tr, t, arg(tr, x, 1));
    put(t, "; (*(int **)T[%d])[r] = v; }\nreturn (*(int **)T[%d])[r] - 1;\n", tnum(u, x->tab), tnum(u, x->tab));
}

/* A definition the checks share: its value for the state kept, by the
   stamp of the state it is of, as ly_b keeps it. */
static void w_kept(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    put(t, "if (*(unsigned *)T[%d] != *(unsigned *)T[%d]) { int v = ", tnum(u, x->ntab), tnum(u, x->ival));
    expr_b(u, tr, t, arg(tr, x, 0));
    put(t, "; *(int *)T[%d] = v; *(unsigned *)T[%d] = *(unsigned *)T[%d]; }\nreturn *(int *)T[%d];\n",
        tnum(u, x->tab), tnum(u, x->ntab), tnum(u, x->ival), tnum(u, x->tab));
}

/* An expression, as a function of its own: for an order the C does not
   fix, or a loop. */
static void helper(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    int fn = u->nfn++;
    Text body = {0};
    if (x->op == LN_INT || x->op == LN_DOT || x->op == LN_TOINT || x->op == LN_EVAL || (x->op == LN_READ && !x->atom)) fn_start(&body, "int64_t", 'e', fn);
    else fn_start(&body, "int", 'e', fn);
    switch (x->op) {
    case LN_READ: w_read(u, tr, &body, x); break;
    case LN_INT: w_int(u, tr, &body, x); break;
    case LN_EQ: case LN_NEQ: w_eq(u, tr, &body, x); break;
    case LN_EQUIV: w_equiv(u, tr, &body, x); break;
    case LN_EXISTS: case LN_FORALL: w_quant(u, tr, &body, x); break;
    case LN_DOT: w_dot(u, tr, &body, x); break;
    case LN_TOINT: w_toint(u, tr, &body, x); break;
    case LN_IN: w_in(u, tr, &body, x); break;
    case LN_RANK: w_rank(u, tr, &body, x); break;
    case LN_KEPT: w_kept(u, tr, &body, x); break;
    case LN_EVAL: w_eval(u, tr, &body, x); break;
    }
    fn = fn_end(u, &body, fn);
    put(t, "e%d()", fn);
}

static void expr_b(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_IN: helper(u, tr, t, x); return;
    case LN_RANK: case LN_KEPT: helper(u, tr, t, x); return;
    case LN_CONST: put(t, "%d", (int)x->k); return;
    case LN_NOT: put(t, "!"); expr_b(u, tr, t, arg(tr, x, 0)); return;
    case LN_AND: case LN_OR:
        put(t, "(");
        for (int i = 0; i < x->n; i++) {
            if (i && x->op == LN_AND) put(t, " && ");
            else if (i) put(t, " || ");
            expr_b(u, tr, t, arg(tr, x, i));
        }
        if (x->n) put(t, ")");
        else put(t, "%d)", x->op == LN_AND);
        return;
    case LN_IMPLIES: put(t, "(!"); expr_b(u, tr, t, arg(tr, x, 0)); put(t, " || "); expr_b(u, tr, t, arg(tr, x, 1)); put(t, ")"); return;
    case LN_EQUIV: helper(u, tr, t, x); return;
    case LN_EQ: case LN_NEQ: helper(u, tr, t, x); return;
    case LN_EXISTS: case LN_FORALL: helper(u, tr, t, x); return;
    case LN_IF: put(t, "("); expr_b(u, tr, t, arg(tr, x, 0)); put(t, " ? "); expr_b(u, tr, t, arg(tr, x, 1)); put(t, " : "); expr_b(u, tr, t, arg(tr, x, 2)); put(t, ")"); return;
    case LN_INT: put(t, "(int)"); expr_id(u, tr, t, x); return;
    case LN_EVAL: if (x->n <= 15) { put(t, "(int)"); helper(u, tr, t, x); return; } break;
    }
    put(t, "A->b(T[%d] /* %d */)", tnum(u, x->ln), x->op);
}

static void expr_id(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *x) {
    switch (x->op) {
    case LN_CONST: put(t, "(int64_t)%lldLL", (long long)x->k); return;
    case LN_SLOT: put(t, "F[%lld]", (long long)x->k); return;
    case LN_READ:
        if (x->atom) { put(t, "(int64_t)"); helper(u, tr, t, x); return; }
        if (arg(tr, x, 0)->op != LN_VAR && x->n <= 15) { helper(u, tr, t, x); return; }   /* a variable's: the checker keeps its id for the state */
        break;
    case LN_INT: helper(u, tr, t, x); return;
    case LN_IF: put(t, "("); expr_b(u, tr, t, arg(tr, x, 0)); put(t, " ? "); expr_id(u, tr, t, arg(tr, x, 1)); put(t, " : "); expr_id(u, tr, t, arg(tr, x, 2)); put(t, ")"); return;
    case LN_DOT: helper(u, tr, t, x); return;
    case LN_TOINT:
        if (arg(tr, x, 0)->op == LN_READ && arg(tr, x, 0)->atom) { helper(u, tr, t, x); return; }
        put(t, "A->toint(");   /* of the id of what it is of, found first: that may intern, moving the checker's values */
        expr_id(u, tr, t, arg(tr, x, 0));
        put(t, ")");
        return;
    case LN_EVAL: if (x->n <= 15) { helper(u, tr, t, x); return; } break;
    default: if (x->t == LT_B) { put(t, "(int64_t)"); expr_b(u, tr, t, x); return; } break;
    }
    put(t, "A->id(T[%d] /* %d */)", tnum(u, x->ln), x->op);
}

/* x written at w + at, of layout l (ly_write_value). */
static void write_value(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *l, const char *w, const char *at, const ManyanCompNode *x) {
    if (x->t == LT_I && l->atom) {
        put(t, "A->write_int(T[%d], %s, %s, ", tnum(u, l->layout), w, at);
        expr_id(u, tr, t, x);
    } else if (l->atom && l->ids) {   /* the rank of the id, as ly_rank_put finds it where it is known, put in its bits */
        put(t, "{ int id = ");
        value_id(u, tr, t, x);
        put(t, ";\nLyIds *ids = *(LyIds **)T[%d];\nint r = ids && id < ids->n && ids->ok[id] != -2 ? (ids->ok[id] ? ids->rank[CLS[id]] : -1) : A->rank_put(T[%d], id);\n"
               "if (r < 0) A->fail();\nSET(%s, %s, %lld, (uint64_t)r); }\n", tnum(u, l->ids), tnum(u, l->layout), w, at, (long long)l->bits);
        return;
    } else {
        put(t, "A->write(T[%d], %s, %s, ", tnum(u, l->layout), w, at);
        value_id(u, tr, t, x);
    }
    put(t, ");\n");
}

/* Whether r adds elements to a subset or takes them out. */
static int is_step(const ManyanCompNode *r) { return r->op == LN_WITH || r->op == LN_WITHOUT; }

/* The steps of r, innermost first, on the words d of s's subset (ly_steps_on). */
static void steps(ManyanCompUnit *u, const Tree *tr, Text *b, const ManyanCompNode *s, const ManyanCompNode *r) {
    if (!is_step(r)) return;
    steps(u, tr, b, s, arg(tr, r, 0));
    for (int i = 1; i < r->n; i++) {
        put(b, "{ int rk = A->rank_put(T[%d], ", tnum(u, s->sub));
        value_id(u, tr, b, arg(tr, r, i));
        put(b, ");\nif (rk < 0) A->fail();\n");
        if (r->op == LN_WITH) put(b, "d[(1 + rk) >> 6] |= (uint64_t)1 << ((1 + rk) & 63); }\n");
        else put(b, "d[(1 + rk) >> 6] &= ~((uint64_t)1 << ((1 + rk) & 63)); }\n");
    }
}

/* s's x' = e written at d (ly_assign_to), as a function of its own. */
static int assign_fn(ManyanCompUnit *u, const Tree *tr, const ManyanCompNode *s) {
    const ManyanCompNode *r = arg(tr, s, 0);
    long long nw = (s->bits + 63) / 64;
    int fn = u->nfn++;
    Text b = {0};
    put(&b, "static void a%d(uint64_t *d) {\n", fn);
    int step = r->op == LN_APPEND || r->op == LN_TAIL;   /* a sequence's Append or Tail: the checker's, in place */
    for (int i = 1; r->op == LN_EXCEPT && i < r->n; i += 2) step |= arg(tr, r, i + 1)->op == LN_APPEND || arg(tr, r, i + 1)->op == LN_TAIL;
    if (step) put(&b, "A->assign_to(T[%d], d);\n", tnum(u, s->ln));
    else if (r->op == LN_EXCEPT || is_step(r) || r->t == LT_P) {
        put(&b, "uint64_t *w; int64_t at;\n");
        const ManyanCompNode *root = r;
        while (is_step(root)) root = arg(tr, root, 0);
        if (r->op == LN_EXCEPT) place(u, tr, &b, arg(tr, r, 0));
        else place(u, tr, &b, root);
        put(&b, "if (at) { for (int j = 0; j < %lld; j++) d[j] = 0; COPY(d, 0, w, at, %lld); }\nelse for (int j = 0; j < %lld; j++) d[j] = w[j];\n",
            nw, (long long)s->bits, nw);
        if (r->op == LN_EXCEPT && r->k) put(&b, "d[0] = (d[0] & ~(uint64_t)3) | %lld;\n", (long long)(r->k - 1));   /* [x \in D |-> e]: its tag */
        if (r->op == LN_EXCEPT)
            for (int i = 1; i < r->n; i += 2) {
                const ManyanCompNode *v = arg(tr, r, i + 1);
                put(&b, "{\n");
                place(u, tr, &b, arg(tr, r, i));
                if (v->op == LN_WITH) {   /* @ \cup {...} */
                    put(&b, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
                    for (int k = 1; k < v->n; k++) {
                        put(&b, "{ int rk = A->rank_put(T[%d], ", tnum(u, v->sub));
                        value_id(u, tr, &b, arg(tr, v, k));
                        put(&b, ");\nif (rk < 0) A->fail();\nint64_t q = at + 1 + rk;\nw[q >> 6] |= (uint64_t)1 << (q & 63); }\n");
                    }
                } else write_value(u, tr, &b, arg(tr, r, i), "w", "at", v);
                put(&b, "}\n");
            }
        else if (is_step(r)) {
            put(&b, "if (d[0] & 1) A->fail();\n");
            steps(u, tr, &b, s, r);
        }
    } else {
        put(&b, "for (int j = 0; j < %lld; j++) d[j] = 0;\n", nw);
        write_value(u, tr, &b, s, "d", "0", r);
    }
    return fn_end(u, &b, fn);
}

/* ly_cont: k's rest, every variable being assigned or not. */
static void cont_body(ManyanCompUnit *u, const Tree *tr, Text *t, const Kont *__counted_by(nk) k, int nk);

/* ly_and: node s's conjuncts from i, then k. */
static void and_body(ManyanCompUnit *u, const Tree *tr, Text *t, int s, int i, const Kont *__counted_by(nk) k, int nk) {
    const ManyanCompNode *x = node(tr, s);
    int from = i;
    for (; i < x->n && arg(tr, x, i)->op == SN_GUARD; i++) {
        put(t, "if (!");
        expr_b(u, tr, t, arg(tr, arg(tr, x, i), 0));
        put(t, ") return;\n");
    }
    if (i > from && nassigned(u) == u->nvars) {
        for (; i < x->n; i++) put(t, "if (!f%d()) return;\n", formula_fn(u, tr, arg(tr, x, i), 0));
        cont_body(u, tr, t, k, nk);
        return;
    }
    if (i == x->n) { cont_body(u, tr, t, k, nk); return; }
    if (i + 1 == x->n) { put(t, "g%d();\n", gen_fn(u, tr, operand(x, i), k, nk)); return; }
    int n = nk + 1;
    if (n < 1) abort();
    Kont *_Owned _Nullable rest = calloc((size_t)n, sizeof *rest);
    if (!rest) { u->code.oom = 1; return; }
    rest[0] = (Kont){s, i + 1};
    for (int j = 1; j < n && j - 1 < nk; j++) rest[j] = k[j - 1];
    put(t, "g%d();\n", gen_fn(u, tr, operand(x, i), rest, n));
    free(rest);
}

static void cont_body(ManyanCompUnit *u, const Tree *tr, Text *t, const Kont *__counted_by(nk) k, int nk) {
    if (nk <= 0) {
        if (nassigned(u) == u->nvars) put(t, "A->found();\n");
        else put(t, "A->fail();\n");
        return;
    }
    if (nassigned(u) < u->nvars) { and_body(u, tr, t, k[0].s, k[0].i, k + 1, nk - 1); return; }
    const ManyanCompNode *x = node(tr, k[0].s);
    for (int i = k[0].i; i < x->n; i++) put(t, "if (!f%d()) return;\n", formula_fn(u, tr, arg(tr, x, i), 0));
    cont_body(u, tr, t, k + 1, nk - 1);
}

static int cont_fn(ManyanCompUnit *u, const Tree *tr, const Kont *__counted_by(nk) k, int nk) {
    int fn, was = made(u, key_of(u, tr, 'k', NULL, 0, k, nk), &fn);
    if (was >= 0) return was;
    size_t entry = u->nmade - 1;
    Text body = {0};
    fn_start(&body, "void", 'g', fn);
    cont_body(u, tr, &body, k, nk);
    return made_as(u, entry, fn_end(u, &body, fn));
}

/* s, then k, by the interpreter (ly_gen), k its chain of LyK. */
static void interpreted(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *s, const Kont *__counted_by(nk) k, int nk) {
    put(t, "void *ks[%d]; int is[%d];\n", nk + 1, nk + 1);
    for (int i = 0; i < nk; i++) put(t, "ks[%d] = T[%d], is[%d] = %d;\n", i, tnum(u, node(tr, k[i].s)->ln), i, k[i].i);
    put(t, "A->gen(T[%d] /* %d */, %d, ks, is);\n", tnum(u, s->ln), s->op, nk);
}

/* ly_gen: node s, then k. */
static void gen_body(ManyanCompUnit *u, const Tree *tr, Text *t, int si, const Kont *__counted_by(nk) k, int nk) {
    const ManyanCompNode *s = node(tr, si);
    switch (s->op) {
    case SN_AND: and_body(u, tr, t, si, 0, k, nk); return;
    case SN_OR:
        for (int i = 0; i < s->n; i++) put(t, "g%d();\n", gen_fn(u, tr, operand(s, i), k, nk));
        return;
    case SN_EXISTS: {
        const ManyanCompNode *d = arg(tr, s, 0);
        int body = gen_fn(u, tr, operand(s, 1), k, nk);
        if (d->t == LT_P) {
            put(t, "uint64_t *w; int64_t at;\n");
            place(u, tr, t, d);
            put(t, "if (w[at >> 6] >> (at & 63) & 1) A->fail();\n");
            if (s->nfilt) put(t, "for (int r = A->next_passing(T[%d], w, at, -1); r >= 0; r = A->next_passing(T[%d], w, at, r)) {\n", tnum(u, s->ln), tnum(u, s->ln));
            else put(t, "for (int r = NEXTR(w, at, %d, -1); r >= 0; r = NEXTR(w, at, %d, r)) {\n", d->nelems, d->nelems);
            put(t, "F[%d] = A->rid(T[%d], r);\ng%d();\n}\n", s->slot, tnum(u, d->sub), body);
        } else
            put(t, "int *ids, n = A->dom_list(T[%d], &ids);\nfor (int i = 0; i < n; i++) {\nF[%d] = ids[i];\ng%d();\n}\n", tnum(u, d->ln), s->slot, body);
        return;
    }
    case SN_FORALL:
        if (s->plain == 2) {   /* a body that assigns nothing: the rest, as many times as it continues */
            put(t, "for (int64_t n = A->count(T[%d]); n > 0; n--) g%d();\n", tnum(u, s->ln), cont_fn(u, tr, k, nk));
            return;
        }
        if (!s->plain) { interpreted(u, tr, t, s, k, nk); return; }   /* a body that generates */
        put(t, "if (!f%d()) return;\n", formula_fn(u, tr, s, 1));
        cont_body(u, tr, t, k, nk);
        return;
    case SN_IF:
        put(t, "if (");
        expr_b(u, tr, t, arg(tr, s, 0));
        put(t, ") g%d();\nelse g%d();\n", gen_fn(u, tr, operand(s, 1), k, nk), gen_fn(u, tr, operand(s, 2), k, nk));
        return;
    case SN_IMPLIES:
        put(t, "if (");
        expr_b(u, tr, t, arg(tr, s, 0));
        put(t, ") g%d();\nelse g%d();\n", gen_fn(u, tr, operand(s, 1), k, nk), cont_fn(u, tr, k, nk));
        return;
    case SN_GUARD:
        put(t, "if (!");
        expr_b(u, tr, t, arg(tr, s, 0));
        put(t, ") return;\n");
        cont_body(u, tr, t, k, nk);
        return;
    case SN_ASSIGN: {
        int v = (int)s->k;
        if (var(u, s->k)->assigned) {   /* a formula, x' = e */
            put(t, "if (!A->assign_holds(T[%d])) return;\n", tnum(u, s->ln));
            cont_body(u, tr, t, k, nk);
            return;
        }
        int a = assign_fn(u, tr, s);
        var(u, v)->assigned = 1;
        int g = cont_fn(u, tr, k, nk);
        var(u, v)->assigned = 0;
        put(t, "a%d(NXT(%d));\nASG[%d] = 1, (*A->nassigned)++;\ng%d();\nASG[%d] = 0, (*A->nassigned)--;\n", a, v, v, g, v);
        return;
    }
    case SN_UNCHANGED: {
        for (int i = 0; s->dom && i < s->ndom; i++)
            if (var(u, s->dom[i])->assigned) { put(t, "A->fail();\n"); return; }   /* x' = x of an x assigned: the engine's */
        for (int i = 0; s->dom && i < s->ndom; i++) {
            int v = s->dom[i];
            var(u, v)->assigned = 1;
            put(t, "for (int j = 0; j < %lld; j++) NXT(%d)[j] = CUR(%d)[j];\nASG[%d] = 1;\n", (long long)((var(u, v)->bits + 63) / 64), v, v, v);
        }
        int g = cont_fn(u, tr, k, nk);
        for (int i = 0; s->dom && i < s->ndom; i++) var(u, s->dom[i])->assigned = 0;
        put(t, "*A->nassigned += %d;\ng%d();\n*A->nassigned -= %d;\n", s->ndom, g, s->ndom);
        for (int i = 0; s->dom && i < s->ndom; i++) put(t, "ASG[%d] = 0;\n", s->dom[i]);
        return;
    }
    }
    interpreted(u, tr, t, s, k, nk);
}

static int gen_fn(ManyanCompUnit *u, const Tree *tr, int s, const Kont *__counted_by(nk) k, int nk) {
    int fn, was = made(u, key_of(u, tr, 'g', node(tr, s), 0, k, nk), &fn);
    if (was >= 0) return was;
    size_t entry = u->nmade - 1;
    Text body = {0};
    fn_start(&body, "void", 'g', fn);
    gen_body(u, tr, &body, s, k, nk);
    return made_as(u, entry, fn_end(u, &body, fn));
}

/* ly_formula_by: s as a formula, every variable assigned or not as vars say. */
static void formula_body(ManyanCompUnit *u, const Tree *tr, Text *t, const ManyanCompNode *s, int by_gen) {
    switch (s->op) {
    case SN_GUARD: put(t, "return "); expr_b(u, tr, t, arg(tr, s, 0)); put(t, ";\n"); return;
    case SN_AND: case SN_OR:
        for (int i = 0; i < s->n; i++)
            if (s->op == SN_AND) put(t, "if (!f%d()) return 0;\n", formula_fn(u, tr, arg(tr, s, i), by_gen));
            else put(t, "if (f%d()) return 1;\n", formula_fn(u, tr, arg(tr, s, i), by_gen));
        put(t, "return %d;\n", s->op == SN_AND);
        return;
    case SN_IF:
        put(t, "return ");
        expr_b(u, tr, t, arg(tr, s, 0));
        put(t, " ? f%d() : f%d();\n", formula_fn(u, tr, arg(tr, s, 1), by_gen), formula_fn(u, tr, arg(tr, s, 2), by_gen));
        return;
    case SN_IMPLIES:
        put(t, "return !");
        expr_b(u, tr, t, arg(tr, s, 0));
        put(t, " || f%d();\n", formula_fn(u, tr, arg(tr, s, 1), by_gen));
        return;
    case SN_FORALL: {
        int d = tnum(u, arg(tr, s, 0)->ln), f = formula_fn(u, tr, arg(tr, s, 1), by_gen);
        if (by_gen) put(t, "int64_t ids[4096];\nint n = A->elements(T[%d], ids);\nfor (int t = 0; t < n; t++) {\nF[%d] = ids[!t ? 0 : n - t];\nif (!f%d()) return 0;\n}\nreturn 1;\n", d, s->slot, f);
        else put(t, "int64_t ids[4096];\nint n = A->elements(T[%d], ids);\nfor (int t = 0; t < n; t++) {\nF[%d] = ids[t];\nif (!f%d()) return 0;\n}\nreturn 1;\n", d, s->slot, f);
        return;
    }
    case SN_ASSIGN:
        if (!var(u, s->k)->assigned) { put(t, "A->fail();\nreturn 0;\n"); return; }
        put(t, "return A->assign_holds(T[%d]);\n", tnum(u, s->ln));
        return;
    }
    put(t, "A->fail();\nreturn 0;\n");   /* \E as a formula: the engine's */
}

static int formula_fn(ManyanCompUnit *u, const Tree *tr, const ManyanCompNode *s, int by_gen) {
    int fn, was = made(u, key_of(u, tr, 'f', s, by_gen, &(Kont){0, 0}, 0), &fn);
    if (was >= 0) return was;
    size_t entry = u->nmade - 1;
    Text body = {0};
    fn_start(&body, "int", 'f', fn);
    formula_body(u, tr, &body, s, by_gen);
    return made_as(u, entry, fn_end(u, &body, fn));
}

/* What a function the library exports was written as, at code[at]. */
__unsafe static void exported(ManyanCompUnit *u, size_t at) {
    if (!u->entries || u->nentry >= u->capentry) {
        if (u->capentry > INT_MAX / 2) { u->code.oom = 1; return; }
        size_t cap = u->capentry ? 2 * u->capentry : 32;
        Body *_Owned _Nullable more = calloc(cap, sizeof *more);
        if (!more) { u->code.oom = 1; return; }
        for (size_t i = 0; u->entries && i < u->nentry && i < u->capentry; i++) more[i] = u->entries[i];
        free(_Take(u->entries));
        u->capentry = cap;
        u->entries = more;
    }
    u->entries[u->nentry++] = (Body){at, u->code.n - at, 0, 0};
}

int manyan_comp_action(ManyanCompUnit *u, const ManyanCompNode *__counted_by(n) node, int n, const char *__null_terminated name) {
    Tree tr = {node, n};
    int nfn = u->nfn;
    size_t ncode = u->code.n, nprotos = u->protos.n, nkeys = u->keys.n, nmade = u->nmade, nbody = u->nbody, nln = u->nln, nentry = u->nentry;
    int fn = gen_fn(u, &tr, 0, &(Kont){0, 0}, 0);
    size_t at = u->code.n;
    put(&u->code, "void %s(void) { g%d(); }\n", name, fn);
    exported(u, at);
    if (!u->code.oom && !u->protos.oom && !u->keys.oom) return 1;
    u->code.n = ncode, u->protos.n = nprotos, u->keys.n = nkeys, u->nfn = nfn, u->nmade = nmade, u->nbody = nbody, u->nln = nln, u->nentry = nentry;   /* as before it */
    u->code.oom = u->protos.oom = u->keys.oom = 0;
    return 0;
}

/* A formula of the lowered tree, node[0], as the function name, of no
   arguments: 1 if it holds of the state (CUR), else 0. */
int manyan_comp_formula(ManyanCompUnit *u, const ManyanCompNode *__counted_by(n) nodes, int n, const char *__null_terminated name) {
    Tree tr = {nodes, n};
    size_t ncode = u->code.n, nprotos = u->protos.n, nkeys = u->keys.n, nmade = u->nmade, nbody = u->nbody, nln = u->nln, nentry = u->nentry;
    int nfn = u->nfn;
    Text body = {0};
    put(&body, "int %s(void) { return ", name);
    expr_b(u, &tr, &body, node(&tr, 0));
    put(&body, "; }\n");
    size_t at = u->code.n;
    add_text(&u->code, &body);
    exported(u, at);
    u->code.oom |= body.oom;
    free(_Take(body.s));
    if (!u->code.oom && !u->protos.oom && !u->keys.oom) return 1;
    u->code.n = ncode, u->protos.n = nprotos, u->keys.n = nkeys, u->nfn = nfn, u->nmade = nmade, u->nbody = nbody, u->nln = nln, u->nentry = nentry;
    u->code.oom = u->protos.oom = u->keys.oom = 0;
    return 0;
}

/* The fingerprint of a state's words (manyan_comp_fingerprint). */
int manyan_comp_fingerprint(ManyanCompUnit *u, const ManyanCompFpVar *__counted_by(nvars) v, int nvars, const char *__null_terminated name) {
    if (nvars < 1 || nvars != u->nvars) return 0;
    size_t ncode = u->code.n, nentry = u->nentry;
    Text t = {0};
    put(&t, "uint64_t %s(const uint64_t *w) {\nuint64_t h = 0, k;\n", name);
    for (int i = 0; i < nvars; i++) {
        put(&t, "k = w[%d] & %lluULL;\n", v[i].woff, v[i].bits ? (((unsigned long long)1 << v[i].bits) - 1) : 0ULL);
        if (v[i].eh) put(&t, "{ const uint64_t *e = *(uint64_t **)T[%d];\nh = FMIX(h + (e ? e[k] : A->fp_var(%d, w + %d))); }\n", tnum(u, v[i].eh), i, v[i].woff);
        else put(&t, "{ const uint64_t *e = *(uint64_t **)T[%d];\nconst char *m = *(char **)T[%d];\nh = FMIX(h + (e && m[k] ? e[k] : A->fp_var(%d, w + %d))); }\n",
                 tnum(u, v[i].wh), tnum(u, v[i].whas), i, v[i].woff);
    }
    put(&t, "return h;\n}\n");
    size_t at = u->code.n;
    add_text(&u->code, &t);
    exported(u, at);
    u->code.oom |= t.oom;
    free(_Take(t.s));
    if (!u->code.oom) return 1;
    u->code.n = ncode, u->nentry = nentry;
    u->code.oom = 0;
    return 0;
}

/* Init's count, from the candidate `from` (manyan_comp_init). */
int manyan_comp_init(ManyanCompUnit *u, const ManyanCompInitTab *__counted_by(ntab) tab, int ntab, const int *__counted_by(ncheck) check, int ncheck, int nfilt, const char *__null_terminated name) {
    if (ntab < 1 || ntab != u->nvars || nfilt < 0 || nfilt > ncheck) return 0;
    int64_t total = 1;
    char *_Owned _Nullable seen = calloc((size_t)ntab, 1);
    if (!seen) return 0;
    for (int k = 0; k < ntab; k++) {
        int v = tab[k].var;
        if (v < 0 || v >= ntab || seen[v] || tab[k].n < 1 || tab[k].nw < 0 || total > INT64_MAX / tab[k].n) { free(seen); return 0; }
        seen[v] = 1, total *= tab[k].n;
    }
    free(seen);
    size_t ncode = u->code.n, nentry = u->nentry;
    Text t = {0};
    put(&t, "int64_t %s(int64_t from, uint64_t *const *W, uint64_t *const *H) {\n", name);
    put(&t, "static const int64_t N[%d] = {", ntab);
    for (int k = 0; k < ntab; k++) put(&t, "%lldLL,", (long long)tab[k].n);
    put(&t, "}, NW[%d] = {", ntab);
    for (int k = 0; k < ntab; k++) put(&t, "%lldLL,", (long long)tab[k].nw);
    put(&t, "};\nstatic const int V[%d] = {", ntab);
    for (int k = 0; k < ntab; k++) put(&t, "%d,", tab[k].var);
    int last = ntab - 1;
    put(&t, "};\nint64_t ix[%d], c = from, done = 0;\nif (from >= %lldLL) return 0;\n"
            "for (int k = %d; k >= 0; k--) ix[k] = c %% N[k], c /= N[k];\n"
            "for (int k = 0; k < %d; k++) CUR(V[k]) = W[k] + ix[k] * NW[k];\nfor (;;) {\n"
            "for (; ix[%d] < N[%d]; ix[%d]++) {\nCUR(V[%d]) = W[%d] + ix[%d] * NW[%d];\nA->begin();\ndone++;\n",
        ntab, (long long)total, last, ntab, last, last, last, last, last, last, last);
    for (int i = 0; i < ncheck; i++) {
        put(&u->protos, "int inv%d(void);\n", check[i]);
        if (i < nfilt) put(&t, "if (!inv%d()) continue;\n", check[i]);
        else put(&t, "if (!inv%d()) A->fail();\n", check[i]);
    }
    put(&t, "{\nuint64_t h = 0;\n");
    for (int v = 0; v < ntab; v++)
        for (int k = 0; k < ntab; k++)
            if (tab[k].var == v) put(&t, "h = FMIX(h + H[%d][ix[%d]]);\n", k, k);
    put(&t, "A->init_pass(h, ix);\n}\n}\nix[%d] = 0;\nint k = %d;\nwhile (k >= 0 && ++ix[k] == N[k]) ix[k] = 0, k--;\nif (k < 0) break;\n"
            "for (int j = 0; j < %d; j++) CUR(V[j]) = W[j] + ix[j] * NW[j];\n}\nreturn done;\n}\n",
        last, last - 1, ntab);
    size_t at = u->code.n;
    add_text(&u->code, &t);
    exported(u, at);
    u->code.oom |= t.oom;
    free(_Take(t.s));
    if (!u->code.oom && !u->protos.oom) return 1;
    u->code.n = ncode, u->nentry = nentry;
    u->code.oom = u->protos.oom = 0;
    return 0;
}

#define STR_(...) #__VA_ARGS__
#define STR(...) STR_(__VA_ARGS__)
#define ADD(t, s) add(t, s, sizeof s - 1)

/* A part is worth a process of cc's when the time cc spends on its bytes, 8 us each, is more than cc's own start, 1/16 s (the constants of
   the build's due time, ly_comp_write): 125000 / 16 bytes. */
#define PART_MIN (125000 / 16)

/* What each part starts with. The library's A and T are the first part's, which the others share; its other functions are static. */
__unsafe static void preamble(Text *c, int nparts, int first) {
    ADD(c, "#include <stdint.h>\ntypedef struct { " STR(MANYAN_COMP_API_FIELDS) " } Api;\n");
    if (nparts == 1) ADD(c, "static const Api *A;\nstatic void *const *T;\n");
    else if (first) ADD(c, "#define SHARED __attribute__((visibility(\"hidden\")))\nSHARED const Api *A;\nSHARED void *const *T;\n");
    else ADD(c, "#define SHARED __attribute__((visibility(\"hidden\")))\nextern SHARED const Api *A;\nextern SHARED void *const *T;\n");
    if (first) ADD(c, "void comp_init(const Api *a, void *const *t) { A = a, T = t; }\n");
    ADD(c, "#define CUR(v) ((*A->cur)[v])\n#define NXT(v) ((*A->next)[v])\n#define F (*A->frame)\n#define ASG (*A->assigned)\n#define CLS (*A->cls)\n"
           "static inline uint64_t FMIX(uint64_t h) {\n__uint128_t m = (__uint128_t)(h ^ 0xa0761d6478bd642fULL) * 0xe7037ed1a0b428dbULL;\nreturn (uint64_t)m ^ (uint64_t)(m >> 64);\n}\n"
           "#define FITS(v) (*A->wide || (v) == (int32_t)(v))\n"
           "static inline uint64_t GET(const uint64_t *w, int64_t at, int64_t width) {\n"
           "if (!width) return 0;\nint64_t i = at >> 6, s = at & 63;\nuint64_t v = w[i] >> s;\n"
           "if (s && s + width > 64) v |= w[i + 1] << (64 - s);\nreturn width < 64 ? v & (((uint64_t)1 << width) - 1) : v;\n}\n"
           "static inline void PUT(uint64_t *w, int64_t at, int64_t width, uint64_t v) {\n"
           "if (!width) return;\nif (width < 64) v &= ((uint64_t)1 << width) - 1;\nint64_t i = at >> 6, s = at & 63;\n"
           "w[i] |= v << s;\nif (s && s + width > 64) w[i + 1] |= v >> (64 - s);\n}\n"
           "typedef struct { int *rid, *rank, *ok; int n; } LyIds;\n"
           "static inline void SET(uint64_t *w, int64_t at, int64_t width, uint64_t v) {\n"
           "if (!width) return;\nint64_t i = at >> 6, s = at & 63;\nuint64_t m = ((uint64_t)1 << width) - 1;\n"
           "w[i] = (w[i] & ~(m << s)) | v << s;\nif (s + width > 64) w[i + 1] = (w[i + 1] & ~(m >> (64 - s))) | v >> (64 - s);\n}\n"
           "static inline void CLEAR(uint64_t *w, int64_t at, int64_t n) {\n"
           "while (n > 0) { int64_t i = at >> 6, s = at & 63, m = n < 64 - s ? n : 64 - s;\n"
           "w[i] &= ~((m == 64 ? ~(uint64_t)0 : ((uint64_t)1 << m) - 1) << s); at += m, n -= m; }\n}\n"
           "static inline void COPY(uint64_t *dw, int64_t dat, const uint64_t *sw, int64_t sat, int64_t n) {\n"
           "CLEAR(dw, dat, n);\nwhile (n > 0) { int64_t m = n < 64 ? n : 64; PUT(dw, dat, m, GET(sw, sat, m)); dat += m, sat += m, n -= m; }\n}\n"
           "static inline int NEXTR(const uint64_t *w, int64_t at, int n, int r) {\n"
           "for (int64_t q = at + 1 + r + 1, end = at + 1 + n; q < end;) {\nint64_t s = q & 63;\nuint64_t word = w[q >> 6] >> s;\n"
           "if (word) { int64_t b = q + __builtin_ctzll(word); return b < end ? (int)(b - at - 1) : -1; }\nq += 64 - s;\n}\nreturn -1;\n}\n");
}

/* One function of the code: its text in code, and the functions it calls (by index in the list). */
typedef struct { size_t at, n; int entry; int *_Unchecked calls; int ncalls; } Piece;

/* The c-th function p calls, by its index in the list; a call added. */
__unsafe static int call_of(const Piece *p, int c) {
    const int *__unsafe_indexable q = p->calls;
    return q[c];
}
__unsafe static void call_put(Piece *p, int j) {
    int *__unsafe_indexable q = p->calls;
    q[p->ncalls++] = j;
}

/* The identifier before the first '(' of the n bytes at s: its start and length. */
__unsafe static size_t name_of(const char *__unsafe_indexable s, size_t n, size_t *__unsafe_indexable len) {
    size_t p = 0;
    while (p < n && s[p] != '(') p++;
    size_t e = p;
    while (p > 0 && (s[p - 1] == '_' || (s[p - 1] >= '0' && s[p - 1] <= '9') || (s[p - 1] >= 'a' && s[p - 1] <= 'z') || (s[p - 1] >= 'A' && s[p - 1] <= 'Z'))) p--;
    *len = e - p;
    return p;
}

__unsafe static int is_ident(int c) { return c == '_' || (c >= '0' && c <= '9') || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }

__unsafe static size_t name_hash(const char *__unsafe_indexable s, size_t n) {
    size_t h = 14695981039346656037u;
    for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)s[i]) * 1099511628211u;
    return h;
}

/* Each piece's calls, of the others; 0 if out of memory. */
__unsafe static int find_calls(const Text *code, Piece *__unsafe_indexable p, int np) {
    size_t cap = 16;
    while (cap < 2 * (size_t)np) cap *= 2;
    int *slot = malloc(cap * sizeof *slot);   /* the pieces by their names' hashes, -1 empty */
    if (!slot) return 0;
    for (size_t i = 0; i < cap; i++) slot[i] = -1;
    for (int i = 0; i < np; i++) {
        size_t l, at = name_of(code->s + p[i].at, p[i].n, &l);
        size_t k = name_hash(code->s + p[i].at + at, l) & (cap - 1);
        while (slot[k] >= 0) k = (k + 1) & (cap - 1);
        slot[k] = i;
        p[i].calls = NULL, p[i].ncalls = 0;
    }
    int ok = 1;
    for (int i = 0; i < np && ok; i++) {
        const char *s = code->s + p[i].at;
        int room = 0;
        for (size_t k = 0; k < p[i].n && ok; k++) {
            if (!is_ident(s[k]) || (k && is_ident(s[k - 1]))) continue;
            size_t e = k;
            while (e < p[i].n && is_ident(s[e])) e++;
            if (e < p[i].n && s[e] == '(')
                for (size_t h = name_hash(s + k, e - k) & (cap - 1); slot[h] >= 0; h = (h + 1) & (cap - 1)) {
                    int j = slot[h];
                    size_t l, at = name_of(code->s + p[j].at, p[j].n, &l);
                    if (j == i || l != e - k || memcmp(code->s + p[j].at + at, s + k, l)) continue;
                    if (p[i].ncalls == room) {
                        int *more = realloc(p[i].calls, sizeof *more * (size_t)(room = room ? 2 * room : 8));
                        if (!more) { ok = 0; break; }
                        p[i].calls = more;
                    }
                    call_put(__unsafe_forge_single(Piece *, p + i), j);
                    break;
                }
            k = e;
        }
    }
    free(slot);
    return ok;
}

/* The function pieces of the code in order: its bodies and what it exports, which tile it; NULL if they do not. */
__unsafe static Piece *pieces(const ManyanCompUnit *u, int *np) {
    size_t n = u->nbody + u->nentry;
    Piece *p = n && n < INT_MAX ? calloc(n, sizeof *p) : NULL;
    if (!p) return NULL;
    size_t i = 0, b = 0, e = 0, at = 0;
    while (i < n) {
        int body = b < u->nbody && (e >= u->nentry || u->bodies[b].at <= u->entries[e].at);
        const Body *x = body ? &u->bodies[b++] : &u->entries[e++];
        if (x->at != at || !x->n) { free(p); return NULL; }
        p[i++] = (Piece){x->at, x->n, !body, NULL, 0};
        at += x->n;
    }
    if (at != u->code.n) { free(p); return NULL; }
    *np = (int)n;
    return p;
}

/* The prototype of a piece's function: its first line to the parenthesis that closes its parameters. */
__unsafe static void prototype(Text *c, const Text *code, const Piece *p) {
    size_t e = 0;
    while (e + 2 < p->n && !(code->s[p->at + e] == ')' && code->s[p->at + e + 1] == ' ' && code->s[p->at + e + 2] == '{')) e++;
    add(c, code->s + p->at, e + 1);
    add(c, ";\n", 2);
}

/* The code cut into at most want parts, none calling a function of another: each exported function with all it calls, the
   functions several of them call once in each part; the exported functions by the bytes they come to, the largest first, to the part with least. 0 if it cannot. */
__unsafe static int cut_parts(const ManyanCompUnit *u, int want, Text *__unsafe_indexable parts) {
    int np = 0;
    Piece *p = pieces(u, &np);
    if (!p) return 0;
    int ok = find_calls(&u->code, p, np);
    int nentry = 0;
    for (int i = 0; i < np; i++) nentry += p[i].entry;
    int *order = ok ? malloc(sizeof *order * (size_t)nentry) : NULL;
    char *in = ok ? calloc((size_t)want * (size_t)np, 1) : NULL;   /* part k has piece i */
    size_t *load = ok ? calloc((size_t)want, sizeof *load) : NULL;
    size_t *size = ok ? calloc((size_t)nentry, sizeof *size) : NULL;   /* the bytes of each exported function's closure */
    int *stack = ok ? malloc(sizeof *stack * (size_t)np * 2) : NULL;
    char *seen = ok ? calloc((size_t)np, 1) : NULL;
    char *root = ok ? calloc((size_t)want * (size_t)np, 1) : NULL;   /* part k exports piece i */
    int parts_made = 0;
    if (order && in && load && size && stack && seen && root) {
        int ne = 0;
        for (int i = 0; i < np; i++) if (p[i].entry) order[ne++] = i;
        for (int x = 0; x < ne; x++) {   /* closure sizes */
            memset(seen, 0, (size_t)np);
            int top = 0;
            stack[top++] = order[x], seen[order[x]] = 1;
            while (top) {
                int i = stack[--top];
                size[x] += p[i].n;
                for (int c = 0; c < p[i].ncalls; c++) if (!seen[call_of(&p[i], c)] && top < 2 * np) seen[call_of(&p[i], c)] = 1, stack[top++] = call_of(&p[i], c);
            }
        }
        for (int x = 1; x < ne; x++) {   /* insertion sort, the largest closure first */
            int o = order[x];
            size_t z = size[x];
            int y = x;
            while (y > 0 && size[y - 1] < z) size[y] = size[y - 1], order[y] = order[y - 1], y--;
            size[y] = z, order[y] = o;
        }
        for (int x = 0; x < ne; x++) {
            int best = 0;
            size_t least = SIZE_MAX;
            memset(seen, 0, (size_t)np);
            int top = 0;
            stack[top++] = order[x], seen[order[x]] = 1;
            size_t add_to[64] = {0};
            while (top) {   /* the closure, and what each part would take of it that it has not */
                int i = stack[--top];
                for (int k = 0; k < want; k++) if (!in[(size_t)k * (size_t)np + (size_t)i]) add_to[k] += p[i].n;
                for (int c = 0; c < p[i].ncalls; c++) if (!seen[call_of(&p[i], c)] && top < 2 * np) seen[call_of(&p[i], c)] = 1, stack[top++] = call_of(&p[i], c);
            }
            size_t longest = 0, cost = SIZE_MAX, copied = SIZE_MAX;
            for (int k = 0; k < want; k++) if (load[k] > longest) longest = load[k];
            for (int k = 0; k < want; k++) {   /* the part that leaves the longest the shortest, then copies least */
                size_t to = load[k] + add_to[k], by = to > longest ? to : longest;
                if (by < cost || (by == cost && add_to[k] < copied)) cost = by, copied = add_to[k], best = k;
            }
            least = load[best] + add_to[best];
            load[best] = least;
            root[(size_t)best * (size_t)np + (size_t)order[x]] = 1;
            for (int i = 0; i < np; i++) if (seen[i]) in[(size_t)best * (size_t)np + (size_t)i] = 1;
        }
        for (int k = 0; k < want; k++) {
            if (!load[k]) continue;
            Text *c = __unsafe_forge_single(Text *, parts + parts_made++);
            for (int i = 0; i < np; i++)   /* an exported function called by another is the library's once, in the part of its own: static in the others */
                if (in[(size_t)k * (size_t)np + (size_t)i]) {
                    if (p[i].entry && !root[(size_t)k * (size_t)np + (size_t)i]) ADD(c, "static ");
                    prototype(c, &u->code, &p[i]);
                }
            for (int i = 0; i < np; i++)
                if (in[(size_t)k * (size_t)np + (size_t)i]) {
                    if (p[i].entry && !root[(size_t)k * (size_t)np + (size_t)i]) ADD(c, "static ");
                    add(c, u->code.s + p[i].at, p[i].n);
                }
        }
    }
    for (int i = 0; i < np; i++) free(p[i].calls);
    free(p), free(order), free(in), free(load), free(size), free(stack), free(seen), free(root);
    return parts_made;
}

/* The build of the unit's code, in as many parts as it is cut into; NULL, with *oom, if out of memory or not started. */
__unsafe static ManyanCompBuild *_Owned _Nullable build_code(ManyanCompUnit *u, int *oom) {
    Text c[64] = {{0}}, part[64] = {{0}};
    int nparts = 0, want = (int)((u->code.n + u->protos.n) / PART_MIN);
    if (want > ncpus()) want = ncpus();
    if (want > 64) want = 64;
    if (want >= 2) nparts = cut_parts(u, want, part);
    if (nparts >= 2) {
        for (int k = 0; k < nparts; k++) preamble(&c[k], nparts, k == 0), add_text(&c[k], &part[k]), c[k].oom |= part[k].oom;
    } else {
        nparts = 1;
        preamble(&c[0], 1, 1);
        add_text(&c[0], &u->protos);
        add_text(&c[0], &u->code);
        c[0].oom |= u->code.oom || u->protos.oom;
    }
    for (int k = 0; k < 64; k++) free(_Take(part[k].s));
    const char *__unsafe_indexable src[64] = {0};
    size_t len[64] = {0};
    for (int k = 0; k < nparts; k++) {
        *oom |= c[k].oom || !c[k].s || c[k].n > c[k].cap;
        src[k] = c[k].s, len[k] = c[k].n;
    }
    ManyanCompBuild *_Owned _Nullable b = *oom ? NULL : manyan_comp_build_parts(src, len, nparts);
    for (int k = 0; k < nparts; k++) free(_Take(c[k].s));
    return b;
}

ManyanCompBuild *_Owned _Nullable manyan_comp_build_unit(ManyanCompUnit *_Owned u, ManyanCompTable *t) {
    int oom = 0;
    ManyanCompBuild *_Owned _Nullable b = build_code(u, &oom);
    int n = u->nln < INT_MAX ? (int)u->nln + 1 : 1;   /* not 0, which calloc may not give; an int, as tnum's */
    if (u->nln >= INT_MAX) oom = 1;
    uintptr_t *_Owned _Nullable table = calloc((size_t)n, sizeof *table);
    if (!table) oom = 1, n = 0;
    else for (int i = 0; i < n; i++) {
        if (!u->ln.t || (size_t)i >= u->ln.n) break;
        table[i] = u->ln.t[i];
    }
    free(_Take(t->t));
    t->n = (size_t)n;
    t->t = table;
    manyan_comp_unit_free(u);
    if (oom && b) {   /* the table is the code's: without it the code is not to run */
        manyan_comp_abandon(b);
        return NULL;
    }
    return b;
}
