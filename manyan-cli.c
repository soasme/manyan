/* manyan: the command line, over the library (manyan.h): a check's options,
   -mcp, -join, the tlasm commands and the -backend commands. See
   docs/manual.md. */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#define __USE_MINGW_ANSI_STDIO 1
#include "manyan.h"
#include "manyan-std.h"
#include "manyan-safec.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <fcntl.h>
#include <limits.h>
#include <math.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#ifndef _WIN32
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
#ifdef __GLIBC__
#include <malloc.h>
#endif
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <io.h>
static long processors(void) {
    SYSTEM_INFO s;
    GetSystemInfo(&s);
    return (long)s.dwNumberOfProcessors;
}
#define _SC_NPROCESSORS_ONLN 0
#define sysconf(name) processors()
#endif
#ifdef __FTLC__
/* FTLC's own library has no renameat: the renameat2 system call, 316 on
   x86-64, the one place FTLC builds manyan. Nor mkdirat, call 258. */
static int mkdirat(int at, const char *path, int mode) {
    long r = __builtin_syscall(258, at, path, mode);
    if (r < 0) errno = (int)-r;
    return r < 0 ? -1 : 0;
}
static int renameat(int from, const char *a, int to, const char *b) {
    long r = __builtin_syscall(316, from, a, to, b, 0);
    if (r < 0) errno = (int)-r;
    return r < 0 ? -1 : 0;
}
/* Nor flock: its system call, 73. */
static int flock(int fd, int op) {
    long r = __builtin_syscall(73, fd, op);
    if (r < 0) errno = (int)-r;
    return r < 0 ? -1 : 0;
}
#elif !defined(_WIN32)
/* POSIX's, in <stdio.h>: safe-c's headers do not declare it. */
extern int renameat(int, const char *, int, const char *);
/* Nor BSD's, in <sys/file.h>. */
extern int flock(int, int);
#endif
#ifndef LOCK_EX
#define LOCK_EX 2
#define LOCK_NB 4
#endif
#ifdef MANYAN_LEAK_CHECK
#include <sanitizer/lsan_interface.h>
#endif

/* Whether it can fork: not on WebAssembly or Windows without Cygwin. */
#ifndef FORKS
#ifdef _WIN32
#define FORKS 0
#else
#define FORKS (SIZE_MAX > UINT32_MAX)
#endif
#endif

/* ----------------------------------------------------------------- helpers */
/* The command owns what cli_alloc, cli_calloc and cli_realloc give: each
   block is on its list until cli_free frees it, or cli_release, at the
   command's end, frees what is left, however the command came to it. What a
   static keeps (tl_repo's repositories, bk_dir) goes with it then. What grows
   with the work done, as -test's models do, is freed as it goes. */

static void *allocated(void *p) {
    if (p) return p;
    fputs("manyan: out of memory\n", stderr);
    exit(MANYAN_ERROR);
}

typedef union CliBlock {
    struct { union CliBlock *prev, *next; } link;
    long double align;   /* the block's memory follows, aligned for any type */
} CliBlock;
static CliBlock cli_blocks = {.link = {&cli_blocks, &cli_blocks}};

static void *cli_link(CliBlock *b) {
    b->link.prev = &cli_blocks, b->link.next = cli_blocks.link.next;
    cli_blocks.link.next->link.prev = b, cli_blocks.link.next = b;
    return b + 1;
}

/* Takes p's block off the list; NULL for NULL. */
static CliBlock *cli_unlink(void *p) {
    if (!p) return NULL;
    CliBlock *b = (CliBlock *)p - 1;
    b->link.prev->link.next = b->link.next, b->link.next->link.prev = b->link.prev;
    return b;
}

static void *cli_alloc(size_t n) {
    if (n > SIZE_MAX - sizeof(CliBlock)) allocated(NULL);
    return cli_link(allocated(malloc(sizeof(CliBlock) + n)));
}
static void *cli_calloc(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size) allocated(NULL);
    return memset(cli_alloc(n * size), 0, n * size);
}
static void *cli_realloc(void *p, size_t n) {
    if (n > SIZE_MAX - sizeof(CliBlock)) allocated(NULL);
    return cli_link(allocated(realloc(cli_unlink(p), sizeof(CliBlock) + n)));
}
static void cli_free(void *p) { free(cli_unlink(p)); }
static void cli_release(void) {
    while (cli_blocks.link.next != &cli_blocks) cli_free(cli_blocks.link.next + 1);
}

static char *cli_strndup(const char *s, size_t n) {
    size_t length = strnlen(s, n);
    char *p = cli_alloc(length + 1);
    memcpy(p, s, length);
    p[length] = 0;
    return p;
}
static char *cli_strdup(const char *s) { return cli_strndup(s, SIZE_MAX); }
/* manyan_tlasm_root's, on the command's list: its own is the caller's. */
static char *cli_tlasm_root(const char *dir) {
    char *root = manyan_tlasm_root(dir), *copy = root ? cli_strdup(root) : NULL;
    (free)(root);
    return copy;
}

/* A growable byte buffer; s is its owner's to free. */
typedef struct { char *s; size_t n, cap; } CliBuf;

static void put(CliBuf *b, const char *s, size_t n) {
    if (n > SIZE_MAX / 2 - b->n - 1) allocated(NULL);
    if (b->n + n + 1 > b->cap) {
        b->cap = (b->n + n + 1) * 2;
        b->s = cli_realloc(b->s, b->cap);
    }
    if (n) memcpy(&b->s[b->n], s, n);   /* s may be NULL, as an empty output */
    b->n += n;
    b->s[b->n] = 0;
}

static void put_string(CliBuf *b, const char *s) { put(b, s, strlen(s)); }

#if defined(__GNUC__)
__attribute__((format(printf, 2, 3)))
#endif
static void put_format(CliBuf *b, const char *fmt, ...) {
    va_list ap, again;
    va_start(ap, fmt);
    va_copy(again, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n > 0) {
        char *text = cli_alloc((size_t)n + 1);
        vsnprintf(text, (size_t)n + 1, fmt, again);
        put(b, text, (size_t)n);
        cli_free(text);
    }
    va_end(again);
}

/* s past its first byte, unless that is the end. */
static const char *__null_terminated cli_next(const char *__null_terminated s) {
    if (*s) s++;
    return s;
}

/* s past the bytes of it that are of set. */
static const char *__null_terminated cli_skip(const char *__null_terminated s, const char *__null_terminated set) {
    while (*s && strchr(set, *s)) s++;
    return s;
}

/* What follows prefix in s, or NULL where s does not start with it. */
static const char *__null_terminated _Nullable cli_after(const char *__null_terminated s, const char *__null_terminated prefix) {
    for (; *prefix; s++, prefix++)
        if (!*s || *s != *prefix) return NULL;
    return s;
}

static void put_json_bytes(CliBuf *b, const char *__counted_by(n) s, size_t n) {
    static const char plain[] = "\b\t\n\f\r\"\\", letter[] = "btnfr\"\\";
    put_string(b, "\"");
    for (size_t i = 0; i < n; i++) {
        size_t found = 0;
        while (found < sizeof plain - 1 && plain[found] != s[i]) found++;
        /* a lone surrogate, as cli_json_parse keeps one: its bytes are not UTF-8.
           Bytes that only begin like one stay as they are, and so does a high
           one before a low one: two escapes would be read as one character. */
        int surrogate = (unsigned char)s[i] == 0xed && i + 1 < n && i + 2 < n && (s[i + 1] & 0xe0) == 0xa0 && (s[i + 2] & 0xc0) == 0x80;
        if (surrogate && !(s[i + 1] & 0x10) && i + 3 < n && i + 4 < n && i + 5 < n && (unsigned char)s[i + 3] == 0xed && (s[i + 4] & 0xf0) == 0xb0 && (s[i + 5] & 0xc0) == 0x80) {
            for (size_t end = i + 5; i < end; i++) put(b, &s[i], 1);
            put(b, &s[i], 1);
        } else if (surrogate) {
            put_format(b, "\\u%04x", 0xd000 | (s[i + 1] & 0x3f) << 6 | (s[i + 2] & 0x3f));
            i += 2;
        } else if (found < sizeof plain - 1) put_format(b, "\\%c", letter[found]);
        else if ((unsigned char)s[i] < 0x20) put_format(b, "\\u%04x", (unsigned char)s[i]);
        else put(b, &s[i], 1);
    }
    put_string(b, "\"");
}

static void put_json_string(CliBuf *b, const char *s) { put_json_bytes(b, s, strlen(s)); }

static void put_value(CliBuf *b, ManyanValue *v) {
    char *json = manyan_value_json(v);
    put_string(b, json);
    free(json);
}

static size_t cli_read_size;   /* the bytes cli_read_file read last */

/* The file's bytes and a 0 after them, the caller's to free, or NULL. */
/* All of f, which it closes. */
static char *cli_read_stream(FILE *f) {
    CliBuf b = {0};
    char chunk[1 << 16];   /* not the file's size: a pipe has none */
    for (size_t got; (got = fread(chunk, 1, sizeof chunk, f)) > 0;) put(&b, chunk, got);
    int failed = ferror(f);
    fclose(f);
    if (failed) return cli_free(b.s), NULL;   /* not what was read before it (#1674) */
    if (!b.s) put(&b, "", 0);
    cli_read_size = b.n;
    return b.s;
}

static char *cli_read_file(const char *path) {
    FILE *f = fopen(path, "rb");
    return f ? cli_read_stream(f) : NULL;
}

#if FORKS
static void cli_own_path(char *path, size_t cap) {
#ifdef __APPLE__
    uint32_t size = (uint32_t)cap;
    if (_NSGetExecutablePath(path, &size)) snprintf(path, cap, "unknown");
#else
    ssize_t n = readlink("/proc/self/exe", path, cap - 1);
    if (n > 0) path[n] = 0;
    else snprintf(path, cap, "unknown");
#endif
}
#endif


static ManyanResult main_result;   /* what the executable found, for a program wrapping it: tests/result.c */
static FILE *_Nullable result_file;   /* -result FILE */
static const char *_Nullable result_path;
static char *_Nullable result_tmp;   /* written, then renamed to result_path; NULL: result_path is no file to replace, written in place */

#ifdef _WIN32
#define RESULT_NEW "wb"
#else
#define RESULT_NEW "wbx"   /* a new file, never through a link another made */
#endif

/* The file -result FILE names, before the check: an earlier run's is
   removed, so that one killed leaves none. 0 where it cannot be written. */
static int result_open(const char *__null_terminated path) {
    struct stat s;
#ifdef _WIN32
    int gone = stat(path, &s);
#else
    int gone = lstat(path, &s);
#endif
    if (result_file) fclose(result_file);
    result_file = NULL, result_path = path, result_tmp = NULL;
    if (!gone && !S_ISREG(s.st_mode)) return (result_file = fopen(path, "wb")) != NULL;   /* a link, a pipe, /dev/stdout */
    size_t n = strlen(path) + 32;
    result_tmp = cli_alloc(n);
    snprintf(result_tmp, n, "%s.tmp%ld", path, (long)getpid());
    remove(result_tmp);
    FILE *f = fopen(result_tmp, RESULT_NEW);
    if (!f) return 0;
    fclose(f), remove(result_tmp);
    if (!gone) remove(path);
    return 1;
}

#if !defined _WIN32 && !defined __EMSCRIPTEN__
/* With -result, a signal that ends the check writes it first. */
static volatile sig_atomic_t ending;   /* that signal */
static pid_t checking_pid;

static void stop_to_write(int sig) {
    if (getpid() != checking_pid) return;   /* a worker: the search ends it */
    if (sig == SIGALRM) manyan_end_by(ending);   /* the check did not stop */
    else if (!ending) ending = sig, alarm(10), manyan_interrupt();
}

static void catch_to_write(void) {
    int sigs[] = {SIGINT, SIGTERM, SIGHUP};
    checking_pid = getpid();
    signal(SIGALRM, stop_to_write);
    for (int i = 0; i < 3; i++) {
        struct sigaction was;
        if (!sigaction(sigs[i], NULL, &was) && was.sa_handler == SIG_DFL) signal(sigs[i], stop_to_write);
    }
}

/* The signals as they were; one that stopped the check ends the process,
   as it would have. */
static void end_as_signalled(void) {
    if (!checking_pid) return;
    alarm(0);
    int sigs[] = {SIGINT, SIGTERM, SIGHUP, SIGALRM};
    for (int i = 0; i < 4; i++) {
        struct sigaction was;
        if (!sigaction(sigs[i], NULL, &was) && was.sa_handler == stop_to_write) signal(sigs[i], SIG_DFL);
    }
    if (ending) manyan_end_by(ending);
    checking_pid = 0;
}
#endif

/* The result in JSON, as the executable ends: as the npm package's result is.
   The exit status, after a check's of status. */
static int write_result(int status) {
    const ManyanResult *r = &main_result;
    CliBuf b = {0};
    put_string(&b, "{\"states\":[");
    for (size_t i = 0; i < r->length; i++) put_string(&b, i ? "," : ""), put_value(&b, r->states[i]);
    put_string(&b, "],\"actions\":[");
    for (size_t i = 0; i < r->length + (r->loop > 0); i++) put_string(&b, i ? "," : ""), put_value(&b, r->actions[i]);
    put_format(&b, "],\"loop\":%zu,\"violated\":[", r->loop);
    for (size_t i = 0; r->violated[i]; i++) put_string(&b, i ? "," : ""), put_json_string(&b, r->violated[i]);
    put_string(&b, "]");
    const char *names[] = {"generated", "distinct", "left", "depth"};
    int64_t counts[] = {r->generated, r->distinct, r->left, r->depth};
    for (int i = 0; i < 4; i++)
        if (counts[i] < 0) put_format(&b, ",\"%s\":null", names[i]);
        else put_format(&b, ",\"%s\":%" PRId64, names[i], counts[i]);
    put_string(&b, "}\n");
    if (result_tmp) result_file = fopen(result_tmp, RESULT_NEW);
    if (!result_file) {
        cli_free(b.s);
        fprintf(stderr, "manyan: cannot write %s\n", result_path);
        result_path = NULL, result_tmp = NULL;
        return status == MANYAN_OK ? MANYAN_ERROR_SYSTEM : status;
    }
    fwrite(b.s, 1, b.n, result_file);
    int lost = ferror(result_file);
    if (fclose(result_file)) lost = 1;
    if (result_tmp && (lost || rename(result_tmp, result_path))) lost = 1, remove(result_tmp);
    cli_free(b.s);
    if (lost) fprintf(stderr, "manyan: cannot write %s\n", result_path);
    result_file = NULL, result_path = NULL, result_tmp = NULL;   /* a check after this one in the process has none */
    return lost && status == MANYAN_OK ? MANYAN_ERROR_SYSTEM : status;
}

/* What safecc takes on trust of the command line and of libc: each string is
   terminated, and so is what strtok, strtoll and strtod give of one. */
__unsafe static const char *__null_terminated cli_string(char *__single s) { return __unsafe_forge_null_terminated(const char *, s); }
__unsafe static int cli_casecmp(const char *a, const char *b) { return strcasecmp(a, b); }
__unsafe static const char *__null_terminated _Nullable cli_token(char *_Nullable list, const char *separators) {
    return __unsafe_forge_null_terminated(const char *, strtok(list, separators));
}
/* The number s starts with into *v, and what follows it. */
__unsafe static const char *__null_terminated cli_integer(const char *s, long long *v) {
    char *__single end;
    *v = strtoll(s, &end, 10);
    return __unsafe_forge_null_terminated(const char *, end);
}
__unsafe static const char *__null_terminated cli_fraction(const char *s, double *v) {
    char *__single end;
    *v = strtod(s, &end);
    return __unsafe_forge_null_terminated(const char *, end);
}

/* argv[i], or "" past its ends. */
static const char *__null_terminated cli_arg(int argc, char **__counted_by(argc) argv, int i) {
    return i >= 0 && i < argc ? cli_string(argv[i]) : "";
}

static int cli_ends(const char *__null_terminated s, const char *__null_terminated suffix) {
    for (; *s; s++)
        if (!strcmp(s, suffix)) return 1;
    return !*suffix;
}

/* The integer n that follows option; as TLC, one that is not an integer is
   refused. */
static long long integer_arg(const char *__null_terminated option, const char *__null_terminated n) {
    long long v;
    errno = 0;
    const char *__null_terminated end = cli_integer(n, &v);
    if (!*n || *end || errno) {
        fprintf(stderr, "manyan: %s takes an integer, not %s\n", option, n);
        exit(MANYAN_ERROR);
    }
    return v;
}

/* ---------------------------------------------------------------- -mcp */

/* A Model Context Protocol server over standard input and output: JSON-RPC
   2.0, a message a line. Its tools check, simulate and validate a trace
   as the executable does, each run as a process of its own, and step a
   model loaded in the server's (manyan_explore). */

/* The JSON of j, as it was read. */
typedef struct CliJson { char kind; double num; char *s; int n; struct CliJson **v, **keys; } CliJson;   /* kind: 0 t f n s a o */

/* The value of the 4 hex digits at s, or -1. */
static int cli_json_hex4(const char *__null_terminated s) {
    int u = 0;
    for (int i = 0; i < 4; i++) {
        unsigned char c = (unsigned char)*s;
        if (!isxdigit(c)) return -1;
        u = u * 16 + (isdigit(c) ? c - '0' : (c | 32) - 'a' + 10);
        s = cli_next(s);
    }
    return u;
}

static CliJson *_Nullable cli_json_parse(const char *__null_terminated *p, int depth) {
    *p = cli_skip(*p, " \t\r\n");
    CliJson *__single j = cli_calloc(1, sizeof *j);
    char c = **p;
    if (depth > 64) return NULL;
    if (c == '{' || c == '[') {
        j->kind = c == '{' ? 'o' : 'a';
        for (*p = cli_next(*p);;) {
            *p = cli_skip(*p, " \t\r\n,");
            if (**p == (c == '{' ? '}' : ']')) { *p = cli_next(*p); return j; }
            CliJson *_Nullable key = NULL;
            if (c == '{') {
                if (!(key = cli_json_parse(p, depth + 1)) || key->kind != 's') return NULL;
                *p = cli_skip(*p, " \t\r\n");
                if (**p != ':') return NULL;
                *p = cli_next(*p);
            }
            CliJson *v = cli_json_parse(p, depth + 1);
            if (!v) return NULL;
            j->v = cli_realloc(j->v, sizeof *j->v * (size_t)(j->n + 1));
            j->keys = cli_realloc(j->keys, sizeof *j->keys * (size_t)(j->n + 1));
            j->keys[j->n] = key;
            j->v[j->n++] = v;
        }
    }
    if (c == '"') {
        CliBuf b = {0};
        put_string(&b, "");
        for (*p = cli_next(*p); **p != '"'; *p = cli_next(*p)) {
            if (!**p) return NULL;
            char e = **p;
            if (e == '\\') {
                *p = cli_next(*p);
                e = **p;
                if (!e) return NULL;   /* a backslash ends the text */
                if (e == 'u') {   /* UTF-8 of a code point, a pair of surrogates one */
                    int u = cli_json_hex4(cli_next(*p));
                    if (u < 0) return NULL;
                    for (int i = 0; i < 4; i++) *p = cli_next(*p);
                    const char *__null_terminated _Nullable second = cli_after(cli_next(*p), "\\u");
                    int low = u >= 0xd800 && u < 0xdc00 && second ? cli_json_hex4(second) : -1;
                    if (low >= 0xdc00 && low < 0xe000) {
                        u = 0x10000 + ((u - 0xd800) << 10) + (low - 0xdc00);
                        for (int i = 0; i < 6; i++) *p = cli_next(*p);
                    }
                    char out[4];
                    int n = u < 0x80 ? 1 : u < 0x800 ? 2 : u < 0x10000 ? 3 : 4;
                    if (n == 1) out[0] = (char)u;
                    else if (n == 2) out[0] = (char)(0xc0 | u >> 6), out[1] = (char)(0x80 | (u & 0x3f));
                    else if (n == 3) out[0] = (char)(0xe0 | u >> 12), out[1] = (char)(0x80 | (u >> 6 & 0x3f)), out[2] = (char)(0x80 | (u & 0x3f));
                    else out[0] = (char)(0xf0 | u >> 18), out[1] = (char)(0x80 | (u >> 12 & 0x3f)), out[2] = (char)(0x80 | (u >> 6 & 0x3f)), out[3] = (char)(0x80 | (u & 0x3f));
                    put(&b, out, (size_t)n);
                    continue;
                }
                for (const char *__null_terminated at = "b\bf\fn\nr\rt\t"; *at; at = cli_next(cli_next(at)))
                    if (*at == e) {
                        e = *cli_next(at);
                        break;
                    }
            }
            put(&b, &e, 1);
        }
        *p = cli_next(*p);
        j->kind = 's', j->s = b.s, j->n = (int)b.n;
        return j;
    }
    const char *__null_terminated _Nullable rest = cli_after(*p, "true");
    if (!rest) rest = cli_after(*p, "false");
    if (!rest) rest = cli_after(*p, "null");
    if (rest) {
        j->kind = c == 'n' ? 0 : c;
        *p = rest;
        return j;
    }
    const char *__null_terminated end = cli_fraction(*p, &j->num);
    if (end == *p) return NULL;
    size_t length = 0;
    for (const char *__null_terminated q = *p; q != end; q = cli_next(q)) length++;
    j->kind = 'n';
    j->s = cli_strndup(*p, length);   /* written back as read: a double has neither 2^53 + 1 nor 1e400 */
    *p = end;
    return j;
}

/* Which of the object j's keys is the n bytes of key, or j->n: a key may hold a NUL. */
static int cli_json_index(const CliJson *j, const char *key, int n) {
    int i = 0;
    while (i < j->n && (j->keys[i]->n != n || memcmp(j->keys[i]->s, key, (size_t)n))) i++;
    return i;
}

static CliJson *cli_json_get(CliJson *j, const char *key) {
    if (!j || j->kind != 'o') return NULL;
    int i = cli_json_index(j, key, (int)strlen(key));
    return i < j->n ? j->v[i] : NULL;
}

static const char *__null_terminated _Nullable cli_json_str(CliJson *j, const char *key) {
    CliJson *v = cli_json_get(j, key);
    return v && v->kind == 's' ? cli_string(v->s) : NULL;
}

/* The directory at or above dir ("" the current one, else ending in /) that
   has a tlasm.json, or NULL. */
static char *cli_tlasm_nearest(const char *dir) {
    for (char *p = cli_strdup(dir);;) {
        struct stat here, up;
        char *file = cli_alloc(strlen(p) + 16);
        sprintf(file, "%stlasm.json", p);
        int found = !stat(file, &here);
        sprintf(file, "%s.", p);
        int top = stat(file, &here) || (sprintf(file, "%s..", p), stat(file, &up)) || (here.st_dev == up.st_dev && here.st_ino == up.st_ino);
        cli_free(file);
        if (found) return p;
        if (top) return cli_free(p), NULL;   /* the file system's root is its own parent */
        char *parent = cli_alloc(strlen(p) + 4);
        sprintf(parent, "%s../", p);
        cli_free(p);
        p = parent;
    }
}

#ifdef _WIN32
/* The absolute path of path, its separators / (PATH_MAX characters at most). */
static char *cli_tl_realpath(const char *path, char *real) {
    if (!_fullpath(real, path, PATH_MAX)) return NULL;
    for (char *p = real; *p; p++) if (*p == '\\') *p = '/';
    return real;
}
#else
#define cli_tl_realpath realpath
#endif

/* Whether the pattern matches rel: * any characters of one component, but not
   the '.' that begins one; every other character itself. A mismatch goes back
   to the component's last * alone, which takes one more character: the time
   is the product of the lengths at most, however many * there are. */
static int cli_tl_glob(const char *pattern, const char *rel) {
    const char *begin = rel, *star = NULL, *taken = NULL;   /* star: what follows the last *; taken: where it takes to */
    for (;;) {
        if (*pattern == '*') {
            if (*rel == '.' && (rel == begin || rel[-1] == '/')) return 0;
            star = ++pattern, taken = rel;
        } else if (*pattern == *rel) {
            if (!*rel) return 1;
            if (*rel == '/') star = NULL;   /* no * before it takes more */
            pattern++, rel++;
        } else {
            if (!star || !*taken || *taken == '/') return 0;
            pattern = star, rel = ++taken;
        }
    }
}

/* Whether a pattern of list matches the directory rel. */
static int cli_tl_matches(CliJson *list, const char *rel) {
    for (int i = 0; list && list->kind == 'a' && i < list->n; i++)
        if (list->v[i]->kind == 's' && cli_tl_glob(list->v[i]->s, rel)) return 1;
    return 0;
}

/* The directory of the workspace that lists the project at root, else root:
   the first "workspace" above it, as peek reads manifests, is the only one
   asked. */
static char *cli_tlasm_workspace(const char *root, CliJson *(*peek)(const char *dir)) {
    char real[PATH_MAX], top[PATH_MAX];
    if (!cli_tl_realpath(*root ? root : ".", real)) return cli_strdup(root);
    char below[PATH_MAX] = "";
    for (char *p = cli_strdup(root);;) {
        if (!cli_tl_realpath(*p ? p : ".", top) || !strcmp(top, below)) break;   /* the file system's root is its own parent */
        CliJson *ws = cli_json_get(peek(p), "workspace");
        if (ws) {
            size_t n = strlen(top);
            if (!strcmp(top, real)) return p;
            if (n && top[n - 1] == '/') n--;   /* the file system's root */
            if (!strncmp(real, top, n) && real[n] == '/' && cli_tl_matches(cli_json_get(ws, "members"), real + n + 1) &&
                !cli_tl_matches(cli_json_get(ws, "exclude"), real + n + 1)) return p;
            break;
        }
        strcpy(below, top);
        char *up = cli_alloc(strlen(p) + 4);
        sprintf(up, "%s../", p);
        p = up;
    }
    return cli_strdup(root);
}

static void cli_json_write(CliBuf *b, CliJson *j) {
    if (!j || !j->kind) { put_string(b, "null"); return; }
    if (j->kind == 't' || j->kind == 'f') { put_string(b, j->kind == 't' ? "true" : "false"); return; }
    if (j->kind == 'n') { j->s ? put_string(b, j->s) : put_format(b, "%.17g", j->num); return; }
    if (j->kind == 's') { put_json_bytes(b, j->s, (size_t)j->n); return; }
    put_string(b, j->kind == 'o' ? "{" : "[");
    for (int i = 0; i < j->n; i++) {
        if (i) put_string(b, ",");
        if (j->kind == 'o') cli_json_write(b, j->keys[i]), put_string(b, ":");
        cli_json_write(b, j->v[i]);
    }
    put_string(b, j->kind == 'o' ? "}" : "]");
}

static int command_options(int argc, char **__counted_by(argc) argv, ManyanOptions *o);

static const char *mcp_self;   /* the executable, which each check runs */
static FILE *mcp_out;          /* the responses: standard output, which manyan's own printing leaves */

static const char MCP_TOOLS[] =
    "{\"tools\":["
    "{\"name\":\"check\",\"description\":\"Model check a TLA+ spec as TLC does: its exit status and TLC's report. "
    "args are more options of manyan's command line, as -workers 4, -inv EXPR, -deadlock, -symbolic or -lint.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"spec\":{\"type\":\"string\",\"description\":\"the root module's path, with or without .tla\"},"
    "\"config\":{\"type\":\"string\",\"description\":\"the model configuration's path; SPEC.cfg if none\"},"
    "\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"spec\"]}},"
    "{\"name\":\"simulate\",\"description\":\"Check random behaviors of a TLA+ spec instead of all its states, as TLC's -simulate.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"spec\":{\"type\":\"string\"},\"config\":{\"type\":\"string\"},"
    "\"traces\":{\"type\":\"integer\",\"description\":\"behaviors to check\"},\"depth\":{\"type\":\"integer\",\"description\":\"states in each\"},"
    "\"seed\":{\"type\":\"integer\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"spec\"]}},"
    "{\"name\":\"validate_trace\",\"description\":\"Check that a TLA+ spec has a behavior whose states are a trace's, as logged by the system it models: "
    "ndJSON, a state a line, or ITF (.itf.json), each state naming some of the variables. Gives the longest prefix of the trace a behavior has where none has it all.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"spec\":{\"type\":\"string\"},\"trace\":{\"type\":\"string\",\"description\":\"the trace's path\"},"
    "\"config\":{\"type\":\"string\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"spec\",\"trace\"]}},"
    "{\"name\":\"generate_test\",\"description\":\"A shortest behavior of a TLA+ spec to a state where the test, a state predicate, holds, "
    "for a test of the system the spec models (model-based testing): its states and the action into each, in JSON.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"spec\":{\"type\":\"string\"},\"test\":{\"type\":\"string\",\"description\":\"a TLA+ expression of a state\"},"
    "\"config\":{\"type\":\"string\"},\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"spec\",\"test\"]}},"
    "{\"name\":\"explore\",\"description\":\"Load a TLA+ spec to step through it with next_states and evaluate: its initial states, each with an id.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"spec\":{\"type\":\"string\"},\"config\":{\"type\":\"string\"},"
    "\"args\":{\"type\":\"array\",\"items\":{\"type\":\"string\"}}},\"required\":[\"spec\"]}},"
    "{\"name\":\"next_states\",\"description\":\"The successors of a state of the spec explore loaded, each with an id, the action into it and its parameters.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"id\":{\"type\":\"integer\"}},\"required\":[\"id\"]}},"
    "{\"name\":\"evaluate\",\"description\":\"The value of a TLA+ expression of the root module in a state of the spec explore loaded.\","
    "\"inputSchema\":{\"type\":\"object\",\"properties\":{\"id\":{\"type\":\"integer\"},\"expression\":{\"type\":\"string\"}},\"required\":[\"id\",\"expression\"]}}"
    "]}";

/* The command line of a tool's arguments: manyan, then before, then
   "args", -config, then the spec. */
static char **mcp_argv(CliJson *a, const char *const *before) {
    int n = 0;
    char **argv = cli_calloc(64 + (size_t)(cli_json_get(a, "args") ? cli_json_get(a, "args")->n : 0), sizeof *argv);
    argv[n++] = (char *)mcp_self;
    for (; before && *before; before++) argv[n++] = (char *)*before;
    CliJson *args = cli_json_get(a, "args");
    for (int i = 0; args && args->kind == 'a' && i < args->n; i++) if (args->v[i]->kind == 's') argv[n++] = args->v[i]->s;
    if (cli_json_str(a, "config")) argv[n++] = "-config", argv[n++] = (char *)cli_json_str(a, "config");
    argv[n++] = (char *)cli_json_str(a, "spec");
    return argv;
}

#if FORKS
/* argv run as a process of its own, no shell: its standard output in out,
   and its errors there too (errors 1), where this one's go (-1) or nowhere
   (0); its exit status. */
static int run_program(char **argv, CliBuf *out, int errors) {
    int fd[2];
    if (pipe(fd)) return MANYAN_ERROR;
    fflush(NULL);
    pid_t pid = fork();
    if (!pid) {
        dup2(fd[1], 1), close(fd[0]), close(fd[1]);
        if (errors >= 0) dup2(errors ? 1 : open("/dev/null", O_WRONLY), 2);
        execvp(argv[0], argv);
        fprintf(stderr, "manyan: cannot run %s\n", argv[0]);
        _exit(MANYAN_ERROR);
    }
    close(fd[1]);
    char chunk[4096];
    ssize_t n;
    while ((n = read(fd[0], chunk, sizeof chunk)) > 0 || (n < 0 && errno == EINTR))
        if (n > 0) put(out, chunk, (size_t)n);
    close(fd[0]);
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) < 0 || n < 0) return MANYAN_ERROR;   /* not part of the output (#1674) */
    return WIFEXITED(status) ? WEXITSTATUS(status) : MANYAN_ERROR;
}
#endif

/* What the command line printed, its standard output and error, in out:
   its exit status. */
static int mcp_run(char **argv, CliBuf *out) {
#if FORKS
    return run_program(argv, out, 1);
#else
    (void)argv;
    put_string(out, "manyan: -mcp runs a check as a process of its own, which this build cannot\n");
    return MANYAN_ERROR;
#endif
}

/* f's text, removed. */
static void mcp_slurp(const char *path, CliBuf *out) {
    FILE *f = fopen(path, "rb");
    char chunk[4096];
    for (size_t n; f && (n = fread(chunk, 1, sizeof chunk, f)) > 0;) put(out, chunk, n);
    if (f) fclose(f);
    remove(path);
}

/* The answer of tool name to its arguments a, in text: 1 if it is an
   error of the tool, as arguments it cannot take, not a check's verdict. */
static int mcp_tool(const char *name, CliJson *a, CliBuf *text) {
    static char result[4096], tmp[4096];
    const char *dir = getenv("TMPDIR") ? getenv("TMPDIR") : "/tmp";
    snprintf(result, sizeof result, "%s/manyan-mcp-%ld.json", dir, (long)getpid());
    snprintf(tmp, sizeof tmp, "%s/manyan-mcp-%ld.out", dir, (long)getpid());
    if (!strcmp(name, "next_states") || !strcmp(name, "evaluate")) {
        CliJson *id = cli_json_get(a, "id");
        const char *expr = cli_json_str(a, "expression");
        if (!id || id->kind != 'n' || (*name == 'e' && !expr)) return put_string(text, "next_states takes an id, and evaluate an expression too"), 1;
        const char *answer = *name == 'n' ? manyan_next((long)id->num) : manyan_eval((long)id->num, expr);
        if (!answer) return put_string(text, "No spec is loaded: explore loads one."), 1;
        put_string(text, answer);
        return !strncmp(answer, "{\"error\"", 8);
    }
    if (!cli_json_str(a, "spec")) return put_string(text, "The spec's path is missing."), 1;
    if (!strcmp(name, "explore")) {   /* in this process: what loading printed, then the initial states */
        const char *before[] = {NULL};
        char **argv = mcp_argv(a, before);
        int argc = 0;
        while (argv[argc]) argc++;
        ManyanOptions o;
        fflush(stdout);
        int saved = dup(1), f = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (f >= 0) dup2(f, 1), close(f);
        int status = command_options(argc, argv, &o);
        status = status < 0 ? manyan_explore(&o) : MANYAN_ERROR;   /* as -version: no model */
        fflush(stdout);
        dup2(saved, 1), close(saved);
        mcp_slurp(tmp, text);
        if (status) return put_format(text, "exit %d\n", status), 1;
        put_string(text, manyan_initial());
        return 0;
    }
    char depth[32], traces[48], seed[32];
    const char *check[] = {"-result", result, NULL}, *sim[] = {"-result", result, "-simulate", traces, "-depth", depth, "-seed", seed, NULL},
               *validate[] = {"-validateTrace", cli_json_str(a, "trace"), NULL}, *test[] = {"-result", result, "-inv", NULL, NULL};
    const char *const *before = check;
    if (!strcmp(name, "simulate")) {
        CliJson *t = cli_json_get(a, "traces"), *d = cli_json_get(a, "depth"), *s = cli_json_get(a, "seed");
        snprintf(traces, sizeof traces, "num=%ld", t && t->kind == 'n' ? (long)t->num : 1L);
        snprintf(depth, sizeof depth, "%ld", d && d->kind == 'n' ? (long)d->num : 100L);
        snprintf(seed, sizeof seed, "%lld", s && s->kind == 'n' ? (long long)s->num : (long long)time(NULL));
        before = sim;
    } else if (!strcmp(name, "validate_trace")) {
        if (!validate[1]) return put_string(text, "The trace's path is missing."), 1;
        before = validate;
    } else if (!strcmp(name, "generate_test")) {
        if (!cli_json_str(a, "test")) return put_string(text, "The test is missing."), 1;
        CliBuf inv = {0};
        put_format(&inv, "~(%s)", cli_json_str(a, "test"));
        test[3] = inv.s;
        before = test;
    } else if (strcmp(name, "check")) return put_format(text, "There is no tool %s.", name), 1;
    remove(result);
    CliBuf out = {0};
    int status = mcp_run(mcp_argv(a, before), &out);
    if (before == test) {   /* the behavior the check found, which violates the test's negation */
        CliBuf found = {0};
        mcp_slurp(result, &found);
        if (status == MANYAN_VIOLATION_SAFETY && found.n) { put_string(text, found.s); return 0; }
        put_string(text, status ? "" : "No reachable state satisfies the test.\n");
    } else remove(result);
    put_format(text, "exit %d\n", status);
    if (out.n) put(text, out.s, out.n);
    return 0;
}

static void mcp_reply(CliJson *id, const char *result, const char *error) {
    CliBuf b = {0};
    put_string(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    cli_json_write(&b, id);
    if (error) put_format(&b, ",\"error\":{\"code\":%d,\"message\":\"%s\"}}\n", *error == 'M' ? -32601 : -32600, error);
    else put_format(&b, ",\"result\":%s}\n", result);
    fwrite(b.s, 1, b.n, mcp_out);
    fflush(mcp_out);
    cli_free(b.s);
}

static int mcp_serve(const char *self) {
    mcp_self = self;
    int fd = dup(1);
    if (fd < 0 || !(mcp_out = fdopen(fd, "w")) || dup2(2, 1) < 0) return MANYAN_ERROR;   /* what manyan prints is the log's */
    CliBuf line = {0};
    for (int c;;) {
        line.n = 0;
        while ((c = getchar()) != EOF && c != '\n') { char ch = (char)c; put(&line, &ch, 1); }
        if (c == EOF && !line.n) return MANYAN_OK;
        put(&line, "", 1);
        const char *p = line.s;
        CliJson *m = cli_json_parse(&p, 0), *id = cli_json_get(m, "id");
        const char *method = cli_json_str(m, "method");
        if (!m || !method) {
            if (m && id) mcp_reply(id, NULL, "Invalid Request");
            continue;
        }
        if (!id) continue;   /* a notification, as notifications/initialized */
        if (!strcmp(method, "initialize")) {
            const char *version = cli_json_str(cli_json_get(m, "params"), "protocolVersion");
            CliBuf r = {0};
            put_string(&r, "{\"protocolVersion\":");
            put_json_string(&r, version ? version : "2025-06-18");
            put_string(&r, ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"manyan\",\"version\":\"" MANYAN_VERSION "\"},"
                         "\"instructions\":\"Manyan checks TLA+ specs as TLC does. Paths are the server's, relative to its directory.\"}");
            mcp_reply(id, r.s, NULL);
            cli_free(r.s);
        } else if (!strcmp(method, "ping")) mcp_reply(id, "{}", NULL);
        else if (!strcmp(method, "tools/list")) mcp_reply(id, MCP_TOOLS, NULL);
        else if (!strcmp(method, "tools/call")) {
            CliJson *params = cli_json_get(m, "params");
            CliBuf text = {0}, r = {0};
            put_string(&text, "");
            int error = mcp_tool(cli_json_str(params, "name") ? cli_json_str(params, "name") : "", cli_json_get(params, "arguments"), &text);
            put_string(&r, "{\"content\":[{\"type\":\"text\",\"text\":");
            put_json_string(&r, text.s);
            put_format(&r, "}],\"isError\":%s}", error ? "true" : "false");
            mcp_reply(id, r.s, NULL);
            cli_free(text.s), cli_free(r.s);
        } else mcp_reply(id, NULL, "Method not found");
    }
}

/* A command line TLC refuses, refused as it does: on stdout, with exit 1. */
static int refuse(const char *__null_terminated fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    printf("Error: ");
    vprintf(fmt, ap);
    va_end(ap);
    printf("\nUsage: java tlc2.TLC [-help] [-option] inputfile\n");
    return 1;
}

/* n as Java's Long.parseLong takes it */
static int java_long(const char *__null_terminated n, long long *v) {
    errno = 0;
    const char *__null_terminated end = cli_integer(n, v);
    return *n && !isspace((unsigned char)*n) && !*end && !errno;
}

/* TLC's words for an option that lacks its value. */
static const char *__null_terminated _Nullable lacks(const char *__null_terminated option) {
    static const char *__null_terminated const words[][2] = {
        {"-aril", "aril required."}, {"-checkpoint", "checkpoint interval required."},
        {"-config", "expect a file name for -config option."}, {"-coverage", "coverage report interval required."},
        {"-depth", "trace length required."}, {"-dfid", "expect a nonnegative integer for -dfid option."},
        {"-dump", "A file name for dumping states required."}, {"-dumpTrace", "A format and a file name for dumping traces required."},
        {"-fp", "expect an integer for -fp option."}, {"-fpbits", "fpbits required."}, {"-fpmem", "fpset memory size required."},
        {"-loadTrace", "A format and a file name for loading traces required."}, {"-lncheck", "expect a strategy such as final for -lncheck option."},
        {"-maxSetSize", "maxSetSize required."}, {"-messagesAsErrors", "-messagesAsErrors requires a comma-separated list of message codes."},
        {"-metadir", "need to specify the metadata directory."}, {"-postCondition", "Module!Operator for postCondition required."},
        {"-recover", "need to specify the metadata directory for recovery."}, {"-seed", "seed required."},
        {"-suppressMessages", "-suppressMessages requires a comma-separated list of message codes."},
        {"-teSpecOutDir", "expected a path for -teSpecOutDir option."}, {"-userFile", "need to specify the full qualified file."},
        {"-workers", "expect an integer or 'auto' for -workers option."},
    };
    for (size_t i = 0; i < sizeof words / sizeof *words; i++)
        if (!strcmp(option, words[i][0])) return words[i][1];
    return NULL;
}

/* The length of the input file's name, less its .tla. */
static int input_stem(const char *__null_terminated file) {
    int n = (int)strlen(file);
    const char *__null_terminated end = file;
    for (int i = 0; i < n - 4; i++) end++;
    return n >= 4 && !strcmp(end, ".tla") ? n - 4 : n;
}

/* Put in *out the integer n that follows option, if an int has it; as TLC,
   another is refused, not cut short. Returns 0 then, the refusal printed: an
   exit here would lose it under test-again. */
static int int_option(const char *__null_terminated option, const char *__null_terminated n, int *out) {
    long long v = integer_arg(option, n);
    if (v < INT_MIN || v > INT_MAX) {
        fprintf(stderr, "manyan: %s takes an integer from %d to %d, not %s\n", option, INT_MIN, INT_MAX, n);
        return 0;
    }
    *out = (int)v;
    return 1;
}

/* The options of the command line argv into o: -1, or the exit status of
   one that checks nothing, as a usage error. */
static int command_options(int argc, char **__counted_by(argc) argv, ManyanOptions *o) {
    manyan_set_vacuity(0), manyan_set_fp_width(0), manyan_set_fp_stop(0), manyan_set_validate_report(NULL);
    *o = (ManyanOptions){.result = &main_result};
    o->check_deadlock = 1;
    const char **properties = cli_calloc((size_t)argc, sizeof(char *));
    const char **invariants = cli_calloc((size_t)argc, sizeof(char *));
    const char **postconditions = cli_calloc((size_t)argc, sizeof(char *));
    const char **dump_traces = cli_calloc((size_t)argc, sizeof(char *));
    int nproperties = 0, ninvariants = 0, npostconditions = 0, ndump_traces = 0;
    o->dump_traces = dump_traces;
    o->properties = properties;
    o->invariants = invariants;
    o->postconditions = postconditions;
    static const char usage[] = "usage: manyan [-config FILE] [-deadlock] [-workers N|auto] [-dump dot FILE] SPEC\n"
                        "       manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test\n"
                        "       manyan -backend NAME[@VERSION] [OPTIONS] SPEC | -backend-list [-all] | -backend-install | -backend-remove | -backend-pin NAME[@VERSION]\n";
    for (int i = 1; i < argc; i++) {
        const char *__null_terminated option = cli_arg(argc, argv, i);
        if (strcmp(option, "-config") == 0 && i + 1 < argc) o->config = cli_arg(argc, argv, ++i);
        else if (strcmp(option, "-deadlock") == 0) o->check_deadlock = 0;
        else if (strcmp(option, "-simulate") == 0 || strcmp(option, "-generate") == 0) {
            o->simulate = 1;
            o->generate = !strcmp(option, "-generate");
            if (i + 1 < argc && (strstr(cli_arg(argc, argv, i + 1), "num=") || strstr(cli_arg(argc, argv, i + 1), "file=") || strstr(cli_arg(argc, argv, i + 1), "stats="))) {
                i++;
                for (const char *__null_terminated _Nullable arg = cli_token(i > 0 && i < argc ? argv[i] : NULL, ","); arg; arg = cli_token(NULL, ",")) {
                    const char *__null_terminated _Nullable num = cli_after(arg, "num="), *__null_terminated _Nullable file = cli_after(arg, "file=");
                    if (num) {   /* TLC's Long.parseLong; it makes at least one */
                        long long n;
                        errno = 0;
                        const char *__null_terminated end = cli_integer(num, &n);
                        if (!*num || *end || errno) { fprintf(stderr, "manyan: num= takes an integer, not %s\n", num); return MANYAN_ERROR; }
                        o->traces = n > 0 ? (long)n : 1;
                    }
                    else if (file) o->trace_file = file;
                    else if (strcmp(arg, "stats=basic") == 0) o->action_stats = 1;
                    else { fprintf(stderr, "manyan: %s %s is not supported\n", option, arg); return MANYAN_ERROR; }
                }
            }
        }
        else if (strcmp(option, "-depth") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v)) return refuse("Error: An integer for trace length required. But encountered %s", n);
            o->depth = (long)v, o->depth_given = 1;
        }
        else if (strcmp(option, "-dfid") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v) || v > INT32_MAX) return refuse("Error: expect a nonnegative integer for -dfid option. But encountered %s", n);
            if (v < 0) return refuse("Error: expect a nonnegative integer for -dfid option.");
            o->dfid = (long)v, o->dfid_given = 1;
        }
        else if (strcmp(option, "-terse") == 0) o->terse = 1;
        else if (strcmp(option, "-integers") == 0 && i + 1 < argc) {
            long long bits = integer_arg(option, cli_arg(argc, argv, ++i));
            o->integers = bits == 32 || bits == 64 ? (int)bits : -1;
        }
        else if (strcmp(option, "-symbolic") == 0) o->symbolic = 1;
        else if (strcmp(option, "-typecheck") == 0) o->typecheck = 1;
        else if (strcmp(option, "-lint") == 0) o->lint = 1;
        else if (strcmp(option, "-fmt") == 0) o->fmt = 1;
        else if (strcmp(option, "-length") == 0 && i + 1 < argc) { o->length = (long)integer_arg(option, cli_arg(argc, argv, ++i)); o->length_given = 1; }
        else if (strcmp(option, "-cinit") == 0 && i + 1 < argc) o->cinit = cli_arg(argc, argv, ++i);
        else if (strcmp(option, "-max-error") == 0 && i + 1 < argc) o->max_error = (long)integer_arg(option, cli_arg(argc, argv, ++i));
        else if (strcmp(option, "-run-dir") == 0 && i + 1 < argc) o->run_dir = cli_arg(argc, argv, ++i);
        else if (strcmp(option, "-seed") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v)) return refuse("Error: An integer for seed required. But encountered %s", n);
            o->seed = v, o->seed_given = 1;
        }
        else if (strcmp(option, "-stack") == 0 && i + 1 < argc) {
            if (!int_option(option, cli_arg(argc, argv, ++i), &o->stack)) return MANYAN_ERROR;
        }
        else if (strcmp(option, "-aril") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v)) return refuse("Error: An integer for aril required. But encountered %s", n);
            o->aril = v;
        }
        else if (strcmp(option, "-workers") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (cli_casecmp(n, "auto") == 0) v = sysconf(_SC_NPROCESSORS_ONLN);
            else if (!java_long(n, &v) || v > INT32_MAX) return refuse("Error: worker number or 'auto' required. But encountered %s", n);
            if (v < 1) return refuse("Error: at least one worker required.");
            o->workers = (int)v;
        }
        else if (strcmp(option, "-dump") == 0 && i + 1 < argc) {
            /* As TLC: -dump dot[,actionlabels,...] FILE writes FILE.dot, -dump FILE the states to FILE.dump. */
            const char *__null_terminated format = cli_arg(argc, argv, ++i);
            const char *__null_terminated _Nullable after = cli_after(format, "dot");
            int dot = after && (!*after || *after == ',') && i + 1 < argc;
            const char *__null_terminated file = dot ? cli_arg(argc, argv, ++i) : format, *__null_terminated ext = dot ? ".dot" : ".dump";
            o->dump_actions = !dot ? 0 : (strstr(format, "actionlabels") ? MANYAN_DUMP_ACTIONLABELS : 0) | (strstr(format, "colorize") ? MANYAN_DUMP_COLORIZE : 0)
                              | (strstr(format, "constrained") ? MANYAN_DUMP_CONSTRAINED : 0) | (strstr(format, "snapshot") ? MANYAN_DUMP_SNAPSHOT : 0);
            o->dump_text = !dot;
            size_t n = strlen(file), k = strlen(ext);
            char *path = cli_alloc(n + k + 1);
            snprintf(path, n + k + 1, "%s%s", file, cli_ends(file, ext) ? "" : ext);
            o->dump = path;
        } else if ((strcmp(option, "-version") == 0 || strcmp(option, "--version") == 0)) { printf("manyan version %s\n", MANYAN_VERSION); return 0; }
        else if (strcmp(option, "-nowarning") == 0) o->nowarning = 1;
        else if (strcmp(option, "-strict") == 0) o->strict = 1;
        else if (strcmp(option, "-minimize") == 0) o->minimize = 1;
        else if (strcmp(option, "-vacuity") == 0) manyan_set_vacuity(1);
        else if (strcmp(option, "-ir-roundtrip") == 0) manyan_set_ir_roundtrip();   /* a test: tests/spec_runner.py --ir */
        else if (strcmp(option, "-tool") == 0) o->tool = 1;
        else if (strcmp(option, "-difftrace") == 0) o->difftrace = 1;
        else if (strcmp(option, "-continue") == 0) o->keep_going = 1;
        else if (strcmp(option, "-view") == 0) o->view = 1;
        else if (strcmp(option, "-userFile") == 0 && i + 1 < argc) o->user_file = cli_arg(argc, argv, ++i);
        else if (strcmp(option, "-result") == 0 && i + 1 < argc) {
            /* what the check found, in JSON, written as it ends however it ends */
            const char *__null_terminated path = cli_arg(argc, argv, ++i);
            if (!result_open(path)) { fprintf(stderr, "manyan: cannot write %s\n", path); return MANYAN_ERROR; }
        }
        else if (cli_after(option, "-D") && strchr(option, '=')) properties[nproperties++] = cli_after(option, "-D");
        else if (strcmp(option, "-inv") == 0 && i + 1 < argc) invariants[ninvariants++] = cli_arg(argc, argv, ++i);
        else if (strcmp(option, "-invlevel") == 0 && i + 1 < argc) {
            /* as TLC: the invariant that the level is below N */
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v) || v < INT32_MIN || v > INT32_MAX) return refuse("Error: An integer for -invlevel required. But encountered %s", n);
            char *e = cli_alloc(strlen(n) + 80);
            sprintf(e, "LET _T == INSTANCE TLC _N == INSTANCE Naturals IN _N!<(_T!TLCGet(\"level\"), %s)", n);
            invariants[ninvariants++] = e;
        }
        else if (strcmp(option, "-postCondition") == 0 && i + 1 < argc) {
            const char *__null_terminated pc = cli_arg(argc, argv, ++i), *__null_terminated bang = pc;
            while (*bang && *bang != '!') bang++;
            if (!*bang) return refuse("Module!Operator for postCondition required. Encountered: %s", pc);
            const char *__null_terminated name = bang;
            name++;
            if (strchr(name, '!')) return refuse("Module!Operator for postCondition must be of the form module!operator. Encountered: %s", pc);
            if (bang == pc) return refuse("Module name for postCondition required. Encountered: %s", pc);
            int module = 0, dotted = 0;
            for (const char *__null_terminated p = pc; p != bang; p++) module++, dotted |= *p == '.';
            if (dotted) return refuse("Module name for postCondition must not contain a dot. Encountered: %.*s", module, pc);
            if (!*name) return refuse("Operator name for postCondition required. Encountered: %s", pc);
            if (strchr(name, '.')) return refuse("Operator name for postCondition must not contain a dot. Encountered: %s", name);
            postconditions[npostconditions++] = pc;
        }
        else if (!cli_casecmp(option, "-dumpTrace") && i + 2 < argc) {   /* as TLC, any case */
            static const char *__null_terminated const formats[] = {"json", "tlc", "tla", "tlcplain", "tlcTESpec", "tlcaction", "dot", "cbor"};
            const char *__null_terminated format = cli_arg(argc, argv, i + 1);
            size_t k = 0;
            while (k < sizeof formats / sizeof *formats && cli_casecmp(format, formats[k])) k++;
            if (k == sizeof formats / sizeof *formats) return refuse("Error: Unknown format %s given to -dumpTrace.", format);
            dump_traces[ndump_traces++] = cli_arg(argc, argv, ++i);
            dump_traces[ndump_traces++] = cli_arg(argc, argv, ++i);
        }
        else if (strcmp(option, "-h") == 0 || strcmp(option, "-help") == 0) { printf("%s", usage); return 0; }
        else if (strcmp(option, "-fp") == 0 && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v) || v < INT32_MIN || v > INT32_MAX) return refuse("Error: A number for -fp is required. But encountered %s", n);
            if (v < 0 || v > 130) return refuse("Error: The number for -fp must be between 0 and 130 (inclusive).");
            o->fp = (int)v;
        }
        else if (!strcmp(option, "-metadir") && i + 1 < argc) o->metadir = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-coordinator") && i + 1 < argc) manyan_set_coordinator(cli_arg(argc, argv, ++i), argc, argv);
        else if (!strcmp(option, "-partitions") && i + 1 < argc) {
            long long n = integer_arg(option, cli_arg(argc, argv, ++i));
            if (n < 1 || n > 1024) { fprintf(stderr, "manyan: -partitions takes a number of workers from 1 to 1024\n"); return MANYAN_ERROR; }
            manyan_set_partitions((int)n);
        }
        else if (!strcmp(option, "-maxSetSize") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v) || v < INT32_MIN || v > INT32_MAX) return refuse("Error: An integer for maxSetSize required. But encountered %s", n);
            if (v < 1) return refuse("Error: Value in interval [0, %d] for maxSetSize required. But encountered %s", INT32_MAX, n);
            o->max_set_size = v, o->max_set_size_given = 1;
        }
        else if (!strcmp(option, "-coverage") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long minutes;
            if (!java_long(n, &minutes) || minutes < INT32_MIN || minutes > INT32_MAX) return refuse("Error: An integer for coverage report interval required. But encountered %s", n);
            if (minutes < 0) return refuse("Error: expect a nonnegative integer for -coverage option.");
            if (minutes > INT32_MAX / 60000) { fprintf(stderr, "manyan: -coverage takes minutes from 0 to %d\n", INT32_MAX / 60000); return MANYAN_ERROR; }
            o->coverage = (int)minutes, o->coverage_given = 1;
        }
        else if (!strcmp(option, "-fpwidth") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            int width = !strcmp(n, "64") ? 64 : !strcmp(n, "96") ? 96 : !strcmp(n, "128") ? 128 : 0;
            if (!width) { fprintf(stderr, "manyan: -fpwidth takes 64, 96 or 128, not %s\n", n); return MANYAN_ERROR; }
            manyan_set_fp_width(width);
        }
        else if (!strcmp(option, "-fpstop")) manyan_set_fp_stop(1);
        else if (!strcmp(option, "-fpmem") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            const char *__null_terminated end = cli_fraction(n, &o->fpmem);
            if (!*n || *end || !(o->fpmem >= 0)) return refuse("Error: An positive integer or a fraction for fpset memory size/percentage required. But encountered %s", n);
        }
        else if (!strcmp(option, "-timeout") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            const char *__null_terminated end = cli_fraction(n, &o->timeout);
            if (!*n || *end || !(o->timeout > 0) || isinf(o->timeout)) { fprintf(stderr, "manyan: -timeout takes a positive number of seconds, not %s\n", n); return MANYAN_ERROR; }
        }
        else if (!strcmp(option, "-memory") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long size;
            errno = 0;
            const char *__null_terminated end = cli_integer(n, &size);
            int shift = *end == 'K' ? 10 : *end == 'M' ? 20 : *end == 'G' ? 30 : 0;
            const char *__null_terminated more = end;
            if (*more) {
                more++;
                if (!shift || *more) size = 0;
            }
            if (size <= 0 || errno || size > LLONG_MAX >> shift) { fprintf(stderr, "manyan: -memory takes a positive number of bytes, or of K, M or G, not %s\n", n); return MANYAN_ERROR; }
            o->memory = size << shift;
        }
        /* TLC's, for its fingerprint set's files */
        else if (!strcmp(option, "-fpbits") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long bits;
            if (!java_long(n, &bits) || bits < INT32_MIN || bits > INT32_MAX) return refuse("Error: An integer for fpbits required. But encountered %s", n);
            if (bits < 0 || bits > 30) return refuse("Error: Value in interval [0, 30] for fpbits required. But encountered %s", n);
        }
        /* TLC's: with these it does not check liveness during the search, but
           for finite counterexamples */
        else if (!strcmp(option, "-lncheck") && i + 1 < argc) {
            const char *__null_terminated when = cli_arg(argc, argv, ++i);
            o->lncheck_end = !cli_casecmp(when, "final") || !cli_casecmp(when, "seqfinal") || !cli_casecmp(when, "off");
        }
        /* the trace spec, its behavior's JSON, and reading one back */
        else if (!strcmp(option, "-teSpecOutDir") && i + 1 < argc) o->te_spec_out = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-generateSpecTE")) o->te_spec = 1, i += i + 1 < argc && !strcmp(cli_arg(argc, argv, i + 1), "nomonolith");
        else if (!strcmp(option, "-noGenerateSpecTE") || !cli_casecmp(option, "-noTE")) o->no_te_spec = 1;
        else if (!strcmp(option, "-jit") || !strcmp(option, "-comp")) {   /* -comp: -jit's old name, until it goes */
            const char *_Nullable after = getenv("MANYAN_JIT_AFTER");
            manyan_set_jit(after ? strtol(after, NULL, 10) : -1);
        }
        else if (!strcmp(option, "-jit-check")) manyan_set_jit_check();
        else if (!strcmp(option, "-noGenerateSpecTEBin") || !cli_casecmp(option, "-noTEBin")) o->no_te_json = 1;
        else if (!cli_casecmp(option, "-loadTrace") && i + 2 < argc) {
            const char *__null_terminated format = cli_arg(argc, argv, i + 1);
            if (cli_casecmp(format, "json") && cli_casecmp(format, "tlc")) return refuse("Error: Unknown format %s given to -loadTrace.", format);
            if (cli_casecmp(format, "json")) {
                fprintf(stderr, "manyan: -loadTrace reads json, not %s\n", format);
                return MANYAN_ERROR;
            }
            o->load_trace = cli_arg(argc, argv, i += 2);
        }
        else if (!strcmp(option, "-validateTrace") && i + 1 < argc) o->validate_trace = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-validateReport") && i + 1 < argc) manyan_set_validate_report(cli_arg(argc, argv, ++i));
        else if (!strcmp(option, "-checkpoint") && i + 1 < argc) {
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            const char *__null_terminated end = cli_fraction(n, &o->checkpoint);
            /* a fraction of a minute too, which TLC refuses */
            if (!*n || *end || isnan(o->checkpoint)) return refuse("Error: An integer for checkpoint interval is required. But encountered %s", n);
            if (o->checkpoint < 0) return refuse("Error: expect a nonnegative integer for -checkpoint option.");
        }
        else if (!strcmp(option, "-recover") && i + 1 < argc) o->recover = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-gzip")) o->gzip = 1;
        else if (!strcmp(option, "-messagesAsErrors") && i + 1 < argc) o->messages_as_errors = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-suppressMessages") && i + 1 < argc) o->suppress_messages = cli_arg(argc, argv, ++i);
        else if (!strcmp(option, "-allow-io")) o->allow_io = 1;
        else if (!strcmp(option, "-cleanup")) {}
        else if (*option == '-') {
            const char *__null_terminated _Nullable words = lacks(option);
            return words ? refuse("Error: %s", words) : refuse("Error: unrecognized option: %s", option);
        }
        else if (o->spec) return refuse("Error: more than one input files: %.*s and %.*s", input_stem(o->spec), o->spec, input_stem(option), option);
        else o->spec = option;
    }
    if (!o->spec) return refuse("Error: Missing input TLA+ module.");
    return -1;
}

/* ------------------------------------------------------------------- tlasm */
/* manyan -add, -remove, -lock and -sync: the TLA+ spec manager of docs/tlasm.md.
   git does the fetching, into bare repositories in a temporary directory.
   Every command resolves, fetches and checks before it writes; an error
   exits there, the project unchanged. */

#if FORKS
#include <dirent.h>
#ifdef MANYAN_DEPS
#include <curl/curl.h>
#include "deps/tls.h"
#include "deps/unpack.h"
#endif

static int run_program(char **argv, CliBuf *out, int errors);
static char *__null_terminated tl_cat(const char *fmt, ...);
static char *tl_tmp;   /* the fetched repositories' */

static _Noreturn void tl_die(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fputs("tlasm: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(MANYAN_ERROR);
}

/* The text of the manifest or lock at path, or NULL if there is none: one
   that cannot be read is an error, never taken for none. */
static char *tl_read_manifest(const char *path) {
    char *text = cli_read_file(path);
    if (!text && errno != ENOENT) tl_die("%s: cannot read it: %s", path, strerror(errno));
    if (text && strlen(text) != cli_read_size) tl_die("%s is not valid JSON", path);
    return text;
}

static char *__null_terminated tl_cat(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *s = cli_alloc((size_t)n + 1);
    va_start(ap, fmt);
    vsnprintf(s, (size_t)n + 1, fmt, ap);
    va_end(ap);
    return __unsafe_forge_null_terminated(char *, s);   /* vsnprintf ends it */
}

/* The first of the lines of curl's config that hand a server a token. */
static int cli_word(const char *s) { return *s && !strpbrk(s, "\"\\\r\n"); }

/* Whether program is on PATH. */
static int cli_on_path(const char *program) {
    const char *path = getenv("PATH");
    for (const char *p = path ? path : "/usr/bin:/bin"; ; p += strcspn(p, ":") + 1) {
        size_t n = strcspn(p, ":");
        char *file = tl_cat("%.*s/%s", n ? (int)n : 1, n ? p : ".", program);
        if (!access(file, X_OK)) return 1;
        if (!p[n]) return 0;
    }
}

/* url's content in file; whether it was had. Only https, and file:// too if
   local. netrc is used where there is one; auth, if given, is "user:password"
   or, with no colon, a bearer token, which no redirect takes to another
   host. */
static int cli_quiet_fetch;   /* a failure is another way's to report */
static int cli_missing;       /* the last one failed as there is no such file */
static int cli_no_netrc;      /* credentials are the caller's to choose: libcurl's netrc would hand a redirect's host its own */
static int cli_http_ok;       /* a registry's http:// URL */
#ifdef MANYAN_DEPS
static int cli_fetch(const char *url, const char *file, int local, const char *auth) {
    static int ready;
    if (!ready++ && curl_global_init(CURL_GLOBAL_DEFAULT)) return 0;
    CURL *curl = curl_easy_init();
    FILE *f = curl ? fopen(file, "wb") : NULL;
    if (!f) { curl_easy_cleanup(curl); return 0; }
    struct curl_slist *headers = NULL;
    tls_trust(curl);
    curl_easy_setopt(curl, CURLOPT_URL, url);
    curl_easy_setopt(curl, CURLOPT_PROTOCOLS_STR, local ? "https,file" : cli_http_ok ? "https,http" : "https");
    curl_easy_setopt(curl, CURLOPT_REDIR_PROTOCOLS_STR, "https");
    curl_easy_setopt(curl, CURLOPT_FOLLOWLOCATION, 1L);
    curl_easy_setopt(curl, CURLOPT_MAXREDIRS, 20L);
    curl_easy_setopt(curl, CURLOPT_FAILONERROR, 1L);
    /* with no HOME, libcurl asks getpwuid, which crashes a static glibc (#1576) */
    const char *home = getenv("HOME");
    if (home && *home && !cli_no_netrc) curl_easy_setopt(curl, CURLOPT_NETRC, (long)CURL_NETRC_OPTIONAL);
    curl_easy_setopt(curl, CURLOPT_USERAGENT, "git/2.0 (manyan)");
    curl_easy_setopt(curl, CURLOPT_WRITEDATA, f);
    if (auth && strchr(auth, ':')) curl_easy_setopt(curl, CURLOPT_USERPWD, auth);
    else if (auth) {
        headers = curl_slist_append(NULL, tl_cat("Authorization: Bearer %s", auth));
        curl_easy_setopt(curl, CURLOPT_HTTPHEADER, headers);
    }
    CURLcode code = curl_easy_perform(curl);
    long answer = 0;
    curl_easy_getinfo(curl, CURLINFO_RESPONSE_CODE, &answer);
    cli_missing = code == CURLE_FILE_COULDNT_READ_FILE || (code == CURLE_HTTP_RETURNED_ERROR && answer == 404);
    if (code != CURLE_OK && !cli_quiet_fetch) fprintf(stderr, "manyan: %s: %s\n", url, curl_easy_strerror(code));
    curl_slist_free_all(headers);
    curl_easy_cleanup(curl);
    return !fclose(f) && code == CURLE_OK;
}
#else
static int cli_fetch(const char *url, const char *file, int local, const char *auth) {
    char *argv[18] = {"curl", "-gfsSL", "-A", "git/2.0 (manyan)", "--proto", local ? "=https,file" : cli_http_ok ? "=https,http" : "=https", "--proto-redir", "=https", "-o", (char *)file, "-w", "%{http_code}"};
    int n = 12;
    if (!cli_no_netrc) argv[n++] = "--netrc-optional";
    char *config = NULL;
    if (auth) {   /* in a file of the scratch directory's: an argument is for all to read */
        config = tl_cat("%s.auth", file);
        int fd = open(config, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (strpbrk(auth, "\r\n")) return 0;
        CliBuf quoted = {0};
        for (const char *c = auth; *c; c++) { if (*c == '"' || *c == '\\') put(&quoted, "\\", 1); put(&quoted, c, 1); }
        put(&quoted, "", 1);
        char *line = strchr(auth, ':') ? tl_cat("user = \"%s\"\n", quoted.s) : tl_cat("header = \"Authorization: Bearer %s\"\n", auth);
        if (fd < 0 || write(fd, line, strlen(line)) != (ssize_t)strlen(line) || close(fd)) return 0;
        argv[n++] = "-K", argv[n++] = config;
    }
    argv[n++] = (char *)url;
    CliBuf none = {0};
    int status = run_program(argv, &none, cli_quiet_fetch ? 0 : -1);
    if (config) remove(config);
    put(&none, "", 0);
    cli_missing = status == 37 || (status == 22 && !strcmp(none.s, "404"));   /* curl's: no file, an HTTP error */
    return !status;
}
#endif

/* The .tar.gz at archive unpacked in the empty directory dir; whether it
   was. */
static int cli_unpack(const char *archive, const char *dir) {
#ifdef MANYAN_DEPS
    char error[512];
    if (!unpack(archive, dir, error, sizeof error)) return 1;
    fprintf(stderr, "manyan: %s\n", error);
    return 0;
#else
    /* tar reads one cut between entries as a whole one: a tar ends in two blocks of zeros */
    CliBuf plain = {0}, none = {0};
    if (run_program((char *[]){"gzip", "-dc", (char *)archive, NULL}, &plain, -1)) return 0;
    size_t last = plain.n;
    while (last && !plain.s[last - 1]) last--;
    if (plain.n % 512 || plain.n - last < 1024) {
        fprintf(stderr, "manyan: %s: a tar with no end: it is cut short\n", archive);
        return 0;
    }
    return !run_program((char *[]){"tar", "-xzf", (char *)archive, "-C", (char *)dir, NULL}, &none, -1);
#endif
}

/* SHA-256 (FIPS 180-4) of n bytes, in hexadecimal. */
static void tl_sha256(const char *data, size_t n, char hex[65]) {
    static const uint32_t K[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    size_t total = (n + 9 + 63) / 64 * 64;   /* the data, a 1 bit and its length */
    for (size_t at = 0; at < total; at += 64) {
        unsigned char block[64] = {0};
        if (at < n) memcpy(block, data + at, n - at < 64 ? n - at : 64);
        if (n >= at && n < at + 64) block[n - at] = 0x80;
        if (at + 64 == total) for (int i = 0; i < 8; i++) block[63 - i] = (unsigned char)((uint64_t)n * 8 >> 8 * i);
        uint32_t w[64], s[8];
        for (int i = 0; i < 64; i++) {
            if (i < 16) w[i] = (uint32_t)block[4 * i] << 24 | (uint32_t)block[4 * i + 1] << 16 | (uint32_t)block[4 * i + 2] << 8 | block[4 * i + 3];
            else {
                uint32_t a = w[i - 15], b = w[i - 2];
                w[i] = w[i - 16] + w[i - 7] + ((a >> 7 | a << 25) ^ (a >> 18 | a << 14) ^ a >> 3) + ((b >> 17 | b << 15) ^ (b >> 19 | b << 13) ^ b >> 10);
            }
        }
        memcpy(s, h, sizeof s);
        for (int i = 0; i < 64; i++) {
            uint32_t a = s[0], e = s[4];
            uint32_t t1 = s[7] + ((e >> 6 | e << 26) ^ (e >> 11 | e << 21) ^ (e >> 25 | e << 7)) + ((e & s[5]) ^ (~e & s[6])) + K[i] + w[i];
            uint32_t t2 = ((a >> 2 | a << 30) ^ (a >> 13 | a << 19) ^ (a >> 22 | a << 10)) + ((a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]));
            memmove(s + 1, s, 7 * sizeof *s);
            s[4] += t1, s[0] = t1 + t2;
        }
        for (int i = 0; i < 8; i++) h[i] += s[i];
    }
    for (int i = 0; i < 8; i++) sprintf(hex + 8 * i, "%08x", h[i]);
}

/* git with argv, its standard output in out, if given; its errors dropped if
   quiet. */
static int tl_git(CliBuf *out, int quiet, const char *const *argv) {
    CliBuf none = {0};
    if (!out) out = &none;
    int status = run_program((char **)argv, out, quiet ? 0 : -1);
    put(out, "", 0);
    return status;
}

#define TL_GIT(out, quiet, ...) tl_git(out, quiet, (const char *const[]){"git", __VA_ARGS__, NULL})

/* Removes path, a buffer of PATH_MAX, and what is under it, opening each
   directory to its owner first (a checker's may not be writable) and following
   no link; whether something of it stays. */
static int cli_remove_at(char *path) {
    struct stat st;
    if (lstat(path, &st)) return errno != ENOENT;
    if (!S_ISDIR(st.st_mode)) return unlink(path) != 0;
    (void)chmod(path, (st.st_mode & 07777) | S_IRWXU);   /* if it cannot, what stays says so */
    DIR *d = opendir(path);
    size_t n = strlen(path);
    /* a directory read while it loses entries may skip some: again, while some go */
    for (int gone = 1; d && gone; rewinddir(d)) {
        gone = 0;
        for (struct dirent *e; (e = readdir(d));) {
            if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
            if (snprintf(path + n, PATH_MAX - n, "/%s", e->d_name) < (int)(PATH_MAX - n)) gone |= !cli_remove_at(path);
            path[n] = 0;
        }
    }
    if (d) closedir(d);
    return rmdir(path) != 0;
}

/* path's tree removed; whether something of it stays (#321, #1013). */
static int cli_remove(const char *path) {
    char at[PATH_MAX];
    return snprintf(at, sizeof at, "%s", path) >= (int)sizeof at || cli_remove_at(at);
}

static void tl_clean(void) {
    if (tl_tmp) cli_remove(tl_tmp);
}

/* A repository: on github.com or gitlab.com (forge 1 or 2) read over https,
   its tags from its ref advertisement and a commit's files from the archive
   the host gives of it; any other, or one that fails that way, through git,
   as git is configured (credential helpers, url.insteadOf, proxies). */
typedef struct TlRepo { const char *url; char *dir, *tags, *head, *path, *tree, *had, *asked; int forge, git; struct TlRepo *next; } TlRepo;

/* Whether url is https://github.com/OWNER/NAME or https://gitlab.com/PATH,
   and its path, without ".git". */
static int tl_forge(const char *url, char **path) {
    int forge = !strncmp(url, "https://github.com/", 19) ? 1 : !strncmp(url, "https://gitlab.com/", 19) ? 2 : 0;
    if (!forge) return 0;
    char *p = cli_strdup(url + 19);
    size_t n = strlen(p);
    while (n && p[n - 1] == '/') p[--n] = 0;
    if (n > 4 && !strcmp(p + n - 4, ".git")) p[n -= 4] = 0;
    int parts = 0;
    for (char *c = p; *c; parts++) {
        size_t m = strcspn(c, "/");
        if (!m || *c == '.' || *c == '-' || strspn(c, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-") != m) return 0;
        c += m, c += *c == '/';
    }
    if (parts < 2 || (forge == 1 && parts != 2)) return 0;
    *path = p;
    return forge;
}

static TlRepo *tl_repo(const char *url) {
    static TlRepo *repos;
    static int n;
    for (TlRepo *r = repos; r; r = r->next) if (!strcmp(r->url, url)) return r;
    if (!tl_tmp) {
        const char *t = getenv("TMPDIR");
        tl_tmp = tl_cat("%s/tlasm-XXXXXX", t && *t ? t : "/tmp");
        if (!mkdtemp(tl_tmp)) tl_die("cannot make a temporary directory %s", tl_tmp);
        atexit(tl_clean);
        manyan_scratch_on_signal(tl_clean);
    }
    TlRepo *r = cli_calloc(1, sizeof *r);
    r->url = url, r->dir = tl_cat("%s/%d", tl_tmp, n++);
    r->forge = tl_forge(url, &r->path);
    r->next = repos;
    return repos = r;
}

/* r through git from now on. */
static void tl_use_git(TlRepo *r) {
    if (!cli_on_path("git"))
        tl_die("%s needs git, which is not on PATH: install git, or use an https:// source on github.com or gitlab.com", r->url);
    if (r->forge) r->forge = 0, r->tags = NULL, r->head = NULL, r->tree = NULL, r->had = NULL;
    if (r->git) return;
    if (TL_GIT(NULL, 0, "init", "-q", "--bare", "--", r->dir)) tl_die("git init failed");
    r->git = 1;
}

/* The host r is read from; MANYAN_TLASM_FORGE, for tests and mirrors, takes
   the place of https://, and may be a file:// directory. */
static char *tl_forge_url(TlRepo *r, int *local) {
    const char *base = getenv("MANYAN_TLASM_FORGE");
    *local = base && !strncmp(base, "file://", 7);
    return tl_cat("%s/%s", base && *base ? base : "https:/", r->forge == 1 ? "github.com" : "gitlab.com");
}

/* GITHUB_TOKEN or GITLAB_TOKEN, if set; never sent to MANYAN_TLASM_FORGE. */
static const char *tl_token(TlRepo *r) {
    const char *t = getenv(r->forge == 1 ? "GITHUB_TOKEN" : "GITLAB_TOKEN"), *base = getenv("MANYAN_TLASM_FORGE");
    return t && cli_word(t) && !(base && *base) ? t : NULL;
}

/* cli_fetch of a forge's, saying nothing where git may yet serve. */
static int tl_fetch_url(const char *url, const char *file, int local, const char *auth) {
    cli_quiet_fetch = cli_on_path("git");
    int had = cli_fetch(url, file, local, auth);
    cli_quiet_fetch = 0;
    return had;
}

/* r's ref advertisement (git's protocol, version 0) as ls-remote lists its
   tags, and its HEAD; whether it was had. */
static int tl_advertised(TlRepo *r) {
    int local;
    const char *token = tl_token(r);
    char *base = tl_forge_url(r, &local), *file = tl_cat("%s.refs", r->dir);
    char *url = tl_cat("%s/%s.git/info/refs%s", base, r->path, local ? "" : "?service=git-upload-pack");
    if (!tl_fetch_url(url, file, local, token ? tl_cat("%s:%s", r->forge == 1 ? "x-access-token" : "oauth2", token) : NULL)) return 0;
    char *text = cli_read_file(file);
    if (!text) return 0;
    CliBuf tags = {0};
    put_string(&tags, "");
    int ended = 0;
    for (size_t at = 0, size = cli_read_size; at + 4 <= size;) {
        char head[5] = {0};
        memcpy(head, text + at, 4);
        if (strspn(head, "0123456789abcdef") != 4) return 0;
        size_t n = strtoul(head, NULL, 16);
        if (!n) { at += 4, ended++; continue; }
        if (n < 4 || n > size - at) return 0;
        const char *line = text + at + 4;
        size_t len = n - 4;
        at += n;
        if (len < 42 || strspn(line, "0123456789abcdef") != 40 || line[40] != ' ') continue;
        const char *name = line + 41;
        size_t m = 0;
        while (41 + m < len && name[m] && name[m] != '\n') m++;
        if (m == 4 && !strncmp(name, "HEAD", 4)) r->head = cli_strndup(line, 40);
        else if (m > 10 && !strncmp(name, "refs/tags/", 10) && !memchr(name, '\t', m))
            put_format(&tags, "%.40s\t%.*s\n", line, (int)m, name);
        ended = 0;
    }
    if (!ended) return 0;   /* cut short */
    r->tags = tags.s;
    return 1;
}

/* Whether a .gitattributes in dir or below makes an archive's files differ
   from the commit's. */
static int tl_rewrites(const char *dir) {
    DIR *d = opendir(dir);
    int rewrites = !d;
    for (struct dirent *e; !rewrites && d && (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        char *path = tl_cat("%s/%s", dir, e->d_name), *text;
        struct stat st;
        if (lstat(path, &st)) continue;
        if (S_ISDIR(st.st_mode)) rewrites = tl_rewrites(path);
        else if (S_ISREG(st.st_mode) && !strcmp(e->d_name, ".gitattributes") && (text = cli_read_file(path)))   /* no link is read; git reads none either */
            rewrites = strstr(text, "export-") || strstr(text, "eol") || strstr(text, "working-tree-encoding") || strstr(text, "ident") || strstr(text, "filter");
    }
    if (d) closedir(d);
    return rewrites;
}

/* GitLab's name for r, its path as one word of a URL. */
static char *tl_project(const char *path) {
    CliBuf id = {0};
    for (const char *c = path; *c; c++) *c == '/' ? put_string(&id, "%2F") : put(&id, c, 1);
    put(&id, "", 0);
    return id.s;
}

/* Whether the archive of commit unpacked at top, which holds no file that
   rewrites it, is known to leave none out for the files of dir ("" the root,
   else ending in "/"). A .gitattributes may export-ignore itself, so where the
   archive has none the host is asked whether the commit does. */
static int tl_no_hidden(TlRepo *r, const char *commit, const char *top, const char *dir) {
    char *name = tl_cat("%s.gitattributes", dir);
    struct stat st;
    if (!lstat(tl_cat("%s/%s", top, name), &st)) return 1;
    char *key = tl_cat("\n%s %s\n", commit, name);
    if (r->asked && strstr(r->asked, key)) return 1;
    /* a name a URL would read another way ("#", "?", "%") is git's to read */
    if (name[strspn(name, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-/")]) return 0;
    int local;
    const char *token = tl_token(r);
    char *base = tl_forge_url(r, &local), *url, *file = tl_cat("%s.attributes", r->dir);
    if (!token) url = tl_cat(r->forge == 1 ? "%s/%s/raw/%s/%s" : "%s/%s/-/raw/%s/%s", base, r->path, commit, name);
    else if (r->forge == 1) url = tl_cat("https://api.github.com/repos/%s/contents/%s?ref=%s", r->path, name, commit);
    else url = tl_cat("https://gitlab.com/api/v4/projects/%s/repository/files/%s?ref=%s", tl_project(r->path), tl_project(name), commit);
    cli_quiet_fetch = 1;
    int had = cli_fetch(url, file, local, token);
    cli_quiet_fetch = 0;
    if (had || !cli_missing) return 0;
    r->asked = tl_cat("%s%s", r->asked ? r->asked : "", key);
    return 1;
}

/* tl_no_hidden for each directory from the root to path's. */
static int tl_no_hidden_above(TlRepo *r, const char *commit, const char *top, const char *path) {
    if (!tl_no_hidden(r, commit, top, "")) return 0;
    for (const char *c = strchr(path, '/'); c; c = strchr(c + 1, '/'))
        if (!tl_no_hidden(r, commit, top, tl_cat("%.*s", (int)(c + 1 - path), path))) return 0;
    return 1;
}

static int bk_safe(const char *root, const char *dir);

/* Whether file starts as a gzip stream does: unpacking takes a zip or a plain
   tar too, and neither is the .tar.gz asked for. */
static int tl_gzipped(const char *file) {
    const char *text = cli_read_file(file);
    return text && cli_read_size > 2 && (unsigned char)text[0] == 0x1f && (unsigned char)text[1] == 0x8b;
}

/* commit's files in r->tree, from the host's archive of it; whether they were
   had as the commit has them. */
static int tl_archive(TlRepo *r, const char *commit) {
    if (r->had && !strcmp(r->had, commit)) return 1;
    if (strlen(commit) != 40 || strspn(commit, "0123456789abcdef") != 40) return 0;
    char *dir = tl_cat("%s.%s", r->dir, commit), *file = tl_cat("%s.tar.gz", dir);
    struct stat st;
    if (lstat(dir, &st)) {
        int local;
        const char *token = tl_token(r), *name = strrchr(r->path, '/') + 1;
        char *base = tl_forge_url(r, &local), *url;
        if (!token) url = r->forge == 1 ? tl_cat("%s/%s/archive/%s.tar.gz", base, r->path, commit)
                                        : tl_cat("%s/%s/-/archive/%s/%s-%s.tar.gz", base, r->path, commit, name, commit);
        else if (r->forge == 1) url = tl_cat("https://api.github.com/repos/%s/tarball/%s", r->path, commit);
        else url = tl_cat("https://gitlab.com/api/v4/projects/%s/repository/archive.tar.gz?sha=%s", tl_project(r->path), commit);
        if (!tl_fetch_url(url, file, local, token) || !tl_gzipped(file) || mkdir(dir, 0700) || !cli_unpack(file, dir)) return 0;
    }
    /* the archive's one directory is the commit's root */
    char *top = NULL;
    int entries = 0;
    DIR *d = opendir(dir);
    for (struct dirent *e; d && (e = readdir(d));)
        if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..") && strcmp(e->d_name, "pax_global_header")) top = tl_cat("%s/%s", dir, e->d_name), entries++;
    if (d) closedir(d);
    if (entries != 1 || lstat(top, &st) || !S_ISDIR(st.st_mode)) return 0;
    /* a link out of the archive is not the commit's to give: a build without
       the libraries has tar unpack it, which keeps such a link */
    if (!bk_safe(top, "")) return 0;
    /* a package's modules are listed from modules/ or the root */
    if (tl_rewrites(top) || !tl_no_hidden_above(r, commit, top, "modules/")) return 0;
    r->tree = top, r->had = cli_strdup(commit);
    return 1;
}

/* The repository's tags, a line "object\trefs/tags/name" each; an annotated
   tag has a second, "name^{}", with its commit. */
static const char *tl_tags(TlRepo *r) {
    if (r->tags) return r->tags;
    if (r->forge && tl_advertised(r)) return r->tags;
    tl_use_git(r);
    CliBuf b = {0};
    if (TL_GIT(&b, 0, "ls-remote", "--tags", "--", r->url)) tl_die("cannot read %s", r->url);
    return r->tags = b.s;
}

/* The commit r's HEAD names. */
static char *tl_head(TlRepo *r) {
    tl_tags(r);
    if (r->forge && r->head) return r->head;
    tl_use_git(r);
    CliBuf head = {0};
    if (TL_GIT(&head, 0, "ls-remote", "--", r->url, "HEAD") || head.n < 40) tl_die("cannot read %s", r->url);
    return cli_strndup(head.s, strcspn(head.s, "\t"));
}

/* The next tag of at's lines: its name and commit; 0 past the last. */
static int tl_next_tag(const char **at, char **name, char **commit) {
    while (**at) {
        const char *line = *at, *end = line + strcspn(line, "\n"), *tab = memchr(line, '\t', (size_t)(end - line));
        *at = *end ? end + 1 : end;
        if (!tab || strncmp(tab + 1, "refs/tags/", 10)) continue;
        const char *tag = tab + 11;
        if (end - tag > 3 && !strncmp(end - 3, "^{}", 3)) continue;
        *name = cli_strndup(tag, (size_t)(end - tag)), *commit = cli_strndup(line, (size_t)(tab - line));
        if (!strncmp(*at + strcspn(*at, "\t\n"), tl_cat("\trefs/tags/%s^{}", *name), 11 + strlen(*name) + 3)) {
            *commit = cli_strndup(*at, strcspn(*at, "\t"));
            *at += strcspn(*at, "\n"), *at += **at == '\n';
        }
        return 1;
    }
    return 0;
}

static char *tl_tag_commit(TlRepo *r, const char *tag) {
    char *name, *commit;
    for (const char *at = tl_tags(r); tl_next_tag(&at, &name, &commit);) if (!strcmp(name, tag)) return commit;
    return NULL;
}

/* commit's files or objects in r, fetched once. */
static void tl_fetch(TlRepo *r, const char *commit) {
    if (r->forge && tl_archive(r, commit)) return;
    tl_use_git(r);
    char *git = tl_cat("--git-dir=%s", r->dir), *object = tl_cat("%s^{commit}", commit);
    if (!TL_GIT(NULL, 1, git, "cat-file", "-e", object)) return;
    if (TL_GIT(NULL, 1, git, "fetch", "-q", "--no-tags", "--depth=1", "--", r->url, commit) || TL_GIT(NULL, 1, git, "cat-file", "-e", object))
        /* a server that gives no commit by name: all its branches and tags */
        TL_GIT(NULL, 0, git, "fetch", "-q", "--tags", "--", r->url, "+refs/heads/*:refs/heads/*");
    if (TL_GIT(NULL, 1, git, "cat-file", "-e", object)) tl_die("%s has no commit %s", r->url, commit);
}

/* The regular file at path under dir, through directories that are no links:
   1 with its content in out, 0 if there is none, -1 if it is none such. */
static int tl_tree_file(const char *dir, const char *path, CliBuf *out) {
    struct stat st;
    for (const char *c = strchr(path, '/'); c; c = strchr(c + 1, '/'))
        if (lstat(tl_cat("%s/%.*s", dir, (int)(c - path), path), &st) || !S_ISDIR(st.st_mode)) return 0;
    char *file = tl_cat("%s/%s", dir, path), *text;
    if (lstat(file, &st)) return 0;
    if (!S_ISREG(st.st_mode) || !(text = cli_read_file(file))) return -1;
    put(out, text, cli_read_size);
    put(out, "", 0);
    return 1;
}

/* The regular file at path of commit, or NULL if there is none. */
static int tl_blob(TlRepo *r, const char *commit, const char *path, CliBuf *out) {
    CliBuf entry = {0};
    tl_fetch(r, commit);
    if (r->forge && !tl_no_hidden_above(r, commit, r->tree, path)) {
        tl_use_git(r);
        tl_fetch(r, commit);
    }
    if (r->forge) {
        int had = tl_tree_file(r->tree, path, out);
        if (had < 0) tl_die("%s of %s is not a regular file", path, r->url);
        if (had) return 1;
        /* A package need not have a manifest; another file missing may be left
           out of the archive, by attributes the archive does not hold. */
        if (!strcmp(path, "tlasm.json") || !cli_on_path("git")) return 0;
        tl_use_git(r);
        tl_fetch(r, commit);
    }
    char *git = tl_cat("--git-dir=%s", r->dir);
    if (TL_GIT(&entry, 0, git, "--literal-pathspecs", "ls-tree", commit, "--", path)) tl_die("cannot read %s of %s", path, r->url);
    if (!entry.n) return 0;
    if (strncmp(entry.s, "100644 blob ", 12) && strncmp(entry.s, "100755 blob ", 12)) tl_die("%s of %s is not a regular file", path, r->url);
    if (TL_GIT(out, 0, git, "cat-file", "blob", tl_cat("%s:%s", commit, path))) tl_die("cannot read %s of %s", path, r->url);
    return 1;
}

static CliJson *tl_json(char kind) {
    CliJson *__single j = cli_calloc(1, sizeof *j);
    j->kind = kind;
    return j;
}

static CliJson *tl_string(const char *s) {
    CliJson *j = tl_json('s');
    j->s = cli_strdup(s), j->n = (int)strlen(s);
    return j;
}

/* Object or array j with v at key (NULL in an array), in place of key's. */
static void tl_set(CliJson *j, const char *key, CliJson *v) {
    int i = key ? cli_json_index(j, key, (int)strlen(key)) : j->n;
    if (i < j->n) { j->v[i] = v; return; }
    j->v = cli_realloc(j->v, sizeof *j->v * (size_t)(j->n + 1));
    j->keys = cli_realloc(j->keys, sizeof *j->keys * (size_t)(j->n + 1));
    j->keys[j->n] = key ? tl_string(key) : NULL;
    j->v[j->n++] = v;
}

static void tl_unset(CliJson *j, const char *key) {
    int i = cli_json_index(j, key, (int)strlen(key));
    if (i == j->n) return;
    j->n--;
    memmove(j->v + i, j->v + i + 1, sizeof *j->v * (size_t)(j->n - i));
    memmove(j->keys + i, j->keys + i + 1, sizeof *j->keys * (size_t)(j->n - i));
}

/* Whether a and b are the same JSON, in any order of keys. */
static int tl_same(CliJson *a, CliJson *b) {
    if (!a || !b || a->kind != b->kind || a->n != b->n) return 0;
    if (a->kind == 's') return !memcmp(a->s, b->s, (size_t)a->n);
    if (a->kind == 'n') return a->num == b->num;
    for (int i = 0; i < a->n; i++) {
        int k = a->kind == 'o' ? cli_json_index(b, a->keys[i]->s, a->keys[i]->n) : i;
        if (k == b->n || !tl_same(a->v[i], b->v[k])) return 0;
    }
    return 1;
}

/* j on lines of their own, but an array of strings on one. */
static void tl_write(CliBuf *b, CliJson *j, int depth) {
    int flat = 1;
    for (int i = 0; j && j->kind == 'a' && i < j->n; i++) flat &= j->v[i]->kind != 'a' && j->v[i]->kind != 'o';
    if (!j || (j->kind != 'o' && j->kind != 'a') || !j->n || (j->kind == 'a' && flat)) { cli_json_write(b, j); return; }
    put_string(b, j->kind == 'o' ? "{" : "[");
    for (int i = 0; i < j->n; i++) {
        put_format(b, "%s\n%*s", i ? "," : "", 2 * depth + 2, "");
        if (j->kind == 'o') cli_json_write(b, j->keys[i]), put_string(b, ": ");
        tl_write(b, j->v[i], depth + 1);
    }
    put_format(b, "\n%*s%s", 2 * depth, "", j->kind == 'o' ? "}" : "]");
}

/* A manifest or lock from text, checked for the standard's version. */
/* The end of the JSON value at p, after its blanks, as RFC 8259 has it, or
   NULL: cli_json_parse reads more, which a file rewritten would not keep. */
static const char *__null_terminated _Nullable json_valid(const char *__null_terminated p, int depth) {
    static const char blank[] = " \t\r\n", digits[] = "0123456789";
    p = cli_skip(p, blank);
    char c = *p;
    if (c == '{' || c == '[') {
        if (depth >= 64) return NULL;
        char close = c == '{' ? '}' : ']';
        p = cli_skip(cli_next(p), blank);
        if (*p == close) return cli_next(p);
        for (;;) {
            const char *__null_terminated _Nullable end;
            if (c == '{') {
                p = cli_skip(p, blank);
                if (*p != '"' || !(end = json_valid(p, depth + 1))) return NULL;
                p = cli_skip(end, blank);
                if (*p != ':') return NULL;
                p = cli_next(p);
            }
            if (!(end = json_valid(p, depth + 1))) return NULL;
            p = cli_skip(end, blank);
            if (*p == close) return cli_next(p);
            if (*p != ',') return NULL;
            p = cli_next(p);
        }
    }
    if (c == '"') {
        for (p = cli_next(p); *p != '"'; p = cli_next(p)) {
            if ((unsigned char)*p < 0x20) return NULL;
            if (*p != '\\') continue;
            p = cli_next(p);
            if (*p == 'u') {
                if (cli_json_hex4(cli_next(p)) < 0) return NULL;
                for (int i = 0; i < 4; i++) p = cli_next(p);
            } else if (!*p || !strchr("\"\\/bfnrt", *p)) return NULL;
        }
        return cli_next(p);
    }
    const char *__null_terminated _Nullable rest = cli_after(p, "true");
    if (!rest) rest = cli_after(p, "null");
    if (!rest) rest = cli_after(p, "false");
    if (rest) return rest;
    if (c == '-') p = cli_next(p);
    char first = *p;
    const char *__null_terminated q = cli_skip(p, digits);
    if (q == p || (q != cli_next(p) && first == '0')) return NULL;
    p = q;
    if (*p == '.') {
        p = cli_next(p);
        if ((q = cli_skip(p, digits)) == p) return NULL;
        p = q;
    }
    if (*p == 'e' || *p == 'E') {
        p = cli_next(p);
        if (*p == '+' || *p == '-') p = cli_next(p);
        if ((q = cli_skip(p, digits)) == p) return NULL;
        p = q;
    }
    return p;
}

static int tl_by_key(const void *a, const void *b) {
    const CliJson *x = *(CliJson *const *)a, *y = *(CliJson *const *)b;
    int c = memcmp(x->s, y->s, (size_t)(x->n < y->n ? x->n : y->n));
    return c ? c : x->n - y->n;
}

/* Readers differ in which of two members of a name they take: refused. */
static void tl_no_duplicates(const CliJson *j, const char *what) {
    if (j->kind == 'o' && j->n > 1) {
        CliJson **keys = cli_alloc(sizeof *keys * (size_t)j->n);
        memcpy(keys, j->keys, sizeof *keys * (size_t)j->n);
        qsort(keys, (size_t)j->n, sizeof *keys, tl_by_key);
        for (int i = 1; i < j->n; i++) if (!tl_by_key(&keys[i - 1], &keys[i])) tl_die("%s has \"%s\" twice", what, keys[i]->s);
        cli_free(keys);
    }
    for (int i = 0; (j->kind == 'o' || j->kind == 'a') && i < j->n; i++) tl_no_duplicates(j->v[i], what);
}

static CliJson *tl_parse(const char *__null_terminated text, const char *what) {
    if (cli_after(text, "\xef\xbb\xbf")) tl_die("%s starts with a byte order mark", what);
    const char *__null_terminated _Nullable end = json_valid(text, 0);
    if (!end || *cli_skip(end, " \t\r\n")) tl_die("%s is not valid JSON", what);
    const char *__null_terminated p = text;
    CliJson *_Nullable j = cli_json_parse(&p, 0);
    if (j) p = cli_skip(p, " \t\r\n");
    if (!j || *p || j->kind != 'o') tl_die("%s is not a JSON object", what);
    tl_no_duplicates(j, what);
    CliJson *v = cli_json_get(j, "tlasm");
    if (!v || v->kind != 'n' || v->num < 1) tl_die("%s has no \"tlasm\": 1", what);
    if (v->num != 1 && v->num != 2) tl_die("%s is of tlasm %g, newer than this manyan's 2", what, v->num);
    if (v->s[strspn(v->s, "0123456789")]) tl_die("%s has no \"tlasm\": 1", what);   /* 1.0 and 1e0 are not integers */
    return j;
}

/* Where path is written before it is renamed to it: this process's own, as
   another may write path meanwhile. */
static char *tl_staged(const char *path) { return tl_cat("%s.tmp%ld", path, (long)getpid()); }

/* Writes tl_staged(path), of path's mode, which a failure removes. */
static int tl_stage(const char *path, const char *text, size_t n) {
    char *tmp = tl_staged(path);
    remove(tmp);
    int fd = open(tmp, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0666);   /* never through a link (#1653) */
    FILE *f = fd < 0 ? NULL : fdopen(fd, "wb");
    if (fd >= 0 && !f) close(fd);
    struct stat st;
    int ok = f && (stat(path, &st) || !fchmod(fileno(f), st.st_mode & 07777)) && fwrite(text, 1, n, f) == n;
    if (f && fclose(f)) ok = 0;
    if (!ok) remove(tmp);
    return ok;
}

/* A symlinked path (a manifest shared by projects) is written through. */
static const char *tl_through(const char *path) {
    struct stat st;
    char real[PATH_MAX];
    return !lstat(path, &st) && S_ISLNK(st.st_mode) && realpath(path, real) ? cli_strdup(real) : path;
}

static void tl_save(const char *path, const char *text, size_t n) {
    path = tl_through(path);
    if (!tl_stage(path, text, n)) tl_die("cannot write %s", path);
    if (rename(tl_staged(path), path)) {
        remove(tl_staged(path));
        tl_die("cannot write %s", path);
    }
}

static CliBuf tl_json_text(CliJson *j) {
    CliBuf b = {0};
    tl_write(&b, j, 0);
    put_string(&b, "\n");
    return b;
}

static void tl_save_json(const char *path, CliJson *j) {
    CliBuf b = tl_json_text(j);
    tl_save(path, b.s, b.n);
}

/* A module path's file name, or NULL if the path is not one. */
/* The last component of path, relative to a package's root with no empty,
   "." or ".." component, nor one a command would take for an option; else NULL. */
static const char *tl_file(const char *path) {
    const char *name = path;
    for (const char *p = path;; p++) {
        if (*p && *p != '/') continue;
        size_t n = (size_t)(p - name);
        if (!n || *name == '-' || (name[0] == '.' && (n == 1 || (n == 2 && name[1] == '.'))) || memchr(name, '\\', n)) return NULL;
        if (!*p) return name;
        name = p + 1;
    }
}

static const char *tl_module_file(const char *path) {
    const char *name = tl_file(path);
    if (!name) return NULL;
    size_t n = strlen(name);
    if (n < 5 || strcmp(name + n - 4, ".tla")) return NULL;
    int letter = 0;
    for (size_t i = 0; i < n - 4; i++) {
        if (!isalnum((unsigned char)name[i]) && name[i] != '_') return NULL;
        letter |= isalpha((unsigned char)name[i]);
    }
    return letter ? name : NULL;
}

/* A version tag: v?N(.N(.N)?)? */
static int tl_version(const char *s, long long v[3]) {
    v[0] = v[1] = v[2] = 0;
    s += *s == 'v';
    for (int i = 0; i < 3; i++) {
        size_t n = strspn(s, "0123456789");
        if (!n || n > 18) return 0;
        v[i] = strtoll(s, NULL, 10);
        s += n;
        if (!*s) return 1;
        if (*s++ != '.') return 0;
    }
    return 0;
}

static int tl_compare(const long long a[3], const long long b[3]) {
    for (int i = 0; i < 3; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

/* Whether v satisfies every comparator of range. */
static int tl_in_range(const char *range, const long long v[3]) {
    int in = 1, lower = 0;
    for (const char *p = range + strspn(range, " "); *p; p += strspn(p, " ")) {
        char *word = cli_strndup(p, strcspn(p, " "));
        p += strlen(word);
        size_t nop = strspn(word, "^<>=");
        char *op = cli_strndup(word, nop);
        long long x[3];
        if (!tl_version(word + nop, x)) tl_die("not a version range: \"%s\"", range);
        int c = tl_compare(v, x);
        if (!strcmp(op, "^")) {
            long long up[3] = {x[0] ? x[0] + 1 : 0, x[0] ? 0 : x[1] + 1, 0};
            in &= c >= 0 && tl_compare(v, up) < 0, lower = 1;
        } else if (!*op) in &= !c, lower = 1;
        else if (!strcmp(op, ">=")) in &= c >= 0, lower = 1;
        else if (!strcmp(op, "<")) in &= c < 0;
        else tl_die("not a version range: \"%s\"", range);
    }
    if (!lower) tl_die("a version range needs a lower bound, ^, >= or a version: \"%s\"", range);
    return in;
}

/* The source a URL names, the same for its https, ssh and user@host: forms. */
static char *tl_source(const char *url) {
    const char *scheme = strstr(url, "://"), *p = scheme ? scheme + 3 : url;
    if (!strncmp(url, "file:", 5)) p = url;
    else if (strcspn(p, "@") < strcspn(p, "/:")) p = strchr(p, '@') + 1;
    char *s = cli_strdup(p), *colon = scheme ? NULL : strchr(s, ':');
    if (colon) *colon = '/';
    size_t n = strlen(s);
    while (n && s[n - 1] == '/') s[--n] = 0;
    if (n > 4 && !strcmp(s + n - 4, ".git")) s[n - 4] = 0;
    return s;
}

/* Whether a part of s, split at /, : and @, starts with -, which git or ssh
   would take as an option. */
static int tl_dashed(const char *s) {
    for (const char *p = s;; p++) {
        if (*p == '-' && (p == s || strchr("/:@", p[-1]))) return 1;
        if (!*p) return 0;
    }
}

/* An https://, ssh:// or user@host:path URL, or a file:// one from a file. */
static int tl_url(const char *url, int local) {
    if (tl_dashed(url) || strchr(url, ' ') || strstr(url, "::")) return 0;
    if (!strncmp(url, "https://", 8) || !strncmp(url, "ssh://", 6)) return 1;
    if (!strncmp(url, "file://", 7)) return local;
    const char *colon = strchr(url, ':'), *at = strchr(url, '@');
    return colon && at && at < colon && !strstr(url, "://") && !memchr(url, '/', (size_t)(colon - url));
}

/* A project's manifest and, of a workspace, its members' (rel: the directory
   from the root, "" the root's own, which is v[0]). */
typedef struct { const char *rel; CliJson *manifest; } TlMember;

typedef struct { const char *root; int workspace; TlMember *v; int n; } TlWorkspace;

/* The manifest of the directory dir, or NULL. */
static CliJson *tl_peek(const char *dir) {
    char *path = tl_cat("%stlasm.json", dir), *text = tl_read_manifest(path);
    return text ? tl_parse(text, path) : NULL;
}

/* The directory of member rel, as a prefix of a path. */
static const char *tl_dir(const TlWorkspace *w, const char *rel) { return *rel ? tl_cat("%s%s/", w->root, rel) : w->root; }

/* Adds to out the directories under the root that pattern names from rel. */
static void tl_expand(const char *root, const char *rel, const char *pattern, char ***out, int *n) {
    size_t len = strcspn(pattern, "/");
    const char *rest = pattern[len] ? pattern + len + 1 : NULL;
    char *part = cli_strndup(pattern, len);
    if (!strchr(part, '*')) {
        char *next = *rel ? tl_cat("%s/%s", rel, part) : part;
        if (rest) tl_expand(root, next, rest, out, n);
        else *out = cli_realloc(*out, sizeof **out * (size_t)(*n + 1)), (*out)[(*n)++] = next;
        return;
    }
    char *at = tl_cat("%s%s", root, rel);
    DIR *d = opendir(*at ? at : ".");
    for (struct dirent *e; d && (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..") || !cli_tl_glob(part, e->d_name)) continue;
        char *next = *rel ? tl_cat("%s/%s", rel, e->d_name) : cli_strdup(e->d_name);
        struct stat st;
        if (stat(tl_cat("%s%s", root, next), &st) || !S_ISDIR(st.st_mode)) continue;
        if (rest) tl_expand(root, next, rest, out, n);
        else *out = cli_realloc(*out, sizeof **out * (size_t)(*n + 1)), (*out)[(*n)++] = next;
    }
    if (d) closedir(d);
}

static int tl_by_rel(const void *a, const void *b) { return strcmp(((const TlMember *)a)->rel, ((const TlMember *)b)->rel); }

/* A manifest with a path dependency says "tlasm": 2, checked as it is read:
   a lock that is current resolves nothing. */
static void tl_path_version(CliJson *manifest, const char *rel) {
    for (int dev = 0; dev < 2; dev++) {
        CliJson *t = cli_json_get(manifest, dev ? "devDependencies" : "dependencies");
        for (int i = 0; t && t->kind == 'o' && i < t->n; i++)
            if (cli_json_get(t->v[i], "path") && cli_json_get(manifest, "tlasm")->num != 2)
                tl_die("%s%stlasm.json: a path dependency needs \"tlasm\": 2", rel, *rel ? "/" : "");
    }
}

static void tl_check_lists(const char *who, CliJson *m);

/* The project at root, its manifest given, and its workspace's members. */
static TlWorkspace tl_workspace(const char *root, CliJson *manifest) {
    TlWorkspace w = {.root = root, .v = cli_alloc(sizeof *w.v), .n = 1};
    w.v[0] = (TlMember){"", manifest};
    tl_path_version(manifest, "");
    tl_check_lists("tlasm.json", manifest);
    CliJson *ws = cli_json_get(manifest, "workspace");
    if (!ws) return w;
    w.workspace = 1;
    if (cli_json_get(manifest, "tlasm")->num != 2) tl_die("tlasm.json: a \"workspace\" needs \"tlasm\": 2");
    CliJson *members = cli_json_get(ws, "members"), *exclude = cli_json_get(ws, "exclude");
    if (!members || members->kind != 'a' || (exclude && exclude->kind != 'a')) tl_die("tlasm.json: \"workspace\" takes a \"members\" array, and an \"exclude\" one if wanted");
    for (CliJson *list = members; list; list = list == members ? exclude : NULL)
        for (int i = 0; i < list->n; i++)
            if (list->v[i]->kind != 's' || !tl_file(list->v[i]->s)) tl_die("tlasm.json: \"workspace\" lists what is not a path under the root");
    for (int i = 0; i < members->n; i++) {
        const char *pattern = members->v[i]->s;
        char **dirs = NULL;
        int ndirs = 0;
        tl_expand(root, "", pattern, &dirs, &ndirs);
        for (int k = 0; k < ndirs; k++) {
            int seen = cli_tl_matches(exclude, dirs[k]);
            for (int j = 0; j < w.n; j++) seen |= !strcmp(w.v[j].rel, dirs[k]);
            if (seen) continue;
            const char *dir = tl_dir(&w, dirs[k]);
            CliJson *m = tl_peek(dir);
            if (!m && strchr(pattern, '*')) continue;
            if (!m) tl_die("workspace member %s has no tlasm.json", dirs[k]);
            if (cli_json_get(m, "workspace")) tl_die("%s/tlasm.json: a workspace member cannot have a \"workspace\"", dirs[k]);
            struct stat st;
            if (!lstat(tl_cat("%stlasm.lock", dir), &st)) tl_die("%s/tlasm.lock: a workspace has one lock, at its root; delete this one", dirs[k]);
            tl_path_version(m, dirs[k]);
            tl_check_lists(tl_cat("%s/tlasm.json", dirs[k]), m);
            w.v = cli_realloc(w.v, sizeof *w.v * (size_t)(w.n + 1));
            w.v[w.n++] = (TlMember){dirs[k], m};
        }
    }
    qsort(w.v + 1, (size_t)(w.n - 1), sizeof *w.v, tl_by_rel);
    for (int i = 0; i < w.n; i++)
        for (int k = 0; k < i; k++) {
            const char *a = cli_json_str(w.v[k].manifest, "name"), *b = cli_json_str(w.v[i].manifest, "name");
            if (a && b && !strcmp(a, b)) tl_die("%s and %s are both named %s", *w.v[k].rel ? w.v[k].rel : "the root", w.v[i].rel, a);
        }
    return w;
}

/* The member at the directory path, or -1. */
static int tl_member_at(const TlWorkspace *w, const char *path) {
    char real[PATH_MAX], other[PATH_MAX];
    if (!realpath(*path ? path : ".", real)) return -1;
    for (int i = 0; i < w->n; i++) {
        const char *dir = tl_dir(w, w->v[i].rel);
        if (realpath(*dir ? dir : ".", other) && !strcmp(real, other)) return i;
    }
    return -1;
}

typedef struct {
    int member;                                   /* 1 + the member a "path" names, or 0 */
    const char *name, *git, *how, *spec, *by;   /* how: version, tag or commit */
    CliJson *files;                                  /* the dependency's "modules" */
    char *commit, *tag;
    long long version[3];
} TlReq;

typedef struct { TlReq *v; int n; } TlReqs;

static void tl_check_name(const char *name, const char *by) {
    if (!isalnum((unsigned char)*name) || name[strspn(name, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-")])
        tl_die("%s requires a package of a bad name: %s", by, name);
}

/* The requirement of {"path": ...}, of the member from (-1: a package's). */
static TlReq tl_path_dependency(const TlWorkspace *w, int from, const char *name, CliJson *d, const char *by) {
    tl_check_name(name, by);
    const char *path = cli_json_str(d, "path");
    if (from < 0) tl_die("%s: %s: a package from git cannot take one by path", by, name);
    if (!path || cli_json_get(d, "git") || cli_json_get(d, "tag") || cli_json_get(d, "commit")) tl_die("%s: %s takes \"path\", with \"version\" if wanted", by, name);
    if (!w->workspace) tl_die("%s: %s: a path dependency needs a workspace that lists both", by, name);
    int i = tl_member_at(w, tl_cat("%s%s", tl_dir(w, w->v[from].rel), path));
    if (i < 0) tl_die("%s: %s: %s is not a member of the workspace", by, name, path);
    if (i == from) tl_die("%s: %s is the package itself", by, name);
    const char *rel = *w->v[i].rel ? w->v[i].rel : ".", *is = cli_json_str(w->v[i].manifest, "name");
    if (is && strcmp(is, name)) tl_die("%s requires %s of %s, whose tlasm.json names it %s", by, name, rel, is);
    if (!i && !is) tl_die("%s: %s: the workspace's root needs a \"name\" to be a dependency", by, name);
    CliJson *range = cli_json_get(d, "version");
    if (range) {
        const char *v = cli_json_str(w->v[i].manifest, "version");
        long long x[3];
        if (range->kind != 's') tl_die("%s: %s: \"version\" is not a string", by, name);
        if (!v || !tl_version(v, x) || !tl_in_range(range->s, x)) tl_die("%s requires version %s of %s, which is %s", by, range->s, name, v ? v : "not given");
    }
    char *source = tl_cat("path:%s", rel);
    return (TlReq){.member = i + 1, .name = name, .by = by, .git = source, .how = "path", .spec = rel, .files = cli_json_get(d, "modules"), .commit = source};
}

/* The requirement of dependency name, checked. */
static TlReq tl_dependency(const char *name, CliJson *d, const char *by, int local) {
    TlReq r = {.name = name, .by = by, .git = cli_json_str(d, "git"), .files = cli_json_get(d, "modules")};
    tl_check_name(name, by);
    const char *how[] = {"version", "tag", "commit"};
    int n = 0;
    for (int i = 0; i < 3; i++) if (cli_json_get(d, how[i])) r.how = how[i], r.spec = cli_json_str(d, how[i]), n++;
    if (!r.git || n != 1 || !r.spec) tl_die("%s: %s takes \"git\" and one of \"version\", \"tag\" and \"commit\"", by, name);
    if (!tl_url(r.git, local)) tl_die("%s: %s: not an https://, ssh:// or user@host:path URL: %s", by, name, r.git);
    size_t len = strlen(r.spec);
    if (!strcmp(r.how, "tag") && (!len || tl_dashed(r.spec) || strpbrk(r.spec, " \t\n\r\v\f:"))) tl_die("%s: %s: not a tag: %s", by, name, r.spec);
    if (!strcmp(r.how, "commit") && ((len != 40 && len != 64) || strspn(r.spec, "0123456789abcdef") != len))
        tl_die("%s: %s: not a commit's full name: %s", by, name, r.spec);
    return r;
}

/* The requirements of manifest's table of this key. */
static void tl_require(TlReqs *q, CliJson *manifest, const char *key, const char *by, int local, const TlWorkspace *w, int from) {
    CliJson *deps = cli_json_get(manifest, key);
    if (deps && deps->kind != 'o') tl_die("%s: \"%s\" is not an object", by, key);
    for (int i = 0; deps && i < deps->n; i++) {
        q->v = cli_realloc(q->v, sizeof *q->v * (size_t)(q->n + 1));
        q->v[q->n++] = cli_json_get(deps->v[i], "path") ? tl_path_dependency(w, from, deps->keys[i]->s, deps->v[i], by)
                                                    : tl_dependency(deps->keys[i]->s, deps->v[i], by, local);
    }
}

/* The manifest at commit, or NULL. */
static CliJson *tl_manifest(TlRepo *r, const char *commit) {
    CliBuf b = {0};
    if (!tl_blob(r, commit, "tlasm.json", &b)) return NULL;
    char *what = tl_cat("tlasm.json of %s", r->url);
    if (strlen(b.s) != b.n) tl_die("%s is not valid JSON", what);
    return tl_parse(b.s, what);
}

/* q's commit: a range's lowest version tag, a tag's or itself. */
static void tl_take(TlReq *q) {
    if (q->member) return;   /* the working tree's */
    TlRepo *r = tl_repo(q->git);
    if (!strcmp(q->how, "commit")) q->commit = cli_strdup(q->spec);
    else if (!strcmp(q->how, "tag")) {
        if (!(q->commit = tl_tag_commit(r, q->spec))) tl_die("%s: no tag %s in %s", q->name, q->spec, q->git);
        q->tag = cli_strdup(q->spec);
        tl_version(q->tag, q->version);
    } else {
        char *tag, *commit;
        long long v[3];
        for (const char *at = tl_tags(r); tl_next_tag(&at, &tag, &commit);) {
            if (!tl_version(tag, v) || !tl_in_range(q->spec, v)) continue;
            int c = q->tag ? tl_compare(v, q->version) : -1;
            /* of two tags of a version, the one with a v, then the first in byte order */
            if (!c && !(c = (*q->tag == 'v') - (*tag == 'v'))) c = strcmp(tag, q->tag);
            if (c < 0) q->tag = tag, q->commit = commit, memcpy(q->version, v, sizeof v);
        }
        if (!q->tag) tl_die("%s: no version tag of %s satisfies %s", q->name, q->git, q->spec);
    }
}

/* path, dir and version: a member's, taken by path: from the root ("." the
   root), as a prefix, and as its manifest says. */
typedef struct { const char *name, *git; char *commit, *tag; char **files; int nfiles; char hash[72]; CliBuf *text;
                 const char *path, *dir, *version; } TlPackage;

typedef struct { TlPackage *v; int n; } TlPackages;

static void tl_conflict(const TlReqs *q, const char *name) {
    fprintf(stderr, "tlasm: conflicting requirements for %s:\n", name);
    for (int i = 0; i < q->n; i++) {
        if (strcmp(q->v[i].name, name)) continue;
        if (q->v[i].member) fprintf(stderr, "  %s requires the member %s\n", q->v[i].by, q->v[i].spec);
        else fprintf(stderr, "  %s requires %s %s of %s\n", q->v[i].by, q->v[i].how, q->v[i].spec, q->v[i].git);
    }
    exit(MANYAN_ERROR);
}

/* The name tlasm_modules holds a package's file under, the path checked. */
static const char *tl_name(const char *path) {
    const char *slash = strrchr(path, '/');
    return slash ? slash + 1 : path;
}

static int tl_ends(const char *s, const char *end) {
    size_t n = strlen(s), k = strlen(end);
    return n > k && !strcmp(s + n - k, end);
}

static int tl_by_name(const void *a, const void *b) {
    return strcmp(tl_name(*(char *const *)a), tl_name(*(char *const *)b));
}

/* A module of p's, or another file of its "files". */
static void tl_add_file(TlPackage *p, const char *path) {
    if (!tl_file(path) || (tl_ends(path, ".tla") && !tl_module_file(path)) || !strcasecmp(tl_file(path), ".tlasm-installed")) tl_die("%s: not a file's path: %s", p->name, path);
    p->files = cli_realloc(p->files, sizeof *p->files * (size_t)(p->nfiles + 1));
    p->files[p->nfiles++] = cli_strdup(path);
}

/* m's "modules" and "files", which are paths where it has them (F4), even
   where a dependency's "modules" stand in their place. */
static void tl_check_lists(const char *who, CliJson *m) {
    CliJson *modules = cli_json_get(m, "modules"), *files = cli_json_get(m, "files");
    if (modules && modules->kind != 'a') tl_die("%s: \"modules\" is not an array of paths", who);
    if (files && files->kind != 'a') tl_die("%s: \"files\" lists what is not a module's: it is not an array", who);
    for (int i = 0; modules && i < modules->n; i++) {
        const char *path = modules->v[i]->kind == 's' ? modules->v[i]->s : "";
        if (!tl_module_file(path)) tl_die("%s: not a module's path: %s", who, path);
    }
    for (int i = 0; files && i < files->n; i++) {
        const char *path = files->v[i]->kind == 's' ? files->v[i]->s : "";
        if (!tl_file(path) || tl_ends(path, ".tla")) tl_die("%s: \"files\" lists what is not a module's: %s", who, path);
    }
}

/* The files p gives: the dependency's "modules", its manifest's, or those
   of its modules/ directory or else its root. */
static void tl_files(TlPackage *p, CliJson *given) {
    TlRepo *r = p->path ? NULL : tl_repo(p->git);
    CliJson *m = p->path ? tl_peek(p->dir) : tl_manifest(r, p->commit), *files = cli_json_get(m, "files");
    tl_check_lists(p->name, m);
    if (!given) given = cli_json_get(m, "modules");
    if (given) {
        for (int i = 0; given->kind == 'a' && i < given->n; i++) {
            const char *path = given->v[i]->kind == 's' ? given->v[i]->s : "";
            if (!tl_module_file(path)) tl_die("%s: not a module's path: %s", p->name, path);
            tl_add_file(p, path);
        }
    } else if (p->path) {
        const char *sub = "modules/";
        DIR *d = opendir(tl_cat("%smodules", p->dir));
        if (!d) sub = "", d = opendir(*p->dir ? p->dir : ".");
        for (struct dirent *e; d && (e = readdir(d));) {
            struct stat st;
            if (tl_ends(e->d_name, ".tla") && tl_module_file(e->d_name) && !lstat(tl_cat("%s%s%s", p->dir, sub, e->d_name), &st) && S_ISREG(st.st_mode))
                tl_add_file(p, tl_cat("%s%s", sub, e->d_name));
        }
        if (d) closedir(d);
    } else if (r->forge && (tl_fetch(r, p->commit), r->forge)) {
        const char *sub = "modules/";
        struct stat st;
        DIR *d = !lstat(tl_cat("%s/modules", r->tree), &st) && S_ISDIR(st.st_mode) ? opendir(tl_cat("%s/modules", r->tree)) : NULL;
        if (!d) sub = "", d = opendir(r->tree);
        for (struct dirent *e; d && (e = readdir(d));)
            if (tl_ends(e->d_name, ".tla") && tl_module_file(e->d_name) && !lstat(tl_cat("%s/%s%s", r->tree, sub, e->d_name), &st) && S_ISREG(st.st_mode))
                tl_add_file(p, tl_cat("%s%s", sub, e->d_name));
        if (d) closedir(d);
    } else {
        char *git = tl_cat("--git-dir=%s", r->dir);
        CliBuf b = {0};
        const char *dir = "modules/";
        if (TL_GIT(&b, 1, git, "ls-tree", "-z", tl_cat("%s:modules", p->commit))) {
            dir = "", b.n = 0;
            if (TL_GIT(&b, 0, git, "ls-tree", "-z", p->commit)) tl_die("cannot list %s", p->git);
        }
        for (const char *e = b.s; e < b.s + b.n; e += strlen(e) + 1) {
            const char *tab = strchr(e, '\t');
            size_t n = tab ? strlen(tab + 1) : 0;
            if (n > 4 && !strcmp(tab + n - 3, ".tla") && !strncmp(e, "100", 3) && tl_module_file(tab + 1)) tl_add_file(p, tl_cat("%s%s", dir, tab + 1));
        }
    }
    if (!p->nfiles) tl_die("%s: %s gives no module: no \"modules\", and no .tla file in modules/ or its root", p->name, p->git);
    /* a package's other files come with it, whatever modules are taken */
    for (int i = 0; files && i < files->n; i++) tl_add_file(p, files->v[i]->s);
    qsort(p->files, (size_t)p->nfiles, sizeof *p->files, tl_by_name);
}

/* The standard's hash of p's files' text. */
static void tl_hash(TlPackage *p, char hash[72]) {
    CliBuf lines = {0};
    put_string(&lines, "");
    for (int i = 0; i < p->nfiles; i++) {
        char hex[65];
        tl_sha256(p->text[i].s, p->text[i].n, hex);
        put_format(&lines, "%s  %s\n", hex, tl_name(p->files[i]));
    }
    strcpy(hash, "sha256:");
    tl_sha256(lines.s, lines.n, hash + 7);
}

static void tl_read_blobs(TlPackage *p) {
    p->text = cli_calloc((size_t)p->nfiles, sizeof *p->text);
    if (p->path) {
        for (int i = 0; i < p->nfiles; i++) {
            char *path = tl_cat("%s%s", p->dir, p->files[i]);
            struct stat st;
            if (lstat(path, &st) || !S_ISREG(st.st_mode) || !(p->text[i].s = cli_read_file(path))) tl_die("%s: %s is not a file of %s", p->name, p->files[i], p->path);
            p->text[i].n = cli_read_size;
        }
        return;
    }
    TlRepo *r = tl_repo(p->git);
    for (int i = 0; i < p->nfiles; i++)
        if (!tl_blob(r, p->commit, p->files[i], &p->text[i])) tl_die("%s: %s is not in %s at %s", p->name, p->files[i], p->git, p->commit);
}

/* The packages the manifest's dependencies take (docs/tlasm.md, Resolution). */
static TlPackages tl_resolve(const TlWorkspace *w) {
    TlReqs q = {0};
    int nroot = 0;
    /* the root's and its members', dev ones too: no package's dev ones */
    for (int i = 0; i < w->n; i++) {
        const char *by = i ? tl_cat("member %s", w->v[i].rel) : "the project";
        tl_require(&q, w->v[i].manifest, "dependencies", by, 1, w, i);
        tl_require(&q, w->v[i].manifest, "devDependencies", by, 1, w, i);
        if (!i) nroot = q.n;
    }
    for (int i = 0; i < q.n; i++) {
        TlReq *a = &q.v[i];
        for (int k = 0; k < i; k++)
            if (!strcmp(q.v[k].name, a->name) && strcmp(tl_source(q.v[k].git), tl_source(a->git))) tl_conflict(&q, a->name);
        tl_take(a);
        int seen = 0;
        for (int k = 0; k < i; k++) seen |= !strcmp(q.v[k].name, a->name) && !strcmp(q.v[k].commit, a->commit);
        if (seen || a->member) continue;   /* a member's are already in */
        CliJson *m = tl_manifest(tl_repo(a->git), a->commit);
        const char *name = cli_json_str(m, "name");
        if (name && strcmp(name, a->name)) tl_die("%s requires %s of %s, whose tlasm.json names it %s", a->by, a->name, a->git, name);
        if (m) tl_require(&q, m, "dependencies", tl_cat("%s %.*s", a->name, a->tag ? 64 : 12, a->tag ? a->tag : a->commit), !strncmp(a->git, "file://", 7), w, -1);
    }
    TlPackages ps = {0};
    for (int i = 0; i < q.n; i++) {
        const char *name = q.v[i].name;
        int first = 1;
        for (int k = 0; k < i; k++) first &= !!strcmp(q.v[k].name, name);
        if (!first) continue;
        TlReq *pin = NULL, *top = NULL;
        CliJson *files = NULL;
        for (int k = i; k < q.n; k++) {
            TlReq *a = &q.v[k];
            if (strcmp(a->name, name)) continue;
            if (strcmp(a->how, "version")) {
                if (pin && strcmp(pin->commit, a->commit)) tl_conflict(&q, name);
                if (!pin) pin = a;
            } else if (!top || tl_compare(a->version, top->version) > 0) top = a;
            if (a->files && !files) files = a->files;
            else if (a->files && k >= nroot && !tl_same(a->files, files) && !(i < nroot && q.v[i].files)) tl_conflict(&q, name);
        }
        TlReq *s = pin ? pin : top;
        char *tag = s->tag;
        for (int k = i; pin && k < q.n; k++)   /* of the tags that pin the commit, one whatever the order */
            if (!strcmp(q.v[k].name, name) && !strcmp(q.v[k].how, "tag") && (!tag || strcmp(q.v[k].tag, tag) < 0)) tag = q.v[k].tag;
        if (pin && top) {   /* the pinned commit has a version tag that satisfies every range */
            char *t, *commit, *found = NULL;
            const char *at = tl_tags(tl_repo(pin->git));
            long long v[3], best[3];
            while (tl_next_tag(&at, &t, &commit)) {
                if (strcmp(commit, pin->commit) || !tl_version(t, v)) continue;
                int in = 1;
                for (int k = i; k < q.n; k++) if (!strcmp(q.v[k].name, name) && !strcmp(q.v[k].how, "version")) in &= tl_in_range(q.v[k].spec, v);
                if (!in) continue;
                int c = found ? tl_compare(v, best) : -1;
                /* the lowest version, as of a range; of two tags of it, the one with a v, then the first in byte order */
                if (!c && !(c = (*found == 'v') - (*t == 'v'))) c = strcmp(t, found);
                if (c < 0) found = t, memcpy(best, v, sizeof v);
            }
            if (!found) tl_conflict(&q, name);
            if (!tag) tag = found;   /* a tag required stays the lock's */
        } else
            for (int k = i; top && k < q.n; k++)
                if (!strcmp(q.v[k].name, name) && !tl_in_range(q.v[k].spec, top->version)) tl_conflict(&q, name);
        ps.v = cli_realloc(ps.v, sizeof *ps.v * (size_t)(ps.n + 1));
        TlPackage *p = &ps.v[ps.n++];
        *p = (TlPackage){.name = name, .git = s->git, .commit = s->commit, .tag = tag};
        if (s->member) p->path = s->spec, p->dir = tl_dir(w, w->v[s->member - 1].rel), p->version = cli_json_str(w->v[s->member - 1].manifest, "version");
        tl_files(p, files);
    }
    return ps;
}

static TlPackages tl_locked(CliJson *lock, const char *root) {
    TlPackages ps = {0};
    CliJson *all = cli_json_get(lock, "packages");
    /* one badly merged or edited by hand may have no package for what it
       requires: installed as it is, it would remove modules (#1508) */
    static const char *const tables[] = {"requires", "devRequires"};
    CliJson *members = cli_json_get(lock, "members");   /* a workspace's require theirs there */
    int nmembers = members && members->kind == 'o' ? members->n : 0;
    for (int m = -1; m < nmembers; m++)
        for (int k = 0; k < 2; k++) {
            CliJson *t = cli_json_get(m < 0 ? lock : members->v[m], tables[k]);
            for (int i = 0; t && t->kind == 'o' && i < t->n; i++)
                if (!cli_json_get(all, t->keys[i]->s)) tl_die("tlasm.lock: no package for %s, which it requires; delete tlasm.lock and run manyan -sync", t->keys[i]->s);
        }
    for (int i = 0; all && all->kind == 'o' && i < all->n; i++) {
        CliJson *j = all->v[i], *files = cli_json_get(j, "files");
        const char *git = cli_json_str(j, "git"), *commit = cli_json_str(j, "commit"), *hash = cli_json_str(j, "hash"), *path = cli_json_str(j, "path");
        CliJson *tag = cli_json_get(j, "tag"), *version = cli_json_get(j, "version");
        int bad = !hash || strlen(hash) != 71 || strncmp(hash, "sha256:", 7) || hash[7 + strspn(hash + 7, "0123456789abcdef")] ||
                  !files || files->kind != 'a' || !files->n || (tag && tag->kind != 's');
        if (path) bad |= (strcmp(path, ".") && !tl_file(path)) || (version && version->kind != 's');
        else bad |= !git || !commit || !tl_url(git, 1) || (strlen(commit) != 40 && strlen(commit) != 64) || commit[strspn(commit, "0123456789abcdef")];
        if (bad) tl_die("tlasm.lock: a bad entry for %s", all->keys[i]->s);
        ps.v = cli_realloc(ps.v, sizeof *ps.v * (size_t)(ps.n + 1));
        TlPackage *p = &ps.v[ps.n++];
        if (path) git = commit = tl_cat("path:%s", path);
        *p = (TlPackage){.name = all->keys[i]->s, .git = git, .commit = cli_strdup(commit), .tag = cli_json_str(j, "tag") ? cli_strdup(cli_json_str(j, "tag")) : NULL};
        if (path) p->path = path, p->dir = strcmp(path, ".") ? tl_cat("%s%s/", root, path) : root, p->version = cli_json_str(j, "version");
        for (int k = 0; k < files->n; k++) tl_add_file(p, files->v[k]->kind == 's' ? files->v[k]->s : "");
        strcpy(p->hash, hash);
    }
    return ps;
}

static int tl_listed(TlPackages ps, const char *file) {
    for (int i = 0; i < ps.n; i++) for (int k = 0; k < ps.v[i].nfiles; k++) if (!strcmp(tl_name(ps.v[i].files[k]), file)) return 1;
    return 0;
}

/* Whether file is not one of ps's but is one's name in another case, which a
   system that ignores case takes for that file. */
static int tl_recased(TlPackages ps, const char *file) {
    if (tl_listed(ps, file)) return 0;
    for (int i = 0; i < ps.n; i++) for (int k = 0; k < ps.v[i].nfiles; k++) if (!strcasecmp(tl_name(ps.v[i].files[k]), file)) return 1;
    return 0;
}

/* What the link tlasm_modules/NAME of a member's file is to be. */
static char *tl_link_to(const TlPackage *p, const char *file) {
    return strcmp(p->path, ".") ? tl_cat("../%s/%s", p->path, file) : tl_cat("../%s", file);
}

/* tlasm_modules is reached by a directory held open, and its files by name
   in it, so that nothing is read, written or removed through a link that a
   repository holds, or one put there meanwhile (#1653). */
static int tl_open_modules(const char *dir) { return open(dir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW); }

static DIR *tl_entries(int fd) {
    int copy = openat(fd, ".", O_RDONLY | O_DIRECTORY);
    DIR *d = copy < 0 ? NULL : fdopendir(copy);
    if (!d && copy >= 0) close(copy);
    return d;
}

static int tl_symlinked(int fd, const char *name) {
    struct stat st;
    return !fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) && S_ISLNK(st.st_mode);
}

/* Whether name is the link to target. */
static int tl_is_link(int fd, const char *name, const char *target) {
    char got[PATH_MAX];
    ssize_t n = readlinkat(fd, name, got, sizeof got - 1);
    return n >= 0 && (got[n] = 0, !strcmp(got, target));
}

/* The first link of tlasm_modules, at dir, that leads out of the project at
   root, else NULL. tlasm makes only links to a member's files, "../PATH". */
static const char *tl_link_out(int fd, const char *dir, const char *root) {
    char top[PATH_MAX], real[PATH_MAX];
    if (!realpath(*root ? root : ".", top)) tl_die("cannot read %s", *root ? root : ".");
    DIR *d = tl_entries(fd);
    if (!d) tl_die("cannot read %s", dir);
    const char *out = NULL;
    for (struct dirent *e; !out && (e = readdir(d));) {
        if (!tl_symlinked(fd, e->d_name)) continue;
        char to[PATH_MAX];
        ssize_t n = readlinkat(fd, e->d_name, to, sizeof to - 1);
        to[n < 0 ? 0 : n] = 0;
        size_t len = strlen(top);
        if (strncmp(to, "../", 3) || !tl_file(to + 3) ||
            (realpath(tl_cat("%s/%s", dir, e->d_name), real) && (strncmp(real, top, len) || real[len] != '/')))
            out = cli_strdup(e->d_name);
    }
    closedir(d);
    return out;
}

/* The contents of name in tlasm_modules, its length in cli_read_size; NULL
   if it cannot be read. A link is read only if asked: one known to be a
   member's. */
static char *tl_read_at(int fd, const char *name, int follow) {
    int in = openat(fd, name, follow ? O_RDONLY : O_RDONLY | O_NOFOLLOW);
    FILE *f = in < 0 ? NULL : fdopen(in, "rb");
    if (!f) {
        if (in >= 0) close(in);
        return NULL;
    }
    return cli_read_stream(f);
}

/* Removes name, a file, a link or an empty directory; 0 on success. */
static int tl_remove_at(int fd, const char *name) {
    struct stat st;
    if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW)) return -1;
    return unlinkat(fd, name, S_ISDIR(st.st_mode) ? AT_REMOVEDIR : 0);
}

/* Stages text for name, of its mode, which a failure removes. */
static int tl_stage_at(int fd, const char *name, const char *text, size_t n) {
    char *tmp = tl_staged(name);
    unlinkat(fd, tmp, 0);
    int out = openat(fd, tmp, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0666);
    FILE *f = out < 0 ? NULL : fdopen(out, "wb");
    if (out >= 0 && !f) close(out);
    struct stat st;
    int ok = f && (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) || !S_ISREG(st.st_mode) || !fchmod(fileno(f), st.st_mode & 07777)) && fwrite(text, 1, n, f) == n;
    if (f && fclose(f)) ok = 0;
    if (!ok) {
        int why = errno;   /* the caller's to report */
        unlinkat(fd, tmp, 0);
        errno = why;
    }
    return ok;
}

/* Whether dir takes no symlink, so a member's file there is a copy. On
   Cygwin, too: it makes links that Windows' own programs cannot open. */
static int tl_no_links(int fd) {
#ifdef __CYGWIN__
    return (void)fd, 1;
#endif
    char *probe = tl_cat(".tlasm-link%ld", (long)getpid());
    if (symlinkat("x", fd, probe)) return 1;
    unlinkat(fd, probe, 0);
    return 0;
}

/* Whether tlasm_modules holds p's files as the lock has them, of its hash: a
   member's as links, a git package's as files. */
static int tl_holds(int fd, TlPackage p) {
    int same = fd >= 0;
    p.text = cli_calloc((size_t)p.nfiles, sizeof *p.text);
    for (int k = 0; same && k < p.nfiles; k++) {
        const char *name = tl_name(p.files[k]);
        int linked = p.path && tl_is_link(fd, name, tl_link_to(&p, p.files[k]));
        if (p.path) same = linked || (!tl_symlinked(fd, name) && tl_no_links(fd));
        else same = !tl_symlinked(fd, name);
        if (same && (p.text[k].s = tl_read_at(fd, name, linked))) p.text[k].n = cli_read_size;
        else same = 0;
    }
    char hash[72];
    if (same) tl_hash(&p, hash), same = !strcmp(hash, p.hash);
    return same;
}

/* tlasm_modules/.tlasm-installed: what syncs put there, as
   {"tlasm":1,"files":{NAME:[PROOF,...]}}, a file's PROOF its sha256 and a
   link's "link:TARGET". A link proves nothing, and nor does a record that
   cannot be read as this, which is told once. */
#define TL_RECORD ".tlasm-installed"

static int tl_utf8(const char *text, size_t n) {
    const unsigned char *p = (const unsigned char *)text, *end = p + n;
    while (p < end) {
        unsigned char c = *p++;
        int more = c < 0x80 ? 0 : c < 0xc2 ? -1 : c < 0xe0 ? 1 : c < 0xf0 ? 2 : c < 0xf5 ? 3 : -1;
        if (more < 0 || more > end - p) return 0;
        while (more--) if ((*p++ & 0xc0) != 0x80) return 0;
    }
    return 1;
}

static int tl_bad_record;   /* one was met, and told */

static CliJson *tl_record(int fd, const char *dir) {
    char *text = fd < 0 ? NULL : tl_read_at(fd, TL_RECORD, 0);
    if (!text) return tl_json('o');
    const char *end = strlen(text) == cli_read_size && tl_utf8(text, cli_read_size) ? json_valid(text, 0) : NULL, *p = text;
    CliJson *j = end && !end[strspn(end, " \t\r\n")] ? cli_json_parse(&p, 0) : NULL;
    CliJson *v = j && j->kind == 'o' ? cli_json_get(j, "tlasm") : NULL, *files = v ? cli_json_get(j, "files") : NULL;
    if (v && v->kind == 'n' && v->num == 1 && files && files->kind == 'o') return files;
    if (!tl_bad_record++) fprintf(stderr, "tlasm: %s/%s is not a record that tlasm can read: taken as none, so it proves no file tlasm's\n", dir, TL_RECORD);
    return tl_json('o');
}

/* The PROOF of what name is now, or NULL for what is no file or link. */
static char *tl_proof(int fd, const char *name) {
    struct stat st;
    char got[PATH_MAX], hex[65], *text;
    if (fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW)) return NULL;
    if (S_ISLNK(st.st_mode)) {
        ssize_t n = readlinkat(fd, name, got, sizeof got - 1);
        return n < 0 ? NULL : (got[n] = 0, tl_cat("link:%s", got));
    }
    if (!S_ISREG(st.st_mode) || !(text = tl_read_at(fd, name, 0))) return NULL;
    tl_sha256(text, cli_read_size, hex);
    return tl_cat("%s", hex);
}

static int tl_recorded(CliJson *record, const char *name, const char *proof) {
    CliJson *all = cli_json_get(record, name);
    for (int i = 0; proof && all && all->kind == 'a' && i < all->n; i++) if (all->v[i]->kind == 's' && !strcmp(all->v[i]->s, proof)) return 1;
    return 0;
}

/* Whether proof is new to the record, where it then is. */
static int tl_note(CliJson *record, const char *name, const char *proof) {
    if (tl_recorded(record, name, proof)) return 0;
    CliJson *all = cli_json_get(record, name);
    if (!all || all->kind != 'a') tl_set(record, name, all = tl_json('a'));
    tl_set(all, NULL, tl_string(proof));
    return 1;
}

static CliBuf tl_record_text(CliJson *files) {
    CliJson *out = tl_json('o'), *one = tl_json('n');
    one->num = 1;
    tl_set(out, "tlasm", one);
    tl_set(out, "files", files);
    CliBuf b = {0};
    tl_write(&b, out, 0);
    put_string(&b, "\n");
    return b;
}

/* The record a command ends with replaces the one there. It may fail to be
   written: what was there stays, which proves no more than is so. */
static void tl_end_record(int fd, const char *dir, CliJson *files) {
    CliBuf b = tl_record_text(files);
    if (tl_stage_at(fd, TL_RECORD, b.s, b.n)) {
        if (!renameat(fd, tl_staged(TL_RECORD), fd, TL_RECORD)) return;
        int why = errno;
        unlinkat(fd, tl_staged(TL_RECORD), 0);
        errno = why;
    }
    fprintf(stderr, "tlasm: could not write %s/%s (%s): a later sync may keep files that the lock drops\n", dir, TL_RECORD, strerror(errno));
}

/* Whether lock ps shows that name is what tlasm put there: a member's link,
   or a file of a package all of whose files have the lock's hash. */
static int tl_locked_there(int fd, TlPackages ps, const char *name) {
    for (int i = 0; i < ps.n; i++)
        for (int k = 0; k < ps.v[i].nfiles; k++) {
            if (strcmp(tl_name(ps.v[i].files[k]), name)) continue;
            if (ps.v[i].path && tl_is_link(fd, name, tl_link_to(&ps.v[i], ps.v[i].files[k]))) return 1;
            if (tl_holds(fd, ps.v[i])) return 1;
        }
    return 0;
}

/* The files of tlasm_modules that are not of ps: those the record or the lock
   old show tlasm installed, as they are now, go (gone); the other modules and
   jars, and listed files, stay (kept). */
static void tl_strays(int fd, TlPackages ps, TlPackages old, CliJson *record, CliJson *gone, CliJson *kept) {
    DIR *d = fd < 0 ? NULL : tl_entries(fd);
    for (struct dirent *e; d && (e = readdir(d));) {
        const char *name = e->d_name;
        if (!strcmp(name, ".") || !strcmp(name, "..") || !strcmp(name, TL_RECORD) || tl_listed(ps, name)) continue;
        if (tl_recorded(record, name, tl_proof(fd, name)) || tl_locked_there(fd, old, name)) tl_set(gone, NULL, tl_string(name));
        else if (tl_ends(name, ".tla") || tl_ends(name, ".jar") || tl_listed(old, name) || cli_json_get(record, name)) tl_set(kept, NULL, tl_string(name));
    }
    if (d) closedir(d);
}

static void tl_tell_kept(const char *dir, CliJson *kept) {
    for (int i = 0; i < kept->n; i++) printf("tlasm: kept %s/%s, which is not in tlasm.lock: tlasm cannot show that it installed it\n", dir, kept->v[i]->s);
}

/* Whether tlasm_modules holds ps's files and none that a sync would remove.
   No, too, if it or a link in it leads elsewhere: tl_install refuses it. */
static int tl_installed(const char *dir, const char *root, TlPackages ps) {
    int fd = tl_open_modules(dir);
    if (fd < 0 && errno != ENOENT) return 0;
    if (fd >= 0 && tl_link_out(fd, dir, root)) return close(fd), 0;
    CliJson *gone = tl_json('a'), *kept = tl_json('a');
    tl_strays(fd, ps, ps, tl_record(fd, dir), gone, kept);
    int same = !gone->n;
    for (int i = 0; same && i < ps.n; i++) same = tl_holds(fd, ps.v[i]);
    if (fd >= 0) close(fd);
    return same;
}

/* Of a tlasm_modules just found to hold ps's files with the lock's hashes:
   adds them to the record, as what an older manyan installed is tlasm's too,
   and names the files that stay. */
static void tl_adopt(const char *dir, TlPackages ps) {
    int fd = tl_open_modules(dir);
    if (fd < 0) return;
    CliJson *record = tl_record(fd, dir), *gone = tl_json('a'), *kept = tl_json('a');
    int noted = 0;
    for (int i = 0; i < ps.n; i++)
        for (int k = 0; k < ps.v[i].nfiles; k++) {
            const char *name = tl_name(ps.v[i].files[k]), *proof = tl_proof(fd, name);
            if (proof) noted |= tl_note(record, name, proof);
        }
    if (noted || tl_bad_record) tl_end_record(fd, dir, record);   /* a bad one is replaced */
    tl_strays(fd, ps, ps, record, gone, kept);
    tl_tell_kept(dir, kept);
    close(fd);
}

/* What a change to tlasm_modules, held open at fd, has moved aside or put
   in place, to undo if it fails. */
typedef struct { const char *name; char *kept; } TlMove;   /* kept NULL: name was put in place */
typedef struct { int fd, n, made; TlMove *v; const char *aside; } TlMoves;

static void tl_moved(TlMoves *m, const char *name, char *kept) {
    m->v = cli_realloc(m->v, sizeof *m->v * (size_t)(m->n + 1));
    m->v[m->n++] = (TlMove){name, kept};
}

/* Moves what is at name, if anything, aside; 0 on an error. */
static int tl_aside(TlMoves *m, const char *name) {
    struct stat st;
    if (fstatat(m->fd, name, &st, AT_SYMLINK_NOFOLLOW)) return errno == ENOENT;
    if (!m->made && mkdirat(m->fd, m->aside, 0700)) return 0;
    m->made = 1;
    char *kept = tl_cat("%s/%d", m->aside, m->n);
    if (renameat(m->fd, name, m->fd, kept)) return 0;
    tl_moved(m, name, kept);
    return 1;
}

/* Renames what was staged for name to it; 0 on an error. */
static int tl_place(TlMoves *m, const char *name) {
    if (renameat(m->fd, tl_staged(name), m->fd, name)) return 0;
    tl_moved(m, name, NULL);
    return 1;
}

/* Ends a change: drops what was moved aside, or, to undo it, moves back. */
static void tl_end(TlMoves *m, int undo) {
    for (int i = m->n; i--;)
        if (!undo) { if (m->v[i].kept) tl_remove_at(m->fd, m->v[i].kept); }
        else if (m->v[i].kept) renameat(m->fd, m->v[i].kept, m->fd, m->v[i].name);
        else unlinkat(m->fd, m->v[i].name, 0);
    if (m->made) unlinkat(m->fd, m->aside, AT_REMOVEDIR);
}

/* Whether name is what a sync writes: in the project's root, where ps and
   old are NULL, its lock or manifest; in tlasm_modules, a module or a file
   either lock lists, or the record of what is installed. */
static int tl_writes(const char *name, const TlPackages *ps, const TlPackages *old) {
    if (!ps) return !strcmp(name, "tlasm.lock") || !strcmp(name, "tlasm.json");
    return !strcmp(name, TL_RECORD) || tl_ends(name, ".tla") || tl_listed(*ps, name) || tl_listed(*old, name);
}

/* Removes what a sync that was killed left in the directory held at fd
   (#1664): the file it had staged for a name it writes, and what it had
   moved aside, of a process no longer running. */
static void tl_sweep(int fd, const TlPackages *ps, const TlPackages *old) {
    DIR *d = tl_entries(fd);
    for (struct dirent *e; d && (e = readdir(d));) {
        const char *name = e->d_name, *pid = NULL, *at = name;
        int aside = ps && !strncmp(name, ".tlasm-old", 10);
        if (aside) pid = name + 10;
        else {
            while ((at = strstr(at, ".tmp"))) pid = (at += 4);
            if (!pid || !tl_writes(tl_cat("%.*s", (int)(pid - 4 - name), name), ps, old)) continue;
        }
        if (*pid < '1' || *pid > '9' || pid[strspn(pid, "0123456789")]) continue;
        if (!kill((pid_t)strtol(pid, NULL, 10), 0) || errno != ESRCH) continue;
        if (!aside) { unlinkat(fd, name, 0); continue; }
        int in = openat(fd, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW);
        DIR *kept = in < 0 ? NULL : tl_entries(in);
        for (struct dirent *f; kept && (f = readdir(kept));)
            if (strcmp(f->d_name, ".") && strcmp(f->d_name, "..")) unlinkat(in, f->d_name, 0);
        if (kept) closedir(kept);
        if (in >= 0) close(in);
        tl_remove_at(fd, name);
    }
    if (d) closedir(d);
}

/* A file a sync writes besides tlasm_modules: its new text and, to undo the
   write, its old; path NULL for none. */
typedef struct { const char *path; CliBuf text; char *had; size_t nhad; } TlWritten;

/* Makes tlasm_modules hold ps's files. A file the lock already pinned that had
   other contents is told. A file of no package goes only if tl_strays shows
   tlasm installed it. All the new files, and the nfiles of files, are written
   before one replaces an old, and what is replaced or removed is kept until
   every change is made: an error leaves all as it was (#1654). */
static void tl_install(const char *dir, const char *root, TlPackages ps, TlPackages old, int current, TlWritten *files, int nfiles) {
    if (mkdir(dir, 0777) && errno != EEXIST) tl_die("cannot make %s", dir);
    /* what is written and removed is the project's: never another
       directory's, through a link a repository holds (#1653) */
    int fd = tl_open_modules(dir);
    if (fd < 0) tl_die("%s is not a directory that tlasm can use: remove it, then run manyan -sync", dir);
    const char *out = tl_link_out(fd, dir, root);
    if (out) tl_die("%s/%s is a link out of the project: remove it, then run manyan -sync", dir, out);
    tl_sweep(fd, &ps, &old);
    for (int i = 0; i < ps.n; i++)
        for (int k = 0; k < ps.v[i].nfiles; k++) {
            const char *name = tl_name(ps.v[i].files[k]);
            struct stat st;
            if (!fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) && S_ISDIR(st.st_mode)) tl_die("cannot write %s/%s: it is a directory", dir, name);
        }
    CliJson *record = tl_record(fd, dir), *gone = tl_json('a'), *kept = tl_json('a'), *now = tl_json('o');
    tl_strays(fd, ps, old, record, gone, kept);   /* before any file changes */
    const char **staged = NULL;
    int nstaged = 0, noted = 0;
    for (int i = 0; i < ps.n; i++)
        for (int k = 0; k < ps.v[i].nfiles; k++) {
            const char *name = tl_name(ps.v[i].files[k]);
            char *path = tl_cat("%s/%s", dir, name);
            CliBuf *text = &ps.v[i].text[k];
            const char *target = ps.v[i].path ? tl_link_to(&ps.v[i], ps.v[i].files[k]) : NULL;
            int copy = target && tl_no_links(fd);
            char hex[65];
            tl_sha256(text->s, text->n, hex);
            const char *proof = target && !copy ? tl_cat("link:%s", target) : tl_cat("%s", hex);
            noted |= tl_note(record, name, proof);
            tl_note(now, name, proof);
            /* to be written though it reads as written: what is there goes first */
            int renamed = 0;
            for (int r = 0; r < gone->n && !renamed; r++) renamed = tl_recased(ps, gone->v[r]->s) && !strcasecmp(gone->v[r]->s, name);
            if (!renamed && target && tl_is_link(fd, name, target)) continue;
            int linked = tl_symlinked(fd, name);
            char *had = linked ? NULL : tl_read_at(fd, name, 0);
            int same = had && cli_read_size == text->n && !memcmp(had, text->s, text->n);
            if (!renamed && same && (!target || copy)) continue;
            if (current && had && !same) printf("tlasm: restored %s, which did not match tlasm.lock\n", path);
            if (copy) printf("tlasm: copied tlasm_modules/%s, as this system makes no symlink: run manyan -sync after editing %s\n", name, ps.v[i].path);
            struct stat st;
            /* a file no rename can replace; one named as a module was seen to above */
            int taken = !fstatat(fd, name, &st, AT_SYMLINK_NOFOLLOW) && S_ISDIR(st.st_mode);
            if (target && !copy) unlinkat(fd, tl_staged(name), 0);
            if (taken || (target && !copy ? symlinkat(target, fd, tl_staged(name)) != 0 : !tl_stage_at(fd, name, text->s, text->n))) {
                while (nstaged) unlinkat(fd, tl_staged(staged[--nstaged]), 0);
                tl_die("cannot write %s", path);
            }
            staged = cli_realloc(staged, sizeof *staged * (size_t)(nstaged + 1));
            staged[nstaged++] = name;
        }
    for (int i = 0; i < nfiles; i++) {
        TlWritten *f = &files[i];
        if (!f->path) continue;
        f->path = tl_through(f->path);
        f->had = cli_read_file(f->path), f->nhad = f->had ? cli_read_size : 0;
        int unread = !f->had && errno != ENOENT;   /* an undo would take it for none */
        if (!unread && tl_stage(f->path, f->text.s, f->text.n)) continue;
        while (nstaged) unlinkat(fd, tl_staged(staged[--nstaged]), 0);
        while (i--) if (files[i].path) remove(tl_staged(files[i].path));
        tl_die("cannot %s %s", unread ? "read" : "write", f->path);
    }
    struct stat at;
    /* the record, of the old files and the new; a failure to write it does not fail a sync: tl_end_record tells */
    if (noted && (fstatat(fd, TL_RECORD, &at, AT_SYMLINK_NOFOLLOW) || !S_ISDIR(at.st_mode))) {
        CliBuf b = tl_record_text(record);
        if (tl_stage_at(fd, TL_RECORD, b.s, b.n)) {
            staged = cli_realloc(staged, sizeof *staged * (size_t)(nstaged + 1));
            staged[nstaged++] = TL_RECORD;
        }
    }
    TlMoves m = {.fd = fd, .aside = tl_cat(".tlasm-old%ld", (long)getpid())};
    const char *failed = NULL, *what = "write";
    /* A stray whose name a new file takes in another case goes before the
       renames: where case is ignored the new one would keep its name, and
       removing it afterwards would remove the new one (#1690). */
    for (int i = 0; !failed && i < gone->n; i++)
        if (tl_recased(ps, gone->v[i]->s) && !tl_aside(&m, gone->v[i]->s)) failed = gone->v[i]->s, what = "remove";
    /* the record is the last staged, and so the first placed */
    for (int i = nstaged - 1; !failed && i >= 0; i--)
        if (!tl_aside(&m, staged[i]) || !tl_place(&m, staged[i])) failed = staged[i];
    for (int i = 0; !failed && i < gone->n; i++)
        if (!tl_recased(ps, gone->v[i]->s) && !tl_aside(&m, gone->v[i]->s)) failed = gone->v[i]->s, what = "remove";
    if (failed) failed = tl_cat("%s/%s", dir, failed);
    int written = 0;
    for (; !failed && written < nfiles; written++)
        if (files[written].path && rename(tl_staged(files[written].path), files[written].path)) failed = files[written].path;
    if (failed) {
        int error = errno;
        /* the files written before the one that failed, as they were */
        for (int i = 0; i < written - 1; i++)
            if (files[i].path && files[i].had) tl_save(files[i].path, files[i].had, files[i].nhad);
            else if (files[i].path) remove(files[i].path);
        tl_end(&m, 1);
        for (int i = 0; i < nstaged; i++) unlinkat(fd, tl_staged(staged[i]), 0);
        for (int i = 0; i < nfiles; i++) if (files[i].path) remove(tl_staged(files[i].path));
        tl_die("cannot %s %s: %s", what, failed, strerror(error));
    }
    tl_end(&m, 0);
    for (int i = 0; i < gone->n; i++) {
        const char *name = gone->v[i]->s;
        if (current || !tl_listed(old, name)) printf("tlasm: removed %s/%s, which is not in tlasm.lock\n", dir, name);
    }
    tl_tell_kept(dir, kept);
    for (int i = 0; i < kept->n; i++) {   /* a file the user edited and may put back */
        CliJson *had = cli_json_get(record, kept->v[i]->s);
        if (had) tl_set(now, kept->v[i]->s, had);
    }
    tl_end_record(fd, dir, now);
    close(fd);
}

/* A line of what a new lock adds or drops. */
static void tl_change(char sign, const TlPackage *p, TlPackages other) {
    for (int i = 0; i < other.n; i++) if (!strcmp(other.v[i].name, p->name) && !strcmp(other.v[i].commit, p->commit)) return;
    if (p->path) printf(" %c %s %s\n", sign, p->name, p->path);
    else printf(" %c %s %.*s\n", sign, p->name, p->tag ? 64 : 12, p->tag ? p->tag : p->commit);
}

/* The manifest's table of this key, empty if it has none. */
static CliJson *tl_table(CliJson *manifest, const char *key) {
    CliJson *t = cli_json_get(manifest, key);
    return t ? t : tl_json('o');
}

/* A lock's "members": what each member requires, of those that require. */
static CliJson *tl_member_requires(const TlWorkspace *w) {
    CliJson *all = tl_json('o');
    for (int i = 1; i < w->n; i++) {
        CliJson *deps = cli_json_get(w->v[i].manifest, "dependencies"), *dev = cli_json_get(w->v[i].manifest, "devDependencies");
        if (!(deps && deps->n) && !(dev && dev->n)) continue;
        CliJson *e = tl_json('o');
        if (deps && deps->n) tl_set(e, "requires", deps);
        if (dev && dev->n) tl_set(e, "devRequires", dev);
        tl_set(all, w->v[i].rel, e);
    }
    return all;
}

/* Whether lock is of the manifests' dependencies and devDependencies. */
static int tl_current(CliJson *lock, const TlWorkspace *w) {
    CliJson *version = cli_json_get(lock, "tlasm");
    return version && version->num == (w->workspace ? 2 : 1) &&
           tl_same(cli_json_get(lock, "requires"), tl_table(w->v[0].manifest, "dependencies")) &&
           tl_same(tl_table(lock, "devRequires"), tl_table(w->v[0].manifest, "devDependencies")) &&
           tl_same(tl_table(lock, "members"), tl_member_requires(w));
}

/* The "modules" the first requirement of name that has one gives. */
static CliJson *tl_given(const TlWorkspace *w, const char *name) {
    for (int i = 0; i < w->n; i++)
        for (int dev = 0; dev < 2; dev++) {
            CliJson *files = cli_json_get(cli_json_get(cli_json_get(w->v[i].manifest, dev ? "devDependencies" : "dependencies"), name), "modules");
            if (files) return files;
        }
    return NULL;
}

/* Whether the lock's members are as their directories now are. */
static int tl_paths_current(const TlWorkspace *w, TlPackages ps) {
    for (int i = 0; i < ps.n; i++) {
        TlPackage *p = &ps.v[i];
        if (!p->path) continue;
        int m = 0;
        while (m < w->n && strcmp(*w->v[m].rel ? w->v[m].rel : ".", p->path)) m++;
        if (m == w->n) return 0;
        const char *v = cli_json_str(w->v[m].manifest, "version"), *name = cli_json_str(w->v[m].manifest, "name");
        if ((name && strcmp(name, p->name)) || !v != !p->version || (v && strcmp(v, p->version))) return 0;
        TlPackage q = {.name = p->name, .git = p->git, .commit = p->commit, .path = p->path, .dir = p->dir};
        tl_files(&q, tl_given(w, p->name));
        if (q.nfiles != p->nfiles) return 0;
        for (int k = 0; k < q.nfiles; k++) if (strcmp(q.files[k], p->files[k])) return 0;
        tl_read_blobs(&q);
        char hash[72];
        tl_hash(&q, hash);
        if (strcmp(hash, p->hash)) return 0;
    }
    return 1;
}

/* Gives to what from holds that is none of the members a client knows, named
   in known, between spaces (F2). */
static void tl_keep_unknown(CliJson *to, CliJson *from, const char *known) {
    for (int i = 0; from && from->kind == 'o' && i < from->n; i++) {
        CliJson *key = from->keys[i];
        if ((int)strlen(key->s) == key->n && !strchr(key->s, ' ') && strstr(known, tl_cat(" %s ", key->s))) continue;
        to->v = cli_realloc(to->v, sizeof *to->v * (size_t)(to->n + 1));
        to->keys = cli_realloc(to->keys, sizeof *to->keys * (size_t)(to->n + 1));
        to->keys[to->n] = key, to->v[to->n++] = from->v[i];
    }
}

/* docs/tlasm.md, Commands: writes the lock if it is not of the manifest's
   dependencies (never if frozen, an error if locked), then, to install,
   makes tlasm_modules match it; and the manifest, if edited. */
#if FORKS
static int bk_recorded(CliJson *pins, CliJson *lock);
static CliJson *bk_old_lock(CliJson *pins, CliJson *lock);
static CliJson *bk_pins_of(CliJson *pins, CliJson *lock);
static CliJson *bk_sync(const char *root, CliJson *pins, CliJson *was, int install, int strict);
#endif

static void tl_sync(const TlWorkspace *w, const char *edited, CliJson *manifest, int install, int locked, int frozen) {
    const char *root = w->root;
    char *lock_path = tl_cat("%stlasm.lock", root), *dir = tl_cat("%stlasm_modules", root);
    char *text = tl_read_manifest(lock_path);
    CliJson *lock = text ? tl_parse(text, lock_path) : NULL;
    CliJson *deps = tl_table(w->v[0].manifest, "dependencies"), *dev = tl_table(w->v[0].manifest, "devDependencies");
    TlPackages old = tl_locked(lock, root);
    int at = open(*root ? root : ".", O_RDONLY | O_DIRECTORY);
    if (at >= 0) tl_sweep(at, NULL, NULL), close(at);
    /* one emptied would remove every module, and no requirement says which (#1675) */
    for (int m = 0; frozen && lock && !old.n && m < 2 * w->n; m++)
        if (tl_table(w->v[m / 2].manifest, m % 2 ? "devDependencies" : "dependencies")->n)
            tl_die("tlasm.lock has no package, though tlasm.json requires some; run manyan -sync");
    int current = lock && (frozen || (tl_current(lock, w) && tl_paths_current(w, old)));
    if (frozen && !lock) tl_die("there is no tlasm.lock; run manyan -lock");
    /* a lock is committed as a manifest is: one it is installed from names a
       file:// package only where the manifest has a file:// dependency, the
       one way to reach one */
    int local = 0;
    for (int m = 0; m < 2 * w->n; m++) {
        CliJson *t = cli_json_get(w->v[m / 2].manifest, m % 2 ? "devDependencies" : "dependencies");
        for (int i = 0; t && t->kind == 'o' && i < t->n; i++) local |= cli_json_str(t->v[i], "git") && !strncmp(cli_json_str(t->v[i], "git"), "file://", 7);
    }
    for (int i = 0; current && !local && i < old.n; i++)
        if (!strncmp(old.v[i].git, "file://", 7)) tl_die("tlasm.lock: %s is a file:// package, which tlasm.json has no way to reach", old.v[i].name);
    /* the root's pins: -locked and -frozen install what the lock records, and
       a pin it has no entry of, as one made before it recorded them, is not
       installed and reads as before */
    CliJson *pins = cli_json_get(w->v[0].manifest, "backends"), *was = cli_json_get(lock, "backends"), *backends = was;
    int stale = 0;
#if FORKS
    was = backends = bk_old_lock(pins, was);
    CliJson *all = cli_json_get(lock, "backends");
    int old_lock = all && was != all;   /* with entries of 0.39.0's, which may lack a pin */
    stale = !frozen && !bk_recorded(locked && (!was || old_lock) ? bk_pins_of(pins, was) : pins, was);
#endif
    if (locked && (!current || stale)) tl_die(lock ? "tlasm.lock is out of date with tlasm.json; run manyan -lock" : "there is no tlasm.lock; run manyan -lock");
    for (int i = 0; locked && pins && pins->kind == 'o' && i < pins->n; i++)
        if (!cli_json_get(was, pins->keys[i]->s)) fprintf(stderr, "manyan: tlasm.lock does not record the pin of %s; run `manyan -sync` to record it\n", pins->keys[i]->s);
    /* -frozen is of the members as they are: a copy of one may be behind */
    if (current && (!install || (tl_installed(dir, root, old) && (!frozen || tl_paths_current(w, old))))) {
        int modules = tl_open_modules(dir);
        if (modules >= 0) tl_sweep(modules, &old, &old), close(modules);
#if FORKS
        backends = bk_sync(root, locked || frozen ? was : pins, was, install, locked || frozen);
#endif
        if (stale) {
            if (backends) tl_set(lock, "backends", backends);
            else tl_unset(lock, "backends");
            tl_save_json(lock_path, lock);
        }
        if (edited) tl_save_json(edited, manifest);
        if (install) {
            tl_adopt(dir, old);
            printf("tlasm: %d package%s up to date\n", old.n, old.n == 1 ? "" : "s");
        }
        else printf("tlasm: tlasm.lock is up to date\n");
        return;
    }
    TlPackages ps = current ? old : tl_resolve(w);
    for (int i = 0; i < ps.n; i++) {
        TlPackage *p = &ps.v[i];
        for (int k = 0; !current && k < old.n; k++)
            if (p->tag && old.v[k].tag && !strcmp(p->tag, old.v[k].tag) && !strcmp(tl_source(p->git), tl_source(old.v[k].git)) && strcmp(p->commit, old.v[k].commit))
                tl_die("%s: tag %s of %s moved from %s to %s; to take it, delete tlasm.lock and run manyan -sync", p->name, p->tag, p->git, old.v[k].commit, p->commit);
        tl_read_blobs(p);
        char hash[72];
        tl_hash(p, hash);
        if (current && p->path && strcmp(hash, p->hash)) tl_die("%s: the files of %s do not have tlasm.lock's hash %s, but %s", p->name, p->path, p->hash, hash);
        if (current && strcmp(hash, p->hash)) tl_die("%s: the files of %s at %s do not have tlasm.lock's hash %s, but %s", p->name, p->git, p->commit, p->hash, hash);
        strcpy(p->hash, hash);
        /* one file name each, on a file system that ignores case too */
        for (int k = 0; k <= i; k++)
            for (int a = 0; a < p->nfiles; a++)
                for (int b = 0; b < (k < i ? ps.v[k].nfiles : a); b++) {
                    const char *file = tl_name(p->files[a]);
                    if (strcasecmp(file, tl_name(ps.v[k].files[b]))) continue;
                    if (k == i) tl_die("%s gives %s twice", p->name, file);
                    tl_die("%s and %s both give module file %s", ps.v[k].name, p->name, file);
                }
    }
#if FORKS
    backends = bk_sync(root, locked || frozen ? was : pins, was, install, locked || frozen);
#endif
    TlWritten files[2] = {{0}};   /* the lock and the manifest */
    if (current && stale) {   /* a current lock gains the pins it lacked, with the rest of the change */
        if (backends) tl_set(lock, "backends", backends);
        else tl_unset(lock, "backends");
        files[0].path = lock_path, files[0].text = tl_json_text(lock);
    }
    if (!current) {
        CliJson *out = tl_json('o'), *packages = tl_json('o'), *one = tl_json('n');
        one->num = w->workspace ? 2 : 1;
        tl_set(out, "tlasm", one);
        tl_set(out, "requires", deps);
        if (dev->n) tl_set(out, "devRequires", dev);
        CliJson *members = tl_member_requires(w);
        if (members->n) tl_set(out, "members", members);
        tl_set(out, "packages", packages);
        if (backends) tl_set(out, "backends", backends);
        for (int i = 0; i < ps.n; i++) {
            TlPackage *p = &ps.v[i];
            CliJson *j = tl_json('o'), *files = tl_json('a');
            for (int k = 0; k < p->nfiles; k++) tl_set(files, NULL, tl_string(p->files[k]));
            if (p->path) {
                tl_set(j, "path", tl_string(p->path));
                if (p->version) tl_set(j, "version", tl_string(p->version));
            } else {
                tl_set(j, "git", tl_string(p->git));
                tl_set(j, "commit", tl_string(p->commit));
                if (p->tag) tl_set(j, "tag", tl_string(p->tag));
            }
            tl_set(j, "files", files);
            tl_set(j, "hash", tl_string(p->hash));
            tl_keep_unknown(j, cli_json_get(cli_json_get(lock, "packages"), p->name), " git commit tag files hash path version ");
            tl_set(packages, p->name, j);
        }
        tl_keep_unknown(out, lock, " tlasm requires devRequires members packages backends ");
        files[0].path = lock_path, files[0].text = tl_json_text(out);
    }
    if (edited) files[1].path = edited, files[1].text = tl_json_text(manifest);
    if (install) tl_install(dir, root, ps, old, current, files, 2);
    else
        for (int i = 0; i < 2; i++) if (files[i].path) tl_save(files[i].path, files[i].text.s, files[i].text.n);
    printf("tlasm: %s %d package%s\n", install ? "installed" : "locked", ps.n, ps.n == 1 ? "" : "s");
    for (int i = 0; !current && i < old.n; i++) tl_change('-', &old.v[i], ps);
    /* what the lock gains, or all of a current one's, as it is installed */
    for (int i = 0; i < ps.n; i++) tl_change('+', &ps.v[i], current ? (TlPackages){0} : old);
}
/* The dependency -add writes for url, at tag if given: a version tag's
   range, another tag, or a commit; and its name, the package's own or the
   URL's last part. */
static CliJson *tl_new_dependency(const char *url, const char *tag, const char **name) {
    if (!tl_url(url, 1)) tl_die("not an https://, ssh://, file:// or user@host:path URL: %s", url);
    TlRepo *r = tl_repo(url);
    CliJson *d = tl_json('o');
    tl_set(d, "git", tl_string(url));
    char *commit = NULL, *found = NULL, *t, *c;
    long long v[3], best[3];
    size_t len = tag ? strlen(tag) : 0;
    if (tag && (len == 40 || len == 64) && strspn(tag, "0123456789abcdef") == len) commit = cli_strdup(tag), tag = NULL;
    else if (tag) {
        if (!(commit = tl_tag_commit(r, tag))) tl_die("no tag %s in %s", tag, url);
        found = cli_strdup(tag);
    } else
        for (const char *at = tl_tags(r); tl_next_tag(&at, &t, &c);)
            if (tl_version(t, v) && (!found || tl_compare(v, best) > 0)) found = t, commit = c, memcpy(best, v, sizeof v);
    if (!commit) {
        commit = tl_head(r);
    }
    if (found && tl_version(found, v)) {
        const char *digits = found + (*found == 'v');
        tl_set(d, "version", tl_string(tl_cat("%s%s", strchr(digits, '.') && strchr(strchr(digits, '.') + 1, '.') ? "^" : ">=", digits)));
    } else if (found) tl_set(d, "tag", tl_string(found));
    else tl_set(d, "commit", tl_string(commit));
    *name = cli_json_str(tl_manifest(r, commit), "name");
    if (!*name) {
        char *u = cli_strdup(url);
        size_t n = strlen(u);
        while (n && u[n - 1] == '/') u[--n] = 0;
        if (n > 4 && !strcmp(u + n - 4, ".git")) u[n - 4] = 0;
        char *p = u + strlen(u);
        while (p > u && p[-1] != '/' && p[-1] != ':') p--;
        *name = p;
    }
    return d;
}
/* The path from the directory from to to, both from the workspace's root. */
static char *tl_relative(const char *from, const char *to) {
    size_t common = 0;
    for (size_t i = 0;; i++) {
        if ((!from[i] || from[i] == '/') && (!to[i] || to[i] == '/')) common = i;
        if (!from[i] || from[i] != to[i]) break;
    }
    CliBuf b = {0};
    put_string(&b, "");
    for (const char *p = from + common; *p;) {
        if (*p == '/') { p++; continue; }
        put_string(&b, "../");
        p += strcspn(p, "/");
    }
    const char *rest = to + common;
    put_string(&b, rest + (*rest == '/'));
    if (b.n && b.s[b.n - 1] == '/') b.s[--b.n] = 0;
    return b.n ? b.s : ".";
}

/* The dependency -add writes, from the member cur, for the member at the
   directory dir; and its name. */
static CliJson *tl_new_path_dependency(const TlWorkspace *w, int cur, const char *dir, const char **name) {
    if (!w->workspace) tl_die("%s: a path dependency needs a workspace that lists both", dir);
    int i = tl_member_at(w, dir);
    if (i < 0) tl_die("%s is not a member of the workspace", dir);
    *name = cli_json_str(w->v[i].manifest, "name");
    if (!*name && *w->v[i].rel) *name = tl_name(w->v[i].rel);
    if (!*name) tl_die("%s: the workspace's root needs a \"name\" to be a dependency", dir);
    CliJson *d = tl_json('o');
    tl_set(d, "path", tl_string(tl_relative(w->v[cur].rel, w->v[i].rel)));
    const char *v = cli_json_str(w->v[i].manifest, "version");
    long long x[3];
    if (v && tl_version(v, x)) {
        const char *digits = v + (*v == 'v');
        tl_set(d, "version", tl_string(tl_cat("%s%s", strchr(digits, '.') && strchr(strchr(digits, '.') + 1, '.') ? "^" : ">=", digits)));
    }
    return d;
}

/* A model of the manifest's "models", checked: its files, the status its
   result is, and its options. */
typedef struct { const char *spec; char *config; int status; CliJson *options; } TlModel;

static const struct { const char *result; int status; } TL_RESULTS[] = {
    {"success", MANYAN_OK}, {"assumption failure", MANYAN_VIOLATION_ASSUMPTION}, {"deadlock failure", MANYAN_VIOLATION_DEADLOCK},
    {"safety failure", MANYAN_VIOLATION_SAFETY}, {"liveness failure", MANYAN_VIOLATION_LIVENESS}};

/* A decimal number, at least 1. */
static int tl_count(const char *s) { return *s >= '1' && *s <= '9' && !s[strspn(s, "0123456789")]; }

/* Entry i of "models", or an error that names it. Its options are only those
   that write no file and give the spec no access to the machine. */
static TlModel tl_model(const char *root, const char *in, CliJson *m, int i) {
    const char *spec = m->kind == 'o' ? cli_json_str(m, "spec") : NULL;
    struct stat st;
    if (!spec || !tl_module_file(spec)) tl_die("%stlasm.json: models[%d]: \"spec\" is not the path of a module", in, i);
    TlModel t = {.spec = spec, .options = cli_json_get(m, "options")};
    CliJson *config = cli_json_get(m, "config");
    if (config && (config->kind != 's' || !tl_file(config->s))) tl_die("%stlasm.json: models[%d]: \"config\" is not a path in the package", in, i);
    t.config = config ? config->s : tl_cat("%.*s.cfg", (int)strlen(spec) - 4, spec);
    const char *files[] = {spec, t.config};
    for (int k = 0; k < 2; k++)
        if (lstat(tl_cat("%s%s", root, files[k]), &st) || !S_ISREG(st.st_mode)) tl_die("%stlasm.json: models[%d]: there is no file %s", in, i, files[k]);
    CliJson *result = cli_json_get(m, "result");
    const char *is = !result ? "success" : result->kind == 's' ? result->s : "";
    t.status = -1;
    for (size_t k = 0; k < sizeof TL_RESULTS / sizeof *TL_RESULTS; k++)
        if (!strcmp(is, TL_RESULTS[k].result)) t.status = TL_RESULTS[k].status;
    if (t.status < 0) tl_die("%stlasm.json: models[%d]: \"result\" is not one of success, assumption failure, deadlock failure, safety failure or liveness failure", in, i);
    CliJson *o = t.options;
    if (o && o->kind != 'a') tl_die("%stlasm.json: models[%d]: \"options\" is not an array", in, i);
    for (int k = 0; o && k < o->n; k++) {
        const char *a = o->v[k]->kind == 's' ? o->v[k]->s : "", *next = k + 1 < o->n && o->v[k + 1]->kind == 's' ? o->v[k + 1]->s : "";
        if (!strcmp(a, "-deadlock")) continue;
        if ((!strcmp(a, "-workers") || !strcmp(a, "-depth")) && tl_count(next)) k++;
        else if (!strcmp(a, "-simulate") && !strncmp(next, "num=", 4) && tl_count(next + 4)) k++;
        else tl_die("%stlasm.json: models[%d]: the options are -deadlock, -workers N, -simulate num=N and -depth N, not %s", in, i, a);
    }
    return t;
}

/* manyan -test: checks each of the root package's models with this program,
   writing nothing, and compares what it gives with its "result". */
/* -DTLA-Library= of the package's own modules, at dir, after those of the
   user's JAVA_TOOL_OPTIONS: the directories of its manifest's "modules", else
   modules/, else its root (#1590). Models may lie elsewhere. */
static char *tl_library(const char *dir, CliJson *manifest) {
    const char *given = getenv("JAVA_TOOL_OPTIONS");
    given = given ? strstr(given, "-DTLA-Library=") : NULL;
    CliBuf b = {0};
    put_string(&b, "-DTLA-Library=");
    if (given) put(&b, given + 14, strcspn(given + 14, " \t\n")), put_string(&b, ":");
    CliJson *files = cli_json_get(manifest, "modules");
    int n = files && files->kind == 'a' ? files->n : 0;
    struct stat st;
    for (int i = 0; i < (n ? n : 1); i++) {
        char *path;
        if (n) {
            const char *file = files->v[i]->kind == 's' ? files->v[i]->s : "";
            if (!tl_module_file(file)) tl_die("%stlasm.json: not a module's path: %s", dir, file);
            const char *slash = strrchr(file, '/');
            path = tl_cat("%s%.*s", dir, slash ? (int)(slash - file) : 0, file);
        } else {
            path = tl_cat("%smodules", dir);
            if (stat(path, &st) || !S_ISDIR(st.st_mode)) path = tl_cat("%s", dir);
        }
        if (!*path) path = tl_cat(".");
        if (strchr(path, ':')) tl_die("TLA-Library cannot name a directory with a ':': %s", path);
        put_format(&b, "%s%s", i ? ":" : "", path);
    }
    return b.s;
}

static int tl_test(const TlWorkspace *w, int cur) {
    /* the models of the project it is run in; from a workspace's root, each
       member's too */
    int first = cur, last = cur ? cur : w->n - 1, total = 0;
    for (int i = first; i <= last; i++) {
        CliJson *models = cli_json_get(w->v[i].manifest, "models");
        if (models && models->kind == 'a') total += models->n;
        else if (models) total = -1;
        if (total < 0) break;
    }
    if (total <= 0) tl_die("tlasm.json: no \"models\" to test");
    char *text = tl_read_manifest(tl_cat("%stlasm.lock", w->root));
    int needs = 0;
    for (int m = 0; m < 2 * w->n; m++) needs |= tl_table(w->v[m / 2].manifest, m % 2 ? "devDependencies" : "dependencies")->n;
    if (text || needs) {
        if (!text) tl_die("there is no tlasm.lock; run manyan -sync");
        CliJson *lock = tl_parse(text, "tlasm.lock");
        TlPackages ps = tl_locked(lock, w->root);
        if (!tl_current(lock, w) || !tl_paths_current(w, ps)) tl_die("tlasm.lock is out of date with tlasm.json; run manyan -sync");
        if (!tl_installed(tl_cat("%stlasm_modules", w->root), w->root, ps)) tl_die("tlasm_modules does not match tlasm.lock; run manyan -sync");
    }
    TlModel *t = cli_calloc((size_t)total, sizeof *t);
    const char **dirs = cli_calloc((size_t)total, sizeof *dirs), **in = cli_calloc((size_t)total, sizeof *in);
    char **library = cli_calloc((size_t)total, sizeof *library);
    int n = 0;
    for (int i = first; i <= last; i++) {
        CliJson *models = cli_json_get(w->v[i].manifest, "models");
        for (int k = 0; models && k < models->n; k++, n++) {
            dirs[n] = tl_dir(w, w->v[i].rel), in[n] = i == cur ? "" : tl_cat("%s/", w->v[i].rel);
            t[n] = tl_model(dirs[n], in[n], models->v[k], k);
            library[n] = tl_library(dirs[n], w->v[i].manifest);
        }
    }
    char self[4096];
    cli_own_path(self, sizeof self);
    int failed = 0;
    for (int i = 0; i < total; i++) {
        int nopts = t[i].options ? t[i].options->n : 0, k = 0;
        char **argv = cli_calloc((size_t)nopts + 7, sizeof *argv);
        argv[k++] = self, argv[k++] = tl_cat("%s%s", dirs[i], t[i].spec), argv[k++] = "-noTE";
        argv[k++] = "-config", argv[k++] = tl_cat("%s%s", dirs[i], t[i].config);
        argv[k++] = library[i];
        for (int a = 0; a < nopts; a++) argv[k++] = t[i].options->v[a]->s;
        CliBuf out = {0};
        int status = run_program(argv, &out, 1);
        failed += status != t[i].status;
        const char *want = "", *got = NULL;
        for (size_t r = 0; r < sizeof TL_RESULTS / sizeof *TL_RESULTS; r++) {
            if (t[i].status == TL_RESULTS[r].status) want = TL_RESULTS[r].result;
            if (status == TL_RESULTS[r].status) got = TL_RESULTS[r].result;
        }
        if (status == t[i].status) printf("ok    %s%s %s%s: %s\n", in[i], t[i].spec, in[i], t[i].config, want);
        else printf("FAIL  %s%s %s%s: expected %s, got %s (exit %d)\n%.*s", in[i], t[i].spec, in[i], t[i].config, want, got ? got : "an error", status, (int)out.n, out.s ? out.s : "");
        /* a model's output may be a long trace: freed, for many models not to
           add up */
        cli_free(out.s), cli_free(argv);
    }
    printf("tlasm: %d model%s, %d failed\n", total, total == 1 ? "" : "s", failed);
    return failed ? MANYAN_ERROR : 0;
}
#endif

/* manyan -add URL[@TAG] or a member's DIR, -remove NAME, -lock [-locked] and -sync
   [-locked | -frozen], in the current directory's project. */

#if FORKS
/* One command at a time edits a project (#1650): a lock of its directory,
   which adds no file to it and ends with the process. A command that finds
   it held waits. Where a directory takes no lock, as over NFS, it goes on. */
static void tl_lock_project(const char *root) {
    int fd = open(*root ? root : ".", O_RDONLY | O_CLOEXEC);
    if (fd >= 0 && !flock(fd, LOCK_EX | LOCK_NB)) return;
    if (fd >= 0 && errno == EWOULDBLOCK) {
        fprintf(stderr, "tlasm: waiting for another command on this project\n");
        int r;
        while ((r = flock(fd, LOCK_EX)) && errno == EINTR) {}
        if (!r) return;
    }
    fprintf(stderr, "tlasm: cannot lock the project, so run no other command on it at once: %s\n", strerror(errno));
}
#endif

static int tlasm_command(int argc, char **argv) {
#if FORKS
    int add = !strcmp(argv[1], "-add"), removing = !strcmp(argv[1], "-remove"), sync = !strcmp(argv[1], "-sync");
    int test = !strcmp(argv[1], "-test"), to_dev = add && argc == 4 && !strcmp(argv[2], "-dev");
    int flag = !add && !removing && !test && argc == 3;
    int locked = flag && !strcmp(argv[2], "-locked"), frozen = flag && sync && !strcmp(argv[2], "-frozen");
    if (argc != 2 + (add || removing) + (locked || frozen) + to_dev) {
        fprintf(stderr, "usage: manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test\n");
        return MANYAN_ERROR;
    }
    /* for git: no transport that runs a command, and no repository of the
       caller's, as in a git hook */
    setenv("GIT_ALLOW_PROTOCOL", "file:https:ssh", 1);
    unsetenv("GIT_DIR"), unsetenv("GIT_WORK_TREE"), unsetenv("GIT_INDEX_FILE"), unsetenv("GIT_OBJECT_DIRECTORY");
    char *here = cli_tlasm_nearest("");
    if (!here && !add) tl_die("no tlasm.json here or above");
    if (!here) here = "";
    char *root = cli_tlasm_workspace(here, tl_peek), *path = tl_cat("%stlasm.json", here);
    if (!test) tl_lock_project(root);
    CliJson *top = tl_peek(root);
    TlWorkspace w = tl_workspace(root, top ? top : tl_parse("{\"tlasm\": 1}", path));
    int cur = tl_member_at(&w, here);
    if (cur < 0) tl_die("%s: not a member of the workspace above it", path);
    CliJson *manifest = w.v[cur].manifest;
    CliJson *deps = cli_json_get(manifest, "dependencies");
    if (!deps) deps = tl_json('o'), tl_set(manifest, "dependencies", deps);
    if (deps->kind != 'o') tl_die("%s: \"dependencies\" is not an object", path);
    CliJson *dev = cli_json_get(manifest, "devDependencies");
    if (to_dev && !dev) dev = tl_json('o'), tl_set(manifest, "devDependencies", dev);
    if (dev && dev->kind != 'o') tl_die("%s: \"devDependencies\" is not an object", path);
    if (add) {
        CliJson *table = to_dev ? dev : deps;
        /* an @ past the URL's host starts the tag */
        char *url = cli_strdup(argv[2 + to_dev]), *colon = strstr(url, "://");
        colon = colon ? strchr(colon + 3, '/') : strchr(url, ':');
        char *at = colon ? strchr(colon, '@') : NULL;
        const char *name, *given = argv[2 + to_dev];
        /* a directory, written as one, is a member to take by path */
        int dir = *given == '/' || !strcmp(given, ".") || !strcmp(given, "..") || !strncmp(given, "./", 2) || !strncmp(given, "../", 3);
        if (at && !dir) *at++ = 0;
        CliJson *d = dir ? tl_new_path_dependency(&w, cur, given, &name) : tl_new_dependency(url, at, &name), *files = cli_json_get(cli_json_get(table, name), "modules");
        if (dir && cli_json_get(manifest, "tlasm")->num != 2) {
            CliJson *two = tl_json('n');
            two->num = 2;
            tl_set(manifest, "tlasm", two);
        }
        if (files) tl_set(d, "modules", files);
        tl_keep_unknown(d, cli_json_get(table, name), " git path version tag commit modules ");
        tl_set(table, name, d);
    } else if (removing) {
        CliJson *table = deps;
        int name_length = (int)strlen(argv[2]), k = cli_json_index(table, argv[2], name_length);
        if (k == table->n && dev) table = dev, k = cli_json_index(table, argv[2], name_length);
        if (k == table->n) tl_die("%s: no dependency %s", path, argv[2]);
        table->n--;
        memmove(table->v + k, table->v + k + 1, sizeof *table->v * (size_t)(table->n - k));
        memmove(table->keys + k, table->keys + k + 1, sizeof *table->keys * (size_t)(table->n - k));
    }
    for (int i = 0; dev && i < dev->n; i++)
        if (cli_json_get(deps, dev->keys[i]->s)) tl_die("%s: %s is in both \"dependencies\" and \"devDependencies\"", path, dev->keys[i]->s);
    if (test) return tl_test(&w, cur);
    tl_sync(&w, add || removing ? path : NULL, manifest, strcmp(argv[1], "-lock") != 0, locked, frozen);
    return 0;
#else
    (void)argc;
    fprintf(stderr, "manyan: %s needs a build that can fork, which this one cannot: pip install manyan\n", argv[1]);
    return MANYAN_ERROR;
#endif
}

/* ---------------------------------------------------------------- backends */
/* manyan -backend NAME[@VERSION] ... runs another model checker from
   soasme/tlaplus-mc-standalone (docs/backends.md); -backend-list,
   -backend-install, -backend-remove and -backend-pin manage the ones kept in
   the user's data directory. A download is kept only after its SHA-256 matched
   the index's, and an install is a directory renamed into place whole: one
   without its installed.json is never run. */

#if FORKS
#define BK_RELEASES "https://github.com/soasme/tlaplus-mc-standalone/releases/download"
#define BK_INDEX "https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json"

/* A checker of the index (where: its URL) or an installed one (its directory). */
typedef struct { char *name, *version, *release, *sha, *where; CliJson *up; int exits_zero; } BkChecker;   /* up: an upstream's own file, its registry entry */
typedef struct { BkChecker *v; int n; char *release; int local; CliJson *all; } BkList;   /* all: an index's artifacts, every system's */

static _Noreturn void bk_die(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fputs("manyan: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(MANYAN_ERROR);
}

static const char *bk_target(void) {
#if defined(__APPLE__) && (defined(__aarch64__) || defined(__arm64__))
    return "macos-arm64";
#elif defined(__APPLE__) && defined(__x86_64__)
    return "macos-x86_64";
#elif defined(__linux__) && defined(__aarch64__)
    return "linux-arm64";
#elif defined(__linux__) && defined(__x86_64__)
    return "linux-x86_64";
#else
    bk_die("there are no prebuilt checkers for this system");
    return NULL;
#endif
}

/* Whether s is safe as a path component: a checker's name or a version. */
static int bk_word(const char *s) {
    if (!*s || *s == '.' || *s == '-') return 0;
    for (; *s; s++) if (!isalnum((unsigned char)*s) && !strchr("._+-", *s)) return 0;
    return 1;
}

/* path as an absolute one, from the working directory. */
static char *bk_abs(const char *path) {
    char here[PATH_MAX];
    if (*path == '/') return cli_strdup(path);
    if (!getcwd(here, sizeof here)) bk_die("cannot read the working directory");
    return tl_cat("%s/%s", here, path);
}

/* $MANYAN_HOME/backends, else under the user's data directory. */
static const char *bk_dir(void) {
    static char *dir;
    if (dir) return dir;
    const char *home = getenv("MANYAN_HOME"), *xdg = getenv("XDG_DATA_HOME"), *h = getenv("HOME");
    if (home && *home) dir = tl_cat("%s/backends", home);
    else if (xdg && *xdg) dir = tl_cat("%s/manyan/backends", xdg);
    else if (h && *h) dir = tl_cat(
#ifdef __APPLE__
        "%s/Library/Application Support/manyan/backends",
#else
        "%s/.local/share/manyan/backends",
#endif
        h);
    else bk_die("set MANYAN_HOME: there is no home directory");
    return dir = bk_abs(dir);   /* to tar, a name with a colon is on another host */
}

/* argv run, its standard output dropped and its errors shown; its status. */
static void bk_mkdirs(const char *path) {
    char *p = cli_strdup(path);
    for (char *s = p + 1; *s; s++)
        if (*s == '/') *s = 0, mkdir(p, 0777), *s = '/';
    if (mkdir(p, 0777) && errno != EEXIST) bk_die("cannot make %s", path);
}

static char *bk_made[4];
static int bk_nmade;
static void bk_sweep(void) { for (int i = 0; i < bk_nmade; i++) cli_remove(bk_made[i]); }

/* A new directory in where, removed as this process exits. */
static char *bk_scratch(const char *where) {
    if (!bk_nmade) atexit(bk_sweep), manyan_scratch_on_signal(bk_sweep);
    if (bk_nmade == 4) bk_die("too many scratch directories");
    char *d = tl_cat("%s/.tmp-XXXXXX", where);
    if (!mkdtemp(d)) bk_die("cannot make a directory in %s", where);
    return bk_made[bk_nmade++] = d;
}

static char *bk_tmp(void) {
    const char *t = getenv("TMPDIR");
    return bk_scratch(bk_abs(t && *t ? t : "/tmp"));
}

/* The registry being read, its credentials ("user:password" or NULL), and
   whether -backend-insecure was given. */
static const char *reg_base, *reg_auth;
static int reg_insecure;

/* "scheme://host[:port]" of url; a URL with a user in it is refused, unsaid. */
static char *reg_origin(const char *url) {
    const char *at = strstr(url, "://");
    if (!at) bk_die("a registry's URLs are absolute");
    const char *host = at + 3, *end = host + strcspn(host, "/?#");
    if (memchr(host, '@', (size_t)(end - host))) bk_die("a URL holds a user name: give credentials as docs/backend-registry.md says, not in a URL");
    return cli_strndup(url, (size_t)(end - url));
}

/* url's content in file; whether it was had. Only https; file:// too where the
   index came from one. Of a registry: http:// too, without credentials, and
   its credentials to its own scheme, host and port only. */
static int bk_try_fetch(const char *url, const char *file, int local) {
    if (!reg_base) {
        if (strncmp(url, "https://", 8) && !(local && !strncmp(url, "file://", 7))) bk_die("%s is not an https:// URL", url);
        return cli_fetch(url, file, local, NULL);
    }
    int http = !strncmp(url, "http://", 7);
    if (strncmp(url, "https://", 8) && !http && !(local && !strncmp(url, "file://", 7))) bk_die("%s is not an https:// URL", url);
    const char *auth = reg_auth && !strcmp(reg_origin(url), reg_origin(reg_base)) ? reg_auth : NULL;
    cli_no_netrc = 1, cli_http_ok = !strncmp(reg_base, "http://", 7);
    int had = cli_fetch(url, file, local, auth);
    cli_no_netrc = cli_http_ok = 0;
    return had;
}

static void bk_fetch(const char *url, const char *file, int local) {
    if (!bk_try_fetch(url, file, local)) bk_die("cannot download %s", url);
}

/* SHA-256 of the file. */
static void bk_sha_file(const char *path, char hex[65]) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st)) bk_die("cannot read %s", path);
    void *data = st.st_size ? mmap(NULL, (size_t)st.st_size, PROT_READ, MAP_PRIVATE, fd, 0) : (void *)"";
    if (data == MAP_FAILED) bk_die("cannot read %s", path);
    tl_sha256(data, (size_t)st.st_size, hex);
    if (st.st_size) munmap(data, (size_t)st.st_size);
    close(fd);
}

static const char *bk_releases(void) {
    const char *releases = getenv("MANYAN_BACKENDS_RELEASES");
    return releases && *releases ? releases : BK_RELEASES;
}

static const char *bk_index_url(const char *release) {
    const char *url = getenv("MANYAN_BACKENDS_INDEX");
    if (release) return tl_cat("%s/%s/index.json", bk_releases(), release);
    return url && *url ? url : BK_INDEX;
}

/* The scratch directory of what is read of the releases, one of the few a run has. */
static char *bk_read_scratch;
static const char *bk_read_dir(void) {
    if (!bk_read_scratch) bk_read_scratch = bk_tmp();
    return bk_read_scratch;
}

/* Whether a build's entry, or the install of it, says it exits 0 where it
   finds a violation: TLC 1.5.6 and 1.5.7. */
static int bk_exits_zero(CliJson *entry) {
    CliJson *code = cli_json_get(entry, "violation_exit_code");
    return code && code->kind == 'n' && !code->num;
}

static void bk_warn_exit(const BkChecker *c) {
    if (c->exits_zero) fprintf(stderr, "manyan: %s %s exits 0 even on a violation: read the verdict from its output\n", c->name, c->version);
}

/* The index of the target's checkers: the latest release's, or release's, which
   a pin names for a version later releases no longer have. With no release in
   the list where need is 0 and it cannot be had. */
static BkList bk_index_if(const char *release, int need) {
    const char *url = bk_index_url(release);
    char *file = tl_cat("%s/index.json", bk_read_dir());
    BkList l = {0};
    l.local = !strncmp(url, "file://", 7);
    if (need) bk_fetch(url, file, l.local);
    else if (!bk_try_fetch(url, file, l.local)) return l;
    const char *p = cli_read_file(file);
    CliJson *j = p ? cli_json_parse(&p, 0) : NULL, *a = cli_json_get(j, "artifacts");
    if (!j || !a || a->kind != 'a' || !cli_json_str(j, "release")) bk_die("%s is not a release index", url);
    l.release = cli_strdup(cli_json_str(j, "release"));
    if (!bk_word(l.release)) bk_die("%s has a bad release", url);   /* written into installed.json and a pin */
    l.all = a;
    for (int i = 0; i < a->n; i++) {
        CliJson *e = a->v[i];
        const char *c = cli_json_str(e, "checker"), *v = cli_json_str(e, "version"), *t = cli_json_str(e, "target"), *u = cli_json_str(e, "url"), *s = cli_json_str(e, "sha256");
        if (!c || !v || !t || !u || !s) bk_die("%s has an entry with no checker, version, target, url or sha256", url);
        if (strcmp(t, bk_target())) continue;
        if (!bk_word(c) || !bk_word(v) || strlen(s) != 64 || strspn(s, "0123456789abcdef") != 64) bk_die("%s has a bad entry for %s", url, c);
        l.v = cli_realloc(l.v, sizeof *l.v * (size_t)(l.n + 1));
        l.v[l.n++] = (BkChecker){cli_strdup(c), cli_strdup(v), l.release, cli_strdup(s), cli_strdup(u), NULL, bk_exits_zero(e)};
    }
    return l;
}

static BkList bk_index(const char *release) { return bk_index_if(release, 1); }

static BkChecker *bk_find(BkList *l, const char *name, const char *version) {
    for (int i = 0; i < l->n; i++) if (!strcmp(l->v[i].name, name) && (!version || !strcmp(l->v[i].version, version))) return &l->v[i];
    return NULL;
}

static char *bk_where(const char *name, const char *version) { return tl_cat("%s/%s/%s-%s", bk_dir(), name, version, bk_target()); }

/* The installed checkers, the one released last first; name, if given, only. */
static BkList bk_installed(const char *name) {
    BkList l = {0};
    DIR *top = opendir(bk_dir());
    char target[64];
    snprintf(target, sizeof target, "-%s", bk_target());
    for (struct dirent *t; top && (t = readdir(top));) {
        if (t->d_name[0] == '.' || (name && strcmp(name, t->d_name))) continue;
        DIR *d = opendir(tl_cat("%s/%s", bk_dir(), t->d_name));
        for (struct dirent *e; d && (e = readdir(d));) {
            size_t n = strlen(e->d_name), m = strlen(target);
            if (n <= m || strcmp(e->d_name + n - m, target)) continue;
            char *dir = tl_cat("%s/%s/%s", bk_dir(), t->d_name, e->d_name), *text = cli_read_file(tl_cat("%s/installed.json", dir));
            const char *p = text;
            CliJson *j = text ? cli_json_parse(&p, 0) : NULL;
            if (!j || !cli_json_str(j, "checker") || !cli_json_str(j, "version") || !cli_json_str(j, "release") || !cli_json_str(j, "sha256") || strcmp(cli_json_str(j, "checker"), t->d_name)) continue;
            l.v = cli_realloc(l.v, sizeof *l.v * (size_t)(l.n + 1));
            l.v[l.n++] = (BkChecker){cli_strdup(cli_json_str(j, "checker")), cli_strdup(cli_json_str(j, "version")), cli_strdup(cli_json_str(j, "release")), cli_strdup(cli_json_str(j, "sha256")), dir, NULL, bk_exits_zero(j)};
        }
        if (d) closedir(d);
    }
    if (top) closedir(top);
    for (int i = 1; i < l.n; i++)   /* by release, newest first */
        for (int k = i; k > 0; k--) {
            long long a[3], b[3];
            tl_version(l.v[k - 1].release, a), tl_version(l.v[k].release, b);
            if (tl_compare(a, b) >= 0) break;
            BkChecker x = l.v[k];
            l.v[k] = l.v[k - 1], l.v[k - 1] = x;
        }
    return l;
}

#ifdef MANYAN_DEPS
/* Whether the archive unpacked at dir, which left nothing outside it, is its
   one directory, name/. */
static void bk_check_top(const char *dir, const char *name) {
    DIR *d = opendir(dir);
    if (!d) bk_die("cannot read %s", dir);
    for (struct dirent *e; (e = readdir(d));)
        if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..") && strcmp(e->d_name, name))
            bk_die("the archive of %s has %s outside of %s/; nothing installed", name, e->d_name, name);
    closedir(d);
}
#else
/* Whether the archive's entries are all inside its one directory, name/; with
   no top, all inside where it is unpacked. */
static void bk_check_entries(const char *archive, const char *name, int top) {
    CliBuf b = {0};
    if (run_program((char *[]){"tar", "-tzf", (char *)archive, NULL}, &b, -1)) bk_die("cannot read the archive of %s", name);
    put(&b, "", 1);
    size_t len = strlen(name);
    for (char *line = b.s, *next; *line; line = next) {
        next = line + strcspn(line, "\n");
        if (*next) *next++ = 0;
        int ok = top ? !strncmp(line, name, len) && (!line[len] || line[len] == '/') : *line != '/';
        for (char *c = line; ok && *c; c = strchr(c, '/') ? strchr(c, '/') + 1 : c + strlen(c)) ok = strncmp(c, "../", 3) && strcmp(c, "..");
        if (!ok) bk_die("the archive of %s has %s outside of %s/; nothing installed", name, line, name);
    }
}
#endif

/* Moves at, a path under root ("" is root itself), along target, following
   the links on the way, *left of them at most; whether it stays under root.
   What does not exist is followed by name. */
static int bk_follow(const char *root, char at[PATH_MAX], const char *target, int *left) {
    if (*target == '/') return 0;
    for (const char *c = target, *next; *c; c = next) {
        size_t n = strcspn(c, "/"), was = strlen(at);
        next = c + n + (c[n] == '/');
        if (!n || (n == 1 && *c == '.')) continue;
        if (n == 2 && c[0] == '.' && c[1] == '.') {
            if (!was) return 0;
            char *up = strrchr(at, '/');
            *(up ? up : at) = 0;
            continue;
        }
        if (snprintf(at + was, PATH_MAX - was, "%s%.*s", was ? "/" : "", (int)n, c) >= (int)(PATH_MAX - was)) return 0;
        char to[PATH_MAX];
        ssize_t got = readlink(tl_cat("%s/%s", root, at), to, sizeof to - 1);
        if (got < 0) continue;   /* no link */
        to[got] = 0;
        at[was] = 0;   /* a link leads from its own directory */
        if (!--*left || !bk_follow(root, at, to, left)) return 0;
    }
    return 1;
}

/* Whether what was unpacked at dir, under root, is directories, files and
   links that lead to somewhere under root (#1037). */
static int bk_safe(const char *root, const char *dir) {
    DIR *d = opendir(*dir ? tl_cat("%s/%s", root, dir) : root);
    int ok = d != NULL;
    for (struct dirent *e; ok && (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        char *name = *dir ? tl_cat("%s/%s", dir, e->d_name) : cli_strdup(e->d_name), *path = tl_cat("%s/%s", root, name);
        struct stat st;
        if (lstat(path, &st)) ok = 0;
        else if (S_ISDIR(st.st_mode)) ok = bk_safe(root, name);
        else if (S_ISLNK(st.st_mode)) {
            char at[PATH_MAX];
            int left = 40;
            snprintf(at, sizeof at, "%s", dir);
            char to[PATH_MAX];
            ssize_t got = readlink(path, to, sizeof to - 1);
            ok = got >= 0 && (to[got] = 0, bk_follow(root, at, to, &left));
        } else ok = S_ISREG(st.st_mode);
    }
    if (d) closedir(d);
    return ok;
}

/* The installed copy of c, if there is one. */
static BkChecker *bk_have(BkChecker *c) {
    BkList have = bk_installed(c->name);
    for (int i = 0; i < have.n; i++) if (!strcmp(have.v[i].version, c->version) && !strcmp(have.v[i].sha, c->sha)) return &have.v[i];
    return NULL;
}

/* The last component of url's path, safe as a file's name. */
static const char *tl_url_name(const char *url) {
    const char *end = url + strcspn(url, "?#"), *name = end;
    while (name > url && name[-1] != '/') name--;
    char *s = cli_strndup(name, (size_t)(end - name));
    return bk_word(s) ? s : "file";
}

static const char *bk_fetched;   /* the download bk_install is given, had and checked already */

/* c of the index, downloaded, checked and installed (or already there). */
static BkChecker bk_install(BkList *index, BkChecker *c) {
    char *where = bk_where(c->name, c->version);
    BkChecker *have = bk_have(c);   /* once: another process may remove it before a second look (#667) */
    if (have) return *have;
    fprintf(stderr, "manyan: installing %s %s for %s\n", c->name, c->version, bk_target());
    bk_mkdirs(bk_dir());
    char *tmp = bk_scratch(bk_dir()), *archive = tl_cat("%s/archive.tar.gz", tmp), hex[65];
    if (bk_fetched) { if (rename(bk_fetched, archive)) bk_die("cannot move %s", bk_fetched); }
    else bk_fetch(c->where, archive, index->local);
    bk_sha_file(archive, hex);
    if (strcmp(hex, c->sha)) bk_die("%s has SHA-256 %s, not the index's %s; nothing installed", c->where, hex, c->sha);
    char *x = tl_cat("%s/x", tmp), *program = NULL;
    bk_mkdirs(x);
    if (!c->up) {
#ifndef MANYAN_DEPS
        bk_check_entries(archive, c->name, 1);   /* tar is not asked to hold to the directory */
#endif
        if (!cli_unpack(archive, x) || !bk_safe(x, "")) bk_die("cannot unpack %s", archive);
#ifdef MANYAN_DEPS
        bk_check_top(x, c->name);
#endif
        char *exe = tl_cat("%s/%s/bin/%s", x, c->name, c->name);
        if (access(exe, X_OK)) bk_die("the archive of %s has no bin/%s; nothing installed", c->name, c->name);
    } else {   /* an upstream's file, the program its registry entry names */
        char *top = tl_cat("%s/%s", x, c->name);
        bk_mkdirs(top);
        const char *format = cli_json_str(c->up, "format"), *path = cli_json_str(c->up, "path");
        int binary = !strcmp(format, "binary"), single = !strcmp(format, "file");
        /* our own layout stays where it was, for the jre/ and lib/ beside bin/ */
        int own = !binary && !single && !strcmp(path, tl_cat("%s/bin/%s", c->name, c->name));
        if (own) top = x;
        const char *stored = single ? tl_url_name(c->where) : "program";
        program = own ? cli_strdup(path) : tl_cat("%s/%s", c->name, binary || single ? stored : path);
        char *exe = tl_cat("%s/%s", x, program);
        if (binary || single) {
            if (rename(archive, exe)) bk_die("cannot move %s", archive);
        } else {
#ifndef MANYAN_DEPS
            bk_check_entries(archive, c->name, 0);
#endif
            if (!cli_unpack(archive, top) || !bk_safe(x, "")) bk_die("cannot unpack %s", archive);
            if (own && !access(tl_cat("%s/installed.json", x), F_OK)) bk_die("the archive of %s has installed.json at its root; nothing installed", c->name);
        }
        struct stat st;
        if (stat(exe, &st) || !S_ISREG(st.st_mode) || (!single && chmod(exe, st.st_mode | 0755))) bk_die("the archive of %s has no program %s; nothing installed", c->name, program);
    }
    CliBuf marker = {0};
    put_format(&marker, "{\"checker\": \"%s\", \"version\": \"%s\", \"target\": \"%s\", \"release\": \"%s\", \"sha256\": \"%s\"", c->name, c->version, bk_target(), index->release, c->sha);
    if (c->up) {   /* an upstream ships no checker.json: what a run needs, kept here */
        CliJson *run = cli_json_get(c->up, "run");
        put_string(&marker, ", \"program\": "), put_json_string(&marker, program);
        put_string(&marker, ", \"format\": "), put_json_string(&marker, cli_json_str(c->up, "format"));
        if (reg_base) put_string(&marker, ", \"registry\": "), put_json_string(&marker, reg_base);
        put_string(&marker, ", \"run\": [");
        for (int i = 0; run && run->kind == 'a' && i < run->n; i++)
            if (run->v[i]->kind == 's') put_string(&marker, i ? ", " : ""), put_json_string(&marker, run->v[i]->s);
        put_string(&marker, "]");
    }
    if (c->exits_zero) put_string(&marker, ", \"violation_exit_code\": 0");
    put_string(&marker, "}\n");
    tl_save(tl_cat("%s/installed.json", x), marker.s, marker.n);
    bk_mkdirs(tl_cat("%s/%s", bk_dir(), c->name));
    for (int tries = 0; rename(x, where); tries++) {   /* where is the whole install or none: rename is atomic */
        int e = errno;
        if ((have = bk_have(c))) return *have;   /* an install of the same made meanwhile (#320) */
        if (tries || (e != EEXIST && e != ENOTEMPTY)) bk_die("cannot move the install to %s: %s", where, strerror(e));
        if (cli_remove(where)) bk_die("cannot remove %s, which is not this install", where);
    }
    return (BkChecker){c->name, c->version, index->release, c->sha, where, NULL, c->exits_zero};
}

/* The version the project pins for name, and the release that has it, if it
   names one, and its archive's SHA-256 for this system, or NULL: "backends" of the tlasm.json at or above dir (none if dir
   is NULL) maps a checker to a version, or to {"version": V, "release": R, "sha256": {TARGET: HASH}}. */
/* The version of a pin, tlasm.json's "1.8.0" or {"version": V, "release": R,
   "sha256": {TARGET: HASH}}, or tlasm.lock's entry of one; its release and
   hashes where it has them. */
static const char *bk_pin_read(CliJson *p, const char *name, const char *path, const char **release, CliJson **hashes) {
    if (p->kind == 's') return p->s;
    if (p->kind != 'o') tl_die("%s: backends.%s is neither a version nor an object", path, name);
    *release = cli_json_str(p, "release");
    CliJson *h = cli_json_get(p, "sha256");
    *hashes = h && h->kind == 'o' ? h : NULL;
    return cli_json_str(p, "version");
}

static const char *bk_pin(const char *dir, const char *name, const char **release, const char **sha) {
    char *root = dir ? cli_tlasm_root(dir) : NULL, *path = root ? tl_cat("%stlasm.json", root) : NULL, *text = path ? tl_read_manifest(path) : NULL;
    if (!text) return NULL;
    CliJson *m = tl_parse(text, path), *b = cli_json_get(m, "backends"), *p = b && b->kind == 'o' ? cli_json_get(b, name) : NULL;
    if (b && b->kind != 'o') tl_die("%s: \"backends\" is not an object", path);
    if (!p) return NULL;
    CliJson *hashes = NULL;
    const char *version = bk_pin_read(p, name, path, release, &hashes);
    *sha = cli_json_str(hashes, bk_target());
    return version;
}

/* The URL of the file named beside the latest index, or NULL. */
static char *bk_beside(const char *file) {
    const char *index = bk_index_url(NULL), *slash = strrchr(index, '/');
    return slash ? tl_cat("%.*s%s", (int)(slash + 1 - index), index, file) : NULL;
}

static int bk_latest_published;   /* the one bk_registry read has "latest" */
static CliJson *bk_skips;         /* and its "skipped" (#1998) */

/* The builds of the latest release's registry.json, which lists every build of
   every checker (#1756), or NULL where it cannot be had. */
static CliJson *bk_registry(int *local) {
    char *url = bk_beside("registry.json"), *file = tl_cat("%s/registry.json", bk_read_dir());
    if (!url) return NULL;
    *local = !strncmp(url, "file://", 7);
    cli_quiet_fetch = 1;   /* a mirror with none: versions.json and the indexes do */
    const char *p = bk_try_fetch(url, file, *local) ? cli_read_file(file) : NULL;
    cli_quiet_fetch = 0;
    CliJson *j = p ? cli_json_parse(&p, 0) : NULL, *a = cli_json_get(j, "artifacts");
    bk_latest_published = cli_json_get(j, "latest") != NULL;
    bk_skips = cli_json_get(j, "skipped");
    return a && a->kind == 'a' ? a : NULL;
}

/* Text of a registry as one line to print: a control character, C1's too, is a
   space, so it cannot move the cursor or fake a line of ours. */
static const char *reg_line(const char *text) {
    char *s = cli_strdup(text);
    for (size_t i = 0; s[i]; i++) {
        unsigned char c = (unsigned char)s[i], next = (unsigned char)s[i + 1];
        if (c < 0x20 || c == 0x7f) s[i] = ' ';
        else if (c == 0xc2 && next >= 0x80 && next < 0xa0) s[i] = s[i + 1] = ' ';
    }
    return s;
}

/* Why the "skipped" list of a registry.json, if it has one, says name's version
   is not published (a version, not a target: #1998); NULL if it does not list it.
   Entries without all three strings are not read. */
static const char *reg_skipped(CliJson *skipped, const char *name, const char *version) {
    for (int i = 0; skipped && skipped->kind == 'a' && i < skipped->n; i++) {
        CliJson *e = skipped->v[i];
        const char *c = cli_json_str(e, "checker"), *v = cli_json_str(e, "version"), *reason = cli_json_str(e, "reason");
        if (c && v && reason && *c && *v && *reason && !strcmp(c, name) && !strcmp(v, version))
            return tl_cat("%s %s is not available: %s", name, version, reg_line(reason));
    }
    return NULL;
}

/* The release of ours that url is an asset of; "upstream" for another's file. */
static const char *bk_url_release(const char *url) {
    const char *base = bk_releases();
    size_t n = strlen(base);
    if (strncmp(url, base, n) || url[n] != '/') return "upstream";
    const char *tag = url + n + 1, *end = strchr(tag, '/');
    const char *release = end ? cli_strndup(tag, (size_t)(end - tag)) : "";
    return bk_word(release) ? release : "upstream";
}

/* A path that stays under where it is taken from. */
static int bk_inside(const char *path) {
    if (!*path || *path == '/') return 0;
    for (const char *c = path; c; c = strchr(c, '/') ? strchr(c, '/') + 1 : NULL)
        if (!strncmp(c, "..", 2) && (!c[2] || c[2] == '/')) return 0;
    return 1;
}

/* Whether a is a registry's build of name for this system, well formed. */
static int bk_listed(CliJson *a, const char *name) {
    const char *f = cli_json_str(a, "format");
    if (f && strcmp(f, "tar.gz") && strcmp(f, "binary")) return 0;   /* a kind the default registry without "latest" cannot install */
    const char *c = cli_json_str(a, "checker"), *v = cli_json_str(a, "version"), *t = cli_json_str(a, "target"), *u = cli_json_str(a, "url"), *s = cli_json_str(a, "sha256");
    return c && v && t && u && s && !strcmp(c, name) && !strcmp(t, bk_target()) && bk_word(v) && strlen(s) == 64 && strspn(s, "0123456789abcdef") == 64;
}

static const char *reg_cannot(CliJson *e);

/* The registry's build of name's version with the SHA-256 sha; with none, the
   last of our own that is listed, else the last of an upstream's (which may lack
   licenses and what we bundle). NULL with no such build, or no registry. */
static BkChecker *bk_registered(BkList *index, const char *name, const char *version, const char *sha) {
    const char *why = NULL;
    int local = 0;
    CliJson *a = bk_registry(&local), *found = NULL;
    int hosted = 0;
    for (int i = 0; a && i < a->n; i++) {
        CliJson *e = a->v[i];
        if (!bk_listed(e, name) || strcmp(cli_json_str(e, "version"), version)) continue;
        if (sha && strcmp(cli_json_str(e, "sha256"), sha)) continue;
        const char *cannot = reg_cannot(e);
        if (cannot) { why = cannot; continue; }
        int ours = strcmp(bk_url_release(cli_json_str(e, "url")), "upstream") != 0;
        if (ours >= hosted) found = e, hosted = ours;
    }
    if (!found && why) bk_die("%s", why);
    if (!found) return NULL;
    const char *url = cli_json_str(found, "url"), *release = bk_url_release(url), *format = cli_json_str(found, "format"), *path = cli_json_str(found, "path");
    if (!hosted && !(format && path && ((!strcmp(format, "binary") && !*path) || (!strcmp(format, "tar.gz") && bk_inside(path)))))
        bk_die("the registry's %s %s has a format or path this manyan cannot install", name, version);
    *index = (BkList){cli_realloc(NULL, sizeof *index->v), 1, cli_strdup(release), local, NULL};
    index->v[0] = (BkChecker){cli_strdup(name), cli_strdup(version), index->release, cli_strdup(cli_json_str(found, "sha256")), cli_strdup(url), hosted ? NULL : found, bk_exits_zero(found)};
    return &index->v[0];
}

/* The systems a version has builds for, as the lists that were read say. */
typedef struct { const char *v[16]; int n; } BkTargets;

static void bk_target_add(BkTargets *t, const char *target) {
    for (int i = 0; target && i < t->n; i++) if (!strcmp(t->v[i], target)) return;
    if (target && bk_word(target) && t->n < 16) t->v[t->n++] = target;
}

/* Adds those of name's version in a list of artifacts, an index's or a registry's. */
static void bk_targets_in(BkTargets *t, CliJson *artifacts, const char *name, const char *version) {
    for (int i = 0; artifacts && artifacts->kind == 'a' && i < artifacts->n; i++) {
        CliJson *a = artifacts->v[i];
        const char *c = cli_json_str(a, "checker"), *v = cli_json_str(a, "version");
        if (c && v && !strcmp(c, name) && !strcmp(v, version)) bk_target_add(t, cli_json_str(a, "target"));
    }
}

static int bk_by_target(const void *a, const void *b) { return strcmp(*(const char *const *)a, *(const char *const *)b); }

/* Ends the run where name's version has builds, and none this system can take. */
static void bk_elsewhere(BkTargets *t, const char *name, const char *version) {
    for (int i = 0; i < t->n; i++) if (!strcmp(t->v[i], bk_target()) || !strcmp(t->v[i], "any")) return;
    if (!t->n) return;
    qsort(t->v, (size_t)t->n, sizeof *t->v, bk_by_target);
    CliBuf list = {0};
    for (int i = 0; i < t->n; i++) put_format(&list, "%s%s", i ? ", " : "", t->v[i]);
    bk_die("%s %s is not available for %s; it is available for %s", name, version, bk_target(), list.s);
}

/* ---- registries (docs/backend-registry.md, specs/backend-registry) ----
   Read here: the registries a project or a run names, and any registry whose
   registry.json has "latest". The default one without it is read as before,
   above and below. */
typedef struct { char **v; int n; } RegList;   /* base URLs, in the order they are asked */

static const char *reg_flag;   /* -backend-registry's */

static void reg_add(RegList *l, const char *base, size_t n) {
    char *b = cli_strndup(base, n);
    if (strncmp(b, "https://", 8) && strncmp(b, "http://", 7) && strncmp(b, "file://", 7)) bk_die("a registry is an https:// base URL, not %s", strchr(b, '@') ? "that" : b);
    reg_origin(b);
    if (b[strlen(b) - 1] != '/') bk_die("a registry's base URL ends in /, which %s does not", b);
    l->v = cli_realloc(l->v, sizeof *l->v * (size_t)(l->n + 1));
    l->v[l->n++] = b;
}

static void reg_add_commas(RegList *l, const char *s) {
    for (const char *p = s; *p; p += strcspn(p, ","), p += *p == ',') reg_add(l, p, strcspn(p, ","));
}

/* The registries the run is to ask: -backend-registry's, else
   MANYAN_BACKENDS_REGISTRY's, else those of the tlasm.json at or above dir.
   Empty: the default one. */
static RegList reg_list(const char *dir) {
    RegList l = {0};
    const char *env = getenv("MANYAN_BACKENDS_REGISTRY");
    if (reg_flag) reg_add_commas(&l, reg_flag);
    else if (env && *env) reg_add_commas(&l, env);
    if (reg_flag || (env && *env)) return l;
    char *root = cli_tlasm_root(dir), *path = root ? tl_cat("%stlasm.json", root) : NULL, *text = path ? tl_read_manifest(path) : NULL;
    if (!text) return l;
    CliJson *m = tl_parse(text, path), *one = cli_json_get(m, "registry"), *all = cli_json_get(m, "registries");
    if (one && all) tl_die("%s: it has both \"registry\" and \"registries\"", path);
    if (one) {
        if (one->kind != 's') tl_die("%s: \"registry\" is not a URL", path);
        reg_add(&l, one->s, strlen(one->s));
    }
    if (all && all->kind != 'a') tl_die("%s: \"registries\" is not a list", path);
    for (int i = 0; all && i < all->n; i++) {
        if (all->v[i]->kind != 's') tl_die("%s: \"registries\" holds a non-URL", path);
        reg_add(&l, all->v[i]->s, strlen(all->v[i]->s));
    }
    return l;
}

/* The next word of *p, or NULL. */
static char *reg_word(const char **p) {
    *p += strspn(*p, " \t\r\n");
    size_t n = strcspn(*p, " \t\r\n");
    if (!n) return NULL;
    char *w = cli_strndup(*p, n);
    *p += n;
    return w;
}

/* host's "login:password" in the netrc text, or NULL. */
static char *reg_netrc(const char *text, const char *host) {
    const char *login = NULL, *password = NULL;
    int here = 0;
    for (char *w; text && (w = reg_word(&text));) {
        if (!strcmp(w, "machine") || !strcmp(w, "default")) {
            if (here && login && password) break;
            char *m = *w == 'm' ? reg_word(&text) : NULL;
            here = *w == 'd' || (m && !strcasecmp(m, host));
            login = password = NULL;
        } else if (!strcmp(w, "login") || !strcmp(w, "password") || !strcmp(w, "account")) {
            char *v = reg_word(&text);
            if (here && *w == 'l') login = v;
            if (here && *w == 'p') password = v;
        } else if (!strcmp(w, "macdef")) break;
    }
    return here && login && password ? tl_cat("%s:%s", login, password) : NULL;
}

/* The user and password for the registry at base, or NULL: from
   MANYAN_BACKENDS_AUTH_<HOST>, ~/.netrc or the user's manyan/backends-auth.
   Never printed. */
static const char *reg_credentials(const char *base) {
    if (!strncmp(base, "file://", 7)) return NULL;
    const char *host = strstr(base, "://") + 3;
    char *hostport = cli_strndup(host, strcspn(host, "/?#")), *name = cli_strdup(hostport);
    for (char *c = name; *c; c++) *c = strchr(".-:", *c) ? '_' : (char)toupper((unsigned char)*c);
    const char *auth = getenv(tl_cat("MANYAN_BACKENDS_AUTH_%s", name));
    if (auth && *auth) {
        if (!strchr(auth, ':')) bk_die("MANYAN_BACKENDS_AUTH_%s is not user:password", name);
    } else {
        const char *home = getenv("HOME"), *xdg = getenv("XDG_CONFIG_HOME");
        char *machine = cli_strndup(hostport, strcspn(hostport, ":"));
        auth = home && *home ? reg_netrc(cli_read_file(tl_cat("%s/.netrc", home)), machine) : NULL;
        char *file = xdg && *xdg ? tl_cat("%s/manyan/backends-auth", xdg) : home && *home ? tl_cat("%s/.config/manyan/backends-auth", home) : NULL;
        struct stat st;
        if (!auth && file && !stat(file, &st)) {
            if (st.st_mode & 077) bk_die("%s can be read by others than you: run chmod 600 on it", file);
            auth = reg_netrc(cli_read_file(file), machine);
        }
    }
    if (auth && !*auth) auth = NULL;
    if (auth && !strncmp(base, "http://", 7) && !reg_insecure)
        bk_die("there is a password for %s, which is not sent over http://: use https://, or -backend-insecure", base);
    return auth;
}

static void reg_use(const char *base) {
    reg_base = NULL;
    reg_auth = reg_credentials(base);
    reg_base = base;
}

/* The registry.json of the registry in use; NULL if it cannot be had. */
static CliJson *reg_load(void) {
    static int count;
    char *url = tl_cat("%sregistry.json", reg_base), *file = tl_cat("%s/registry%d.json", bk_read_dir(), count++);
    const char *p = bk_try_fetch(url, file, !strncmp(reg_base, "file://", 7)) ? cli_read_file(file) : NULL;
    if (!p) return NULL;
    CliJson *j = cli_json_parse(&p, 0), *format = cli_json_get(j, "format"), *a = cli_json_get(j, "artifacts");
    if (!j || !a || a->kind != 'a') bk_die("%sregistry.json is not a registry", reg_base);
    if (!format || format->kind != 'n' || format->num < 1 || format->num != (double)(long long)format->num)
        bk_die("%sregistry.json has no whole \"format\" of 1 or more; nothing installed from %s", reg_base, reg_base);
    if (format->num > 1) bk_die("the registry %s has format %s, and this manyan reads 1; nothing installed from it", reg_base, format->s);
    return j;
}

/* Whether dotted version a is lower than b, part by part as numbers. */
static int reg_older(const char *a, const char *b) {
    for (;;) {
        char *x, *y;
        long i = strtol(a, &x, 10), k = strtol(b, &y, 10);
        if (i != k) return i < k;
        if (*x != '.' && *y != '.') return 0;
        a = *x == '.' ? x + 1 : "0", b = *y == '.' ? y + 1 : "0";
    }
}

#ifdef __linux__
/* The system's glibc, "2.39", or NULL where the C library is another. Asked of
   the system: a static manyan would report the glibc it was built with. */
static const char *reg_glibc(void) {
    static const char *version;
    static int asked;
    if (asked++) return version;
    CliBuf out = {0};
    if (run_program((char *[]){"getconf", "GNU_LIBC_VERSION", NULL}, &out, 0)) return NULL;
    put(&out, "", 1);
    if (strncmp(out.s, "glibc ", 6)) return NULL;
    return version = cli_strndup(out.s + 6, strcspn(out.s + 6, " \r\n"));
}
#endif

/* Whether s is a version floor: numbers with dots between. */
static int reg_floor(const char *s) {
    for (;;) {
        size_t n = strspn(s, "0123456789");
        if (!n) return 0;
        if (!s[n]) return 1;
        if (s[n] != '.') return 0;
        s += n + 1;
    }
}

/* The first version number that `program --version` prints, or NULL. */
static const char *reg_version_of(const char *program) {
    CliBuf out = {0};
    if (run_program((char *[]){(char *)program, "--version", NULL}, &out, 1)) return NULL;
    put(&out, "", 1);
    for (const char *p = out.s; *p; p++) {
        if (!isdigit((unsigned char)*p)) continue;
        /* a word of its own, or after a "v" that is one */
        const char *before = p > out.s && p[-1] == 'v' ? p - 1 : p;
        if (before == out.s || !isalnum((unsigned char)before[-1])) return cli_strndup(p, strspn(p, "0123456789."));
    }
    return NULL;
}

/* Why this system cannot run the entry, or NULL: its glibc, or a program it
   requires that is not on the PATH, or is older than "NAME>=VERSION" asks.
   Asked before anything is downloaded. */
static const char *reg_cannot(CliJson *e) {
    const char *name = cli_json_str(e, "checker"), *version = cli_json_str(e, "version");
#ifdef __linux__
    const char *need = cli_json_str(e, "glibc");
    if (need) {
        const char *has = reg_glibc();
        if (!has) return tl_cat("%s %s needs glibc %s; this system's C library is not glibc", name, version, need);
        if (reg_older(has, need)) return tl_cat("%s %s needs glibc %s; this system has %s", name, version, need, has);
    }
#endif
    CliJson *requires = cli_json_get(e, "requires");
    for (int i = 0; requires && requires->kind == 'a' && i < requires->n; i++) {
        const char *asked = requires->v[i]->kind == 's' ? requires->v[i]->s : "", *floor = strstr(asked, ">=");
        const char *program = floor ? cli_strndup(asked, (size_t)(floor - asked)) : asked;
        if (floor) floor += 2;
        if (!bk_word(program) || (floor && !reg_floor(floor))) return tl_cat("%s %s requires %s, which this manyan cannot check", name, version, asked);
        if (!cli_on_path(program)) return tl_cat("%s %s needs %s, which is not on the PATH", name, version, program);
        if (!floor) continue;
        const char *has = reg_version_of(program);
        if (!has) return tl_cat("%s %s needs %s >= %s; `%s --version` printed no version", name, version, program, floor, program);
        if (reg_older(has, floor)) return tl_cat("%s %s needs %s >= %s, found %s", name, version, program, floor, has);
    }
    return NULL;
}

/* Whether e is an entry of name this client knows, for target: others are
   skipped, never refused (#1927). */
static int reg_entry(CliJson *e, const char *name, const char *target) {
    const char *c = cli_json_str(e, "checker"), *v = cli_json_str(e, "version"), *t = cli_json_str(e, "target"), *u = cli_json_str(e, "url"),
               *s = cli_json_str(e, "sha256"), *f = cli_json_str(e, "format"), *path = cli_json_str(e, "path");
    if (!c || !v || !t || !u || !s || !f || strcmp(c, name) || strcmp(t, target) || !bk_word(v)) return 0;
    if (strlen(s) != 64 || strspn(s, "0123456789abcdef") != 64) return 0;
    if (!strcmp(f, "tar.gz")) return path && bk_inside(path);
    if (path && *path) return 0;
    CliJson *run = cli_json_get(e, "run");
    return !strcmp(f, "binary") || (!strcmp(f, "file") && run && run->kind == 'a' && run->n);
}

/* The entry's URL, of the registry's where it is relative. */
static const char *reg_url(const char *url) {
    if (strstr(url, "://")) return url;
    return *url == '/' ? tl_cat("%s%s", reg_origin(reg_base), url) : tl_cat("%s%s", reg_base, url);
}

static const char *reg_from;   /* the registry that listed what was installed last */

/* The download of entry e, installed: whether its bytes were had, the listed
   ones. */
static int reg_try(CliJson *e, BkChecker *installed) {
    static char *scratch;
    static int count;
    const char *url = reg_url(cli_json_str(e, "url")), *sha = cli_json_str(e, "sha256");
    BkChecker c = {cli_strdup(cli_json_str(e, "checker")), cli_strdup(cli_json_str(e, "version")), "registry", cli_strdup(sha), (char *)url, e, bk_exits_zero(e)};
    BkChecker *have = bk_have(&c);
    if (have) return *installed = *have, reg_from = reg_base, 1;
    if (!scratch) bk_mkdirs(bk_dir()), scratch = bk_scratch(bk_dir());
    char *file = tl_cat("%s/download%d", scratch, count++), hex[65];
    if (!bk_try_fetch(url, file, !strncmp(reg_base, "file://", 7))) return fprintf(stderr, "manyan: cannot download %s\n", url), 0;
    bk_sha_file(file, hex);
    if (strcmp(hex, sha)) return fprintf(stderr, "manyan: %s has SHA-256 %s, not the listed %s\n", url, hex, sha), 0;
    BkList index = {NULL, 0, "registry", !strncmp(reg_base, "file://", 7), NULL};
    bk_fetched = file;
    *installed = bk_install(&index, &c);
    bk_fetched = NULL;
    reg_from = reg_base;
    return 1;
}

/* The entries of j this system can run of name (version and sha where given),
   the best first: its own target before "any", the version before another of
   the same bytes, the last listed before those above. *why, what kept one out. */
static CliJson *reg_candidates(CliJson *j, const char *name, const char *version, const char *sha, const char **why) {
    CliJson *a = cli_json_get(j, "artifacts"), *out = tl_json('a');
    for (int any = 0; any < 2; any++)
        for (int other = 0; other < (sha && version ? 2 : 1); other++)
            for (int i = a->n - 1; i >= 0; i--) {
                CliJson *e = a->v[i];
                if (!reg_entry(e, name, any ? "any" : bk_target())) continue;
                if (sha && strcmp(cli_json_str(e, "sha256"), sha)) continue;
                if (version && (strcmp(cli_json_str(e, "version"), version) == 0) == other) continue;   /* with a sha, another name of the bytes comes second */
                const char *cannot = reg_cannot(e);
                if (cannot) *why = cannot;
                else tl_set(out, NULL, e);
            }
    return out;
}

static int reg_lists(CliJson *j, const char *name) {
    CliJson *a = cli_json_get(j, "artifacts");
    for (int i = 0; i < a->n; i++) if (reg_entry(a->v[i], name, bk_target()) || reg_entry(a->v[i], name, "any")) return 1;
    return 0;
}

/* The version a bare name gets of j: "latest"'s, else the only one listed;
   NULL where name is not listed. */
static const char *reg_latest(CliJson *j, const char *name) {
    CliJson *a = cli_json_get(j, "artifacts");
    const char *latest = cli_json_str(cli_json_get(j, "latest"), name), *only = NULL;
    CliBuf has = {0};
    int several = 0;
    for (int i = 0; i < a->n; i++) {
        if (!reg_entry(a->v[i], name, bk_target()) && !reg_entry(a->v[i], name, "any")) continue;
        const char *v = cli_json_str(a->v[i], "version");
        if (only && strcmp(only, v)) several = 1;
        only = v;
        put_format(&has, " %s@%s", name, v);
    }
    if (!only) return NULL;
    if (latest) return latest;
    if (several) bk_die("%s lists several versions of %s and no \"latest\": say which, as %s@VERSION, or pin one; it has:%s", reg_base, name, name, has.s);
    return only;
}

/* The registry the lock of the project at dir has for name, or NULL. */
static const char *reg_locked(const char *dir, const char *name) {
    char *root = dir ? cli_tlasm_root(dir) : NULL, *path = root ? tl_cat("%stlasm.lock", root) : NULL, *text = path ? tl_read_manifest(path) : NULL;
    return text ? cli_json_str(cli_json_get(cli_json_get(tl_parse(text, path), "backends"), name), "registry") : NULL;
}

/* name installed from the registries of l: with a pin's sha, any that has and
   serves those bytes, the lock's first; else the first in order that lists the
   checker, and one that cannot be read ends it. */
static BkChecker reg_install(const RegList *l, const char *dir, const char *name, const char *version, const char *sha) {
    BkChecker done = {0};
    const char *why = NULL, *locked = sha ? reg_locked(dir, name) : NULL;
    int first = -1;
    BkTargets t = {0};
    for (int i = 0; locked && i < l->n; i++) if (!strcmp(l->v[i], locked)) first = i;
    for (int k = first < 0 ? 0 : -1; k < l->n; k++) {
        if (k >= 0 && k == first) continue;
        const char *base = l->v[k < 0 ? first : k];
        reg_use(base);
        CliJson *j = reg_load();
        if (!j) {
            if (!sha) bk_die("cannot read the registry %s; nothing installed, as a later one may list another build of %s", base, name);
            fprintf(stderr, "manyan: cannot read the registry %s\n", base);
            continue;
        }
        const char *skip = version ? reg_skipped(cli_json_get(j, "skipped"), name, version) : NULL;
        if (skip && !sha) bk_die("%s", skip);
        if (skip) {   /* a later registry may serve the pinned bytes */
            why = skip;
            continue;
        }
        const char *want = version ? version : sha || !reg_lists(j, name) ? NULL : reg_latest(j, name);
        if (!sha && version) bk_targets_in(&t, cli_json_get(j, "artifacts"), name, version);
        if (!sha && !reg_lists(j, name)) continue;
        CliJson *c = reg_candidates(j, name, want, sha, &why);
        for (int i = 0; i < c->n; i++)
            if ((sha || !strcmp(cli_json_str(c->v[i], "sha256"), cli_json_str(c->v[0], "sha256"))) && reg_try(c->v[i], &done)) return done;
        if (!sha) {
            if (why) bk_die("%s", why);
            if (c->n) bk_die("cannot install %s %s from %s", name, want, base);
            bk_elsewhere(&t, name, want);
            bk_die("%s has no %s %s for %s", base, name, want, bk_target());
        }
    }
    if (why) bk_die("%s", why);
    if (sha) bk_die("no registry serves %s with the pinned SHA-256 %s; nothing installed", name, sha);
    if (!sha && version) bk_elsewhere(&t, name, version);
    bk_die("no registry lists %s for %s", name, bk_target());
    return done;
}

/* The first registry of l that lists name's version with the SHA-256 sha for
   this system, or NULL. */
static const char *reg_listed(const RegList *l, const char *name, const char *version, const char *sha) {
    for (int k = 0; k < l->n; k++) {
        reg_use(l->v[k]);
        CliJson *j = reg_load(), *a = cli_json_get(j, "artifacts");
        for (int i = 0; a && i < a->n; i++)
            if ((reg_entry(a->v[i], name, bk_target()) || reg_entry(a->v[i], name, "any"))
                && !strcmp(cli_json_str(a->v[i], "version"), version) && !strcmp(cli_json_str(a->v[i], "sha256"), sha)) return l->v[k];
    }
    return NULL;
}

/* Whether the run reads registries as here: it or the project names some, or
   the default one has "latest". */
static int reg_active(const char *dir, RegList *l) {
    *l = reg_list(dir ? dir : "");
    if (l->n) return 1;
    char *base = bk_beside("");
    if (!base) return 0;
    int local = 0;
    CliJson *a = bk_registry(&local);
    if (!a || !bk_latest_published) return 0;
    reg_add(l, base, strlen(base));
    return 1;
}

/* The checkers of the latest release's versions.json, which lists every
   version ever released, beside its index: {checker: {version: [{release,
   sha256: {target: hash}}, ...newest first]}}. NULL, *unread its URL, where it
   cannot be had. */
static CliJson *bk_versions(const char **unread) {
    char *url = bk_beside("versions.json"), *file = tl_cat("%s/versions.json", bk_read_dir());
    if (!url) { *unread = bk_index_url(NULL); return NULL; }
    const char *p = bk_try_fetch(url, file, !strncmp(url, "file://", 7)) ? cli_read_file(file) : NULL;
    CliJson *j = p ? cli_json_parse(&p, 0) : NULL, *c = cli_json_get(j, "checkers");
    if (!c || c->kind != 'o') { *unread = url; return NULL; }
    return c;
}

/* The release that had name's version, by versions.json; the one whose archive
   for this system has sha, if given. NULL, *unread the file's URL, where it
   cannot be had. */
static const char *bk_release_of(const char *name, const char *version, const char *sha, const char **unread) {
    CliJson *c = bk_versions(unread);
    if (!c) return NULL;
    CliJson *v = cli_json_get(cli_json_get(c, name), version);
    for (int i = 0; v && v->kind == 'a' && i < v->n; i++) {   /* newest first */
        const char *r = cli_json_str(v->v[i], "release"), *h = cli_json_str(cli_json_get(v->v[i], "sha256"), bk_target());
        if (r && bk_word(r) && h && (!sha || !strcmp(h, sha))) return cli_strdup(r);
    }
    return NULL;
}

/* name's version (NULL: the latest) in release's index, or with no release in
   the latest; else, or where the hash there is not sha, the registry's build,
   else in the release versions.json names; index, the one it is of. A pin of an
   upstream's build names no release: "upstream". */
static BkChecker *bk_locate(BkList *index, const char *name, const char *version, const char *release, const char *sha) {
    int upstream = release && !strcmp(release, "upstream");
    BkList listed = {0};
    BkChecker *c = NULL, *built = upstream && version ? bk_registered(&listed, name, version, sha) : NULL;
    if (built) return *index = listed, &index->v[0];
    /* with a hash, the registry does where the release's index cannot be had */
    *index = bk_index_if(upstream ? NULL : release, !sha);
    if (!upstream) c = bk_find(index, name, version);
    if (version && !upstream && (sha ? !c || strcmp(c->sha, sha) : !c && !release))
        if (bk_registered(&listed, name, version, sha)) return *index = listed, &index->v[0];
    if (!index->release) *index = bk_index(upstream ? NULL : release);   /* say what cannot be had */
    const char *unread = NULL, *had = !c && version && !release ? bk_release_of(name, version, sha, &unread) : NULL;
    if (had) {
        BkList old = bk_index(had);
        if ((c = bk_find(&old, name, version))) *index = old;
    }
    if (c) return c;
    int local = 0;
    const char *skip = version && bk_registry(&local) ? reg_skipped(bk_skips, name, version) : NULL;
    if (skip) bk_die("%s", skip);
    if (version) {
        BkTargets t = {0};
        bk_targets_in(&t, index->all, name, version);
        bk_targets_in(&t, bk_registry(&local), name, version);
        const char *ignored = NULL;
        CliJson *all = cli_json_get(cli_json_get(bk_versions(&ignored), name), version);
        for (int i = 0; all && all->kind == 'a' && i < all->n; i++) {
            CliJson *h = cli_json_get(all->v[i], "sha256");
            for (int k = 0; h && h->kind == 'o' && k < h->n; k++) bk_target_add(&t, h->keys[k]->s);
        }
        bk_elsewhere(&t, name, version);
    }
    CliBuf has = {0};
    for (int i = 0; i < index->n; i++) put_format(&has, " %s@%s", index->v[i].name, index->v[i].version);
    BkChecker *other = bk_find(index, name, NULL);
    bk_die("no %s%s%s for %s in release %s; it has:%s%s%s%s%s%s", name, version ? " " : "", version ? version : "", bk_target(), index->release, has.s ? has.s : "",
           other ? "\nmanyan: to pin one: manyan -backend-pin " : "", other ? tl_cat("%s@%s", name, other->version) : "",
           unread ? "\nmanyan: an older release may have it, but cannot read " : "", unread ? unread : "", "");
    return NULL;
}

/* name's version, or any with no version, with the hash and release of its pin
   where it has them: the one installed, else installed first. */
static BkChecker bk_obtain(const char *dir, const char *name, const char *version, const char *release, const char *sha) {
    BkList have = bk_installed(name);
    for (int i = 0; i < have.n; i++) if (!version || !strcmp(have.v[i].version, version)) {
        if (sha && strcmp(have.v[i].sha, sha)) bk_die("%s %s is installed with SHA-256 %s, not the pin's %s; run -backend-remove %s@%s", name, version, have.v[i].sha, sha, name, version);
        return have.v[i];
    }
    RegList l;
    if (reg_active(dir, &l)) return reg_install(&l, dir, name, version, sha);
    BkList index;
    BkChecker *c = bk_locate(&index, name, version, release, sha);
    if (sha && strcmp(c->sha, sha)) bk_die("%s %s has SHA-256 %s in release %s, not the pin's %s; nothing installed", name, version, c->sha, index.release, sha);
    return bk_install(&index, c);
}

/* The checker NAME[@VERSION] names: the version given, else the project's pin,
   else the newest installed, else the index's; installed first if need be.
   With warn, what the pin of that version leaves unchecked is said. */
static BkChecker bk_resolve(const char *dir, const char *name, const char *version, int warn) {
    const char *release = NULL, *sha = NULL, *pinned = bk_pin(dir, name, &release, &sha);
    if (!version) version = pinned;
    if (!pinned || !version || strcmp(pinned, version)) release = sha = NULL;   /* the pin's release and hash are of its version */
    if (release && !bk_word(release)) bk_die("not a release: %s", release);
    if (warn && pinned && version && !strcmp(pinned, version) && (!sha || (!release && !reg_locked(dir, name) && !reg_list(dir).n)))
        fprintf(stderr, "manyan: %s %s pin has no %s%s; run `manyan -backend-pin %s@%s` to complete it\n", name, version,
                release ? "hash for " : "release", release ? bk_target() : "", name, version);
    return bk_obtain(dir, name, version, release, sha);
}

/* Manyan's own: no other checker has them. -length and -run-dir are too, but a
   TLC-family run gives them meaning (BkAsked); another checker is refused them. */
static const char *const bk_own[] = {"-coordinator", "-join", "-partitions", "-jit", "-jit-check", "-comp", "-symbolic", "-cinit", "-max-error", "-typecheck", "-lint", "-fmt", "-allow-io", "-vacuity",
    "-strict", "-minimize", "-stack", "-integers", "-validateTrace", "-mcp", "-result", "-timeout", "-memory", "-fpwidth", "-fpstop", NULL};

/* Apalache's spelling of what Manyan's flags mean there; "" takes the flag and
   passes nothing, as -symbolic, which Apalache always is. */
static const struct { const char *flag; int arity; const char *to; } bk_apalache[] = {
    {"-config", 1, "--config=%s"}, {"-deadlock", 0, "--no-deadlock"}, {"-length", 1, "--length=%s"}, {"-inv", 1, "--inv=%s"},
    {"-cinit", 1, "--cinit=%s"}, {"-max-error", 1, "--max-error=%s"}, {"-run-dir", 1, "--run-dir=%s"}, {"-symbolic", 0, ""}};

typedef struct { char **v; int n; } BkArgs;

/* What a TLC-family run is asked that its command line has no word for: the
   directory its counterexample is written to in ITF (-run-dir), and the steps
   its behaviors are bounded to (-length), which is a constraint of the run's
   own, not an option of the checker's. */
typedef struct { const char *run_dir; long length; } BkAsked;
static void bk_push(BkArgs *a, const char *s) {
    a->v = cli_realloc(a->v, sizeof *a->v * (size_t)(a->n + 2));
    a->v[a->n++] = cli_strdup(s), a->v[a->n] = NULL;
}

static char *bk_links(const char *links, const char *dir, const char *spec);

/* -length N for a checker that takes TLC's command line: a module in tmp that
   extends the spec and defines an action constraint, TLCGet("level") < N (the
   level of an initial state is 1), and the configuration with the constraint
   added, put in a in place of -config's. TLC checks the state a refused step
   reaches and goes no further, so the last states checked are N steps from an
   initial one. The spec's modules and the project's tlasm_modules are linked
   beside it, and the module is returned. */
static char *bk_bound(BkArgs *a, const char *spec, const char *tmp, long length) {
    size_t n = strlen(spec);
    char *base = cli_strndup(spec, n > 4 && !strcmp(spec + n - 4, ".tla") ? n - 4 : n);
    const char *slash = strrchr(base, '/'), *module = slash ? slash + 1 : base;
    char *dir = cli_strndup(base, (size_t)(module - base)), *had = NULL;
    for (int i = 0; i + 1 < a->n; i++) if (!strcmp(a->v[i], "-config")) had = a->v[i + 1];
    char *text = cli_read_file(had ? had : tl_cat("%s%s.cfg", dir, module));
    if (had && !text) bk_die("cannot read the configuration %s", had);
    bk_links(tmp, dir, spec);
    char *file = tl_cat("%s/ManyanLength", tmp), *cfg = tl_cat("%s.cfg", file);
    char *def = tl_cat("---- MODULE ManyanLength ----\nEXTENDS %s, TLC\nManyanSteps == TLCGet(\"level\") < %ld\n====\n", module, length);
    tl_save(tl_cat("%s.tla", file), def, strlen(def));
    text = tl_cat("%s\nACTION_CONSTRAINT ManyanSteps\n", text ? text : "");
    tl_save(cfg, text, strlen(text));
    if (had) {
        for (int i = 0; i + 1 < a->n; i++) if (!strcmp(a->v[i], "-config")) a->v[i + 1] = cfg;
    } else bk_push(a, "-config"), bk_push(a, cfg);
    return file;
}

/* The checker's arguments for Manyan's: what -config, -workers and the like
   mean to it, and what follows a -- as written. A flag it has no counterpart for ends the run here, exit 255.
   family: 1 takes TLC's command line, 2 is Apalache's, 0 has only what its
   checker.json says, and -config. The last argument is the module. */
static BkArgs bk_translate(const char *name, int family, CliJson *run, int argc, char **argv, const char *tmp, int *scan, BkAsked *asked) {
    BkArgs a = {0};
    const char *config = NULL, *metadir = NULL, *spec = argc ? argv[argc - 1] : NULL;
    if (!spec || *spec == '-') bk_die("%s: no module to check", name);
    int module = family, takes = family;   /* checker.json's run takes the module, and a config (#323) */
    for (int i = 0; !family && run && i < run->n; i++)
        if (run->v[i]->kind == 's') module |= !!strstr(run->v[i]->s, "{module}"), takes |= !!strstr(run->v[i]->s, "{config}");
    if (!module) bk_die("%s: its checker.json has no \"run\" that takes {module}; nothing was run", name);
    for (int i = 0; run && i < run->n && run->v[i]->kind == 's' && run->v[i]->s[0] != '-' && !strchr(run->v[i]->s, '{'); i++) bk_push(&a, run->v[i]->s);
    int prefix = a.n;
    for (int i = 0; i < argc - 1; i++) {
        const char *f = argv[i];
        if (!strcmp(f, "--")) {   /* the rest is the checker's, as written */
            for (; ++i < argc - 1; bk_push(&a, argv[i])) if (!strcmp(argv[i], "-metadir") && i + 1 < argc - 1) metadir = argv[i + 1];
            break;
        }
        if (family == 1) {
            if (*f != '-') {   /* an option's value, as -config MDP.cfg's (#324) */
                bk_push(&a, f);
                continue;
            }
            if (!strcmp(f, "-run-dir") || !strcmp(f, "-length")) {
                if (i + 1 >= argc - 1) bk_die("%s takes an argument", f);
                if (!strcmp(f, "-run-dir")) asked->run_dir = argv[++i];
                else {
                    char *end;
                    asked->length = strtol(argv[++i], &end, 10);
                    if (!*argv[i] || *end || asked->length < 1) bk_die("-length takes a number of steps, 1 or more: TLC checks the states a step reaches, so it cannot be bounded to none; nothing was run");
                }
                continue;
            }
            for (int k = 0; bk_own[k]; k++) if (!strcmp(f, bk_own[k])) bk_die("%s is Manyan's own, which %s has no counterpart of; nothing was run", f, name);
            if (f[1] == 'D') bk_die("%s is a Java option: set JAVA_TOOL_OPTIONS=%s for a Java checker; nothing was run", f, f);
            if (i + 1 < argc - 1 && !strcmp(f, "-metadir")) metadir = argv[i + 1];
            bk_push(&a, !strcmp(f, "-noTE") ? "-noGenerateSpecTE" : !strcmp(f, "-noTEBin") ? "-noGenerateSpecTEBin" : f);
            continue;
        }
        int k = 0, arity = 1;
        if (family == 2) {
            while (k < 8 && strcmp(bk_apalache[k].flag, f)) k++;
            if (k < 8) arity = bk_apalache[k].arity;
        } else k = strcmp(f, "-config") || !takes ? 8 : 0;
        if (k == 8) bk_die("%s has no counterpart of %s; nothing was run", name, f);
        if (i + arity > argc - 2) bk_die("%s takes an argument", f);
        if (!strcmp(f, "-inv") && family == 2 && strspn(argv[i + 1], "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_,") != strlen(argv[i + 1]))
            bk_die("%s: Apalache's --inv takes operator names, as Inv or InvA,InvB, not %s; nothing was run", name, argv[i + 1]);
        if (!strcmp(f, "-config")) config = argv[i + 1];
        else if (family == 2 && *bk_apalache[k].to) bk_push(&a, arity ? tl_cat(bk_apalache[k].to, argv[i + 1]) : bk_apalache[k].to);
        i += arity;
    }
    char *cfg = NULL;
    if (!config && family != 1) {   /* as Manyan's, the module's .cfg */
        size_t n = strlen(spec);
        cfg = tl_cat("%.*s.cfg", (int)(n > 4 && !strcmp(spec + n - 4, ".tla") ? n - 4 : n), spec);
        if (!access(cfg, R_OK)) config = cfg;
    }
    if (family == 2) {
        size_t n = strlen(spec);
        if (config) bk_push(&a, tl_cat("--config=%s", config));
        bk_push(&a, n > 4 && !strcmp(spec + n - 4, ".tla") ? spec : tl_cat("%s.tla", spec));
        *scan = 1;
    } else if (family == 1) {
        if (!metadir) bk_push(&a, "-metadir"), bk_push(&a, tmp);   /* or the states are kept in ./states */
        bk_push(&a, asked->length ? bk_bound(&a, spec, tmp, asked->length) : spec);
    } else {   /* checker.json's arguments, the config's left out where there is none */
        /* the module's file, as Manyan reads a name without .tla: a checker here may not (#1996) */
        size_t len = strlen(spec);
        const char *file = len > 4 && !strcmp(spec + len - 4, ".tla") ? spec : tl_cat("%s.tla", spec);
        if (access(file, R_OK)) file = spec;
        for (int i = prefix; run && i < run->n; i++) {
            const char *s = run->v[i]->kind == 's' ? run->v[i]->s : "";
            if (strstr(s, "{config}") && !config) {
                if (strstr(s, "{module}")) bk_die("%s: its checker.json takes the module and the config in one argument; nothing was run", name);
                const char *before = i > prefix && run->v[i - 1]->kind == 's' ? run->v[i - 1]->s : "";
                if (!strcmp(s, "{config}") && a.n > prefix && *before == '-' && !strchr(before, '=') && !strstr(before, "{module}")) a.v[--a.n] = NULL;   /* its flag */
                continue;
            }
            char *t = cli_strdup(s);
            const char *rep[3][2] = {{"{config}", config}, {"{module}", file}, {"{tmp}", tmp}};
            for (int r = 0; r < 3; r++) {
                char *at = strstr(t, rep[r][0]);
                if (at) *at = 0, t = tl_cat("%s%s%s", t, rep[r][1], at + strlen(rep[r][0]));
            }
            bk_push(&a, t);
        }
    }
    return a;
}

/* The status Manyan reports for the checker's: those it has, and as TLC's
   where the checker is TLC's; any other is 255. */
static int bk_status(const char *name, int family, int status, int deadlock) {
    static const int known[] = {0, 1, 10, 11, 12, 13, 14, 75, 76, 77, 150, 151, 255};
    if (status < 0) {   /* bk_exec's: minus the signal */
        fprintf(stderr, "manyan: %s killed by signal %d; reporting %d\n", name, -status, MANYAN_ERROR);
        return MANYAN_ERROR;
    }
    if (family == 2 && status == 12 && deadlock) return MANYAN_VIOLATION_DEADLOCK;
    for (size_t i = 0; i < sizeof known / sizeof *known; i++) if (known[i] == status) return status;
    fprintf(stderr, "manyan: %s exited %d, which has no Manyan status; reporting %d\n", name, status, MANYAN_ERROR);
    return MANYAN_ERROR;
}

/* The output of a run bounded by -length, going on by lines: TLC's "No error has
   been found." says, as Manyan's own search does, that the search was bounded.
   line holds the part of a line not yet ended; n == 0 ends it. */
static void bk_bounded(CliBuf *line, const char *chunk, size_t n, const char *bound) {
    static const char done[] = "Model checking completed. No error has been found.";
    for (size_t i = 0; i < n || (!n && line->n); i++) {
        if (n) put(line, chunk + i, 1);
        if (n && chunk[i] != '\n') continue;
        if (line->n == sizeof done && !memcmp(line->s, done, sizeof done - 1)) printf("%.*s %s.\n", (int)sizeof done - 2, done, bound);
        else (void)fwrite(line->s, 1, line->n, stdout);
        line->n = 0;
        if (!n) break;
    }
}

/* argv run, its output going on as it comes; with scan, its last lines are
   kept for the caller, in tail. The exit status, minus the signal for a signal. */
static int bk_exec(char **argv, int scan, char tail[8192], CliBuf *all, const char *bound) {
    int fd[2] = {-1, -1};
    if (scan && pipe(fd)) bk_die("cannot make a pipe");
    fflush(NULL);
    sigset_t ends, was;   /* none of them between the fork and bk_child */
    sigemptyset(&ends), sigaddset(&ends, SIGTERM), sigaddset(&ends, SIGHUP);
    sigprocmask(SIG_BLOCK, &ends, &was);
    pid_t pid = fork();
    if (!pid) {
        signal(SIGINT, SIG_DFL);
        struct sigaction act;   /* ended_by is Manyan's: the child takes a signal by default */
        if (!sigaction(SIGTERM, NULL, &act) && act.sa_handler != SIG_IGN) signal(SIGTERM, SIG_DFL);
        if (!sigaction(SIGHUP, NULL, &act) && act.sa_handler != SIG_IGN) signal(SIGHUP, SIG_DFL);
        sigprocmask(SIG_SETMASK, &was, NULL);
        if (scan) dup2(fd[1], 1), close(fd[0]), close(fd[1]);
        execvp(argv[0], argv);   /* a "file" entry's command names its program, as java */
        fprintf(stderr, "manyan: cannot run %s\n", argv[0]);
        _exit(MANYAN_ERROR);
    }
    signal(SIGINT, SIG_IGN);   /* the checker is interrupted; this goes on to clean up */
    manyan_child_on_signal(pid);
    sigprocmask(SIG_SETMASK, &was, NULL);
    size_t n = 0;
    CliBuf line = {0};
    if (scan) {
        close(fd[1]);
        char chunk[4096];
        for (ssize_t got; (got = read(fd[0], chunk, sizeof chunk)) > 0;) {
            if (all) put(all, chunk, (size_t)got);
            if (bound) bk_bounded(&line, chunk, (size_t)got, bound);
            else (void)fwrite(chunk, 1, (size_t)got, stdout);
            (void)fflush(stdout);
            if (n + (size_t)got > 8191) {
                size_t drop = n + (size_t)got - 8191;
                memmove(tail, tail + drop, n - drop), n -= drop;
            }
            memcpy(tail + n, chunk, (size_t)got), n += (size_t)got;
        }
        close(fd[0]);
        if (bound) bk_bounded(&line, "", 0, bound), (void)fflush(stdout);
        tail[n] = 0;
    }
    int status = 0;
    int waited = pid < 0 || waitpid(pid, &status, 0) < 0;
    manyan_child_on_signal(0);
    if (waited) return MANYAN_ERROR;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -WTERMSIG(status);
}

/* manyan -backend NAME[@VERSION] ARGS: ARGS as Manyan's, the checker run. */
/* The jars tlasm_modules holds of the packages the project of the spec in
   dir names itself, as tlasm.lock lists them, in name order, each after a
   ':'. A package those depend on adds none: a project sees what Java it
   runs. */
static char *bk_jars(const char *dir) {
    char *root = cli_tlasm_root(dir);
    if (!root) return "";
    char *text = tl_read_manifest(tl_cat("%stlasm.lock", root)), *manifest_text = tl_read_manifest(tl_cat("%stlasm.json", root));
    if (!text || !manifest_text) return "";
    TlPackages ps = tl_locked(tl_parse(text, "tlasm.lock"), root);
    TlWorkspace w = tl_workspace(root, tl_parse(manifest_text, "tlasm.json"));
    char **jars = NULL;
    int n = 0;
    for (int i = 0; i < ps.n; i++) {
        int named = 0;
        for (int m = 0; m < 2 * w.n; m++) named |= !!cli_json_get(cli_json_get(w.v[m / 2].manifest, m % 2 ? "devDependencies" : "dependencies"), ps.v[i].name);
        if (!named) continue;
        for (int k = 0; k < ps.v[i].nfiles; k++)
            if (tl_ends(ps.v[i].files[k], ".jar")) jars = cli_realloc(jars, sizeof *jars * (size_t)(n + 1)), jars[n++] = ps.v[i].files[k];
    }
    if (!n) return "";
    char *modules = tl_cat("%stlasm_modules", root);
    if (!tl_installed(modules, root, ps)) bk_die("tlasm_modules does not match tlasm.lock; run manyan -sync");
    qsort(jars, (size_t)n, sizeof *jars, tl_by_name);
    CliBuf path = {0};
    for (int i = 0; i < n; i++) {
        if (strchr(modules, ':') || strchr(tl_name(jars[i]), ':')) bk_die("a class path cannot hold %s/%s", modules, tl_name(jars[i]));
        put_format(&path, ":%s/%s", modules, tl_name(jars[i]));
    }
    return path.s;
}

/* Whether the user gives a Java checker a TLA-Library, which stands. */
static int bk_user_library(void) {
    const char *given = getenv("JAVA_TOOL_OPTIONS");
    return given && strstr(given, "-DTLA-Library=");
}

/* The library TLC is to search: own, if the spec names a module Manyan has
   built in (bk_builtin_library), else the project's tlasm_modules, which it
   searches as Manyan does; NULL: neither, or the user gives TLC a TLA-Library. */
static char *bk_library(const char *dir, char *own) {
    char *root = cli_tlasm_root(dir), *modules = root ? tl_cat("%stlasm_modules", root) : NULL;
    struct stat st;
    return bk_user_library() ? NULL : own ? own : modules && !stat(modules, &st) && S_ISDIR(st.st_mode) ? modules : NULL;
}

/* How each checker but TLC takes a directory of modules, from its README,
   --help and source (#2004, #2076): an option, joined to the directory when it
   ends in '=', before the run's own leading words when first; or else a
   variable. docs/backends.md has the file and line of each. */
static const struct { const char *checker, *flag, *variable; int first; } bk_libraries[] = {
    {"bbcvc-tla-rs", "--library", NULL, 0}, {"diodor", "--library", NULL, 0}, {"dive", "--library-path", NULL, 0},
    {"everystate", "-DTLA-Library=", NULL, 0}, {"irontla", "-TLA-Library", NULL, 0}, {"stla", "-DTLA-Library=", NULL, 1},
    {"taehoon-tla-rs", "--lib", NULL, 1}, {"tla-lean", "-I", NULL, 0}, {"tla-mc", "-lib", NULL, 0}, {"tla-ts", "-DTLA-Library=", NULL, 1},
    {"tlac", NULL, "TLA_LIBRARY", 0}, {"tlago", "-I", NULL, 0}, {"tlaplusplus", NULL, "TLA_LIBRARY_PATH", 0},
    {"tlc-rs", NULL, "TLA_LIBRARY", 0}, {"tlc-static", "-DTLA-Library=", NULL, 0}, {"tlx", "-I", NULL, 0}, {"warpspec", "--lib", NULL, 0}};

static int bk_in(const char *const *list, const char *name) {
    while (*list && strcmp(*list, name)) list++;
    return !!*list;
}

/* TLC, and the checkers that go as it, search a library only for a module
   named without a directory: they run in the spec's directory (#2075). */
static const char *const bk_enter[] = {"stla", "tlac", "tlc", "tlc-static", NULL};

/* These look for a module in the spec's directory and nowhere else: they are
   given links to it and to tlasm_modules (#2076). */
static const char *const bk_linked[] = {"apalache", "moon-tla", "tla-rs", NULL};

/* Whether the project of the spec in dir has a module in tlasm_modules. */
static int bk_has_modules(const char *dir) {
    char *root = cli_tlasm_root(dir);
    DIR *d = root ? opendir(tl_cat("%stlasm_modules", root)) : NULL;
    int has = 0;
    for (struct dirent *e; d && !has && (e = readdir(d));) has = tl_ends(e->d_name, ".tla");
    if (d) closedir(d);
    return has;
}

/* Links in links, a scratch directory, for a checker that looks in the spec's
   directory only (#2076): to the .tla and .cfg files of dir, then to the
   modules of tlasm_modules that dir has none of. The spec as written, in it.
   The links go with the scratch directory; none is in the project. */
static char *bk_links(const char *links, const char *dir, const char *spec) {
    char *root = cli_tlasm_root(dir), *from[2] = {bk_abs(dir), root ? tl_cat("%stlasm_modules/", bk_abs(root)) : NULL};
    for (int k = 0; k < 2; k++) {
        DIR *d = from[k] ? opendir(from[k]) : NULL;
        for (struct dirent *e; d && (e = readdir(d));)
            if ((tl_ends(e->d_name, ".tla") || (!k && tl_ends(e->d_name, ".cfg"))) && symlink(tl_cat("%s%s", from[k], e->d_name), tl_cat("%s/%s", links, e->d_name)) && errno != EEXIST)
                bk_die("cannot link %s%s in %s", from[k], e->d_name, links);
        if (d) closedir(d);
    }
    const char *slash = strrchr(spec, '/');
    return tl_cat("%s/%s", links, slash ? slash + 1 : spec);
}

/* Apalache and Variants are built into Manyan, which a checker's library is
   not: a spec that EXTENDS one is not found by it. */
static const char *const bk_builtin[] = {"Apalache", "Variants", NULL};

/* For a spec that names one of them, of which neither its directory nor the
   project's tlasm_modules has a file: a library in tmp, with a link to each
   module of tlasm_modules and the text of each one built in that is missing.
   NULL when the spec names none such. */
static char *bk_builtin_library(const char *dir, const char *spec, const char *tmp) {
    char *text = cli_read_file(spec), *root = cli_tlasm_root(dir), *library = NULL;
    if (!text) text = cli_read_file(tl_cat("%s.tla", spec));
    char *from = root ? tl_cat("%stlasm_modules/", bk_abs(root)) : NULL;
    struct stat st;
    for (int i = 0; text && bk_builtin[i]; i++) {
        if (!strstr(text, bk_builtin[i]) || !stat(tl_cat("%s%s.tla", dir, bk_builtin[i]), &st)) continue;
        if (!library) {
            library = tl_cat("%s/library", tmp);
            if (mkdir(library, 0777)) bk_die("cannot make %s", library);
            DIR *d = from ? opendir(from) : NULL;
            for (struct dirent *e; d && (e = readdir(d));)
                if (tl_ends(e->d_name, ".tla") && symlink(tl_cat("%s%s", from, e->d_name), tl_cat("%s/%s", library, e->d_name)))
                    bk_die("cannot link %s%s in %s", from, e->d_name, library);
            if (d) closedir(d);
        }
        char *path = tl_cat("%s/%s.tla", library, bk_builtin[i]);
        if (!lstat(path, &st)) continue;   /* the project's own */
        FILE *f = fopen(path, "wb");
        if (manyan_std_init()) bk_die("out of memory");
        if (!f || fputs(manyan_std_source(bk_builtin[i]), f) == EOF || fclose(f)) bk_die("cannot write %s", path);
    }
    return library;
}

/* The options of v, n of them, whose value is a path of the user's: from the
   working directory, in the one the checker will have. What follows -- is the
   checker's, as written. */
static void bk_absolute(char **v, int n) {
    static const char *const paths[] = {"-config", "-metadir", "-userFile", "-recover", "-dump", "-run-dir", NULL};
    for (int i = 0; i + 1 < n && strcmp(v[i], "--"); i++) {
        if ((!cli_casecmp(v[i], "-dumpTrace") || !cli_casecmp(v[i], "-loadTrace")) && i + 2 < n) {   /* FORMAT FILE, in any case as TLC takes them */
            v[i + 2] = bk_abs(v[i + 2]), i += 2;
            continue;
        }
        if (!bk_in(paths, v[i])) continue;
        if (!strcmp(v[i], "-dump") && !strncmp(v[i + 1], "dot", 3) && (!v[i + 1][3] || v[i + 1][3] == ',') && i + 2 < n) i++;   /* -dump dot[,OPTIONS] FILE */
        v[i + 1] = bk_abs(v[i + 1]), i++;
    }
}

/* Gives a checker but TLC the project's tlasm_modules, or own, the library of
   bk_builtin_library, in a or in its environment, or says that it cannot see
   them; prefix is how many of a are the run's own leading words. */
static void bk_give_library(const char *name, const char *dir, char *own, BkArgs *a, int prefix) {
    if (!strcmp(name, "manyan") || (!own && !bk_has_modules(dir))) return;   /* Manyan reads them itself */
    int i = 0, n = (int)(sizeof bk_libraries / sizeof *bk_libraries);
    while (i < n && strcmp(bk_libraries[i].checker, name)) i++;
    if (i == n) {
        int linked = bk_in(bk_linked, name);   /* given the project's modules by links; Apalache has the two of its own */
        if (own ? strcmp(name, "apalache") : !linked)
            fprintf(stderr, "manyan: %s has no library path: %s not visible to it\n", name,
                    !own ? "the modules of tlasm_modules are" : linked ? "Apalache and Variants are" : "Apalache, Variants and the modules of tlasm_modules are");
        return;
    }
    const char *flag = bk_libraries[i].flag, *variable = bk_libraries[i].variable;
    char *library = own ? own : tl_cat("%stlasm_modules", cli_tlasm_root(dir));
    if (variable) {
#if FORKS
        if (!getenv(variable)) setenv(variable, library, 1);
#endif
        return;
    }
    int joined = flag[strlen(flag) - 1] == '=';
    if (joined) {
        if (bk_user_library()) return;   /* the user's TLA-Library stands */
        if (strchr(library, ':')) bk_die("TLA-Library cannot name a directory with a ':': %s", library);
    }
    int at = bk_libraries[i].first ? 0 : prefix, added = joined ? 1 : 2, had = a->n;
    for (int k = 0; k < added; k++) bk_push(a, "");
    memmove(a->v + at + added, a->v + at, sizeof *a->v * (size_t)(had - at));
    if (joined) a->v[at] = tl_cat("%s%s", flag, library);
    else a->v[at] = cli_strdup(flag), a->v[at + 1] = library;
}

static int bk_run(int argc, char **argv) {
    if (argc < 4) bk_die("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC");
    char *name = cli_strdup(argv[2]), *version = strchr(name, '@');
    if (version) *version++ = 0;
    if (!bk_word(name) || (version && !bk_word(version))) bk_die("not a checker NAME[@VERSION]: %s", argv[2]);
    char *spec = argv[argc - 1], *slash = strrchr(spec, '/'), *dir = slash ? cli_strndup(spec, (size_t)(slash - spec) + 1) : cli_strdup("");
    int enter = *dir && bk_in(bk_enter, name);
    char **av = memcpy(cli_alloc(sizeof *av * (size_t)argc), argv, sizeof *av * (size_t)argc);
    if (enter) {   /* in the spec's directory, the module named without it, the user's paths kept (#2075) */
        dir = bk_abs(dir);
        bk_absolute(av + 3, argc - 4);
        av[argc - 1] = slash + 1;
    }
    BkChecker c = bk_resolve(dir, name, version, 1);
    char *text = cli_read_file(tl_cat("%s/installed.json", c.where));
    const char *p = text;
    CliJson *meta = text ? cli_json_parse(&p, 0) : NULL;
    const char *program = cli_json_str(meta, "program");   /* an upstream's build */
    if (!program) {
        text = cli_read_file(tl_cat("%s/%s/checker.json", c.where, name)), p = text;
        meta = text ? cli_json_parse(&p, 0) : NULL;
    }
    CliJson *run = cli_json_get(meta, "run");
    int family = !strcmp(name, "tlc") || !strcmp(name, "tlc-rs") || !strcmp(name, "bbcvc-tla-rs") ? 1 : !strcmp(name, "apalache") ? 2 : 0;
    char *tmp = bk_tmp(), *own = bk_builtin_library(dir, spec, tmp);
    int scan = 0;
    const char *format = cli_json_str(meta, "format");
    int single = format && !strcmp(format, "file");
    char *exe = program ? tl_cat("%s/%s", c.where, program) : tl_cat("%s/%s/bin/%s", c.where, name, name);
    /* TLC's own script gives it its jar alone and no property: with a
       project's jars or tlasm_modules, run its Java as the script does */
    int tlc = !strcmp(name, "tlc");
    const char *jars = tlc ? bk_jars(dir) : "", *library = tlc ? bk_library(dir, own) : NULL;
    /* a "file" entry's run is the whole command, its program first; for a
       checker whose options are translated, what it says of the module, the
       config and tmp is left to the translation */
    CliJson *command = tl_json('a');
    for (int i = 0; single && run && i < run->n; i++) {
        const char *w = run->v[i]->kind == 's' ? run->v[i]->s : "", *at = strstr(w, "{file}");
        if (family && (strstr(w, "{module}") || strstr(w, "{config}") || strstr(w, "{tmp}"))) {
            if (*w == '{' && command->n && *command->v[command->n - 1]->s == '-') command->n--;   /* its flag */
            continue;
        }
        tl_set(command, NULL, tl_string(at ? tl_cat("%.*s%s%s%s", (int)(at - w), w, exe, jars, at + 6) : w));
    }
    CliJson *words = single && !family ? command : !single && run && run->kind == 'a' ? run : NULL;
    if (bk_in(bk_linked, name) && bk_has_modules(dir)) av[argc - 1] = bk_links(tmp, dir, spec);
    if (enter && chdir(dir)) bk_die("cannot enter %s", dir);
    BkAsked asked = {0};
    BkArgs a = bk_translate(name, family, words, argc - 3, av + 3, tmp, &scan, &asked);
    scan |= family == 1 && (asked.run_dir || asked.length);   /* its output is read, or kept for the counterexample */
    int prefix = 0;   /* the run's leading words, as bk_translate puts them first */
    for (int i = 0; !family && words && i < words->n && words->v[i]->kind == 's' && words->v[i]->s[0] != '-' && !strchr(words->v[i]->s, '{'); i++) prefix++;
    if (strcmp(name, "tlc")) bk_give_library(name, dir, own, &a, prefix);
    char *args[a.n + command->n + 7];
    int n = 0;
    if (single) {
        for (int i = 0; family && i < command->n; i++) {
            args[n++] = command->v[i]->s;
            if (!i && library) args[n++] = tl_cat("-DTLA-Library=%s", library);
        }
    } else if (*jars || library) {
        if (program && strcmp(program, tl_cat("%s/bin/%s", name, name))) bk_die("an upstream's build of tlc takes no jars and no TLA-Library");
        if (library && strchr(library, ':')) bk_die("TLA-Library cannot name a directory with a ':': %s", library);
        args[n++] = tl_cat("%s/%s/jre/bin/java", c.where, name);
        args[n++] = "-XX:+UseParallelGC";
        if (library) args[n++] = tl_cat("-DTLA-Library=%s", library);
        args[n++] = "-cp";
        args[n++] = tl_cat("%s/%s/lib/tla2tools.jar%s", c.where, name, jars);
        args[n++] = "tlc2.TLC";
    } else args[n++] = exe;
    for (int i = 0; i < a.n; i++) args[n++] = a.v[i];
    args[n] = NULL;
    bk_warn_exit(&c);
    fprintf(stderr, "manyan: running %s %s\n", name, c.version);
    char tail[8192] = "";
    CliBuf all = {0};
    char *bound = asked.length ? tl_cat("in the bounded search: behaviors of up to %ld steps", asked.length) : NULL;
    int status = bk_exec(args, scan, tail, asked.run_dir ? &all : NULL, bound);
    const char *why = NULL;
    if (family == 1 && asked.run_dir && status > 0 && manyan_itf_from_text(all.s ? all.s : "", asked.run_dir, &why) < 0)
        fprintf(stderr, "manyan: the counterexample is not written to %s: the text of %s has %s\n", asked.run_dir, name, why);
    return bk_status(name, family, status, scan && strstr(tail, "The outcome is: Deadlock"));
}

/* Whether tlasm.lock's "backends" record the pins: each one's version, release
   and hashes, whatever registry it came from. */
static int bk_recorded(CliJson *pins, CliJson *lock) {
    int n = pins && pins->kind == 'o' ? pins->n : 0;
    if (!lock) return !n;
    if (lock->kind != 'o' || lock->n != n) return 0;
    for (int i = 0; i < n; i++) {
        const char *name = pins->keys[i]->s, *release = NULL, *had_release = NULL;
        CliJson *hashes = NULL, *had_hashes = NULL, *e = cli_json_get(lock, name);
        if (!e || e->kind != 'o') return 0;
        const char *v = bk_pin_read(pins->v[i], name, "tlasm.json", &release, &hashes), *had = bk_pin_read(e, name, "tlasm.lock", &had_release, &had_hashes);
        if (!v || !had || strcmp(v, had) || !release != !had_release || (release && strcmp(release, had_release))
            || !hashes != !had_hashes || (hashes && !tl_same(hashes, had_hashes))) return 0;
    }
    return 1;
}

/* 0.39.0's -backend-pin records only a pin's registry and hashes, in a lock of
   the pins it made, or in a later one's beside its entries. Such an entry is
   read as the one recorded now: the version and release of its pin where their
   hashes are the same; one of other hashes stays, and so is out of date; one of
   no pin is dropped. NULL with no entry left; a lock with no such entry as it
   is. */
static CliJson *bk_old_lock(CliJson *pins, CliJson *lock) {
    if (!lock || lock->kind != 'o') return lock;
    int old = 0;
    CliJson *out = tl_json('o');
    for (int i = 0; i < lock->n; i++) {
        const char *name = lock->keys[i]->s, *release = NULL;
        CliJson *pin = cli_json_get(pins, name), *e = lock->v[i], *hashes = NULL;
        if (!cli_json_get(e, "version")) {
            old = 1;
            if (!pin) continue;
            const char *version = bk_pin_read(pin, name, "tlasm.json", &release, &hashes);
            if (version && hashes && tl_same(cli_json_get(e, "sha256"), hashes)) {
                CliJson *now = tl_json('o'), *registry = cli_json_get(e, "registry");
                tl_set(now, "version", tl_string(version));
                if (release) tl_set(now, "release", tl_string(release));
                if (registry) tl_set(now, "registry", registry);
                tl_set(now, "sha256", hashes);
                e = now;
            }
        }
        tl_set(out, name, e);
    }
    return !old ? lock : out->n ? out : NULL;
}

/* The pins that have an entry in lock. */
static CliJson *bk_pins_of(CliJson *pins, CliJson *lock) {
    CliJson *out = tl_json('o');
    for (int i = 0; pins && pins->kind == 'o' && i < pins->n; i++) if (cli_json_get(lock, pins->keys[i]->s)) tl_set(out, pins->keys[i]->s, pins->v[i]);
    return out;
}

/* manyan -sync's backends (specs/sync-pinned-backends): each of pins installed
   by its hash for this system, never without one, and what tlasm.lock is to
   record of them, or NULL with none. was: what it records now. strict
   (-locked, -frozen): a pin with no hash here fails. */
static CliJson *bk_sync(const char *root, CliJson *pins, CliJson *was, int install, int strict) {
    if (pins && pins->kind != 'o') tl_die("%stlasm.%s: \"backends\" is not an object", root, strict ? "lock" : "json");
    CliJson *out = tl_json('o');
    for (int i = 0; pins && i < pins->n; i++) {
        const char *name = pins->keys[i]->s, *release = NULL;
        CliJson *hashes = NULL;
        const char *version = bk_pin_read(pins->v[i], name, strict ? "tlasm.lock" : "tlasm.json", &release, &hashes);
        if (strict && !version) tl_die("tlasm.lock: backends.%s has no version and is not of tlasm.json's pin; run manyan -sync", name);
        if (!bk_word(name) || !version || !bk_word(version) || (release && !bk_word(release))) tl_die("backends.%s is not a checker's pin", name);
        const char *sha = cli_json_str(hashes, bk_target());
        CliJson *old = cli_json_get(was, name), *e = tl_json('o');
        const char *registry = hashes && tl_same(cli_json_get(old, "sha256"), hashes) ? cli_json_str(old, "registry") : NULL;
        if (!sha) {
            if (strict && install) bk_die("%s %s has no sha256 for %s in tlasm.lock; nothing installed", name, version, bk_target());
            if (install) fprintf(stderr, "manyan: %s %s has no sha256 for %s, so it is not installed; run `manyan -backend-pin %s@%s`\n", name, version, bk_target(), name, version);
        } else if (install) {
            BkChecker c = bk_obtain(root, name, version, release, sha);
            bk_warn_exit(&c);
            char *text = cli_read_file(tl_cat("%s/installed.json", c.where));
            const char *p = text, *from = text ? cli_json_str(cli_json_parse(&p, 0), "registry") : NULL;
            if (from) registry = from;
        }
        tl_set(e, "version", tl_string(version));
        if (release) tl_set(e, "release", tl_string(release));
        if (registry) tl_set(e, "registry", tl_string(registry));
        if (hashes) tl_set(e, "sha256", hashes);
        tl_set(out, name, e);
    }
    return out->n ? out : NULL;
}

/* tlasm.lock's "backends": where each pin came from, looked at first by a
   pinned install. A project with dependencies and no lock yet gets none, which
   -sync -frozen would take for a lock of no packages. */
static void reg_lock_write(const char *root, CliJson *manifest, const char *name, const char *version, const char *registry, CliJson *pin) {
    char *path = tl_cat("%stlasm.lock", root), *text = tl_read_manifest(path);
    CliJson *lock = text ? tl_parse(text, path) : NULL;
    if (!registry) return;
    if (!lock) {
        static const char *const keys[] = {"dependencies", "devDependencies", "workspace"};
        for (int i = 0; i < 3; i++) {
            CliJson *d = cli_json_get(manifest, keys[i]);
            if (d && d->n) {
                fprintf(stderr, "manyan: the registry is not recorded: run `manyan -lock`, then `manyan -backend-pin %s@%s`\n", name, version);
                return;
            }
        }
        lock = tl_parse("{\"tlasm\": 1, \"requires\": {}, \"packages\": {}}", path);
    }
    CliJson *b = cli_json_get(lock, "backends"), *one = tl_json('o');
    if (!b || b->kind != 'o') b = tl_json('o'), tl_set(lock, "backends", b);
    tl_set(one, "version", tl_string(version));
    if (cli_json_get(pin, "release")) tl_set(one, "release", cli_json_get(pin, "release"));
    tl_set(one, "registry", tl_string(registry)), tl_set(one, "sha256", cli_json_get(pin, "sha256"));
    tl_set(b, name, one);
    tl_save_json(path, lock);
}

/* manyan -backend-pin NAME[@VERSION]: its version into the project's tlasm.json. */
static void bk_pin_write(const char *name, const char *version) {
    char *root = cli_tlasm_root(""), *path = tl_cat("%stlasm.json", root ? root : "");
#if FORKS
    tl_lock_project(root ? root : "");   /* as -add, which writes it too */
#endif
    char *text = tl_read_manifest(path);
    const char *from = NULL;   /* of registries read as such, the one that lists what is pinned */
    BkChecker c = {0};
    BkList index = {0};
    RegList l;
    if (reg_active(root ? root : "", &l)) {
        /* NAME@VERSION pins an installed build only if one of these registries
           lists it; a bare name, the version they give it (#1682) */
        const char *release = NULL, *sha = NULL, *pinned = bk_pin(root ? root : "", name, &release, &sha);
        if (!version || !pinned || strcmp(pinned, version)) sha = NULL;
        BkList have = {0};
        if (version) have = bk_installed(name);
        for (int i = 0; i < have.n && !c.name; i++)
            if (!strcmp(have.v[i].version, version) && (!sha || !strcmp(have.v[i].sha, sha))
                && (from = reg_listed(&l, name, have.v[i].version, have.v[i].sha))) c = have.v[i];
        if (!c.name) c = reg_install(&l, root ? root : "", name, version, sha), from = reg_from;
        reg_base = NULL;
    } else {
        index = bk_index_if(NULL, 0);
        /* @VERSION, from the pin's release if it is the pin's (#318); a bare name,
           the latest release's version (#1682), with no index the installed one. */
        const char *dir = root ? root : "";
        BkChecker *newest = !version && index.release ? bk_find(&index, name, NULL) : NULL;
        if (newest) {
            const char *release = NULL, *sha = NULL;
            bk_pin(dir, name, &release, &sha);
            version = newest->version;
            if (release && strcmp(release, index.release)) dir = NULL;   /* a pin of another release's archive is replaced whole */
        } else if (!version) dir = NULL;
        c = bk_resolve(dir, name, version, 0);
        if (!strcmp(c.release, "registry"))
            bk_die("the installed %s %s is of a registry this project does not name: name it, or run -backend-remove %s@%s", name, c.version, name, c.version);
    }
    bk_warn_exit(&c);
    CliJson *m = text ? tl_parse(text, path) : tl_parse("{\"tlasm\": 1}", path), *b = cli_json_get(m, "backends");
    if (!b) b = tl_json('o'), tl_set(m, "backends", b);
    if (b->kind != 'o') tl_die("%s: \"backends\" is not an object", path);
    CliJson *old = cli_json_get(b, name), *p = tl_json('o'), *h = tl_json('o');
    const char *ov = old && old->kind == 'o' ? cli_json_str(old, "version") : NULL, *orel = ov ? cli_json_str(old, "release") : NULL;
    CliJson *oh = ov && !strcmp(ov, c.version) && (!orel || (!from && !strcmp(orel, c.release))) ? cli_json_get(old, "sha256") : NULL;   /* of this archive: same release (#319) */
    for (int i = 0; oh && oh->kind == 'o' && i < oh->n; i++) if (oh->v[i]->kind == 's') tl_set(h, oh->keys[i]->s, oh->v[i]);   /* other systems' */
    const char *kept = cli_json_str(h, bk_target());   /* also of an install the pin was not asked about (#1659) */
    if (kept && strcmp(kept, c.sha)) bk_die("%s %s is installed with SHA-256 %s, not the pin's %s; %s is left as it was", name, c.version, c.sha, kept, path);
    /* every system's hash in the release's index, so a pin made here protects
       the others; none it has is changed */
    int listed = from != NULL, upstream = !listed && !strcmp(c.release, "upstream"), local = 0;
    if (listed) {   /* for each system, the last listed of its own, else of "any" */
        static const char *const targets[] = {"linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64"};
        reg_use(from);
        CliJson *j = reg_load(), *a = cli_json_get(j, "artifacts");
        if (!a) fprintf(stderr, "manyan: cannot read the registry %s: only %s's hash is pinned\n", from, bk_target());
        for (int k = 0; a && k < 4; k++)
            for (int any = 0; any < 2 && !cli_json_get(h, targets[k]); any++)
                for (int i = a->n - 1; i >= 0; i--)
                    if (reg_entry(a->v[i], name, any ? "any" : targets[k]) && !strcmp(cli_json_str(a->v[i], "version"), c.version)) {
                        tl_set(h, targets[k], tl_string(cli_json_str(a->v[i], "sha256")));
                        break;
                    }
        reg_base = NULL;
    }
    CliJson *builds = upstream ? bk_registry(&local) : NULL;
    if (upstream && !builds) fprintf(stderr, "manyan: cannot read registry.json: only %s's hash is pinned\n", bk_target());
    CliJson *fresh = tl_json('o');
    for (int i = 0; builds && i < builds->n; i++) {   /* the last listed of each */
        CliJson *e = builds->v[i];
        const char *n = cli_json_str(e, "checker"), *v = cli_json_str(e, "version"), *t = cli_json_str(e, "target"), *u = cli_json_str(e, "url"), *sum = cli_json_str(e, "sha256");
        if (n && v && t && u && sum && !strcmp(n, name) && !strcmp(v, c.version) && bk_word(t) && !strcmp(bk_url_release(u), "upstream")
            && strlen(sum) == 64 && strspn(sum, "0123456789abcdef") == 64) tl_set(fresh, t, tl_string(sum));
    }
    for (int i = 0; i < fresh->n; i++) if (!cli_json_get(h, fresh->keys[i]->s)) tl_set(h, fresh->keys[i]->s, fresh->v[i]);
    if (upstream || listed) index = (BkList){0};
    else if (!index.release || strcmp(index.release, c.release)) index = bk_index_if(c.release, 0);
    if (!upstream && !listed && !index.release) fprintf(stderr, "manyan: cannot read the index of release %s: only %s's hash is pinned\n", c.release, bk_target());
    for (int i = 0; index.release && i < index.all->n; i++) {
        CliJson *e = index.all->v[i];
        const char *n = cli_json_str(e, "checker"), *v = cli_json_str(e, "version"), *t = cli_json_str(e, "target"), *sum = cli_json_str(e, "sha256"), *was;
        if (strcmp(n, name) || strcmp(v, c.version) || !bk_word(t) || strlen(sum) != 64 || strspn(sum, "0123456789abcdef") != 64) continue;
        was = strcmp(t, bk_target()) ? cli_json_str(h, t) : c.sha;
        if (was && strcmp(was, sum)) bk_die("%s %s for %s has SHA-256 %s in release %s, not %s; %s is left as it was", name, c.version, t, sum, c.release, was, path);
        tl_set(h, t, tl_string(sum));
    }
    tl_set(h, bk_target(), tl_string(c.sha));
    tl_set(p, "version", tl_string(c.version));
    if (!listed) tl_set(p, "release", tl_string(c.release));   /* a registry's build is of no release of ours */
    tl_set(p, "sha256", h);
    tl_set(b, name, p);
    tl_save_json(path, m);
    printf("%s: %s %s\n", path, name, c.version);
    reg_lock_write(root ? root : "", m, name, c.version, from ? from : bk_beside(""), p);
}

/* Versions newest first: runs of digits as numbers, and a version before
   those that add a "-..." to it, as 1.8.0 before 1.8.0-pre. */
static int bk_newer(const void *x, const void *y) {
    const char *a = *(const char *const *)x, *b = *(const char *const *)y;
    while (*a && *b) {
        if (isdigit((unsigned char)*a) && isdigit((unsigned char)*b)) {
            char *after_a, *after_b;
            unsigned long long m = strtoull(a, &after_a, 10), n = strtoull(b, &after_b, 10);
            if (m != n) return m < n ? 1 : -1;
            a = after_a, b = after_b;
        } else if (*a != *b) return (unsigned char)*a < (unsigned char)*b ? 1 : -1;
        else a++, b++;
    }
    if (*a) return *a == '-' ? 1 : -1;
    if (*b) return *b == '-' ? -1 : 1;
    return 0;
}

static void bk_print_offered(const char *name, const char *version, const BkList *have) {
    int installed = 0;
    for (int j = 0; j < have->n; j++) installed |= !strcmp(have->v[j].version, version);
    printf("%s %s%s\n", name, version, installed ? " (installed)" : "");
}

static int bk_by_name(const void *x, const void *y) { return strcmp(*(const char *const *)x, *(const char *const *)y); }

static void bk_offer(const char ***list, int *n, const char *s) {
    for (int i = 0; i < *n; i++) if (!strcmp((*list)[i], s)) return;
    *list = cli_realloc(*list, sizeof **list * (size_t)(*n + 1));
    (*list)[(*n)++] = s;
}

/* The registry's versions with a build for this system; whether it was read. */
static void bk_list_builds(CliJson *a) {
    int n = 0;
    const char **names = NULL;
    for (int i = 0; i < a->n; i++) {
        const char *c = cli_json_str(a->v[i], "checker");
        if (c && bk_word(c) && (reg_base ? cli_json_str(a->v[i], "version") != NULL : bk_listed(a->v[i], c))) bk_offer(&names, &n, c);
    }
    if (n > 1) qsort(names, (size_t)n, sizeof *names, bk_by_name);
    for (int k = 0; k < n; k++) {
        const char **versions = NULL;
        int m = 0;
        for (int i = 0; i < a->n; i++)
            if (reg_base ? !strcmp(cli_json_str(a->v[i], "checker"), names[k]) : bk_listed(a->v[i], names[k])) bk_offer(&versions, &m, cli_json_str(a->v[i], "version"));
        if (m > 1) qsort(versions, (size_t)m, sizeof *versions, bk_newer);
        BkList have = bk_installed(names[k]);
        for (int i = 0; i < m; i++) bk_print_offered(names[k], versions[i], &have);
    }
}

/* The versions the registries of l list with a build for this system. */
static void reg_list_all(const RegList *l) {
    CliJson *all = tl_json('a');
    for (int k = 0; k < l->n; k++) {
        reg_use(l->v[k]);
        CliJson *j = reg_load(), *a = cli_json_get(j, "artifacts");
        if (!j) fprintf(stderr, "manyan: cannot read the registry %s\n", l->v[k]);
        for (int i = 0; a && i < a->n; i++) {
            const char *c = cli_json_str(a->v[i], "checker");
            if (!c || !bk_word(c)) continue;
            if (reg_entry(a->v[i], c, bk_target())) tl_set(all, NULL, a->v[i]);
            else if (reg_entry(a->v[i], c, "any")) tl_set(a->v[i], "target", tl_string(bk_target())), tl_set(all, NULL, a->v[i]);
        }
    }
    bk_list_builds(all);
}

/* -backend-list -all: every version with a build for this system, by
   registry.json; else by versions.json; else the latest index's. */
static void bk_list_all(void) {
    RegList l;
    if (reg_active("", &l)) { reg_list_all(&l); return; }
    int local = 0;
    CliJson *a = bk_registry(&local);
    if (a) { bk_list_builds(a); return; }
    const char *unread = NULL;
    CliJson *c = bk_versions(&unread);
    if (!c) {
        fprintf(stderr, "manyan: cannot read %s: listing the latest release's versions only\n", unread);
        BkList l = bk_index(NULL);
        for (int i = 0; i < l.n; i++) {
            BkList have = bk_installed(l.v[i].name);
            bk_print_offered(l.v[i].name, l.v[i].version, &have);
        }
        return;
    }
    for (int i = 0; i < c->n; i++) {
        const char *name = c->keys[i]->s;
        CliJson *versions = c->v[i];
        if (!bk_word(name) || versions->kind != 'o') continue;
        const char **here = NULL;
        int n = 0;
        for (int k = 0; k < versions->n; k++) {
            CliJson *builds = versions->v[k];
            int built = 0;
            for (int b = 0; builds->kind == 'a' && b < builds->n; b++)
                built |= cli_json_str(cli_json_get(builds->v[b], "sha256"), bk_target()) != NULL;
            if (!built || !bk_word(versions->keys[k]->s)) continue;
            here = cli_realloc(here, sizeof *here * (size_t)(n + 1));
            here[n++] = versions->keys[k]->s;
        }
        if (n > 1) qsort(here, (size_t)n, sizeof *here, bk_newer);
        BkList have = bk_installed(name);
        for (int k = 0; k < n; k++) bk_print_offered(name, here[k], &have);
    }
}

static int bk_command(int argc, char **argv) {
    /* -backend-registry URL and -backend-insecure, anywhere after the verb and
       before a -- */
    int kept = argc < 2 ? argc : 2, rest = 0;
    for (int i = 2; i < argc; i++) {
        rest |= !strcmp(argv[i], "--");
        if (!rest && !strcmp(argv[i], "-backend-insecure")) reg_insecure = 1;
        else if (!rest && !strcmp(argv[i], "-backend-registry")) {
            if (++i == argc) bk_die("-backend-registry takes a URL");
            reg_flag = argv[i];
        } else argv[kept++] = argv[i];
    }
    argc = kept, argv[argc] = NULL;
    const char *verb = argv[1] + strlen("-backend");
    if (!*verb) return bk_run(argc, argv);
    char *name = argc > 2 ? cli_strdup(argv[2]) : NULL, *version = name ? strchr(name, '@') : NULL;
    if (version) *version++ = 0;
    if (!strcmp(verb, "-list") && (argc == 2 || (argc == 3 && !strcmp(argv[2], "-all")))) {
        if (argc == 3) return bk_list_all(), 0;
        BkList l = bk_installed(NULL);
        for (int i = 0; i < l.n; i++) printf("%s %s %s release %s\n", l.v[i].name, l.v[i].version, bk_target(), l.v[i].release);
        return 0;
    }
    if (argc == 3 && name && bk_word(name) && (!version || bk_word(version))) {
        if (!strcmp(verb, "-install")) {
            RegList l;
            BkList index;
            BkChecker i = {0};
            if (reg_active("", &l)) {   /* a pinned install is of the pin's digest */
                const char *release = NULL, *sha = NULL, *pinned = bk_pin("", name, &release, &sha), *want = version ? version : pinned;
                if (!pinned || strcmp(pinned, want)) sha = NULL;
                i = reg_install(&l, "", name, want, sha);
            }
            if (!i.name) {
                BkChecker *c = bk_locate(&index, name, version, NULL, NULL);
                i = bk_install(&index, c);
            }
            bk_warn_exit(&i);
            printf("%s %s: %s\n", i.name, i.version, i.where);
            return 0;
        }
        if (!strcmp(verb, "-remove")) {
            char *where = version ? bk_where(name, version) : tl_cat("%s/%s", bk_dir(), name);
            if (access(where, F_OK)) bk_die("%s%s%s is not installed", name, version ? " " : "", version ? version : "");
            /* out of place whole first, as an install comes: a removal stopped part-way leaves none */
            char *gone = bk_scratch(bk_dir());
            struct stat st;
            if (!stat(where, &st)) (void)chmod(where, (st.st_mode & 07777) | S_IRWXU);   /* a directory moves only if writable */
            if (rename(where, tl_cat("%s/old", gone)) || cli_remove(gone)) bk_die("cannot remove %s", where);
            bk_nmade--;
            return 0;
        }
        if (!strcmp(verb, "-pin")) return bk_pin_write(name, version), 0;
    }
    fprintf(stderr, "usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC | -backend-list [-all] | -backend-install NAME[@VERSION] | -backend-remove NAME[@VERSION] | -backend-pin NAME[@VERSION], each with [-backend-registry URL] [-backend-insecure]\n");
    return MANYAN_ERROR;
}
#else
static int bk_command(int argc, char **argv) {
    (void)argc, (void)argv;
    fprintf(stderr, "manyan: -backend needs a system with fork, which this build's has not\n");
    return MANYAN_ERROR;
}
#endif

#ifdef __GLIBC__
#include <malloc.h>
#endif

static int run(int argc, char **argv) {
#ifdef __GLIBC__
    /* A state's evaluation frees its chunks as the next one asks for them
       again, hundreds of MB late in a long trace: kept, or each state faults
       its pages in anew (#169). The peak has been paid for by then. */
    mallopt(M_TRIM_THRESHOLD, 1 << 30), mallopt(M_MMAP_THRESHOLD, 32 << 20);
#endif
#ifdef _WIN32
    _setmode(_fileno(stdout), _O_BINARY), _setmode(_fileno(stderr), _O_BINARY);   /* lines end in \n, as elsewhere */
#endif
    if (manyan_std_init()) { fprintf(stderr, "manyan: out of memory\n"); return MANYAN_ERROR; }
    if (argc == 2 && !strcmp(argv[1], "-mcp")) return mcp_serve(argv[0]);
    if (argc >= 2 && !strcmp(argv[1], "-join")) return manyan_join(argc, argv, command_options);
    if (argc >= 2 && !strncmp(argv[1], "-backend", 8)) return bk_command(argc, argv);
    if (argc >= 2 && (!strcmp(argv[1], "-add") || !strcmp(argv[1], "-remove") || !strcmp(argv[1], "-lock") || !strcmp(argv[1], "-sync") || !strcmp(argv[1], "-test"))) return tlasm_command(argc, argv);
    ManyanOptions o;
    int status = command_options(argc, argv, &o);
    if (status >= 0) return status;
#ifdef __linux__
    /* The kernel kills what does not fit, with no counts. Not under `ulimit
       -f`: a budget counts shared memory in a file (map_counted), which that
       caps. */
    struct rlimit files;
    manyan_set_memory_default(!getrlimit(RLIMIT_FSIZE, &files) && files.rlim_cur == RLIM_INFINITY);
#endif
#if !defined _WIN32 && !defined __EMSCRIPTEN__
    if (result_path) catch_to_write();
#endif
    status = manyan_check(&o);
    manyan_set_memory_default(0);   /* a process may check again (tests/again.c) */
    if (result_path) status = write_result(status);
#if !defined _WIN32 && !defined __EMSCRIPTEN__
    end_as_signalled();
#endif
#ifdef MANYAN_LEAK_CHECK
    __lsan_do_leak_check();   /* what manyan_check made and returned without is lost */
#endif
    return status;
}

int main(int argc, char **argv) {
    atexit(cli_release);   /* first, so last: after what reads the command's memory */
#ifdef SIGXFSZ
    signal(SIGXFSZ, SIG_IGN);   /* a write past `ulimit -f` fails, and is told, as a full disk's (#1681) */
#endif
    int status = run(argc, argv);
    /* What was printed is output too: a full disk loses it as it does a file's. */
    int e = fflush(stdout) ? errno : 0;
    if (!e && !ferror(stdout)) return status;
    fprintf(stderr, "manyan: writing standard output%s%s\n", e ? ": " : " failed", e ? strerror(e) : "");
    return status == MANYAN_OK ? MANYAN_ERROR_SYSTEM : status;
}

/* manyan_explore with the options of a command line, for a caller with no
   ManyanOptions to fill, as JavaScript's of WebAssembly. */
int manyan_explore_args(int argc, char **argv) {
    if (manyan_std_init()) return MANYAN_ERROR;
    ManyanOptions o;
    int status = command_options(argc, argv, &o);
    return status < 0 ? manyan_explore(&o) : MANYAN_ERROR;   /* as -version: no model */
}

/* manyan_check_ir with the options of a command line, its SPEC any name,
   and -result written as the executable writes it: JavaScript's IR. */
int manyan_check_ir_args(const ManyanIR *ir, int argc, char **argv) {
    if (manyan_std_init()) return MANYAN_ERROR;
    ManyanOptions o;
    int status = command_options(argc, argv, &o);
    if (status >= 0) return status;
    status = manyan_check_ir(ir, &o);
    if (result_path) status = write_result(status);
    return status;
}
