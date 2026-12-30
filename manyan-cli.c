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
#ifdef __SAFE_C__
#include "manyan-libc.h"
#else
extern int renameat(int, const char *, int, const char *);
/* Nor BSD's, in <sys/file.h>. */
extern int flock(int, int);
#endif
#ifndef LOCK_EX
#define LOCK_EX 2
#define LOCK_NB 4
#endif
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

/* The list of blocks reads each one's header before the memory it gave out,
   which Safe C's bounds cannot describe: the allocator is taken on trust. */
__unsafe static void *cli_link(CliBlock *b) { __unsafe {
    b->link.prev = &cli_blocks, b->link.next = cli_blocks.link.next;
    cli_blocks.link.next->link.prev = b, cli_blocks.link.next = b;
    return __unsafe_forge_bidi_indexable(char *, b, sizeof *b + 1) + sizeof *b;
}}

/* Takes p's block off the list; NULL for NULL. */
__unsafe static CliBlock *_Nullable cli_unlink(void *p) { __unsafe {
    if (!p) return NULL;
    CliBlock *b = __unsafe_forge_bidi_indexable(CliBlock *, (uintptr_t)p - sizeof(CliBlock), sizeof(CliBlock));
    b->link.prev->link.next = b->link.next, b->link.next->link.prev = b->link.prev;
    return b;
}}

__unsafe static void *cli_alloc(size_t n) {
    if (n > SIZE_MAX - sizeof(CliBlock)) allocated(NULL);
    return cli_link(allocated(malloc(sizeof(CliBlock) + n)));
}
__unsafe static void *cli_calloc(size_t n, size_t size) {
    if (size && n > SIZE_MAX / size) allocated(NULL);
    return memset(cli_alloc(n * size), 0, n * size);
}
__unsafe static void *cli_realloc(void *p, size_t n) {
    if (n > SIZE_MAX - sizeof(CliBlock)) allocated(NULL);
    return cli_link(allocated(realloc(cli_unlink(p), sizeof(CliBlock) + n)));
}
__unsafe static void cli_free(void *p) { free(cli_unlink(p)); }
__unsafe static void cli_release(void) { __unsafe {
    while (cli_blocks.link.next != &cli_blocks) cli_free(__unsafe_forge_bidi_indexable(void *, (uintptr_t)cli_blocks.link.next + sizeof(CliBlock), 1));
}}

__unsafe static char *cli_strndup(const char *s, size_t n) { __unsafe {
    size_t length = strnlen(s, n);
    char *p = __unsafe_forge_bidi_indexable(char *, cli_alloc(length + 1), length + 1);
    memcpy(p, __unsafe_forge_bidi_indexable(const char *, s, length), length);
    p[length] = 0;
    return p;
}}
static char *cli_strdup(const char *s) { return cli_strndup(s, SIZE_MAX); }
/* manyan_tlasm_root's, on the command's list: its own is the caller's. */
__unsafe static char *_Nullable cli_tlasm_root(const char *dir) { __unsafe {
    char *root = manyan_tlasm_root(dir), *copy = root ? cli_strdup(root) : NULL;
    (free)(root);
    return copy;
}}

/* A growable byte buffer; s is its owner's to free. */
typedef struct { char *s; size_t n, cap; } CliBuf;

__unsafe static void put(CliBuf *b, const char *__counted_by_or_null(n) s, size_t n) { __unsafe {
    if (n > SIZE_MAX / 2 - b->n - 1) allocated(NULL);
    if (b->n + n + 1 > b->cap) {
        b->cap = (b->n + n + 1) * 2;
        b->s = cli_realloc(b->s, b->cap);
    }
    char *to = __unsafe_forge_bidi_indexable(char *, b->s, b->cap);
    if (n) memcpy(&to[b->n], s, n);   /* s may be NULL, as an empty output */
    b->n += n;
    to[b->n] = 0;
}}

static void put_string(CliBuf *b, const char *s) { __unsafe { size_t n = strlen(s); put(b, __unsafe_forge_bidi_indexable(const char *, s, n), n); } }   /* a string holds its strlen */
/* put takes a string to safe-c: these are for bytes that are none. */
static void put_bytes(CliBuf *b, const char *__counted_by(n) bytes, size_t n) { put(b, bytes, n); }
__unsafe static void put_buffer(CliBuf *b, const CliBuf *from) { put(b, from->s, from->n); }

#if defined(__GNUC__)
__attribute__((format(printf, 2, 3)))
#endif
__unsafe static void put_format(CliBuf *b, const char *__null_terminated fmt, ...) { __unsafe {
    va_list ap, again;
    va_start(ap, fmt);
    va_copy(again, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n > 0) {
        char *text = __unsafe_forge_bidi_indexable(char *, cli_alloc((size_t)n + 1), (size_t)n + 1);
        vsnprintf(text, (size_t)n + 1, fmt, again);
        put(b, text, (size_t)n);
        cli_free(text);
    }
    va_end(again);
}}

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

/* s past k bytes, but never past its end. */
static const char *__null_terminated cli_drop(const char *__null_terminated s, size_t k) {
    for (; k && *s; k--) s++;
    return s;
}

/* How many bytes at the start of s are of set, or are none of it. */
static size_t cli_span(const char *__null_terminated s, const char *__null_terminated set) { return strspn(s, set); }
static size_t cli_cspan(const char *__null_terminated s, const char *__null_terminated set) { return strcspn(s, set); }

/* The environment's value of name, or NULL: a string that stays. */
__unsafe static const char *__null_terminated _Nullable cli_env(const char *__null_terminated name) {
    return __unsafe_forge_null_terminated(const char *, getenv(name));
}

/* A string's n bytes, and a buffer's: safecc takes their count on trust. */
__unsafe static const char *__counted_by(n) cli_view(const char *__null_terminated s, size_t n) { return (void)n, __unsafe_forge_bidi_indexable(const char *, s, n); }
__unsafe static const char *__counted_by(n) cli_window(const char *__single s, size_t n) { return (void)n, __unsafe_forge_bidi_indexable(const char *, s, n); }

/* A buffer a 0 ends, as put and cli_read_file leave theirs, as a string. */
__unsafe static char *__null_terminated cli_ended(char *__single s) { return __unsafe_forge_null_terminated(char *, s); }

/* Byte i of s's n, or 0 past them: what parses reads through this. */
static char cli_byte(const char *__counted_by(n) s, size_t n, size_t i) {
    if (i < n) return s[i];
    return 0;
}

/* Whether the bytes of s from i on start with prefix. */
static int cli_has(const char *__counted_by(n) s, size_t n, size_t i, const char *__null_terminated prefix) {
    for (; *prefix; prefix = cli_next(prefix), i++)
        if (i >= n || cli_byte(s, n, i) != *prefix) return 0;
    return 1;
}

/* A copy of the k bytes of s from i on, as a string. */
__unsafe static char *__null_terminated cli_copy(const char *__counted_by(k) s, size_t k) {
    char *p = __unsafe_forge_bidi_indexable(char *, cli_alloc(k + 1), k + 1);
    memcpy(p, s, k);
    p[k] = 0;
    return __unsafe_forge_null_terminated(char *, p);
}
static char *__null_terminated cli_part(const char *__counted_by(n) s, size_t n, size_t i, size_t k) {
    if (i > n) i = n;
    if (k > n - i) k = n - i;
    return cli_copy(s + i, k);
}


/* What follows prefix in s, or NULL where s does not start with it. */
static const char *__null_terminated _Nullable cli_after(const char *__null_terminated s, const char *__null_terminated prefix) {
    for (; *prefix; s++, prefix++)
        if (!*s || *s != *prefix) return NULL;
    return s;
}

static void put_json_bytes(CliBuf *b, const char *__counted_by(n) s, size_t n) { __unsafe {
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
}}

static void put_json_string(CliBuf *b, const char *s) { __unsafe { size_t n = strlen(s); put_json_bytes(b, __unsafe_forge_bidi_indexable(const char *, s, n), n); } }   /* a string holds its strlen */

static void put_value(CliBuf *b, ManyanValue *v) {
    char *json = manyan_value_json(v);
    put_string(b, cli_ended(json));
    free(json);
}

static _Thread_local size_t cli_read_size;   /* the bytes cli_read_file read last */

/* The file's bytes and a 0 after them, the caller's to free, or NULL. */
/* All of f, which it closes. */
static char *_Nullable cli_read_stream(FILE *f) {
    CliBuf b = {0};
    char chunk[1 << 16];   /* not the file's size: a pipe has none */
    for (size_t got; (got = fread(chunk, 1, sizeof chunk, f)) > 0;) put(&b, chunk, got);
    int failed = ferror(f);
    fclose(f);
    if (failed) {   /* not what was read before it (#1674) */
        cli_free(b.s);
        return NULL;
    }
    if (!b.s) put(&b, "", 0);
    cli_read_size = b.n;
    return b.s;
}

static char *_Nullable cli_read_file(const char *path) {
    FILE *f = fopen(path, "rb");
    return f ? cli_read_stream(f) : NULL;
}

#if FORKS
__unsafe static void cli_own_path(char *__counted_by(cap) path, size_t cap) { __unsafe {
#ifdef __APPLE__
    uint32_t size = (uint32_t)cap;
    if (_NSGetExecutablePath(path, &size)) snprintf(path, cap, "unknown");
#else
    ssize_t n = readlink("/proc/self/exe", path, cap - 1);
    if (n > 0) path[n] = 0;
    else snprintf(path, cap, "unknown");
#endif
}}
#endif


static ManyanResult main_result;   /* what the executable found, for a program wrapping it: tests/result.c */
static FILE *_Nullable result_file;   /* -result FILE */
static const char *_Nullable result_path;

/* The result in JSON, as the executable ends: as the npm package's result is.
   The exit status, after a check's of status. */
__unsafe static int write_result(int status) { __unsafe {
    const ManyanResult *r = &main_result;
    CliBuf b = {0};
    put_string(&b, "{\"states\":[");
    for (size_t i = 0; i < r->length; i++) put_string(&b, i ? "," : ""), put_value(&b, __unsafe_forge_single(ManyanValue *, __unsafe_forge_bidi_indexable(ManyanValue *const *, r->states, r->length * sizeof(ManyanValue *))[i]));
    put_string(&b, "],\"actions\":[");
    for (size_t i = 0; i < r->length + (r->loop > 0); i++) put_string(&b, i ? "," : ""), put_value(&b, __unsafe_forge_single(ManyanValue *, __unsafe_forge_bidi_indexable(ManyanValue *const *, r->actions, (r->length + 1) * sizeof(ManyanValue *))[i]));
    put_format(&b, "],\"loop\":%zu,\"violated\":[", r->loop);
    const char *const *violated = __unsafe_forge_bidi_indexable(const char *const *, r->violated, SIZE_MAX / 2);
    for (size_t i = 0; violated[i]; i++) put_string(&b, i ? "," : ""), put_json_string(&b, violated[i]);
    put_string(&b, "]");
    const char *names[] = {"generated", "distinct", "left", "depth"};
    int64_t counts[] = {r->generated, r->distinct, r->left, r->depth};
    for (int i = 0; i < 4; i++)
        if (counts[i] < 0) put_format(&b, ",\"%s\":null", names[i]);
        else put_format(&b, ",\"%s\":%" PRId64, names[i], counts[i]);
    put_string(&b, "}\n");
    fwrite(b.s, 1, b.n, result_file);
    int lost = ferror(result_file);
    if (fclose(result_file)) lost = 1;
    cli_free(b.s);
    if (lost) fprintf(stderr, "manyan: cannot write %s\n", result_path);
    result_file = NULL, result_path = NULL;   /* a check after this one in the process has none */
    return lost && status == MANYAN_OK ? MANYAN_ERROR_SYSTEM : status;
}}

/* What safecc takes on trust of the command line and of libc: each string is
   terminated, and so is what strtok, strtoll and strtod give of one. */
__unsafe static const char *__null_terminated cli_string(char *__single s) { return __unsafe_forge_null_terminated(const char *, s); }
static int cli_casecmp(const char *a, const char *b) { return strcasecmp(a, b); }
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

__unsafe static CliJson *cli_json_new(void) { return cli_calloc(1, sizeof(CliJson)); }
/* v after j's last value, under the name key, NULL in an array. */
__unsafe static void cli_json_push(CliJson *j, CliJson *_Nullable key, CliJson *v) {
    size_t size = sizeof *j->v * (size_t)(j->n + 1);   /* a name's is the same */
    CliJson *__single *values = __unsafe_forge_bidi_indexable(CliJson *__single *, cli_realloc(j->v, size), size);
    CliJson *__single *keys = __unsafe_forge_bidi_indexable(CliJson *__single *, cli_realloc(j->keys, size), size);
    values[j->n] = v, keys[j->n] = key;
    j->v = values, j->keys = keys, j->n++;
}

static CliJson *_Nullable cli_json_parse(const char *__null_terminated *p, int depth) {
    *p = cli_skip(*p, " \t\r\n");
    CliJson *__single j = cli_json_new();
    char c = **p;
    if (depth > 64) return NULL;
    if (c == '{' || c == '[') {
        j->kind = c == '{' ? 'o' : 'a';
        for (*p = cli_next(*p);;) {
            *p = cli_skip(*p, " \t\r\n,");
            if (**p == (c == '{' ? '}' : ']')) { *p = cli_next(*p); return j; }
            CliJson *__single _Nullable key = NULL;
            if (c == '{') {
                if (!(key = cli_json_parse(p, depth + 1)) || key->kind != 's') return NULL;
                *p = cli_skip(*p, " \t\r\n");
                if (**p != ':') return NULL;
                *p = cli_next(*p);
            }
            CliJson *v = cli_json_parse(p, depth + 1);
            if (!v) return NULL;
            cli_json_push(j, key, v);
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
                    put_bytes(&b, out, (size_t)n);
                    continue;
                }
                for (const char *__null_terminated at = "b\bf\fn\nr\rt\t"; *at; at = cli_next(cli_next(at)))
                    if (*at == e) {
                        e = *cli_next(at);
                        break;
                    }
            }
            put_bytes(&b, &e, 1);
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

/* The i-th of j's values, and of its names, i within them. */
__unsafe static CliJson *cli_json_at(const CliJson *j, int i) {
    if (i < 0 || i >= j->n) fputs("manyan: no such JSON value\n", stderr), exit(MANYAN_ERROR);
    return __unsafe_forge_bidi_indexable(CliJson *__single *, j->v, sizeof *j->v * (size_t)j->n)[i];
}
__unsafe static CliJson *cli_json_name(const CliJson *j, int i) {
    if (i < 0 || i >= j->n) fputs("manyan: no such JSON value\n", stderr), exit(MANYAN_ERROR);
    return __unsafe_forge_bidi_indexable(CliJson *__single *, j->keys, sizeof *j->keys * (size_t)j->n)[i];
}
/* Whether name is the n bytes at key, a 0 among them or not. */
static int cli_json_named(const CliJson *name, const char *key, int n) { __unsafe { return name->n == n && !memcmp(name->s, __unsafe_forge_bidi_indexable(const char *, key, n), (size_t)n); } }

/* The index of the name that is the n bytes at key; j->n where j has none. */
static int cli_json_index(const CliJson *j, const char *key, int n) {
    int i = 0;
    while (i < j->n && !cli_json_named(cli_json_name(j, i), key, n)) i++;
    return i;
}

static const char *__null_terminated cli_json_key(const CliJson *j, int i) { return cli_string(cli_json_name(j, i)->s); }
/* j, a string, as JSON: its n bytes, a 0 among them or not. */
__unsafe static void cli_json_write_string(CliBuf *b, const CliJson *j) { put_json_bytes(b, j->s, (size_t)j->n); }

/* cli_json_get, on a j that its caller says it does not change: what is found
   is only to be read. */
static CliJson *_Nullable cli_json_in(const CliJson *_Nullable j, const char *key) {
    if (!j || j->kind != 'o') return NULL;
    int i = cli_json_index(j, key, (int)strlen(key));
    return i < j->n ? cli_json_at(j, i) : NULL;
}
static CliJson *_Nullable cli_json_get(CliJson *_Nullable j, const char *key) { return cli_json_in(j, key); }

static const char *__null_terminated _Nullable cli_json_str(const CliJson *_Nullable j, const char *key) {
    CliJson *_Nullable v = cli_json_in(j, key);
    return v && v->kind == 's' ? cli_string(v->s) : NULL;
}

/* The directory at or above dir ("" the current one, else ending in /) that
   has a tlasm.json, or NULL. */
/* stat of head and tail, one after the other. */
__unsafe static int cli_stat_of(const char *head, const char *tail, struct stat *st) {
    CliBuf path = {0};
    put_format(&path, "%s%s", head, tail);
    int failed = stat(path.s, st);
    cli_free(path.s);
    return failed;
}
/* The directory above dir, which is "" or ends with '/'. */
__unsafe static char *cli_parent(const char *dir) {
    CliBuf parent = {0};
    put_format(&parent, "%s../", dir);
    return parent.s;
}

static char *_Nullable cli_tlasm_nearest(const char *dir) {
    for (char *__single p = cli_strdup(dir);;) {
        struct stat here, up;
        const char *__null_terminated at = cli_string(p);
        int found = !cli_stat_of(at, "tlasm.json", &here);
        int top = cli_stat_of(at, ".", &here) || cli_stat_of(at, "..", &up) || (here.st_dev == up.st_dev && here.st_ino == up.st_ino);
        if (found) return p;
        if (top) {   /* the file system's root is its own parent */
            cli_free(p);
            return NULL;
        }
        char *__single parent = cli_parent(at);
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
    const char *__null_terminated star = "", *__null_terminated taken = "";   /* what follows the last *, and where it takes to */
    int starred = 0, begins = 1;   /* whether a * can take more, and rel begins a component */
    for (;;) {
        if (*pattern == '*') {
            if (*rel == '.' && begins) return 0;
            pattern = cli_next(pattern);
            star = pattern, taken = rel, starred = 1;
        } else if (*pattern == *rel) {
            if (!*rel) return 1;
            if (*rel == '/') starred = 0;   /* no * before it takes more */
            begins = *rel == '/';
            pattern = cli_next(pattern), rel = cli_next(rel);
        } else {
            if (!starred || !*taken || *taken == '/') return 0;
            taken = cli_next(taken);   /* past a byte that is no '/' */
            pattern = star, rel = taken, begins = 0;
        }
    }
}

/* Whether a pattern of list matches the directory rel. */
static int cli_tl_matches(CliJson *list, const char *rel) {
    for (int i = 0; list && list->kind == 'a' && i < list->n; i++) {
        CliJson *__single one = cli_json_at(list, i);
        if (one->kind == 's' && cli_tl_glob(cli_string(one->s), rel)) return 1;
    }
    return 0;
}

/* The absolute path of path, "" the current directory, in real; whether it
   has one. */
__unsafe static int cli_real(const char *path, char real[PATH_MAX]) { return cli_tl_realpath(*path ? path : ".", real) != NULL; }
/* What of the path real is below the directory top, or NULL. */
static const char *__null_terminated _Nullable cli_below(const char *__null_terminated real, const char *__null_terminated top) {
    for (; *top; top = cli_next(top), real = cli_next(real)) {
        if (*top == '/' && !*cli_next(top)) break;   /* the file system's root */
        if (*real != *top) return NULL;
    }
    return *real == '/' ? cli_next(real) : NULL;
}

/* The directory of the workspace that lists the project at root, else root:
   the first "workspace" above it, as peek reads manifests, is the only one
   asked. */
static char *cli_tlasm_workspace(const char *root, CliJson *_Nullable (*peek)(const char *dir)) {
    char real_path[PATH_MAX], top_path[PATH_MAX], below_path[PATH_MAX] = "";
    if (!cli_real(root, real_path)) return cli_strdup(root);
    const char *__null_terminated real = cli_string(real_path);
    for (char *__single p = cli_strdup(root);;) {
        const char *__null_terminated at = cli_string(p);
        if (!cli_real(at, top_path)) break;
        const char *__null_terminated top = cli_string(top_path);
        if (!strcmp(top, cli_string(below_path))) break;   /* the file system's root is its own parent */
        CliJson *ws = cli_json_get(peek(at), "workspace");
        if (ws) {
            if (!strcmp(top, real)) return p;
            const char *__null_terminated _Nullable rel = cli_below(real, top);
            if (rel && cli_tl_matches(cli_json_get(ws, "members"), rel) && !cli_tl_matches(cli_json_get(ws, "exclude"), rel)) return p;
            break;
        }
        snprintf(below_path, sizeof below_path, "%s", top);
        p = cli_parent(at);
    }
    return cli_strdup(root);
}

static void cli_json_write(CliBuf *b, CliJson *_Nullable j) {
    if (!j || !j->kind) { put_string(b, "null"); return; }
    if (j->kind == 't' || j->kind == 'f') { put_string(b, j->kind == 't' ? "true" : "false"); return; }
    if (j->kind == 'n') { j->s ? put_string(b, cli_string(j->s)) : put_format(b, "%.17g", j->num); return; }
    if (j->kind == 's') { cli_json_write_string(b, j); return; }
    put_string(b, j->kind == 'o' ? "{" : "[");
    for (int i = 0; i < j->n; i++) {
        if (i) put_string(b, ",");
        if (j->kind == 'o') cli_json_write(b, cli_json_name(j, i)), put_string(b, ":");
        cli_json_write(b, cli_json_at(j, i));
    }
    put_string(b, j->kind == 'o' ? "}" : "]");
}

static int command_options(int argc, char **__counted_by(argc) argv, ManyanOptions *o);

static const char *__null_terminated mcp_self = "";   /* the executable, which each check runs */
static FILE *_Nullable mcp_out;        /* the responses: standard output, which manyan's own printing leaves */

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

/* The checker's argv: n arguments, then NULL, in cap places. */
typedef struct { const char *__null_terminated _Nullable *__counted_by(cap) v; int cap, n; } BkArgs;
__unsafe static void bk_push(BkArgs *a, const char *__null_terminated s) {
    if (a->n + 2 > a->cap) {
        int cap = 2 * a->n + 16;
        size_t size = sizeof *a->v * (size_t)cap;
        a->v = __unsafe_forge_bidi_indexable(const char *__null_terminated _Nullable *, cli_realloc((void *)a->v, size), size), a->cap = cap;
    }
    a->v[a->n++] = s, a->v[a->n] = NULL;
}
/* The end of a tool's command line, after manyan and the tool's own options:
   "args", -config, then the spec. */
static void mcp_argv(BkArgs *argv, CliJson *_Nullable a, const char *__null_terminated spec) {
    CliJson *args = cli_json_get(a, "args");
    for (int i = 0; args && args->kind == 'a' && i < args->n; i++) {
        CliJson *__single v = cli_json_at(args, i);
        if (v->kind == 's') bk_push(argv, cli_string(v->s));
    }
    const char *__null_terminated _Nullable config = cli_json_str(a, "config");
    if (config) bk_push(argv, "-config"), bk_push(argv, config);
    bk_push(argv, spec);
}

/* command_options takes main's argv, and writes none of it. */
__unsafe static int mcp_options(const BkArgs *argv, ManyanOptions *o) { return command_options(argv->n, (void *)argv->v, o); }


#if FORKS
/* argv, which ends with NULL, in this process's place: it returns only where
   it cannot. */
__unsafe static void cli_exec(char **argv) {
    execvp(argv[0], argv);
    fprintf(stderr, "manyan: cannot run %s\n", argv[0]);
}

/* argv run as a process of its own, no shell: its standard output in out,
   and its errors there too (errors 1), where this one's go (-1) or nowhere
   (0); its exit status. */
__unsafe static int run_program(char **argv, CliBuf *out, int errors) {
    int fd[2];
    if (pipe(fd)) return MANYAN_ERROR;
    fflush(NULL);
    pid_t pid = fork();
    if (!pid) {
        dup2(fd[1], 1), close(fd[0]), close(fd[1]);
        if (errors >= 0) dup2(errors ? 1 : open("/dev/null", O_WRONLY), 2);
        cli_exec(argv);
        _exit(MANYAN_ERROR);
    }
    close(fd[1]);
    char chunk[4096];
    ssize_t n;
    while (((n = read(fd[0], chunk, sizeof chunk)) > 0 && n <= (ssize_t)sizeof chunk) || (n < 0 && errno == EINTR))
        if (n > 0) put_bytes(out, chunk, (size_t)n);
    close(fd[0]);
    int status = 0;
    if (pid < 0 || waitpid(pid, &status, 0) < 0 || n < 0) return MANYAN_ERROR;   /* not part of the output (#1674) */
    return WIFEXITED(status) ? WEXITSTATUS(status) : MANYAN_ERROR;
}
#endif

/* What the command line printed, its standard output and error, in out:
   its exit status. */
__unsafe static int mcp_run(const BkArgs *argv, CliBuf *out) {
#if FORKS
    return run_program((void *)argv->v, out, 1);   /* execvp changes none */
#else
    (void)argv;
    put_string(out, "manyan: -mcp runs a check as a process of its own, which this build cannot\n");
    return MANYAN_ERROR;
#endif
}

/* f's text, removed. */
static void mcp_slurp(const char *__null_terminated path, CliBuf *out) {
    FILE *f = fopen(path, "rb");
    char chunk[4096];
    for (size_t n; f && (n = fread(chunk, 1, sizeof chunk, f)) > 0 && n <= sizeof chunk;) put_bytes(out, chunk, n);
    if (f) fclose(f);
    remove(path);
}

/* The answer of tool name to its arguments a, in text: 1 if it is an
   error of the tool, as arguments it cannot take, not a check's verdict. */
static int mcp_tool(const char *__null_terminated name, CliJson *_Nullable a, CliBuf *text) {
    char result_path[4096], tmp_path[4096];
    const char *set = getenv("TMPDIR"), *dir = set ? set : "/tmp";
    snprintf(result_path, sizeof result_path, "%s/manyan-mcp-%ld.json", dir, (long)getpid());
    snprintf(tmp_path, sizeof tmp_path, "%s/manyan-mcp-%ld.out", dir, (long)getpid());
    const char *__null_terminated result = cli_string(result_path), *__null_terminated tmp = cli_string(tmp_path);
    if (!strcmp(name, "next_states") || !strcmp(name, "evaluate")) {
        CliJson *id = cli_json_get(a, "id");
        const char *expr = cli_json_str(a, "expression");
        if (!id || id->kind != 'n' || (*name == 'e' && !expr)) return put_string(text, "next_states takes an id, and evaluate an expression too"), 1;
        const char *answer = *name == 'n' ? manyan_next((long)id->num) : manyan_eval((long)id->num, expr ? expr : "");
        if (!answer) return put_string(text, "No spec is loaded: explore loads one."), 1;
        put_string(text, answer);
        return !strncmp(answer, "{\"error\"", 8);
    }
    const char *__null_terminated _Nullable spec = cli_json_str(a, "spec");
    if (!spec) return put_string(text, "The spec's path is missing."), 1;
    if (!strcmp(name, "explore")) {   /* in this process: what loading printed, then the initial states */
        BkArgs argv = {0};
        bk_push(&argv, mcp_self);
        mcp_argv(&argv, a, spec);
        ManyanOptions o;
        fflush(stdout);
        int saved = dup(1), f = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (f >= 0) dup2(f, 1), close(f);
        int status = mcp_options(&argv, &o);
        status = status < 0 ? manyan_explore(&o) : MANYAN_ERROR;   /* as -version: no model */
        fflush(stdout);
        dup2(saved, 1), close(saved);
        mcp_slurp(tmp, text);
        if (status) return put_format(text, "exit %d\n", status), 1;
        put_string(text, manyan_initial());
        return 0;
    }
    BkArgs argv = {0};
    CliBuf inv = {0};
    char traces[48], depth[32], seed[32];   /* argv points into them */
    int generate = !strcmp(name, "generate_test");
    if (!strcmp(name, "simulate")) {
        CliJson *t = cli_json_get(a, "traces"), *d = cli_json_get(a, "depth"), *s = cli_json_get(a, "seed");
        snprintf(traces, sizeof traces, "num=%ld", t && t->kind == 'n' ? (long)t->num : 1L);
        snprintf(depth, sizeof depth, "%ld", d && d->kind == 'n' ? (long)d->num : 100L);
        snprintf(seed, sizeof seed, "%lld", s && s->kind == 'n' ? (long long)s->num : (long long)time(NULL));
        bk_push(&argv, mcp_self), bk_push(&argv, "-result"), bk_push(&argv, result), bk_push(&argv, "-simulate");
        bk_push(&argv, cli_string(traces)), bk_push(&argv, "-depth"), bk_push(&argv, cli_string(depth));
        bk_push(&argv, "-seed"), bk_push(&argv, cli_string(seed));
    } else if (!strcmp(name, "validate_trace")) {
        const char *__null_terminated _Nullable trace = cli_json_str(a, "trace");
        if (!trace) return put_string(text, "The trace's path is missing."), 1;
        bk_push(&argv, mcp_self), bk_push(&argv, "-validateTrace"), bk_push(&argv, trace);
    } else if (generate) {
        const char *__null_terminated _Nullable test = cli_json_str(a, "test");
        if (!test) return put_string(text, "The test is missing."), 1;
        bk_push(&argv, mcp_self), bk_push(&argv, "-result"), bk_push(&argv, result), bk_push(&argv, "-inv");
        put_format(&inv, "~(%s)", test);
        bk_push(&argv, cli_string(inv.s));
    } else if (strcmp(name, "check")) return put_format(text, "There is no tool %s.", name), 1;
    else bk_push(&argv, mcp_self), bk_push(&argv, "-result"), bk_push(&argv, result);
    mcp_argv(&argv, a, spec);
    remove(result);
    CliBuf out = {0};
    int status = mcp_run(&argv, &out);
    if (generate) {   /* the behavior the check found, which violates the test's negation */
        CliBuf found = {0};
        mcp_slurp(result, &found);
        if (status == MANYAN_VIOLATION_SAFETY && found.n) { put_string(text, cli_string(found.s)); return 0; }
        put_string(text, status ? "" : "No reachable state satisfies the test.\n");
    } else remove(result);
    put_format(text, "exit %d\n", status);
    if (out.n) put_buffer(text, &out);
    return 0;
}

__unsafe static void mcp_send(const CliBuf *b) {
    (void)fwrite(b->s, 1, b->n, mcp_out);   /* a client that left reads nothing */
    fflush(mcp_out);
}

static void mcp_reply(CliJson *_Nullable id, const char *__null_terminated _Nullable result, const char *__null_terminated _Nullable error) {
    CliBuf b = {0};
    put_string(&b, "{\"jsonrpc\":\"2.0\",\"id\":");
    cli_json_write(&b, id);
    if (error) put_format(&b, ",\"error\":{\"code\":%d,\"message\":\"%s\"}}\n", *error == 'M' ? -32601 : -32600, error);
    else put_format(&b, ",\"result\":%s}\n", result ? result : "null");
    mcp_send(&b);
    cli_free(b.s);
}

static int mcp_serve(const char *__null_terminated self) {
    mcp_self = self;
    int fd = dup(1);
    if (fd < 0 || !(mcp_out = fdopen(fd, "w")) || dup2(2, 1) < 0) return MANYAN_ERROR;   /* what manyan prints is the log's */
    CliBuf line = {0};
    for (int c;;) {
        line.n = 0;
        while ((c = getchar()) != EOF && c != '\n') { char ch = (char)c; put_bytes(&line, &ch, 1); }
        if (c == EOF && !line.n) return MANYAN_OK;
        put(&line, "", 1);
        const char *__null_terminated p = cli_string(line.s);
        CliJson *m = cli_json_parse(&p, 0), *id = cli_json_get(m, "id");
        const char *__null_terminated _Nullable method = cli_json_str(m, "method");
        if (!m || !method) {
            if (m && id) mcp_reply(id, NULL, "Invalid Request");
            continue;
        }
        if (!id) continue;   /* a notification, as notifications/initialized */
        if (!strcmp(method, "initialize")) {
            const char *__null_terminated _Nullable version = cli_json_str(cli_json_get(m, "params"), "protocolVersion");
            CliBuf r = {0};
            put_string(&r, "{\"protocolVersion\":");
            put_json_string(&r, version ? version : "2025-06-18");
            put_string(&r, ",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"manyan\",\"version\":\"" MANYAN_VERSION "\"},"
                         "\"instructions\":\"Manyan checks TLA+ specs as TLC does. Paths are the server's, relative to its directory.\"}");
            mcp_reply(id, cli_string(r.s), NULL);
            cli_free(r.s);
        } else if (!strcmp(method, "ping")) mcp_reply(id, "{}", NULL);
        else if (!strcmp(method, "tools/list")) mcp_reply(id, MCP_TOOLS, NULL);
        else if (!strcmp(method, "tools/call")) {
            CliJson *params = cli_json_get(m, "params");
            CliBuf text = {0}, r = {0};
            put_string(&text, "");
            const char *__null_terminated _Nullable tool = cli_json_str(params, "name");
            int error = mcp_tool(tool ? tool : "", cli_json_get(params, "arguments"), &text);
            put_string(&r, "{\"content\":[{\"type\":\"text\",\"text\":");
            put_json_string(&r, cli_string(text.s));
            put_string(&r, error ? "}],\"isError\":true}" : "}],\"isError\":false}");
            mcp_reply(id, cli_string(r.s), NULL);
            cli_free(text.s), cli_free(r.s);
        } else mcp_reply(id, NULL, "Method not found");
    }
}

/* A command line TLC refuses, refused as it does: on stdout, with exit 1. */
/* A macro, as safe-c has no rule for va_start. */
#define refuse(...) (printf("Error: "), printf(__VA_ARGS__), printf("\nUsage: java tlc2.TLC [-help] [-option] inputfile\n"), 1)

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
    return n >= 4 && !strcmp(cli_drop(file, (size_t)(n - 4)), ".tla") ? n - 4 : n;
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

__unsafe static char *__null_terminated tl_cat(const char *fmt, ...) { __unsafe {
    va_list ap;
    va_start(ap, fmt);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    char *out = __unsafe_forge_bidi_indexable(char *, cli_alloc((size_t)n + 1), (size_t)n + 1);
    va_start(ap, fmt);
    vsnprintf(out, (size_t)n + 1, fmt, ap);
    va_end(ap);
    return __unsafe_forge_null_terminated(char *, out);   /* vsnprintf ends it */
}}

/* The lists command_options fills: room for n strings, all NULL, and the
   store of one. No list takes more than the arguments there are. */
__unsafe static const char *__null_terminated _Nullable *__single cli_strings(int n) {
    return __unsafe_forge_single(const char *__null_terminated _Nullable *, cli_calloc((size_t)n, sizeof(char *)));
}
__unsafe static void cli_add(const char *__null_terminated _Nullable *__single list, int i, const char *__null_terminated _Nullable s) {
    __unsafe { __unsafe_forge_bidi_indexable(const char *__null_terminated _Nullable *, list, (size_t)(i + 1) * sizeof(char *))[i] = s; }
}

/* The options of the command line argv into o: -1, or the exit status of
   one that checks nothing, as a usage error. */
static int command_options(int argc, char **__counted_by(argc) argv, ManyanOptions *o) {
    manyan_set_vacuity(0), manyan_set_fp_width(0), manyan_set_fp_stop(0);
    __unsafe { manyan_set_validate_report(NULL); }   /* NULL: none */
    *o = (ManyanOptions){.result = &main_result};
    o->check_deadlock = 1;
    const char *__null_terminated _Nullable *__single properties = cli_strings(argc);
    const char *__null_terminated _Nullable *__single invariants = cli_strings(argc);
    const char *__null_terminated _Nullable *__single postconditions = cli_strings(argc);
    const char *__null_terminated _Nullable *__single dump_traces = cli_strings(argc);
    int nproperties = 0, ninvariants = 0, npostconditions = 0, ndump_traces = 0;
    o->dump_traces = dump_traces;
    o->properties = properties;
    o->invariants = invariants;
    o->postconditions = postconditions;
    static const char usage[__null_terminated] = "usage: manyan [-config FILE] [-deadlock] [-workers N|auto] [-dump dot FILE] SPEC\n"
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
            o->dump = tl_cat("%s%s", file, cli_ends(file, ext) ? "" : ext);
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
            if (result_file) fclose(result_file);
            const char *__null_terminated path = cli_arg(argc, argv, ++i);
            result_path = path;
            if (!(result_file = fopen(path, "wb"))) { fprintf(stderr, "manyan: cannot write %s\n", path); return MANYAN_ERROR; }
        }
        else if (cli_after(option, "-D") && strchr(option, '=')) cli_add(properties, nproperties++, cli_after(option, "-D"));
        else if (strcmp(option, "-inv") == 0 && i + 1 < argc) cli_add(invariants, ninvariants++, cli_arg(argc, argv, ++i));
        else if (strcmp(option, "-invlevel") == 0 && i + 1 < argc) {
            /* as TLC: the invariant that the level is below N */
            const char *__null_terminated n = cli_arg(argc, argv, ++i);
            long long v;
            if (!java_long(n, &v) || v < INT32_MIN || v > INT32_MAX) return refuse("Error: An integer for -invlevel required. But encountered %s", n);
            cli_add(invariants, ninvariants++, tl_cat("LET _T == INSTANCE TLC _N == INSTANCE Naturals IN _N!<(_T!TLCGet(\"level\"), %s)", n));
        }
        else if (strcmp(option, "-postCondition") == 0 && i + 1 < argc) {
            const char *__null_terminated pc = cli_arg(argc, argv, ++i), *__null_terminated bang = pc;
            while (*bang && *bang != '!') bang++;
            if (!*bang) return refuse("Module!Operator for postCondition required. Encountered: %s", pc);
            const char *__null_terminated name = bang;
            if (*name) name++;
            if (strchr(name, '!')) return refuse("Module!Operator for postCondition must be of the form module!operator. Encountered: %s", pc);
            if (bang == pc) return refuse("Module name for postCondition required. Encountered: %s", pc);
            int module = 0, dotted = 0;
            for (const char *__null_terminated p = pc; *p && p != bang; p++) module++, dotted |= *p == '.';
            if (dotted) return refuse("Module name for postCondition must not contain a dot. Encountered: %.*s", module, pc);
            if (!*name) return refuse("Operator name for postCondition required. Encountered: %s", pc);
            if (strchr(name, '.')) return refuse("Operator name for postCondition must not contain a dot. Encountered: %s", name);
            cli_add(postconditions, npostconditions++, pc);
        }
        else if (!cli_casecmp(option, "-dumpTrace") && i + 2 < argc) {   /* as TLC, any case */
            static const char *__null_terminated const formats[] = {"json", "tlc", "tla", "tlcplain", "tlcTESpec", "tlcaction", "dot", "cbor"};
            const char *__null_terminated format = cli_arg(argc, argv, i + 1);
            size_t k = 0;
            while (k < sizeof formats / sizeof *formats && cli_casecmp(format, formats[k])) k++;
            if (k == sizeof formats / sizeof *formats) return refuse("Error: Unknown format %s given to -dumpTrace.", format);
            cli_add(dump_traces, ndump_traces++, cli_arg(argc, argv, ++i));
            cli_add(dump_traces, ndump_traces++, cli_arg(argc, argv, ++i));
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
        else if (!strcmp(option, "-coordinator") && i + 1 < argc) __unsafe { manyan_set_coordinator(cli_arg(argc, argv, ++i), argc, argv); }   /* keeps the arguments */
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
        else if (!strcmp(option, "-jit")) {
            const char *_Nullable after = getenv("MANYAN_JIT_AFTER");
            manyan_set_jit(after ? strtol(after, NULL, 10) : -1);
        }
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
static char *__null_terminated _Nullable tl_tmp;   /* the fetched repositories' */

__unsafe static _Noreturn void tl_die(const char *__null_terminated fmt, ...) { __unsafe {
    va_list ap;
    va_start(ap, fmt);
    fputs("tlasm: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(MANYAN_ERROR);
}}

/* The text of the manifest or lock at path, or NULL if there is none: one
   that cannot be read is an error, never taken for none. */
static char *__null_terminated _Nullable tl_read_manifest(const char *__null_terminated path) {
    char *_Nullable text = cli_read_file(path);
    if (!text && errno != ENOENT) __unsafe { tl_die("%s: cannot read it: %s", path, strerror(errno)); }
    if (!text) return NULL;
    char *__null_terminated whole = cli_ended(text);
    if (strlen(whole) != cli_read_size) tl_die("%s is not valid JSON", path);
    return whole;
}

/* The first of the lines of curl's config that hand a server a token. */
static int cli_word(const char *__null_terminated s) { return *s && !strpbrk(s, "\"\\\r\n"); }

/* Whether program is on PATH. */
static int cli_on_path(const char *program) {
    const char *__null_terminated _Nullable path = cli_env("PATH");
    for (const char *__null_terminated p = path ? path : "/usr/bin:/bin"; ; ) {
        size_t n = cli_cspan(p, ":");
        char *__null_terminated file = n ? tl_cat("%.*s/%s", (int)n, p, program) : tl_cat("./%s", program);
        if (!access(file, X_OK)) return 1;
        const char *__null_terminated end = cli_drop(p, n);
        if (!*end) return 0;
        p = cli_next(end);
    }
}

/* url's content in file; whether it was had. Only https, and file:// too if
   local. netrc is used where there is one; auth, if given, is "user:password"
   or, with no colon, a bearer token, which no redirect takes to another
   host. */
static _Thread_local int cli_quiet_fetch;   /* a failure is another way's to report */
static _Thread_local int cli_missing;       /* the last one failed as there is no such file */
static _Thread_local int cli_no_netrc;      /* credentials are the caller's to choose: libcurl's netrc would hand a redirect's host its own */
static _Thread_local int cli_http_ok;       /* a registry's http:// URL */
#ifdef MANYAN_DEPS
/* libcurl's calls are its own to check: each string here is terminated. */
__unsafe static int cli_fetch(const char *__null_terminated url, const char *__null_terminated file, int local, const char *__null_terminated _Nullable auth) {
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
/* curl's command line, and its config of the token: unchecked calls of libc
   and of run_program, on terminated strings. */
__unsafe static int cli_fetch(const char *__null_terminated url, const char *__null_terminated file, int local, const char *__null_terminated _Nullable auth) { __unsafe {
    char *argv[18] = {"curl", "-gfsSL", "-A", "git/2.0 (manyan)", "--proto", local ? "=https,file" : cli_http_ok ? "=https,http" : "=https", "--proto-redir", "=https", "-o", __unsafe_forge_single(char *, file), "-w", "%{http_code}"};
    int n = 12;
    if (!cli_no_netrc) argv[n++] = "--netrc-optional";
    char *config = NULL;
    if (auth) {   /* in a file of the scratch directory's: an argument is for all to read */
        char *__null_terminated made = tl_cat("%s.auth", file);
        config = __unsafe_forge_single(char *, made);
        int fd = open(made, O_WRONLY | O_CREAT | O_TRUNC, 0600);
        if (strpbrk(auth, "\r\n")) return 0;
        CliBuf quoted = {0};
        for (const char *__null_terminated c = auth; *c; c = cli_next(c)) {
            char one = *c;
            if (one == '"' || one == '\\') put(&quoted, "\\", 1);
            put(&quoted, &one, 1);
        }
        put(&quoted, "", 1);
        char *__null_terminated line = strchr(auth, ':') ? tl_cat("user = \"%s\"\n", cli_ended(quoted.s)) : tl_cat("header = \"Authorization: Bearer %s\"\n", auth);
        size_t length = strlen(line);
        if (fd < 0 || write(fd, __unsafe_forge_bidi_indexable(const char *, line, length), length) != (ssize_t)length || close(fd)) return 0;
        argv[n++] = "-K", argv[n++] = config;
    }
    argv[n++] = __unsafe_forge_single(char *, url);
    CliBuf none = {0};
    int status = run_program(argv, &none, cli_quiet_fetch ? 0 : -1);
    if (config) remove(config);
    put(&none, "", 0);
    cli_missing = status == 37 || (status == 22 && !strcmp(none.s, "404"));   /* curl's: no file, an HTTP error */
    return !status;
}}
#endif

/* The .tar.gz at archive unpacked in the empty directory dir; whether it
   was. */
static int cli_unpack(const char *__null_terminated archive, const char *__null_terminated dir) {
#ifdef MANYAN_DEPS
    char error[512];
    __unsafe {
        if (!unpack(archive, dir, error, sizeof error)) return 1;
        fprintf(stderr, "manyan: %s\n", error);   /* unpack ends it */
    }
    return 0;
#else
    /* tar reads one cut between entries as a whole one: a tar ends in two blocks of zeros */
    CliBuf plain = {0}, none = {0};
    __unsafe {
        if (run_program((char *[]){"gzip", "-dc", (char *)archive, NULL}, &plain, -1)) return 0;
        size_t last = plain.n;
        const char *__bidi_indexable tail = __unsafe_forge_bidi_indexable(const char *, plain.s, plain.n);
        while (last && !tail[last - 1]) last--;
        if (plain.n % 512 || plain.n - last < 1024) {
            fprintf(stderr, "manyan: %s: a tar with no end: it is cut short\n", archive);
            return 0;
        }
        return !run_program((char *[]){"tar", "-xzf", (char *)archive, "-C", (char *)dir, NULL}, &none, -1);
    }
#endif
}

/* SHA-256 (FIPS 180-4) of n bytes, in hexadecimal. */
static void tl_sha256(const char *__counted_by_or_null(n) _Nullable data, size_t n, char hex[65]) {
    static const uint32_t K[64] = {
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    size_t total = (n + 9 + 63) / 64 * 64;   /* the data, a 1 bit and its length */
    for (size_t at = 0; at < total; at += 64) {
        unsigned char block[64] = {0};
        for (size_t i = 0; data && i < 64 && at < n && i < n - at; i++) block[i] = (unsigned char)data[at + i];
        if (n >= at && n - at < 64) block[n - at] = 0x80;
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
    for (int i = 0; i < 64; i++) hex[i] = "0123456789abcdef"[h[i / 8] >> (28 - 4 * (i % 8)) & 15];
    hex[64] = 0;
}

/* git with argv, its standard output in out, if given; its errors dropped if
   quiet. */
__unsafe static int tl_git(CliBuf *_Nullable out, int quiet, const char *__null_terminated _Nullable const *argv) {
    CliBuf none = {0};
    if (!out) out = &none;
    int status = run_program((void *)argv, out, quiet ? 0 : -1);   /* execvp changes none */
    put(out, "", 0);
    return status;
}

#define TL_GIT(out, quiet, ...) tl_git(out, quiet, (const char *__null_terminated _Nullable[]){"git", __VA_ARGS__, NULL})

/* Removes path, a buffer of PATH_MAX, and what is under it, opening each
   directory to its owner first (a checker's may not be writable) and following
   no link; whether something of it stays. */
__unsafe static int cli_remove_at(char *path) { __unsafe {
    char *at = __unsafe_forge_bidi_indexable(char *, path, PATH_MAX);
    const char *__null_terminated name = __unsafe_forge_null_terminated(const char *, path);
    struct stat st;
    if (lstat(name, &st)) return errno != ENOENT;
    if (!S_ISDIR(st.st_mode)) return unlink(name) != 0;
    (void)chmod(name, (st.st_mode & 07777) | S_IRWXU);   /* if it cannot, what stays says so */
    DIR *d = opendir(name);
    size_t n = strlen(name);
    /* a directory read while it loses entries may skip some: again, while some go */
    for (int gone = 1; d && gone; rewinddir(d)) {
        gone = 0;
        for (struct dirent *e; (e = readdir(d));) {
            if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
            if (snprintf(at + n, PATH_MAX - n, "/%s", e->d_name) < (int)(PATH_MAX - n)) gone |= !cli_remove_at(path);
            at[n] = 0;
        }
    }
    if (d) closedir(d);
    return rmdir(name) != 0;
}}

/* path's tree removed; whether something of it stays (#321, #1013). */
static int cli_remove(const char *path) {
    char at[PATH_MAX];
    return snprintf(at, sizeof at, "%s", path) >= (int)sizeof at || cli_remove_at(at);
}

__unsafe static void tl_clean(void) {
    if (tl_tmp) cli_remove(tl_tmp);
}

/* A repository: on github.com or gitlab.com (forge 1 or 2) read over https,
   its tags from its ref advertisement and a commit's files from the archive
   the host gives of it; any other, or one that fails that way, through git,
   as git is configured (credential helpers, url.insteadOf, proxies). */
typedef struct TlRepo {
    const char *__null_terminated url;
    char *__null_terminated dir;
    char *__null_terminated _Nullable tags, *__null_terminated _Nullable head, *__null_terminated _Nullable tree, *__null_terminated _Nullable had, *__null_terminated _Nullable asked;
    const char *__null_terminated _Nullable path;
    int forge, git;
    struct TlRepo *_Nullable next;
} TlRepo;

/* Whether url is https://github.com/OWNER/NAME or https://gitlab.com/PATH,
   and its path, without ".git". */
static int tl_forge(const char *__null_terminated url, const char *__null_terminated _Nullable *path) {
    const char *__null_terminated _Nullable rest = cli_after(url, "https://github.com/");
    int forge = rest ? 1 : 2;
    if (!rest) rest = cli_after(url, "https://gitlab.com/");
    if (!rest) return 0;
    size_t n = strlen(rest);
    const char *b = cli_view(rest, n);
    size_t size = n;
    while (n && cli_byte(b, size, n - 1) == '/') n--;
    if (n > 4 && cli_has(b, size, n - 4, ".git")) n -= 4;
    const char *__null_terminated p = cli_part(b, size, 0, n);
    int parts = 0;
    for (const char *__null_terminated c = p; *c; parts++) {
        size_t m = cli_cspan(c, "/");
        if (!m || *c == '.' || *c == '-' || cli_span(c, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-") != m) return 0;
        c = cli_drop(c, m);
        if (*c == '/') c = cli_next(c);
    }
    if (parts < 2 || (forge == 1 && parts != 2)) return 0;
    *path = p;
    return forge;
}

static TlRepo *tl_repo(const char *__null_terminated url) {
    static _Thread_local TlRepo *_Nullable repos;
    static _Thread_local int n;
    for (TlRepo *_Nullable r = repos; r; r = r->next) if (!strcmp(r->url, url)) return r;
    if (!tl_tmp) {
        const char *__null_terminated _Nullable t = cli_env("TMPDIR");
        tl_tmp = tl_cat("%s/tlasm-XXXXXX", t && *t ? t : "/tmp");
        __unsafe { if (!mkdtemp(tl_tmp)) tl_die("cannot make a temporary directory %s", tl_tmp); }
        atexit(tl_clean);
        manyan_scratch_on_signal(tl_clean);
    }
    TlRepo *__single r;
    __unsafe { r = cli_calloc(1, sizeof *r); }   /* one of its size */
    r->url = url, r->dir = tl_cat("%s/%d", tl_tmp, n++);
    r->forge = tl_forge(url, &r->path);
    r->next = repos;
    repos = r;
    return r;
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
static char *__null_terminated tl_forge_url(TlRepo *r, int *local) {
    const char *__null_terminated _Nullable base = cli_env("MANYAN_TLASM_FORGE");
    *local = base && cli_after(base, "file://");
    return tl_cat("%s/%s", base && *base ? base : "https:/", r->forge == 1 ? "github.com" : "gitlab.com");
}

/* GITHUB_TOKEN or GITLAB_TOKEN, if set; never sent to MANYAN_TLASM_FORGE. */
static const char *__null_terminated _Nullable tl_token(TlRepo *r) {
    const char *__null_terminated _Nullable t = cli_env(r->forge == 1 ? "GITHUB_TOKEN" : "GITLAB_TOKEN");
    const char *__null_terminated _Nullable base = cli_env("MANYAN_TLASM_FORGE");
    return t && cli_word(t) && !(base && *base) ? t : NULL;
}

/* cli_fetch of a forge's, saying nothing where git may yet serve. */
static int tl_fetch_url(const char *__null_terminated url, const char *__null_terminated file, int local, const char *__null_terminated _Nullable auth) {
    cli_quiet_fetch = cli_on_path("git");
    int had = cli_fetch(url, file, local, auth);
    cli_quiet_fetch = 0;
    return had;
}

/* r's ref advertisement (git's protocol, version 0) as ls-remote lists its
   tags, and its HEAD; whether it was had. */
static int tl_advertised(TlRepo *r) {
    int local;
    const char *__null_terminated _Nullable token = tl_token(r), *__null_terminated _Nullable path = r->path;
    if (!path) return 0;
    char *__null_terminated base = tl_forge_url(r, &local), *__null_terminated file = tl_cat("%s.refs", r->dir);
    char *__null_terminated url = tl_cat("%s/%s.git/info/refs%s", base, path, local ? "" : "?service=git-upload-pack");
    if (!tl_fetch_url(url, file, local, token ? tl_cat("%s:%s", r->forge == 1 ? "x-access-token" : "oauth2", token) : NULL)) return 0;
    const char *_Nullable read = cli_read_file(file);
    if (!read) return 0;
    size_t size = cli_read_size;
    const char *text = cli_window(read, size);
    CliBuf tags = {0};
    put_string(&tags, "");
    int ended = 0;
    for (size_t at = 0; at + 4 <= size;) {
        size_t n = 0;
        for (int i = 0; i < 4; i++) {
            char c = cli_byte(text, size, at + i);
            if (c >= '0' && c <= '9') n = 16 * n + (size_t)(c - '0');
            else if (c >= 'a' && c <= 'f') n = 16 * n + (size_t)(c - 'a' + 10);
            else return 0;
        }
        if (!n) { at += 4, ended++; continue; }
        if (n < 4 || n > size - at) return 0;
        size_t line = at + 4, len = n - 4;
        at += n;
        if (len < 42 || cli_byte(text, size, line + 40) != ' ') continue;
        int hex = 0;
        while (hex < 40) {
            char c = cli_byte(text, size, line + (size_t)hex);
            if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) break;
            hex++;
        }
        if (hex < 40) continue;
        size_t name = line + 41, m = 0;
        for (; 41 + m < len; m++) {
            char c = cli_byte(text, size, name + m);
            if (!c || c == '\n') break;
        }
        int tabbed = 0;
        for (size_t i = 0; i < m; i++) tabbed |= cli_byte(text, size, name + i) == '\t';
        if (m == 4 && cli_has(text, size, name, "HEAD")) r->head = cli_part(text, size, line, 40);
        else if (m > 10 && cli_has(text, size, name, "refs/tags/") && !tabbed)
            put_format(&tags, "%s\t%s\n", cli_part(text, size, line, 40), cli_part(text, size, name, m));
        ended = 0;
    }
    if (!ended) return 0;   /* cut short */
    r->tags = cli_ended(tags.s);   /* put ends it */
    return 1;
}

/* The name of an entry of a directory, which ends it. */
__unsafe static const char *__null_terminated tl_entry(struct dirent *e) { return __unsafe_forge_null_terminated(const char *, e->d_name); }

/* Whether a .gitattributes in dir or below makes an archive's files differ
   from the commit's. */
static int tl_rewrites(const char *__null_terminated dir) {
    DIR *d = opendir(dir);
    int rewrites = !d;
    for (struct dirent *e; !rewrites && d && (e = readdir(d));) {
        const char *__null_terminated name = tl_entry(e);
        if (!strcmp(name, ".") || !strcmp(name, "..")) continue;
        char *__null_terminated path = tl_cat("%s/%s", dir, name);
        struct stat st;
        if (lstat(path, &st)) continue;
        if (S_ISDIR(st.st_mode)) rewrites = tl_rewrites(path);
        else if (S_ISREG(st.st_mode) && !strcmp(name, ".gitattributes")) {   /* no link is read; git reads none either */
            char *_Nullable read = cli_read_file(path);
            const char *__null_terminated _Nullable text = read ? cli_ended(read) : NULL;   /* a 0 follows its bytes */
            rewrites = text && (strstr(text, "export-") || strstr(text, "eol") || strstr(text, "working-tree-encoding") || strstr(text, "ident") || strstr(text, "filter"));
        }
    }
    if (d) closedir(d);
    return rewrites;
}

/* GitLab's name for r, its path as one word of a URL. */
static char *__null_terminated tl_project(const char *__null_terminated path) {
    CliBuf id = {0};
    put_string(&id, "");
    for (const char *__null_terminated c = path; *c; c = cli_next(c))
        if (*c == '/') put_string(&id, "%2F");
        else put_format(&id, "%c", *c);
    return cli_ended(id.s);
}

/* Whether the archive of commit unpacked at top, which holds no file that
   rewrites it, is known to leave none out for the files of dir ("" the root,
   else ending in "/"). A .gitattributes may export-ignore itself, so where the
   archive has none the host is asked whether the commit does. */
static int tl_no_hidden(TlRepo *r, const char *__null_terminated commit, const char *__null_terminated top, const char *__null_terminated dir) {
    char *__null_terminated name = tl_cat("%s.gitattributes", dir);
    struct stat st;
    if (!lstat(tl_cat("%s/%s", top, name), &st)) return 1;
    char *__null_terminated key = tl_cat("\n%s %s\n", commit, name);
    const char *__null_terminated _Nullable asked = r->asked, *__null_terminated _Nullable path = r->path;
    if (asked && strstr(asked, key)) return 1;
    if (!path) return 0;
    if (*cli_drop(name, cli_span(name, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-/"))) return 0;
    int local;
    const char *__null_terminated _Nullable token = tl_token(r);
    char *__null_terminated base = tl_forge_url(r, &local), *__null_terminated url, *__null_terminated file = tl_cat("%s.attributes", r->dir);
    if (!token && r->forge == 1) url = tl_cat("%s/%s/raw/%s/%s", base, path, commit, name);
    else if (!token) url = tl_cat("%s/%s/-/raw/%s/%s", base, path, commit, name);
    else if (r->forge == 1) url = tl_cat("https://api.github.com/repos/%s/contents/%s?ref=%s", path, name, commit);
    else url = tl_cat("https://gitlab.com/api/v4/projects/%s/repository/files/%s?ref=%s", tl_project(path), tl_project(name), commit);
    cli_quiet_fetch = 1;
    int had = cli_fetch(url, file, local, token);
    cli_quiet_fetch = 0;
    if (had || !cli_missing) return 0;
    r->asked = tl_cat("%s%s", asked ? asked : "", key);
    return 1;
}

/* tl_no_hidden for each directory from the root to path's. */
static int tl_no_hidden_above(TlRepo *r, const char *__null_terminated commit, const char *__null_terminated top, const char *__null_terminated path) {
    if (!tl_no_hidden(r, commit, top, "")) return 0;
    CliBuf dir = {0};
    for (const char *__null_terminated c = path; *c; c = cli_next(c)) {
        put_format(&dir, "%c", *c);
        if (*c == '/' && !tl_no_hidden(r, commit, top, tl_cat("%s", cli_ended(dir.s)))) return 0;
    }
    return 1;
}

static int bk_safe(const char *root, const char *dir);

/* Whether file starts as a gzip stream does: unpacking takes a zip or a plain
   tar too, and neither is the .tar.gz asked for. */
__unsafe static int tl_gzipped(const char *__null_terminated file) { __unsafe {
    const char *text = cli_read_file(file);
    return text && cli_read_size > 2 && (unsigned char)text[0] == 0x1f && (unsigned char)text[1] == 0x8b;
}}

/* commit's files in r->tree, from the host's archive of it; whether they were
   had as the commit has them. */
static int tl_archive(TlRepo *r, const char *__null_terminated commit) {
    const char *__null_terminated _Nullable had = r->had;
    if (had && !strcmp(had, commit)) return 1;
    const char *__null_terminated _Nullable path = r->path;
    if (!path || strlen(commit) != 40 || cli_span(commit, "0123456789abcdef") != 40) return 0;
    char *__null_terminated dir = tl_cat("%s.%s", r->dir, commit), *__null_terminated file = tl_cat("%s.tar.gz", dir);
    struct stat st;
    if (lstat(dir, &st)) {
        int local;
        const char *__null_terminated _Nullable token = tl_token(r);
        const char *__null_terminated name = path;
        for (const char *__null_terminated c = path; *c; c = cli_next(c)) if (*c == '/') name = cli_next(c);
        char *__null_terminated base = tl_forge_url(r, &local), *__null_terminated url;
        if (!token) url = r->forge == 1 ? tl_cat("%s/%s/archive/%s.tar.gz", base, path, commit)
                                        : tl_cat("%s/%s/-/archive/%s/%s-%s.tar.gz", base, path, commit, name, commit);
        else if (r->forge == 1) url = tl_cat("https://api.github.com/repos/%s/tarball/%s", path, commit);
        else url = tl_cat("https://gitlab.com/api/v4/projects/%s/repository/archive.tar.gz?sha=%s", tl_project(path), commit);
        if (!tl_fetch_url(url, file, local, token) || !tl_gzipped(file) || mkdir(dir, 0700) || !cli_unpack(file, dir)) return 0;
    }
    /* the archive's one directory is the commit's root */
    char *__null_terminated _Nullable top = NULL;
    int entries = 0;
    DIR *d = opendir(dir);
    for (struct dirent *e; d && (e = readdir(d));) {
        const char *__null_terminated name = tl_entry(e);
        if (strcmp(name, ".") && strcmp(name, "..") && strcmp(name, "pax_global_header")) top = tl_cat("%s/%s", dir, name), entries++;
    }
    if (d) closedir(d);
    if (entries != 1 || !top || lstat(top, &st) || !S_ISDIR(st.st_mode)) return 0;
    /* a link out of the archive is not the commit's to give: a build without
       the libraries has tar unpack it, which keeps such a link */
    if (!bk_safe(top, "")) return 0;
    /* a package's modules are listed from modules/ or the root */
    if (tl_rewrites(top) || !tl_no_hidden_above(r, commit, top, "modules/")) return 0;
    r->tree = top, r->had = tl_cat("%s", commit);
    return 1;
}

/* The repository's tags, a line "object\trefs/tags/name" each; an annotated
   tag has a second, "name^{}", with its commit. */
static const char *__null_terminated tl_tags(TlRepo *r) {
    if (!r->tags && r->forge) tl_advertised(r);
    const char *__null_terminated _Nullable had = r->tags;
    if (had) return had;
    tl_use_git(r);
    CliBuf b = {0};
    if (TL_GIT(&b, 0, "ls-remote", "--tags", "--", r->url)) tl_die("cannot read %s", r->url);
    char *__null_terminated ran = cli_ended(b.s);   /* put ends it */
    r->tags = ran;
    return ran;
}

/* The commit r's HEAD names. */
static char *__null_terminated tl_head(TlRepo *r) {
    tl_tags(r);
    if (r->forge && r->head) return r->head;
    tl_use_git(r);
    CliBuf head = {0};
    if (TL_GIT(&head, 0, "ls-remote", "--", r->url, "HEAD") || head.n < 40) tl_die("cannot read %s", r->url);
    size_t size = head.n, n = 0;
    const char *text = cli_window(head.s, size);
    while (n < size && cli_byte(text, size, n) != '\t') n++;
    return cli_part(text, size, 0, n);
}

/* The next tag of at's lines: its name and commit; 0 past the last. */
static int tl_next_tag(const char *__null_terminated *at, char *__null_terminated _Nullable *name, char *__null_terminated _Nullable *commit) {
    while (**at) {
        /* this line and the next: the whole list, each time, is quadratic */
        size_t first = cli_cspan(*at, "\n"), end = 0, tab = 0;
        size_t size = first + 1 + cli_cspan(cli_drop(*at, first + 1), "\n");
        if (!*cli_drop(*at, first)) size = first;
        const char *line = cli_view(*at, size);
        while (end < size && cli_byte(line, size, end) != '\n') end++;
        while (tab < end && cli_byte(line, size, tab) != '\t') tab++;
        *at = cli_drop(*at, end + 1);
        if (tab == end || end - tab < 11 || !cli_has(line, size, tab + 1, "refs/tags/")) continue;
        size_t tag = tab + 11, n = end - tag;
        if (n > 3 && cli_has(line, size, end - 3, "^{}")) continue;
        char *__null_terminated found = cli_part(line, size, tag, n);
        *name = found, *commit = cli_part(line, size, 0, tab);
        /* the next line, if it is this tag's commit: "object\trefs/tags/NAME^{}" */
        size_t object = end + 1;
        while (object < size && cli_byte(line, size, object) != '\t' && cli_byte(line, size, object) != '\n') object++;
        if (object < size && cli_has(line, size, object, tl_cat("\trefs/tags/%s^{}", found))) {
            *commit = cli_part(line, size, end + 1, object - end - 1);
            *at = cli_drop(*at, cli_cspan(*at, "\n"));
            if (**at == '\n') *at = cli_next(*at);
        }
        return 1;
    }
    return 0;
}

static char *__null_terminated _Nullable tl_tag_commit(TlRepo *r, const char *__null_terminated tag) {
    char *__null_terminated _Nullable name = NULL, *__null_terminated _Nullable commit = NULL;
    for (const char *__null_terminated at = tl_tags(r); tl_next_tag(&at, &name, &commit);) if (name && !strcmp(name, tag)) return commit;
    return NULL;
}

/* commit's files or objects in r, fetched once. */
static void tl_fetch(TlRepo *r, const char *__null_terminated commit) {
    if (r->forge && tl_archive(r, commit)) return;
    tl_use_git(r);
    char *__null_terminated git = tl_cat("--git-dir=%s", r->dir), *__null_terminated object = tl_cat("%s^{commit}", commit);
    if (!TL_GIT(NULL, 1, git, "cat-file", "-e", object)) return;
    if (TL_GIT(NULL, 1, git, "fetch", "-q", "--no-tags", "--depth=1", "--", r->url, commit) || TL_GIT(NULL, 1, git, "cat-file", "-e", object))
        /* a server that gives no commit by name: all its branches and tags */
        TL_GIT(NULL, 0, git, "fetch", "-q", "--tags", "--", r->url, "+refs/heads/*:refs/heads/*");
    if (TL_GIT(NULL, 1, git, "cat-file", "-e", object)) tl_die("%s has no commit %s", r->url, commit);
}

/* The regular file at path under dir, through directories that are no links:
   1 with its content in out, 0 if there is none, -1 if it is none such. */
static int tl_tree_file(const char *__null_terminated dir, const char *__null_terminated path, CliBuf *out) {
    struct stat st;
    CliBuf part = {0};
    for (const char *__null_terminated c = path; *c; c = cli_next(c)) {
        if (*c == '/' && (lstat(tl_cat("%s/%s", dir, cli_ended(part.s)), &st) || !S_ISDIR(st.st_mode))) return 0;
        put_format(&part, "%c", *c);
    }
    char *__null_terminated file = tl_cat("%s/%s", dir, path);
    char *_Nullable text = NULL;
    if (lstat(file, &st)) return 0;
    if (!S_ISREG(st.st_mode) || !(text = cli_read_file(file))) return -1;
    __unsafe { put(out, __unsafe_forge_bidi_indexable(const char *, text, cli_read_size), cli_read_size); }
    put_string(out, "");
    return 1;
}

/* The regular file at path of commit, or NULL if there is none. */
static int tl_blob(TlRepo *r, const char *__null_terminated commit, const char *__null_terminated path, CliBuf *out) {
    CliBuf entry = {0};
    tl_fetch(r, commit);
    const char *__null_terminated _Nullable had_tree = r->tree;
    if (r->forge && had_tree && !tl_no_hidden_above(r, commit, had_tree, path)) {
        tl_use_git(r);
        tl_fetch(r, commit);
    }
    if (r->forge) {
        const char *__null_terminated _Nullable tree = r->tree;
        int had = tree ? tl_tree_file(tree, path, out) : 0;
        if (had < 0) tl_die("%s of %s is not a regular file", path, r->url);
        if (had) return 1;
        /* A package need not have a manifest; another file missing may be left
           out of the archive, by attributes the archive does not hold. */
        if (!strcmp(path, "tlasm.json") || !cli_on_path("git")) return 0;
        tl_use_git(r);
        tl_fetch(r, commit);
    }
    char *__null_terminated git = tl_cat("--git-dir=%s", r->dir);
    if (TL_GIT(&entry, 0, git, "--literal-pathspecs", "ls-tree", commit, "--", path)) tl_die("cannot read %s of %s", path, r->url);
    if (!entry.n) return 0;
    const char *__null_terminated line = cli_ended(entry.s);
    if (!cli_after(line, "100644 blob ") && !cli_after(line, "100755 blob ")) tl_die("%s of %s is not a regular file", path, r->url);
    if (TL_GIT(out, 0, git, "cat-file", "blob", tl_cat("%s:%s", commit, path))) tl_die("cannot read %s of %s", path, r->url);
    return 1;
}

__unsafe static CliJson *tl_json(char kind) { __unsafe {
    CliJson *j = __unsafe_forge_single(CliJson *, cli_calloc(1, sizeof(CliJson)));
    j->kind = kind;
    return j;
}}

static CliJson *tl_string(const char *s) {
    CliJson *j = tl_json('s');
    j->s = cli_strdup(s), j->n = (int)strlen(s);
    return j;
}

/* The i-th of an object's or array's values or keys, read and stored: the
   counts are the struct's n, which its pointers are not typed with. */
__unsafe static CliJson *__single cli_item(CliJson *const *items, int i) { __unsafe {
    return __unsafe_forge_single(CliJson *, __unsafe_forge_bidi_indexable(CliJson *const *, items, (size_t)(i + 1) * sizeof(CliJson *))[i]);
}}
__unsafe static void cli_append(CliJson *j, CliJson *_Nullable key, CliJson *v) { __unsafe {
    size_t size = sizeof(CliJson *) * (size_t)(j->n + 1);
    CliJson **values = __unsafe_forge_bidi_indexable(CliJson **, cli_realloc(j->v, size), size);
    CliJson **keys = __unsafe_forge_bidi_indexable(CliJson **, cli_realloc(j->keys, size), size);
    values[j->n] = v, keys[j->n] = key;
    j->v = values, j->keys = keys, j->n++;
}}
__unsafe static void cli_put_item(CliJson *j, int i, CliJson *v) { __unsafe {
    __unsafe_forge_bidi_indexable(CliJson **, j->v, (size_t)(i + 1) * sizeof(CliJson *))[i] = v;
}}

/* Object or array j with v at key (NULL in an array), in place of key's. */
static void tl_set(CliJson *j, const char *__null_terminated _Nullable key, CliJson *v) {
    int i = key ? cli_json_index(j, key, (int)strlen(key)) : j->n;
    if (i < j->n) { cli_put_item(j, i, v); return; }
    cli_append(j, key ? tl_string(key) : NULL, v);
}

/* The object j without key. */
static CliJson *tl_without(const CliJson *j, const char *__null_terminated key) {
    CliJson *__single out = tl_json('o');
    for (int i = 0; i < j->n; i++) if (strcmp(cli_json_key(j, i), key)) tl_set(out, cli_json_key(j, i), cli_json_at(j, i));
    return out;
}

/* Whether a and b are the same JSON, in any order of keys. */
static int tl_same(CliJson *a, CliJson *b) {
    if (!a || !b || a->kind != b->kind || a->n != b->n) return 0;
    if (a->kind == 's') __unsafe { return !memcmp(a->s, b->s, (size_t)a->n); }
    if (a->kind == 'n') return a->num == b->num;
    for (int i = 0; i < a->n; i++) {
        int k = a->kind == 'o' ? cli_json_index(b, cli_ended(cli_item(a->keys, i)->s), cli_item(a->keys, i)->n) : i;
        if (k == b->n || !tl_same(cli_item(a->v, i), cli_item(b->v, k))) return 0;
    }
    return 1;
}

/* j on lines of their own, but an array of strings on one. */
static void tl_write(CliBuf *b, CliJson *j, int depth) {
    int flat = 1;
    for (int i = 0; j && j->kind == 'a' && i < j->n; i++) flat &= cli_item(j->v, i)->kind != 'a' && cli_item(j->v, i)->kind != 'o';
    if (!j || (j->kind != 'o' && j->kind != 'a') || !j->n || (j->kind == 'a' && flat)) { cli_json_write(b, j); return; }
    put_string(b, j->kind == 'o' ? "{" : "[");
    for (int i = 0; i < j->n; i++) {
        __unsafe { put_format(b, "%s\n%*s", i ? "," : "", 2 * depth + 2, ""); }
        if (j->kind == 'o') cli_json_write(b, cli_item(j->keys, i)), put_string(b, ": ");
        tl_write(b, cli_item(j->v, i), depth + 1);
    }
    __unsafe { put_format(b, "\n%*s%s", 2 * depth, "", j->kind == 'o' ? "}" : "]"); }
}

/* A manifest or lock from text, checked for the standard's version. */
/* The end of the JSON value at p, after its blanks, as RFC 8259 has it, or
   NULL: cli_json_parse reads more, which a file rewritten would not keep. */
static const char *__null_terminated _Nullable json_valid(const char *__null_terminated p, int depth) {
    static const char blank[] = " \t\r\n", digits[] = "0123456789";
    p = cli_skip(p, blank);
    char c = *p;
    if (depth > 64) return NULL;
    if (c == '{' || c == '[') {
        char close = c == '{' ? '}' : ']';
        p = cli_skip(cli_next(p), blank);
        if (*p == close) return cli_next(p);
        for (;;) {
            const char *__null_terminated _Nullable end = NULL;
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

static CliJson *tl_parse(const char *__null_terminated text, const char *what) {
    if (cli_after(text, "\xef\xbb\xbf")) tl_die("%s starts with a byte order mark", what);
    const char *__null_terminated _Nullable end = json_valid(text, 0);
    if (!end || *cli_skip(end, " \t\r\n")) tl_die("%s is not valid JSON", what);
    const char *__null_terminated p = text;
    CliJson *_Nullable j = cli_json_parse(&p, 0);
    if (j) p = cli_skip(p, " \t\r\n");
    if (!j || *p || j->kind != 'o') tl_die("%s is not a JSON object", what);
    CliJson *v = cli_json_get(j, "tlasm");
    if (!v || v->kind != 'n' || v->num < 1) tl_die("%s has no \"tlasm\": 1", what);
    if (v->num != 1 && v->num != 2) tl_die("%s is of tlasm %g, newer than this manyan's 2", what, v->num);
    return j;
}

/* Where path is written before it is renamed to it: this process's own, as
   another may write path meanwhile. */
__unsafe static int tl_unlink(int fd, const char *__null_terminated name, int flags) { return unlinkat(fd, name, flags); }
__unsafe static int tl_symlink(const char *__null_terminated target, int fd, const char *__null_terminated name) { return symlinkat(target, fd, name); }
__unsafe static int tl_openat(int fd, const char *__null_terminated name, int flags) { return openat(fd, name, flags, 0); }
__unsafe static int tl_lstat_at(int fd, const char *__null_terminated name, struct stat *st) { return fstatat(fd, name, st, AT_SYMLINK_NOFOLLOW); }
/* What error says, in one thread. */
__unsafe static const char *__null_terminated tl_why(int error) { return __unsafe_forge_null_terminated(const char *, strerror(error)); }

static char *__null_terminated tl_staged(const char *__null_terminated path) { return tl_cat("%s.tmp%ld", path, (long)getpid()); }

/* Writes tl_staged(path), of path's mode, which a failure removes. */
static int tl_stage(const char *__null_terminated path, const char *text, size_t n) {
    char *__null_terminated tmp = tl_staged(path);
    remove(tmp);
    int fd = open(tmp, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0666);   /* never through a link (#1653) */
    FILE *f = NULL;
    if (fd >= 0) f = fdopen(fd, "wb");
    if (fd >= 0 && !f) close(fd);
    struct stat st;
    int ok = f && (stat(path, &st) || !fchmod(fileno(f), st.st_mode & 07777));
    __unsafe { ok = ok && fwrite(__unsafe_forge_bidi_indexable(const char *, text, n), 1, n, f) == n; }
    if (f && fclose(f)) ok = 0;
    if (!ok) remove(tmp);
    return ok;
}

/* A symlinked path (a manifest shared by projects) is written through. */
__unsafe static const char *__null_terminated tl_through(const char *__null_terminated path) {
    struct stat st;
    char real[PATH_MAX];
    return !lstat(path, &st) && S_ISLNK(st.st_mode) && realpath(path, real) ? cli_string(cli_strdup(real)) : path;
}

static void tl_save(const char *__null_terminated path, const char *text, size_t n) {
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

__unsafe static void tl_save_json(const char *path, CliJson *j) {
    CliBuf b = tl_json_text(j);
    tl_save(path, b.s, b.n);
}

/* A module path's file name, or NULL if the path is not one. */
/* The last component of path, relative to a package's root with no empty,
   "." or ".." component, nor one a command would take for an option; else NULL. */
static const char *__null_terminated _Nullable tl_file(const char *__null_terminated path) {
    const char *__null_terminated name = path;
    for (const char *__null_terminated p = path;; p = cli_next(p)) {
        if (*p && *p != '/') continue;
        size_t n = cli_cspan(name, "/");   /* to p */
        if (!n || *name == '-' || (*name == '.' && (n == 1 || (n == 2 && *cli_next(name) == '.'))) || cli_cspan(name, "\\/") < n) return NULL;
        if (!*p) return name;
        name = cli_next(p);
    }
}

static const char *__null_terminated _Nullable tl_module_file(const char *__null_terminated path) {
    const char *__null_terminated _Nullable name = tl_file(path);
    if (!name) return NULL;
    size_t n = strlen(name);
    if (n < 5 || strcmp(cli_drop(name, n - 4), ".tla")) return NULL;
    int letter = 0;
    const char *__null_terminated c = name;
    for (size_t i = 0; i < n - 4; i++, c = cli_next(c)) {
        if (!isalnum((unsigned char)*c) && *c != '_') return NULL;
        letter |= isalpha((unsigned char)*c);
    }
    return letter ? name : NULL;
}

/* A version tag: v?N(.N(.N)?)? */
__unsafe static int tl_version(const char *text, long long v[3]) {   /* scans a string by hand */
    const char *s = __unsafe_null_terminated_to_indexable(text);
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
__unsafe static int tl_in_range(const char *text, const long long v[3]) {
    const char *range = __unsafe_null_terminated_to_indexable(text);
    int in = 1, lower = 0;
    for (const char *p = range + strspn(range, " "); *p; p += strspn(p, " ")) {
        char *word = cli_strndup(p, strcspn(p, " "));
        p += strlen(word);
        size_t nop = strspn(word, "^<>=");
        char *op = cli_strndup(word, nop);
        long long x[3];
        if (!tl_version(word + nop, x)) tl_die("not a version range: \"%s\"", text);
        int c = tl_compare(v, x);
        if (!strcmp(op, "^")) {
            long long up[3] = {x[0] ? x[0] + 1 : 0, x[0] ? 0 : x[1] + 1, 0};
            in &= c >= 0 && tl_compare(v, up) < 0, lower = 1;
        } else if (!*op) in &= !c, lower = 1;
        else if (!strcmp(op, ">=")) in &= c >= 0, lower = 1;
        else if (!strcmp(op, "<")) in &= c < 0;
        else tl_die("not a version range: \"%s\"", text);
    }
    if (!lower) tl_die("a version range needs a lower bound, ^, >= or a version: \"%s\"", text);
    return in;
}

/* The source a URL names, the same for its https, ssh and user@host: forms. */
__unsafe static char *tl_source(const char *text) {
    const char *url = __unsafe_null_terminated_to_indexable(text);
    const char *found = strstr(url, "://") ? __unsafe_null_terminated_to_indexable(strstr(url, "://")) : NULL;
    const char *scheme = found, *p = scheme ? scheme + 3 : url;
    if (!strncmp(url, "file:", 5)) p = url;
    else if (strcspn(p, "@") < strcspn(p, "/:")) p += strcspn(p, "@") + 1;
    char *s = cli_strdup(p), *colon = scheme ? NULL : strchr(s, ':');
    if (colon) *colon = '/';
    size_t n = strlen(s);
    while (n && s[n - 1] == '/') s[--n] = 0;
    if (n > 4 && !strcmp(s + n - 4, ".git")) s[n - 4] = 0;
    return s;
}

/* Whether a part of s, split at /, : and @, starts with -, which git or ssh
   would take as an option. */
__unsafe static int tl_dashed(const char *text) {
    const char *s = __unsafe_null_terminated_to_indexable(text);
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
    return colon && at && at < colon && !strstr(url, "://") && strcspn(url, "/") >= (size_t)(colon - url);
}

/* A project's manifest and, of a workspace, its members' (rel: the directory
   from the root, "" the root's own, which is v[0]). */
typedef struct { const char *rel; CliJson *manifest; } TlMember;

typedef struct { const char *root; int workspace; TlMember *__counted_by(n) v; int n; } TlWorkspace;

/* The manifest of the directory dir, or NULL. */
static CliJson *_Nullable tl_peek(const char *dir) { __unsafe {
    char *path = tl_cat("%stlasm.json", dir), *text = tl_read_manifest(path);
    return text ? tl_parse(text, path) : NULL;
}}

/* The directory of member rel, as a prefix of a path. */
static const char *tl_dir(const TlWorkspace *w, const char *rel) { return *rel ? tl_cat("%s%s/", w->root, rel) : w->root; }

/* Adds to out the directories under the root that pattern names from rel. */
typedef struct { const char *__null_terminated *__counted_by(n) v; int n; } TlDirs;   /* directories */
__unsafe static void tl_add_dir(TlDirs *out, const char *__null_terminated dir) {
    size_t size = sizeof *out->v * (size_t)(out->n + 1);
    const char *__null_terminated *v = __unsafe_forge_bidi_indexable(const char *__null_terminated *, cli_realloc(out->v, size), size);
    v[out->n] = dir;
    out->v = v, out->n++;
}
/* Scans pattern and reads directories by hand. */
__unsafe static void tl_expand(const char *root, const char *rel, const char *glob, TlDirs *out) {
    const char *pattern = __unsafe_null_terminated_to_indexable(glob);
    size_t len = strcspn(pattern, "/");
    const char *rest = pattern[len] ? pattern + len + 1 : NULL;
    const char *__null_terminated part = cli_string(cli_strndup(pattern, len));
    if (!strchr(part, '*')) {
        const char *__null_terminated next = *rel ? tl_cat("%s/%s", rel, part) : part;
        if (rest) tl_expand(root, next, rest, out);
        else tl_add_dir(out, next);
        return;
    }
    char *at = tl_cat("%s%s", root, rel);
    DIR *d = opendir(*at ? at : ".");
    for (struct dirent *e; d && (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..") || !cli_tl_glob(part, e->d_name)) continue;
        const char *__null_terminated next = *rel ? tl_cat("%s/%s", rel, e->d_name) : cli_string(cli_strdup(e->d_name));
        struct stat st;
        if (stat(tl_cat("%s%s", root, next), &st) || !S_ISDIR(st.st_mode)) continue;
        if (rest) tl_expand(root, next, rest, out);
        else tl_add_dir(out, next);
    }
    if (d) closedir(d);
}

__unsafe static int tl_by_rel(const void *a, const void *b) { return strcmp(((const TlMember *)a)->rel, ((const TlMember *)b)->rel); }

static int tl_is_2(CliJson *manifest) {
    CliJson *_Nullable tlasm = cli_json_get(manifest, "tlasm");
    return tlasm && tlasm->num == 2;
}

/* A manifest with a path dependency says "tlasm": 2, checked as it is read:
   a lock that is current resolves nothing. */
static void tl_path_version(CliJson *manifest, const char *rel) {
    for (int dev = 0; dev < 2; dev++) {
        CliJson *_Nullable t = cli_json_get(manifest, dev ? "devDependencies" : "dependencies");
        for (int i = 0; t && t->kind == 'o' && i < t->n; i++)
            if (cli_json_get(cli_json_at(t, i), "path") && !tl_is_2(manifest))
                tl_die("%s%stlasm.json: a path dependency needs \"tlasm\": 2", rel, *rel ? "/" : "");
    }
}

static TlMember *tl_member(const TlWorkspace *w, int i) {
    if (i < 0 || i >= w->n) tl_die("no such workspace member");
    return &w->v[i];
}
/* The k-th of dirs. */
static const char *__null_terminated tl_dir_at(const TlDirs *dirs, int k) {
    if (k < 0 || k >= dirs->n) tl_die("no such directory");
    return dirs->v[k];
}
__unsafe static void tl_add_member(TlWorkspace *w, const char *rel, CliJson *manifest) {
    size_t size = sizeof *w->v * (size_t)(w->n + 1);
    TlMember *v = __unsafe_forge_bidi_indexable(TlMember *, cli_realloc(w->v, size), size);
    v[w->n] = (TlMember){rel, manifest};
    w->v = v, w->n++;
}
__unsafe static void tl_sort_members(TlWorkspace *w) { qsort(w->v + 1, (size_t)(w->n - 1), sizeof *w->v, tl_by_rel); }

/* The project at root, its manifest given, and its workspace's members. */
static TlWorkspace tl_workspace(const char *root, CliJson *manifest) {
    TlWorkspace w = {.root = root};
    tl_add_member(&w, "", manifest);
    tl_path_version(manifest, "");
    CliJson *_Nullable ws = cli_json_get(manifest, "workspace");
    if (!ws) return w;
    w.workspace = 1;
    if (!tl_is_2(manifest)) tl_die("tlasm.json: a \"workspace\" needs \"tlasm\": 2");
    CliJson *__single _Nullable members = cli_json_get(ws, "members"), *__single _Nullable exclude = cli_json_get(ws, "exclude");
    if (!members || members->kind != 'a' || (exclude && exclude->kind != 'a')) tl_die("tlasm.json: \"workspace\" takes a \"members\" array, and an \"exclude\" one if wanted");
    for (CliJson *__single _Nullable list = members; list; list = list == members ? exclude : NULL)
        for (int i = 0; i < list->n; i++)
            if (cli_json_at(list, i)->kind != 's' || !tl_file(cli_string(cli_json_at(list, i)->s))) tl_die("tlasm.json: \"workspace\" lists what is not a path under the root");
    for (int i = 0; i < members->n; i++) {
        const char *__null_terminated pattern = cli_string(cli_json_at(members, i)->s);
        TlDirs dirs = {0};
        tl_expand(root, "", pattern, &dirs);
        for (int k = 0; k < dirs.n; k++) {
            const char *__null_terminated dir_k = tl_dir_at(&dirs, k);
            int seen = exclude && cli_tl_matches(exclude, dir_k);
            for (int j = 0; j < w.n; j++) seen |= !strcmp(tl_member(&w, j)->rel, dir_k);
            if (seen) continue;
            const char *dir = tl_dir(&w, dir_k);
            CliJson *_Nullable m = tl_peek(dir);
            if (!m && strchr(pattern, '*')) continue;
            if (!m) tl_die("workspace member %s has no tlasm.json", dir_k);
            if (cli_json_get(m, "workspace")) tl_die("%s/tlasm.json: a workspace member cannot have a \"workspace\"", dir_k);
            struct stat st;
            if (!lstat(tl_cat("%stlasm.lock", dir), &st)) tl_die("%s/tlasm.lock: a workspace has one lock, at its root; delete this one", dir_k);
            tl_path_version(m, dir_k);
            tl_add_member(&w, dir_k, m);
        }
    }
    tl_sort_members(&w);
    for (int i = 0; i < w.n; i++)
        for (int k = 0; k < i; k++) {
            const char *a = cli_json_str(tl_member(&w, k)->manifest, "name"), *b = cli_json_str(tl_member(&w, i)->manifest, "name");
            if (a && b && !strcmp(a, b)) tl_die("%s and %s are both named %s", *tl_member(&w, k)->rel ? tl_member(&w, k)->rel : "the root", tl_member(&w, i)->rel, a);
        }
    return w;
}

/* The member at the directory path, or -1. */
__unsafe static int tl_member_at(const TlWorkspace *w, const char *path) { __unsafe {
    char real[PATH_MAX], other[PATH_MAX];
    if (!realpath(*path ? path : ".", real)) return -1;
    for (int i = 0; i < w->n; i++) {
        const char *dir = tl_dir(w, w->v[i].rel);
        if (realpath(*dir ? dir : ".", other) && !strcmp(real, other)) return i;
    }
    return -1;
}}

typedef struct {
    int member;                                   /* 1 + the member a "path" names, or 0 */
    const char *__null_terminated name, *__null_terminated git, *__null_terminated how, *__null_terminated spec, *__null_terminated by;   /* how: version, tag or commit */
    CliJson *_Nullable files;                        /* the dependency's "modules" */
    const char *__null_terminated _Nullable commit, *__null_terminated _Nullable tag;
    long long version[3];
} TlReq;

typedef struct { TlReq *__counted_by(n) v; int n; } TlReqs;
__unsafe static void tl_add_req(TlReqs *q, TlReq r) {
    size_t size = sizeof *q->v * (size_t)(q->n + 1);
    TlReq *v = __unsafe_forge_bidi_indexable(TlReq *, cli_realloc(q->v, size), size);
    v[q->n] = r;
    q->v = v, q->n++;
}

static void tl_check_name(const char *name, const char *by) { __unsafe {
    if (!isalnum((unsigned char)*name) || strspn(name, "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_.-") != strlen(name))
        tl_die("%s requires a package of a bad name: %s", by, name);
}}

/* The requirement of {"path": ...}, of the member from (-1: a package's). */
__unsafe static TlReq tl_path_dependency(const TlWorkspace *w, int from, const char *name, CliJson *d, const char *by) { __unsafe {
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
}}

/* The requirement of dependency name, checked. */
__unsafe static TlReq tl_dependency(const char *name, CliJson *d, const char *by, int local) { __unsafe {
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
}}

/* The requirements of manifest's table of this key. */
static void tl_require(TlReqs *q, CliJson *manifest, const char *key, const char *by, int local, const TlWorkspace *w, int from) {
    CliJson *_Nullable deps = cli_json_get(manifest, key);
    if (deps && deps->kind != 'o') tl_die("%s: \"%s\" is not an object", by, key);
    for (int i = 0; deps && i < deps->n; i++) {
        CliJson *__single d = cli_json_at(deps, i);
        const char *__null_terminated name = cli_json_key(deps, i);
        tl_add_req(q, cli_json_get(d, "path") ? tl_path_dependency(w, from, name, d, by) : tl_dependency(name, d, by, local));
    }
}

/* The manifest at commit, or NULL. */
__unsafe static CliJson *tl_manifest(TlRepo *r, const char *commit) { __unsafe {
    CliBuf b = {0};
    if (!tl_blob(r, commit, "tlasm.json", &b)) return NULL;
    char *what = tl_cat("tlasm.json of %s", r->url);
    if (strlen(b.s) != b.n) tl_die("%s is not valid JSON", what);
    return tl_parse(b.s, what);
}}

/* q's commit: a range's lowest version tag, a tag's or itself. */
__unsafe static void tl_take(TlReq *q) { __unsafe {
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
}}

/* path, dir and version: a member's, taken by path: from the root ("." the
   root), as a prefix, and as its manifest says. */
typedef struct { const char *__null_terminated name, *__null_terminated git, *__null_terminated commit, *__null_terminated _Nullable tag;
                 const char *__null_terminated *__counted_by(nfiles) files; int nfiles; char hash[72]; CliBuf *_Nullable text;
                 const char *__null_terminated _Nullable path, *__null_terminated _Nullable dir, *__null_terminated _Nullable version; } TlPackage;

typedef struct { TlPackage *__counted_by(n) v; int n; } TlPackages;

/* The i-th package, and the k-th file of one. */
static TlPackage *tl_package(const TlPackages *ps, int i) {
    if (i < 0 || i >= ps->n) tl_die("no such package");
    return &ps->v[i];
}
static const char *__null_terminated tl_file_of(const TlPackage *p, int k) {
    if (k < 0 || k >= p->nfiles) tl_die("no such file");
    return p->files[k];
}
__unsafe static TlPackage *tl_add_package(TlPackages *ps, TlPackage p) {
    size_t size = sizeof *ps->v * (size_t)(ps->n + 1);
    TlPackage *v = __unsafe_forge_bidi_indexable(TlPackage *, cli_realloc(ps->v, size), size);
    v[ps->n] = p;
    ps->v = v, ps->n++;
    return &v[ps->n - 1];
}
/* The text of p's k-th file, which tl_read_blobs made room for. */
__unsafe static CliBuf *tl_text(const TlPackage *p, int k) {
    if (!p->text || k < 0 || k >= p->nfiles) tl_die("%s: no such file", p->name);
    __unsafe { return __unsafe_forge_single(CliBuf *, __unsafe_forge_bidi_indexable(CliBuf *, p->text, (size_t)(k + 1) * sizeof(CliBuf)) + k); }
}

static void tl_conflict(const TlReqs *q, const char *name) {
    fprintf(stderr, "tlasm: conflicting requirements for %s:\n", name);
    for (int i = 0; i < q->n; i++) {
        if (strcmp(q->v[i].name, name)) continue;
        if (q->v[i].member) fprintf(stderr, "  %s requires the member %s\n", q->v[i].by, q->v[i].spec);
        else fprintf(stderr, "  %s requires %s %s of %s\n", q->v[i].by, q->v[i].how, q->v[i].spec, q->v[i].git);
    }
    exit(MANYAN_ERROR);
}

/* Some file names, in order once sorted. */
typedef struct { const char *__null_terminated *__counted_by(n) v; int n; } TlNames;
__unsafe static void tl_add_name(TlNames *names, const char *__null_terminated name) {
    size_t size = sizeof *names->v * (size_t)(names->n + 1);
    const char *__null_terminated *v = __unsafe_forge_bidi_indexable(const char *__null_terminated *, cli_realloc((void *)names->v, size), size);
    v[names->n] = name;
    names->v = v, names->n++;
}
/* The i-th of names, i within them. */
static const char *__null_terminated tl_name_at(const TlNames *names, int i) {
    if (i < 0 || i >= names->n) tl_die("no such name");
    return names->v[i];
}
/* The name tlasm_modules holds a package's file under, the path checked. */
static const char *tl_name(const char *path) { __unsafe {
    const char *slash = strrchr(path, '/');
    return slash ? slash + 1 : path;
}}

static int tl_ends(const char *s, const char *end) { __unsafe {
    size_t n = strlen(s), k = strlen(end);
    return n > k && !strcmp(__unsafe_forge_null_terminated(const char *, __unsafe_forge_bidi_indexable(const char *, s, n + 1) + (n - k)), end);
}}

__unsafe static int tl_by_name(const void *a, const void *b) {
    return strcmp(tl_name(*(char *const *)a), tl_name(*(char *const *)b));
}

__unsafe static void tl_push_file(TlPackage *p, const char *__null_terminated path) {
    size_t size = sizeof *p->files * (size_t)(p->nfiles + 1);
    const char *__null_terminated *v = __unsafe_forge_bidi_indexable(const char *__null_terminated *, cli_realloc((void *)p->files, size), size);
    v[p->nfiles] = path;
    p->files = v, p->nfiles++;
}
__unsafe static void tl_sort_files(TlPackage *p) { qsort((void *)p->files, (size_t)p->nfiles, sizeof *p->files, tl_by_name); }

/* A module of p's, or another file of its "files". */
static void tl_add_file(TlPackage *p, const char *__null_terminated path) {
    const char *__null_terminated _Nullable base = tl_file(path);
    if (!base || (tl_ends(path, ".tla") && !tl_module_file(path)) || !strcasecmp(base, ".tlasm-installed")) tl_die("%s: not a file's path: %s", p->name, path);
    tl_push_file(p, cli_string(cli_strdup(path)));
}

static void tl_fetch_of(TlRepo *r, const char *commit) { __unsafe { tl_fetch(r, __unsafe_forge_null_terminated(const char *, commit)); } }

/* The files p gives: the dependency's "modules", its manifest's, or those
   of its modules/ directory or else its root. */
static void tl_files(TlPackage *p, CliJson *given) {
    TlRepo *r = p->path ? NULL : tl_repo(p->git);
    const char *__null_terminated _Nullable dir = p->dir;
    CliJson *_Nullable m = r ? tl_manifest(r, p->commit) : dir ? tl_peek(dir) : NULL, *_Nullable files = cli_json_get(m, "files");
    if (!given) given = cli_json_get(m, "modules");
    if (given) {
        for (int i = 0; given->kind == 'a' && i < given->n; i++) {
            CliJson *__single g = cli_json_at(given, i);
            const char *__null_terminated path = g->kind == 's' ? cli_string(g->s) : "";
            if (!tl_module_file(path)) tl_die("%s: not a module's path: %s", p->name, path);
            tl_add_file(p, path);
        }
    } else if (p->path) {
        const char *__null_terminated sub = "modules/", *__null_terminated root;
        __unsafe { root = __unsafe_forge_null_terminated(const char *, p->dir); }
        DIR *d = opendir(tl_cat("%smodules", root));
        if (!d) sub = "", d = opendir(*root ? root : ".");
        for (struct dirent *e; d && (e = readdir(d));) {
            const char *__null_terminated name = tl_entry(e);
            struct stat st;
            if (tl_ends(name, ".tla") && tl_module_file(name) && !lstat(tl_cat("%s%s%s", root, sub, name), &st) && S_ISREG(st.st_mode))
                tl_add_file(p, tl_cat("%s%s", sub, name));
        }
        if (d) closedir(d);
    } else if (r && r->forge && (tl_fetch_of(r, p->commit), r->forge)) {
        const char *__null_terminated sub = "modules/";
        const char *__null_terminated _Nullable tree = r->tree;
        struct stat st;
        DIR *d = tree && !lstat(tl_cat("%s/modules", tree), &st) && S_ISDIR(st.st_mode) ? opendir(tl_cat("%s/modules", tree)) : NULL;
        if (!d && tree) sub = "", d = opendir(tree);
        for (struct dirent *e; tree && d && (e = readdir(d));) {
            const char *__null_terminated name = tl_entry(e);
            if (tl_ends(name, ".tla") && tl_module_file(name) && !lstat(tl_cat("%s/%s%s", tree, sub, name), &st) && S_ISREG(st.st_mode))
                tl_add_file(p, tl_cat("%s%s", sub, name));
        }
        if (d) closedir(d);
    } else if (r) {
        char *__null_terminated git = tl_cat("--git-dir=%s", r->dir);
        const char *__null_terminated commit;
        __unsafe { commit = __unsafe_forge_null_terminated(const char *, p->commit); }
        CliBuf b = {0};
        const char *__null_terminated dir = "modules/";
        if (TL_GIT(&b, 1, git, "ls-tree", "-z", tl_cat("%s:modules", commit))) {
            dir = "", b.n = 0;
            if (TL_GIT(&b, 0, git, "ls-tree", "-z", commit)) tl_die("cannot list %s", p->git);
        }
        size_t size = b.n;
        const char *out = cli_window(b.s, size);
        /* "MODE TYPE OBJECT\tNAME", each ended by a 0 */
        for (size_t at = 0, end; at < size; at = end + 1) {
            for (end = at; end < size && cli_byte(out, size, end); end++) {}
            size_t tab = at;
            while (tab < end && cli_byte(out, size, tab) != '\t') tab++;
            if (tab == end) continue;
            char *__null_terminated name = cli_part(out, size, tab + 1, end - tab - 1);
            size_t n = strlen(name);
            if (n > 4 && !strcmp(cli_drop(name, n - 4), ".tla") && cli_has(out, size, at, "100") && tl_module_file(name)) tl_add_file(p, tl_cat("%s%s", dir, name));
        }
    }
    if (!p->nfiles) tl_die("%s: %s gives no module: no \"modules\", and no .tla file in modules/ or its root", p->name, p->git);
    /* a package's other files come with it, whatever modules are taken */
    for (int i = 0; files && i < files->n; i++) {
        CliJson *__single _Nullable f = files->kind == 'a' ? cli_json_at(files, i) : NULL;   /* a string's n is its length */
        const char *__null_terminated path = f && f->kind == 's' ? cli_string(f->s) : "";
        if (!tl_file(path) || tl_ends(path, ".tla")) tl_die("%s: \"files\" lists what is not a module's: %s", p->name, path);
        tl_add_file(p, path);
    }
    tl_sort_files(p);
}

/* The standard's hash of p's files' text. */
static void tl_hash(TlPackage *p, char hash[72]) { __unsafe {
    CliBuf lines = {0};
    put_string(&lines, "");
    for (int i = 0; i < p->nfiles; i++) {
        char hex[65];
        tl_sha256(tl_text(p, i)->s, tl_text(p, i)->n, hex);
        put_format(&lines, "%s  %s\n", hex, tl_name(p->files[i]));
    }
    strcpy(hash, "sha256:");
    tl_sha256(lines.s, lines.n, hash + 7);
}}

__unsafe static void tl_read_blobs(TlPackage *p) { __unsafe {
    p->text = cli_calloc((size_t)p->nfiles, sizeof *p->text);
    if (p->path) {
        for (int i = 0; i < p->nfiles; i++) {
            char *path = tl_cat("%s%s", p->dir, p->files[i]);
            struct stat st;
            if (lstat(path, &st) || !S_ISREG(st.st_mode) || !(tl_text(p, i)->s = cli_read_file(path))) tl_die("%s: %s is not a file of %s", p->name, p->files[i], p->path);
            tl_text(p, i)->n = cli_read_size;
        }
        return;
    }
    TlRepo *r = tl_repo(p->git);
    for (int i = 0; i < p->nfiles; i++)
        if (!tl_blob(r, p->commit, p->files[i], tl_text(p, i))) tl_die("%s: %s is not in %s at %s", p->name, p->files[i], p->git, p->commit);
}}

__unsafe static CliJson *tl_manifest_of(const TlWorkspace *w, int i);
__unsafe static const char *__null_terminated tl_member_rel(const TlWorkspace *w, int i) { __unsafe {
    return __unsafe_forge_null_terminated(const char *, __unsafe_forge_bidi_indexable(TlMember *, w->v, sizeof *w->v * (size_t)(i + 1))[i].rel);
}}
static const char *__null_terminated tl_member_dir(const TlWorkspace *w, int i) { __unsafe {
    return __unsafe_forge_null_terminated(const char *, tl_dir(w, tl_member_rel(w, i)));
}}
/* The i-th requirement, i within them; it moves as more are added. */
__unsafe static TlReq *__single tl_req(const TlReqs *q, int i) { __unsafe { return __unsafe_forge_single(TlReq *, &q->v[i]); } }
/* The commit a requirement tl_take has taken names. */
static const char *__null_terminated tl_commit_of(const TlReq *a) {
    const char *__null_terminated _Nullable commit = a->commit;
    if (!commit) tl_die("%s: no commit taken", a->name);
    return commit;
}

/* The tag of pin's commit whose version every range of the requirements from
   the i-th, of pin's name, takes; or NULL. The lowest version, as of a range;
   of two tags of it, the one with a v, then the first in byte order. The tags
   are read as their reader gives them, untyped. */
__unsafe static const char *__null_terminated _Nullable tl_pinned_tag(const TlReqs *q, int i, const TlReq *pin) { __unsafe {
    const char *__null_terminated at = tl_tags(tl_repo(pin->git));
    char *__single t, *__single commit, *__single _Nullable found = NULL;
    long long v[3], best[3];
    while (tl_next_tag(&at, &t, &commit)) {
        if (strcmp(commit, pin->commit) || !tl_version(t, v)) continue;
        int in = 1;
        for (int k = i; k < q->n; k++) if (!strcmp(tl_req(q, k)->name, pin->name) && !strcmp(tl_req(q, k)->how, "version")) in &= tl_in_range(tl_req(q, k)->spec, v);
        if (!in) continue;
        int c = found ? tl_compare(v, best) : -1;
        if (!c && !(c = (*found == 'v') - (*t == 'v'))) c = strcmp(t, found);
        if (c < 0) found = t, memcpy(best, v, sizeof v);
    }
    return found ? __unsafe_forge_null_terminated(const char *, found) : NULL;
}}

/* The packages the manifest's dependencies take (docs/tlasm.md, Resolution). */
static TlPackages tl_resolve(const TlWorkspace *w) {
    TlReqs q = {0};
    int nroot = 0;
    /* the root's and its members', dev ones too: no package's dev ones */
    for (int i = 0; i < w->n; i++) {
        const char *__null_terminated by = i ? tl_cat("member %s", tl_member_rel(w, i)) : "the project";
        tl_require(&q, tl_manifest_of(w, i), "dependencies", by, 1, w, i);
        tl_require(&q, tl_manifest_of(w, i), "devDependencies", by, 1, w, i);
        if (!i) nroot = q.n;
    }
    for (int i = 0; i < q.n; i++) {
        TlReq *__single a = tl_req(&q, i);
        for (int k = 0; k < i; k++)
            if (!strcmp(tl_req(&q, k)->name, a->name) && strcmp(cli_string(tl_source(tl_req(&q, k)->git)), cli_string(tl_source(a->git)))) tl_conflict(&q, a->name);
        tl_take(a);
        a = tl_req(&q, i);
        const char *__null_terminated commit = tl_commit_of(a);
        int seen = 0;
        for (int k = 0; k < i; k++) seen |= !strcmp(tl_req(&q, k)->name, a->name) && !strcmp(tl_commit_of(tl_req(&q, k)), commit);
        if (seen || a->member) continue;   /* a member's are already in */
        CliJson *__single _Nullable m = tl_manifest(tl_repo(a->git), commit);
        const char *__null_terminated _Nullable name = cli_json_str(m, "name");
        if (name && strcmp(name, a->name)) tl_die("%s requires %s of %s, whose tlasm.json names it %s", a->by, a->name, a->git, name);
        if (m) tl_require(&q, m, "dependencies", tl_cat("%s %.*s", a->name, a->tag ? 64 : 12, a->tag ? a->tag : commit), !strncmp(a->git, "file://", 7), w, -1);
    }
    TlPackages ps = {0};
    for (int i = 0; i < q.n; i++) {
        const char *__null_terminated name = tl_req(&q, i)->name;
        int first = 1;
        for (int k = 0; k < i; k++) first &= !!strcmp(tl_req(&q, k)->name, name);
        if (!first) continue;
        TlReq *__single _Nullable pin = NULL, *__single _Nullable top = NULL;
        CliJson *__single _Nullable files = NULL;
        for (int k = i; k < q.n; k++) {
            TlReq *__single a = tl_req(&q, k);
            if (strcmp(a->name, name)) continue;
            if (strcmp(a->how, "version")) {
                if (pin && strcmp(tl_commit_of(pin), tl_commit_of(a))) tl_conflict(&q, name);
                if (!pin) pin = a;
            } else if (!top || tl_compare(a->version, top->version) > 0) top = a;
            if (a->files && !files) files = a->files;
            else if (a->files && k >= nroot && !tl_same(a->files, files) && !(i < nroot && tl_req(&q, i)->files)) tl_conflict(&q, name);
        }
        TlReq *__single _Nullable s = pin ? pin : top;
        if (!s) continue;   /* the i-th is one of the two */
        const char *__null_terminated _Nullable tag = s->tag;
        for (int k = i; pin && k < q.n; k++) {   /* of the tags that pin the commit, one whatever the order */
            TlReq *__single a = tl_req(&q, k);
            const char *__null_terminated _Nullable t = a->tag;
            if (!strcmp(a->name, name) && !strcmp(a->how, "tag") && t && (!tag || strcmp(t, tag) < 0)) tag = t;
        }
        if (pin && top) {   /* a version tag of the pinned commit that satisfies every range */
            const char *__null_terminated _Nullable found = tl_pinned_tag(&q, i, pin);
            if (!found) tl_conflict(&q, name);
            if (!tag) tag = found;   /* a tag required stays the lock's */
        } else
            for (int k = i; top && k < q.n; k++) {
                long long v[3] = {top->version[0], top->version[1], top->version[2]};
                if (!strcmp(tl_req(&q, k)->name, name) && !tl_in_range(tl_req(&q, k)->spec, v)) tl_conflict(&q, name);
            }
        TlPackage *__single p = tl_add_package(&ps, (TlPackage){.name = name, .git = s->git, .commit = tl_commit_of(s), .tag = tag});
        if (s->member) p->path = s->spec, p->dir = tl_member_dir(w, s->member - 1), p->version = cli_json_str(tl_manifest_of(w, s->member - 1), "version");
        tl_files(p, files);
    }
    return ps;
}

__unsafe static TlPackages tl_locked(CliJson *_Nullable lock, const char *root) { __unsafe {
    TlPackages ps = {0};
    CliJson *_Nullable all = cli_json_get(lock, "packages");
    /* one badly merged or edited by hand may have no package for what it
       requires: installed as it is, it would remove modules (#1508) */
    static const char *const tables[] = {"requires", "devRequires"};
    CliJson *_Nullable members = cli_json_get(lock, "members");   /* a workspace's require theirs there */
    int nmembers = members && members->kind == 'o' ? members->n : 0;
    for (int m = -1; m < nmembers; m++)
        for (int k = 0; k < 2; k++) {
            CliJson *_Nullable t = cli_json_get(m < 0 ? lock : cli_json_at(members, m), tables[k]);
            for (int i = 0; t && t->kind == 'o' && i < t->n; i++)
                if (!cli_json_get(all, cli_json_key(t, i))) tl_die("tlasm.lock: no package for %s, which it requires; delete tlasm.lock and run manyan -sync", cli_json_key(t, i));
        }
    for (int i = 0; all && all->kind == 'o' && i < all->n; i++) {
        CliJson *__single j = cli_json_at(all, i), *__single _Nullable files = cli_json_get(j, "files");
        const char *__null_terminated _Nullable git = cli_json_str(j, "git"), *__null_terminated _Nullable commit = cli_json_str(j, "commit"), *__null_terminated _Nullable hash = cli_json_str(j, "hash"), *__null_terminated _Nullable path = cli_json_str(j, "path");
        int bad = !hash || !files || files->kind != 'a' || strlen(hash) != 71;
        if (path) bad |= strcmp(path, ".") && !tl_file(path);
        else bad |= !git || !commit || !tl_url(git, 1) || strlen(commit) < 40 || strspn(commit, "0123456789abcdef") != strlen(commit);
        if (bad) tl_die("tlasm.lock: a bad entry for %s", cli_json_key(all, i));
        if (path) git = commit = tl_cat("path:%s", path);
        const char *__null_terminated _Nullable tag = cli_json_str(j, "tag");
        TlPackage *p = tl_add_package(&ps, (TlPackage){.name = cli_json_key(all, i), .git = git, .commit = cli_string(cli_strdup(commit)), .tag = tag ? cli_string(cli_strdup(tag)) : NULL});
        if (path) p->path = path, p->dir = strcmp(path, ".") ? tl_cat("%s%s/", root, path) : root, p->version = cli_json_str(j, "version");
        for (int k = 0; k < files->n; k++) {
            CliJson *__single f = cli_json_at(files, k);
            tl_add_file(p, f->kind == 's' ? cli_string(f->s) : "");
        }
        strcpy(p->hash, hash);
    }
    return ps;
}}

/* Whether hash, of n bytes, is not p's. */
__unsafe static int tl_other_hash(const TlPackage *p, const char *__counted_by(n) hash, size_t n) { return strncmp(hash, p->hash, n); }

/* Whether had, of cli_read_size bytes, is b. */
__unsafe static int tl_same_bytes(const char *__null_terminated had, const CliBuf *b) {
    return cli_read_size == b->n && !memcmp(__unsafe_forge_bidi_indexable(const char *, had, cli_read_size), b->s, b->n);
}

static const char *__null_terminated tl_rel(const TlWorkspace *w, int i) { __unsafe {
    return __unsafe_forge_null_terminated(const char *, tl_member(w, i)->rel);
}}
static int tl_listed(const TlPackages *ps, const char *file) {
    for (int i = 0; i < ps->n; i++) for (int k = 0; k < tl_package(ps, i)->nfiles; k++) if (!strcmp(tl_name(tl_file_of(tl_package(ps, i), k)), file)) return 1;
    return 0;
}

/* Whether file is not one of ps's but is one's name in another case, which a
   system that ignores case takes for that file. */
static int tl_recased(const TlPackages *ps, const char *__null_terminated file) {
    if (tl_listed(ps, file)) return 0;
    for (int i = 0; i < ps->n; i++) for (int k = 0; k < tl_package(ps, i)->nfiles; k++) if (!strcasecmp(tl_name(tl_file_of(tl_package(ps, i), k)), file)) return 1;
    return 0;
}

/* What the link tlasm_modules/NAME of a member's file is to be. */
__unsafe static const char *__null_terminated tl_link_to(const TlPackage *p, const char *__null_terminated file) {
    return strcmp(p->path, ".") ? tl_cat("../%s/%s", p->path, file) : tl_cat("../%s", file);
}

/* tlasm_modules is reached by a directory held open, and its files by name
   in it, so that nothing is read, written or removed through a link that a
   repository holds, or one put there meanwhile (#1653). */
static int tl_open_modules(const char *dir) { return open(dir, O_RDONLY | O_DIRECTORY | O_NOFOLLOW); }

static DIR *_Nullable tl_entries(int fd) {
    int copy = tl_openat(fd, ".", O_RDONLY | O_DIRECTORY);
    DIR *d = copy < 0 ? NULL : fdopendir(copy);
    if (!d && copy >= 0) close(copy);
    return d;
}

__unsafe static int tl_symlinked(int fd, const char *name) {
    struct stat st;
    return !tl_lstat_at(fd, name, &st) && S_ISLNK(st.st_mode);
}

/* Whether name is the link to target. */
__unsafe static int tl_is_link(int fd, const char *__null_terminated name, const char *__null_terminated target) {
    char got[PATH_MAX];
    ssize_t n = readlinkat(fd, name, got, sizeof got - 1);
    return n >= 0 && (got[n] = 0, !strcmp(got, target));
}

/* The first link of tlasm_modules, at dir, that leads out of the project at
   root, else NULL. tlasm makes only links to a member's files, "../PATH". */
__unsafe static const char *__null_terminated _Nullable tl_link_out(int fd, const char *__null_terminated dir, const char *__null_terminated root) {
    char top[PATH_MAX], real[PATH_MAX];
    if (!realpath(*root ? root : ".", top)) tl_die("cannot read %s", *root ? root : ".");
    DIR *d = tl_entries(fd);
    if (!d) tl_die("cannot read %s", dir);
    const char *__null_terminated _Nullable out = NULL;
    for (struct dirent *e; !out && (e = readdir(d));) {
        if (!tl_symlinked(fd, e->d_name)) continue;
        char to[PATH_MAX];
        ssize_t n = readlinkat(fd, e->d_name, to, sizeof to - 1);
        to[n < 0 ? 0 : n] = 0;
        size_t len = strlen(top);
        if (strncmp(to, "../", 3) || !tl_file(to + 3) ||
            (realpath(tl_cat("%s/%s", dir, e->d_name), real) && (strncmp(real, top, len) || real[len] != '/')))
            out = cli_string(cli_strdup(e->d_name));
    }
    closedir(d);
    return out;
}

/* The contents of name in tlasm_modules, its length in cli_read_size; NULL
   if it cannot be read. A link is read only if asked: one known to be a
   member's. */
static char *_Nullable tl_read_at(int fd, const char *__null_terminated name, int follow) {
    int in = tl_openat(fd, name, follow ? O_RDONLY : O_RDONLY | O_NOFOLLOW);   /* no mode is read */
    FILE *f = in < 0 ? NULL : fdopen(in, "rb");
    if (!f) {
        if (in >= 0) close(in);
        return NULL;
    }
    return cli_read_stream(f);
}


/* Removes name, a file, a link or an empty directory; 0 on success. */
static int tl_remove_at(int fd, const char *__null_terminated name) {
    struct stat st;
    if (tl_lstat_at(fd, name, &st)) return -1;
    return tl_unlink(fd, name, S_ISDIR(st.st_mode) ? AT_REMOVEDIR : 0);
}

/* Stages text for name, of its mode, which a failure removes. */
__unsafe static int tl_stage_at(int fd, const char *__null_terminated name, const CliBuf *buf) {
    const char *text = buf->s;
    size_t n = buf->n;
    const char *__null_terminated tmp = tl_staged(name);
    tl_unlink(fd, tmp, 0);
    int out = openat(fd, tmp, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0666);
    FILE *f = out < 0 ? NULL : fdopen(out, "wb");
    if (out >= 0 && !f) close(out);
    struct stat st;
    int ok = f && (tl_lstat_at(fd, name, &st) || !S_ISREG(st.st_mode) || !fchmod(fileno(f), st.st_mode & 07777)) && fwrite(text, 1, n, f) == n;
    if (f && fclose(f)) ok = 0;
    if (!ok) {
        int why = errno;   /* the caller's to report */
        tl_unlink(fd, tmp, 0);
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

/* The contents of name in tlasm_modules as a string, or NULL; a 0 among them
   ends it early, which cli_read_size tells. */
__unsafe static const char *__null_terminated _Nullable tl_had_at(int fd, const char *__null_terminated name) {
    char *had = tl_read_at(fd, name, 0);
    return had ? __unsafe_forge_null_terminated(const char *, had) : NULL;
}
/* Room for p's files' texts. */
__unsafe static void tl_new_text(TlPackage *p) { p->text = cli_calloc((size_t)p->nfiles, sizeof *p->text); }
/* Whether tlasm_modules holds p's files as the lock has them, of its hash: a
   member's as links, a git package's as files. */
static int tl_holds(int fd, TlPackage p) {
    int same = fd >= 0;
    tl_new_text(&p);
    for (int k = 0; same && k < p.nfiles; k++) {
        const char *__null_terminated name = tl_name(tl_file_of(&p, k));
        int linked = p.path && tl_is_link(fd, name, tl_link_to(&p, tl_file_of(&p, k)));
        if (p.path) same = linked || (!tl_symlinked(fd, name) && tl_no_links(fd));
        else same = !tl_symlinked(fd, name);
        if (same && (tl_text(&p, k)->s = tl_read_at(fd, name, linked))) tl_text(&p, k)->n = cli_read_size;
        else same = 0;
    }
    char hash[72];
    if (same) tl_hash(&p, hash), same = !tl_other_hash(&p, hash, sizeof hash);
    return same;
}

/* tlasm_modules/.tlasm-installed: what syncs put there, as
   {"tlasm":1,"files":{NAME:[PROOF,...]}}, a file's PROOF its sha256 and a
   link's "link:TARGET". A link proves nothing, and nor does a record that
   cannot be read as this, which is told once. */
#define TL_RECORD ".tlasm-installed"

static int tl_utf8(const char *__null_terminated p) {
    while (*p) {
        unsigned char c = (unsigned char)*p;
        p = cli_next(p);
        int more = c < 0x80 ? 0 : c < 0xc2 ? -1 : c < 0xe0 ? 1 : c < 0xf0 ? 2 : c < 0xf5 ? 3 : -1;
        if (more < 0) return 0;
        for (; more; more--, p = cli_next(p)) if (((unsigned char)*p & 0xc0) != 0x80) return 0;   /* the 0 at the end is none */
    }
    return 1;
}

static _Thread_local int tl_bad_record;   /* one was met, and told */

static CliJson *tl_record(int fd, const char *__null_terminated dir) {
    const char *__null_terminated _Nullable text = fd < 0 ? NULL : tl_had_at(fd, TL_RECORD);
    if (!text) return tl_json('o');
    size_t n = cli_read_size;
    const char *__null_terminated _Nullable end = strlen(text) == n && tl_utf8(text) ? json_valid(text, 0) : NULL;
    const char *__null_terminated p = text;
    CliJson *_Nullable j = end && !*cli_skip(end, " \t\r\n") ? cli_json_parse(&p, 0) : NULL;
    CliJson *_Nullable v = j && j->kind == 'o' ? cli_json_get(j, "tlasm") : NULL, *_Nullable files = v ? cli_json_get(j, "files") : NULL;
    if (v && v->kind == 'n' && v->num == 1 && files && files->kind == 'o') return files;
    if (!tl_bad_record++) fprintf(stderr, "tlasm: %s/%s is not a record that tlasm can read: taken as none, so it proves no file tlasm's\n", dir, TL_RECORD);
    return tl_json('o');
}

/* What the link at name points to, or NULL. */
__unsafe static const char *__null_terminated _Nullable tl_target(int fd, const char *__null_terminated name) {
    char got[PATH_MAX];
    ssize_t n = readlinkat(fd, name, got, sizeof got - 1);
    return n < 0 ? NULL : (got[n] = 0, __unsafe_forge_null_terminated(const char *, cli_strdup(got)));
}

/* The sha256 of the n bytes at s. */
__unsafe static void tl_sha256_of(const char *__null_terminated s, size_t n, char hex[65]) { tl_sha256(__unsafe_forge_bidi_indexable(const char *, s, n), n, hex); }

__unsafe static void tl_sha256_buf(const CliBuf *b, char hex[65]) { __unsafe { tl_sha256(b->s, b->n, hex); } }

/* The PROOF of what name is now, or NULL for what is no file or link. */
static const char *__null_terminated _Nullable tl_proof(int fd, const char *__null_terminated name) {
    struct stat st;
    char hex[65];
    if (tl_lstat_at(fd, name, &st)) return NULL;
    if (S_ISLNK(st.st_mode)) {
        const char *__null_terminated _Nullable to = tl_target(fd, name);
        return to ? tl_cat("link:%s", to) : NULL;
    }
    const char *__null_terminated _Nullable text = S_ISREG(st.st_mode) ? tl_had_at(fd, name) : NULL;
    if (!text) return NULL;
    size_t n = cli_read_size;
    tl_sha256_of(text, n, hex);
    return tl_cat("%s", hex);
}

/* The i-th of list's values, a string. */
static const char *__null_terminated tl_string_at(const CliJson *list, int i) { return cli_string(cli_json_at(list, i)->s); }

static int tl_recorded(CliJson *record, const char *__null_terminated name, const char *__null_terminated _Nullable proof) {
    CliJson *_Nullable all = cli_json_get(record, name);
    for (int i = 0; proof && all && all->kind == 'a' && i < all->n; i++) if (cli_json_at(all, i)->kind == 's' && !strcmp(tl_string_at(all, i), proof)) return 1;
    return 0;
}

/* name's proofs in the record, made if it has none. */
static CliJson *tl_proofs(CliJson *record, const char *__null_terminated name) {
    CliJson *_Nullable had = cli_json_get(record, name);
    if (had && had->kind == 'a') return had;
    CliJson *made = tl_json('a');
    tl_set(record, name, made);
    return made;
}

/* Whether proof is new to the record, where it then is. */
static int tl_note(CliJson *record, const char *__null_terminated name, const char *__null_terminated proof) {
    if (tl_recorded(record, name, proof)) return 0;
    tl_set(tl_proofs(record, name), NULL, tl_string(proof));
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
static void tl_end_record(int fd, const char *__null_terminated dir, CliJson *files) {
    CliBuf b = tl_record_text(files);
    if (tl_stage_at(fd, TL_RECORD, &b)) {
        if (!renameat(fd, tl_staged(TL_RECORD), fd, TL_RECORD)) return;
        int why = errno;
        tl_unlink(fd, tl_staged(TL_RECORD), 0);
        errno = why;
    }
    fprintf(stderr, "tlasm: could not write %s/%s (%s): a later sync may keep files that the lock drops\n", dir, TL_RECORD, tl_why(errno));
}

/* Whether lock ps shows that name is what tlasm put there: a member's link,
   or a file of a package all of whose files have the lock's hash. */
static int tl_locked_there(int fd, const TlPackages *ps, const char *__null_terminated name) {
    for (int i = 0; i < ps->n; i++)
        for (int k = 0; k < tl_package(ps, i)->nfiles; k++) {
            const TlPackage *__single p = tl_package(ps, i);
            if (strcmp(tl_name(tl_file_of(p, k)), name)) continue;
            if (p->path && tl_is_link(fd, name, tl_link_to(p, tl_file_of(p, k)))) return 1;
            if (tl_holds(fd, *p)) return 1;
        }
    return 0;
}

/* The files of tlasm_modules that are not of ps: those the record or the lock
   old show tlasm installed, as they are now, go (gone); the other modules and
   jars, and listed files, stay (kept). */
static void tl_strays(int fd, const TlPackages *ps, const TlPackages *old, CliJson *record, CliJson *gone, CliJson *kept) {
    DIR *d = fd < 0 ? NULL : tl_entries(fd);
    for (struct dirent *e; d && (e = readdir(d));) {
        const char *__null_terminated name = tl_entry(e);
        if (!strcmp(name, ".") || !strcmp(name, "..") || !strcmp(name, TL_RECORD) || tl_listed(ps, name)) continue;
        if (tl_recorded(record, name, tl_proof(fd, name)) || tl_locked_there(fd, old, name)) tl_set(gone, NULL, tl_string(name));
        else if (tl_ends(name, ".tla") || tl_ends(name, ".jar") || tl_listed(old, name) || cli_json_get(record, name)) tl_set(kept, NULL, tl_string(name));
    }
    if (d) closedir(d);
}

static void tl_tell_kept(const char *__null_terminated dir, CliJson *kept) {
    for (int i = 0; i < kept->n; i++) printf("tlasm: kept %s/%s, which is not in tlasm.lock: tlasm cannot show that it installed it\n", dir, tl_string_at(kept, i));
}

/* Whether tlasm_modules holds ps's files and none that a sync would remove.
   No, too, if it or a link in it leads elsewhere: tl_install refuses it. */
static int tl_installed(const char *__null_terminated dir, const char *__null_terminated root, const TlPackages *ps) {
    int fd = tl_open_modules(dir);
    if (fd < 0 && errno != ENOENT) return 0;
    if (fd >= 0 && tl_link_out(fd, dir, root)) return close(fd), 0;
    CliJson *gone = tl_json('a'), *kept = tl_json('a');
    tl_strays(fd, ps, ps, tl_record(fd, dir), gone, kept);
    int same = !gone->n;
    for (int i = 0; same && i < ps->n; i++) same = tl_holds(fd, *tl_package(ps, i));
    if (fd >= 0) close(fd);
    return same;
}

/* Of a tlasm_modules just found to hold ps's files with the lock's hashes:
   adds them to the record, as what an older manyan installed is tlasm's too,
   and names the files that stay. */
static void tl_adopt(const char *__null_terminated dir, const TlPackages *ps) {
    int fd = tl_open_modules(dir);
    if (fd < 0) return;
    CliJson *record = tl_record(fd, dir), *gone = tl_json('a'), *kept = tl_json('a');
    int noted = 0;
    for (int i = 0; i < ps->n; i++)
        for (int k = 0; k < tl_package(ps, i)->nfiles; k++) {
            const char *__null_terminated name = tl_name(tl_file_of(tl_package(ps, i), k));
            const char *__null_terminated _Nullable proof = tl_proof(fd, name);
            if (proof) noted |= tl_note(record, name, proof);
        }
    if (noted || tl_bad_record) tl_end_record(fd, dir, record);   /* a bad one is replaced */
    tl_strays(fd, ps, ps, record, gone, kept);
    tl_tell_kept(dir, kept);
    close(fd);
}

/* What a change to tlasm_modules, held open at fd, has moved aside or put
   in place, to undo if it fails. */
typedef struct { const char *__null_terminated name, *__null_terminated _Nullable kept; } TlMove;   /* kept NULL: name was put in place */
typedef struct { int fd, n, made; TlMove *__counted_by(n) v; const char *__null_terminated aside; } TlMoves;
static TlMove *tl_move(const TlMoves *m, int i) {
    if (i < 0 || i >= m->n) tl_die("no such file to move");
    return &m->v[i];
}

__unsafe static void tl_moved(TlMoves *m, const char *__null_terminated name, const char *__null_terminated _Nullable kept) {
    size_t size = sizeof *m->v * (size_t)(m->n + 1);
    TlMove *v = __unsafe_forge_bidi_indexable(TlMove *, cli_realloc(m->v, size), size);
    v[m->n] = (TlMove){name, kept};
    m->v = v, m->n++;
}

/* Moves what is at name, if anything, aside; 0 on an error. */
static int tl_aside(TlMoves *m, const char *__null_terminated name) {
    struct stat st;
    if (tl_lstat_at(m->fd, name, &st)) return errno == ENOENT;
    if (!m->made && mkdirat(m->fd, m->aside, 0700)) return 0;
    m->made = 1;
    const char *__null_terminated kept = tl_cat("%s/%d", m->aside, m->n);
    if (renameat(m->fd, name, m->fd, kept)) return 0;
    tl_moved(m, name, kept);
    return 1;
}

/* Renames what was staged for name to it; 0 on an error. */
static int tl_place(TlMoves *m, const char *__null_terminated name) {
    if (renameat(m->fd, tl_staged(name), m->fd, name)) return 0;
    tl_moved(m, name, NULL);
    return 1;
}

/* Ends a change: drops what was moved aside, or, to undo it, moves back. */
static void tl_end(TlMoves *m, int undo) {
    for (int i = m->n; i--;)
    {
        const char *__null_terminated _Nullable kept = tl_move(m, i)->kept;
        if (!undo) { if (kept) tl_remove_at(m->fd, kept); }
        else if (kept) renameat(m->fd, kept, m->fd, tl_move(m, i)->name);
        else unlinkat(m->fd, tl_move(m, i)->name, 0);
    }
    if (m->made) unlinkat(m->fd, m->aside, AT_REMOVEDIR);
}

/* Whether name is what a sync writes: in the project's root, where ps and
   old are NULL, its lock or manifest; in tlasm_modules, a module or a file
   either lock lists, or the record of what is installed. */
static int tl_writes(const char *name, const TlPackages *ps, const TlPackages *old) {
    if (!ps) return !strcmp(name, "tlasm.lock") || !strcmp(name, "tlasm.json");
    return !strcmp(name, TL_RECORD) || tl_ends(name, ".tla") || tl_listed(ps, name) || tl_listed(old, name);
}

/* Removes what a sync that was killed left in the directory held at fd
   (#1664): the file it had staged for a name it writes, and what it had
   moved aside, of a process no longer running. */
/* Where the ".tmp" last in s, of n bytes, ends, else 0. */
__unsafe static size_t tl_after_tmp(const char *__counted_by(n) s, size_t n) {
    size_t at = 0;
    for (size_t i = 0; i + 4 <= n; i++) if (!memcmp(s + i, ".tmp", 4)) at = i + 4;
    return at;
}
/* The process number that s, of n bytes, spells, else 0. */
static long tl_number(const char *__counted_by(n) s, size_t n) {
    long v = 0;
    if (!n || s[0] < '1') return 0;
    for (size_t i = 0; i < n; i++) {
        if (s[i] < '0' || s[i] > '9' || v > (INT_MAX - 9) / 10) return 0;
        v = v * 10 + (s[i] - '0');
    }
    return v;
}

__unsafe static void tl_sweep(int fd, const TlPackages *_Nullable ps, const TlPackages *_Nullable old) {
    DIR *d = tl_entries(fd);
    for (struct dirent *e; d && (e = readdir(d));) {
        size_t n = strlen(e->d_name);
        int aside = ps && !strncmp(e->d_name, ".tlasm-old", 10);
        size_t at = aside ? 10 : tl_after_tmp(e->d_name, n);
        if (!aside && (!at || !tl_writes(tl_cat("%.*s", (int)(at - 4), e->d_name), ps, old))) continue;
        long pid = tl_number(e->d_name + at, n - at);
        if (!pid || !kill((pid_t)pid, 0) || errno != ESRCH) continue;
        const char *__null_terminated name = tl_entry(e);
        if (!aside) { tl_unlink(fd, name, 0); continue; }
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
typedef struct { const char *__null_terminated _Nullable path; CliBuf text; char *_Nullable had; size_t nhad; } TlWritten;

/* A CliBuf's s holds its n bytes. */
__unsafe static void tl_read_before(TlWritten *f) { if (f->path) f->had = cli_read_file(f->path), f->nhad = f->had ? cli_read_size : 0; }
__unsafe static int tl_stage_text(const char *__null_terminated _Nullable path, const CliBuf *text) { return path && tl_stage(path, text->s, text->n); }
__unsafe static void tl_save_text(const char *__null_terminated _Nullable path, const CliBuf *text) { if (path) tl_save(path, text->s, text->n); }
__unsafe static void tl_put_back(const TlWritten *f) { if (f->path) tl_save(f->path, f->had, f->nhad); }

/* Makes tlasm_modules hold ps's files. A file the lock already pinned that had
   other contents is told. A file of no package goes only if tl_strays shows
   tlasm installed it. All the new files, and the nfiles of files, are written
   before one replaces an old, and what is replaced or removed is kept until
   every change is made: an error leaves all as it was (#1654). */
static void tl_install(const char *__null_terminated dir, const char *__null_terminated root, const TlPackages *ps, const TlPackages *old, int current, TlWritten *__counted_by(nfiles) files, int nfiles) {
    if (mkdir(dir, 0777) && errno != EEXIST) tl_die("cannot make %s", dir);
    /* what is written and removed is the project's: never another
       directory's, through a link a repository holds (#1653) */
    int fd = tl_open_modules(dir);
    if (fd < 0) tl_die("%s is not a directory that tlasm can use: remove it, then run manyan -sync", dir);
    const char *__null_terminated _Nullable out = tl_link_out(fd, dir, root);
    if (out) tl_die("%s/%s is a link out of the project: remove it, then run manyan -sync", dir, out);
    tl_sweep(fd, ps, old);
    for (int i = 0; i < ps->n; i++)
        for (int k = 0; k < tl_package(ps, i)->nfiles; k++) {
            const char *name = tl_name(tl_file_of(tl_package(ps, i), k));
            struct stat st;
            if (!tl_lstat_at(fd, name, &st) && S_ISDIR(st.st_mode)) tl_die("cannot write %s/%s: it is a directory", dir, name);
        }
    CliJson *record = tl_record(fd, dir), *gone = tl_json('a'), *kept = tl_json('a'), *now = tl_json('o');
    tl_strays(fd, ps, old, record, gone, kept);   /* before any file changes */
    TlNames staged = {0};
    int noted = 0;
    for (int i = 0; i < ps->n; i++)
        for (int k = 0; k < tl_package(ps, i)->nfiles; k++) {
            const char *__null_terminated name = tl_name(tl_file_of(tl_package(ps, i), k));
            const char *__null_terminated path = tl_cat("%s/%s", dir, name);
            CliBuf *__single text = tl_text(tl_package(ps, i), k);
            const char *__null_terminated _Nullable target = tl_package(ps, i)->path ? tl_link_to(tl_package(ps, i), tl_file_of(tl_package(ps, i), k)) : NULL;
            int copy = target && tl_no_links(fd);
            char hex[65];
            tl_sha256_buf(text, hex);
            const char *__null_terminated proof = target && !copy ? tl_cat("link:%s", target) : tl_cat("%s", hex);
            noted |= tl_note(record, name, proof);
            tl_note(now, name, proof);
            /* to be written though it reads as written: what is there goes first */
            int renamed = 0;
            for (int r = 0; r < gone->n && !renamed; r++) renamed = tl_recased(ps, tl_string_at(gone, r)) && !strcasecmp(tl_string_at(gone, r), name);
            if (!renamed && target && tl_is_link(fd, name, target)) continue;
            int linked = tl_symlinked(fd, name);
            const char *__null_terminated _Nullable had = linked ? NULL : tl_had_at(fd, name);
            int same = had && tl_same_bytes(had, text);
            if (!renamed && same && (!target || copy)) continue;
            if (current && had && !same) printf("tlasm: restored %s, which did not match tlasm.lock\n", path);
            if (copy) printf("tlasm: copied tlasm_modules/%s, as this system makes no symlink: run manyan -sync after editing %s\n", name, tl_package(ps, i)->path);
            struct stat st;
            /* a file no rename can replace; one named as a module was seen to above */
            int taken = !tl_lstat_at(fd, name, &st) && S_ISDIR(st.st_mode);
            if (target && !copy) tl_unlink(fd, tl_staged(name), 0);
            if (taken || (target && !copy ? tl_symlink(target, fd, tl_staged(name)) != 0 : !tl_stage_at(fd, name, text))) {
                for (int n = staged.n; n--;) tl_unlink(fd, tl_staged(tl_name_at(&staged, n)), 0);
                tl_die("cannot write %s", path);
            }
            tl_add_name(&staged, name);
        }
    for (int i = 0; i < nfiles; i++) {
        TlWritten *f = &files[i];
        if (!f->path) continue;
        f->path = tl_through(f->path);
        tl_read_before(f);
        int unread = !f->had && errno != ENOENT;   /* an undo would take it for none */
        if (!unread && tl_stage_text(f->path, &f->text)) continue;
        for (int n = staged.n; n--;) tl_unlink(fd, tl_staged(tl_name_at(&staged, n)), 0);
        while (i--) if (files[i].path) remove(tl_staged(files[i].path));
        tl_die("cannot %s %s", unread ? "read" : "write", f->path);
    }
    if (noted) {   /* the record, of the old files and the new */
        CliBuf b = tl_record_text(record);
        if (!tl_stage_at(fd, TL_RECORD, &b)) {
            for (int n = staged.n; n--;) tl_unlink(fd, tl_staged(tl_name_at(&staged, n)), 0);
            for (int i = 0; i < nfiles; i++) if (files[i].path) remove(tl_staged(files[i].path));
            tl_die("cannot write %s/%s", dir, TL_RECORD);
        }
        tl_add_name(&staged, TL_RECORD);
    }
    TlMoves m = {.fd = fd, .aside = tl_cat(".tlasm-old%ld", (long)getpid())};
    const char *__null_terminated _Nullable failed = NULL, *__null_terminated what = "write";
    /* A stray whose name a new file takes in another case goes before the
       renames: where case is ignored the new one would keep its name, and
       removing it afterwards would remove the new one (#1690). */
    for (int i = 0; !failed && i < gone->n; i++)
        if (tl_recased(ps, tl_string_at(gone, i)) && !tl_aside(&m, tl_string_at(gone, i))) failed = tl_string_at(gone, i), what = "remove";
    /* the record is the last staged, and so the first placed */
    for (int i = staged.n - 1; !failed && i >= 0; i--) {
        const char *__null_terminated name = tl_name_at(&staged, i);
        if (!tl_aside(&m, name) || !tl_place(&m, name)) failed = name;
    }
    for (int i = 0; !failed && i < gone->n; i++)
        if (!tl_recased(ps, tl_string_at(gone, i)) && !tl_aside(&m, tl_string_at(gone, i))) failed = tl_string_at(gone, i), what = "remove";
    if (failed) failed = tl_cat("%s/%s", dir, failed);
    int written = 0;
    for (; !failed && written < nfiles; written++)
        if (files[written].path && rename(tl_staged(files[written].path), files[written].path)) failed = files[written].path;
    if (failed) {
        int error = errno;
        /* the files written before the one that failed, as they were */
        for (int i = 0; i < written - 1; i++)
            if (files[i].path && files[i].had) tl_put_back(&files[i]);
            else if (files[i].path) remove(files[i].path);
        tl_end(&m, 1);
        for (int i = 0; i < staged.n; i++) tl_unlink(fd, tl_staged(tl_name_at(&staged, i)), 0);
        for (int i = 0; i < nfiles; i++) if (files[i].path) remove(tl_staged(files[i].path));
        tl_die("cannot %s %s: %s", what, failed, tl_why(error));
    }
    tl_end(&m, 0);
    for (int i = 0; i < gone->n; i++) {
        const char *__null_terminated name = tl_string_at(gone, i);
        if (current || !tl_listed(old, name)) printf("tlasm: removed %s/%s, which is not in tlasm.lock\n", dir, name);
    }
    tl_tell_kept(dir, kept);
    for (int i = 0; i < kept->n; i++) {   /* a file the user edited and may put back */
        CliJson *_Nullable had = cli_json_get(record, tl_string_at(kept, i));
        if (had) tl_set(now, tl_string_at(kept, i), had);
    }
    tl_end_record(fd, dir, now);
    close(fd);
}

/* A line of what a new lock adds or drops. */
static void tl_change(char sign, const TlPackage *p, const TlPackages *other) {
    for (int i = 0; i < other->n; i++) if (!strcmp(other->v[i].name, p->name) && !strcmp(other->v[i].commit, p->commit)) return;
    if (p->path) printf(" %c %s %s\n", sign, p->name, p->path);
    else printf(" %c %s %.*s\n", sign, p->name, p->tag ? 64 : 12, p->tag ? p->tag : p->commit);
}

__unsafe static CliJson *tl_manifest_of(const TlWorkspace *w, int i) {
    if (i < 0 || i >= w->n) tl_die("no such workspace member");
    return __unsafe_forge_bidi_indexable(const TlMember *, w->v, (size_t)w->n * sizeof *w->v)[i].manifest;
}

__unsafe static const char *__null_terminated tl_rel_of(const TlWorkspace *w, int i) {
    if (i < 0 || i >= w->n) tl_die("no such workspace member");
    return __unsafe_forge_null_terminated(const char *, __unsafe_forge_bidi_indexable(const TlMember *, w->v, (size_t)w->n * sizeof *w->v)[i].rel);
}
__unsafe static void tl_pin(TlPackage *p, const char *__counted_by(n) hash, size_t n) { memcpy(p->hash, hash, n); }

/* The manifest's table of this key, empty if it has none. */
static CliJson *tl_table(CliJson *manifest, const char *key) {
    CliJson *_Nullable t = cli_json_get(manifest, key);
    if (t) return t;
    return tl_json('o');
}

/* A lock's "members": what each member requires, of those that require. */
static CliJson *tl_member_requires(const TlWorkspace *w) {
    CliJson *all = tl_json('o');
    for (int i = 1; i < w->n; i++) {
        CliJson *_Nullable deps = cli_json_get(tl_manifest_of(w, i), "dependencies"), *_Nullable dev = cli_json_get(tl_manifest_of(w, i), "devDependencies");
        if (!(deps && deps->n) && !(dev && dev->n)) continue;
        CliJson *e = tl_json('o');
        if (deps && deps->n) tl_set(e, "requires", deps);
        if (dev && dev->n) tl_set(e, "devRequires", dev);
        tl_set(all, tl_rel_of(w, i), e);
    }
    return all;
}

/* Whether lock is of the manifests' dependencies and devDependencies. */
static int tl_current(CliJson *lock, const TlWorkspace *w) {
    CliJson *_Nullable version = cli_json_get(lock, "tlasm");
    return version && version->num == (w->workspace ? 2 : 1) &&
           tl_same(cli_json_get(lock, "requires"), tl_table(tl_manifest_of(w, 0), "dependencies")) &&
           tl_same(tl_table(lock, "devRequires"), tl_table(tl_manifest_of(w, 0), "devDependencies")) &&
           tl_same(tl_table(lock, "members"), tl_member_requires(w));
}

/* The "modules" the first requirement of name that has one gives. */
static CliJson *_Nullable tl_given(const TlWorkspace *w, const char *name) {
    for (int i = 0; i < w->n; i++)
        for (int dev = 0; dev < 2; dev++) {
            CliJson *_Nullable files = cli_json_get(cli_json_get(cli_json_get(tl_manifest_of(w, i), dev ? "devDependencies" : "dependencies"), name), "modules");
            if (files) return files;
        }
    return NULL;
}

/* Whether the lock's members are as their directories now are. */
static int tl_paths_current(const TlWorkspace *w, const TlPackages *ps) {
    for (int i = 0; i < ps->n; i++) {
        TlPackage *__single p = tl_package(ps, i);
        if (!p->path) continue;
        int m = 0;
        while (m < w->n && strcmp(*tl_rel_of(w, m) ? tl_rel_of(w, m) : ".", p->path)) m++;
        if (m == w->n) return 0;
        const char *__null_terminated _Nullable v = cli_json_str(tl_manifest_of(w, m), "version"), *__null_terminated _Nullable name = cli_json_str(tl_manifest_of(w, m), "name");
        const char *__null_terminated _Nullable pinned = p->version;
        if ((name && strcmp(name, p->name)) || !v != !pinned || (v && pinned && strcmp(v, pinned))) return 0;
        TlPackage q = {.name = p->name, .git = p->git, .commit = p->commit, .path = p->path, .dir = p->dir};
        tl_files(&q, tl_given(w, p->name));
        if (q.nfiles != p->nfiles) return 0;
        for (int k = 0; k < q.nfiles && k < p->nfiles; k++) if (strcmp(tl_file_of(&q, k), tl_file_of(p, k))) return 0;
        tl_read_blobs(&q);
        char hash[72];
        tl_hash(&q, hash);
        if (tl_other_hash(p, hash, sizeof hash)) return 0;
    }
    return 1;
}

__unsafe static int tl_same_source(const char *__null_terminated a, const char *__null_terminated b) { return !strcmp(tl_source(a), tl_source(b)); }
__unsafe static const char *__null_terminated tl_root(const TlWorkspace *w) { return __unsafe_forge_null_terminated(const char *, w->root); }
/* The temporaries a run that died left at the root. */
__unsafe static void tl_sweep_root(int at) { tl_sweep(at, NULL, NULL); }

/* docs/tlasm.md, Commands: writes the lock if it is not of the manifest's
   dependencies (never if frozen, an error if locked), then, to install,
   makes tlasm_modules match it; and the manifest, if edited. */
#if FORKS
static int bk_recorded(CliJson *_Nullable pins, CliJson *_Nullable lock);
static CliJson *_Nullable bk_old_lock(CliJson *_Nullable pins, CliJson *_Nullable lock);
static CliJson *bk_pins_of(CliJson *_Nullable pins, CliJson *_Nullable lock);
static CliJson *_Nullable bk_sync(const char *__null_terminated root, CliJson *_Nullable pins, CliJson *_Nullable was, int install, int strict);
#endif

static void tl_sync(const TlWorkspace *w, const char *edited, CliJson *manifest, int install, int locked, int frozen) {
    const char *__null_terminated root = tl_root(w);
    const char *__null_terminated lock_path = tl_cat("%stlasm.lock", root), *__null_terminated dir = tl_cat("%stlasm_modules", root);
    const char *__null_terminated _Nullable text = tl_read_manifest(lock_path);
    CliJson *_Nullable lock = text ? tl_parse(text, lock_path) : NULL;
    CliJson *deps = tl_table(tl_manifest_of(w, 0), "dependencies"), *dev = tl_table(tl_manifest_of(w, 0), "devDependencies");
    TlPackages old = tl_locked(lock, root);
    int at = open(*root ? root : ".", O_RDONLY | O_DIRECTORY);
    if (at >= 0) tl_sweep_root(at), close(at);
    /* one emptied would remove every module, and no requirement says which (#1675) */
    for (int m = 0; frozen && lock && !old.n && m < 2 * w->n; m++)
        if (tl_table(tl_manifest_of(w, m / 2), m % 2 ? "devDependencies" : "dependencies")->n)
            tl_die("tlasm.lock has no package, though tlasm.json requires some; run manyan -sync");
    int current = lock && (frozen || (tl_current(lock, w) && tl_paths_current(w, &old)));
    if (frozen && !lock) tl_die("there is no tlasm.lock; run manyan -lock");
    /* a lock is committed as a manifest is: one it is installed from names a
       file:// package only where the manifest has a file:// dependency, the
       one way to reach one */
    int local = 0;
    for (int m = 0; m < 2 * w->n; m++) {
        CliJson *_Nullable t = cli_json_get(tl_manifest_of(w, m / 2), m % 2 ? "devDependencies" : "dependencies");
        for (int i = 0; t && t->kind == 'o' && i < t->n; i++) {
            const char *__null_terminated _Nullable git = cli_json_str(cli_json_at(t, i), "git");
            local |= git && !strncmp(git, "file://", 7);
        }
    }
    for (int i = 0; current && !local && i < old.n; i++)
        if (!strncmp(tl_package(&old, i)->git, "file://", 7)) tl_die("tlasm.lock: %s is a file:// package, which tlasm.json has no way to reach", tl_package(&old, i)->name);
    /* the root's pins: -locked and -frozen install what the lock records, and
       a pin it has no entry of, as one made before it recorded them, is not
       installed and reads as before */
    CliJson *_Nullable pins = cli_json_get(tl_manifest_of(w, 0), "backends"), *_Nullable was = cli_json_get(lock, "backends"), *_Nullable backends = was;
    int stale = 0;
#if FORKS
    was = backends = bk_old_lock(pins, was);
    CliJson *all = cli_json_get(lock, "backends");
    int old_lock = all && was != all;   /* with entries of 0.39.0's, which may lack a pin */
    CliJson *_Nullable asked = pins;
    if (locked && (!was || old_lock)) asked = bk_pins_of(pins, was);
    stale = !frozen && !bk_recorded(asked, was);
#endif
    if (locked && (!current || stale)) tl_die(lock ? "tlasm.lock is out of date with tlasm.json; run manyan -lock" : "there is no tlasm.lock; run manyan -lock");
    for (int i = 0; locked && pins && pins->kind == 'o' && i < pins->n; i++)
        if (!cli_json_get(was, cli_json_key(pins, i))) fprintf(stderr, "manyan: tlasm.lock does not record the pin of %s; run `manyan -sync` to record it\n", cli_json_key(pins, i));
    /* -frozen is of the members as they are: a copy of one may be behind */
    if (current && (!install || (tl_installed(dir, root, &old) && (!frozen || tl_paths_current(w, &old))))) {
#if FORKS
        backends = bk_sync(root, locked || frozen ? was : pins, was, install, locked || frozen);
#endif
        if (stale && lock) {
            if (backends) tl_set(lock, "backends", backends);
            CliJson *__single written = lock;
            if (!backends) written = tl_without(lock, "backends");
            tl_save_json(lock_path, written);
        }
        int modules = tl_open_modules(dir);
        if (modules >= 0) tl_sweep(modules, &old, &old), close(modules);
        if (edited) tl_save_json(edited, manifest);
        if (install) {
            tl_adopt(dir, &old);
            const char *__null_terminated many = "";
            if (old.n != 1) many = "s";
            printf("tlasm: %d package%s up to date\n", old.n, many);
        }
        else printf("tlasm: tlasm.lock is up to date\n");
        return;
    }
    TlPackages ps = current ? old : tl_resolve(w);
    for (int i = 0; i < ps.n; i++) {
        TlPackage *__single p = tl_package(&ps, i);
        for (int k = 0; !current && k < old.n; k++)
            {
            const TlPackage *__single o = tl_package(&old, k);
            const char *__null_terminated _Nullable tag = p->tag, *__null_terminated _Nullable was = o->tag;
            if (tag && was && !strcmp(tag, was) && tl_same_source(p->git, o->git) && strcmp(p->commit, o->commit))
                tl_die("%s: tag %s of %s moved from %s to %s; to take it, delete tlasm.lock and run manyan -sync", p->name, tag, p->git, o->commit, p->commit);
        }
        tl_read_blobs(p);
        char hash[72];
        tl_hash(p, hash);
        if (current && p->path && tl_other_hash(p, hash, sizeof hash)) tl_die("%s: the files of %s do not have tlasm.lock's hash %s, but %s", p->name, p->path, p->hash, hash);
        if (current && tl_other_hash(p, hash, sizeof hash)) tl_die("%s: the files of %s at %s do not have tlasm.lock's hash %s, but %s", p->name, p->git, p->commit, p->hash, hash);
        tl_pin(p, hash, sizeof hash);
        /* one file name each, on a file system that ignores case too */
        for (int k = 0; k <= i; k++)
            for (int a = 0; a < p->nfiles; a++)
                for (int b = 0; b < (k < i ? tl_package(&ps, k)->nfiles : a); b++) {
                    const char *__null_terminated file = tl_name(tl_file_of(p, a));
                    if (strcasecmp(file, tl_name(tl_file_of(tl_package(&ps, k), b)))) continue;
                    if (k == i) tl_die("%s gives %s twice", p->name, file);
                    tl_die("%s and %s both give module file %s", tl_package(&ps, k)->name, p->name, file);
                }
    }
#if FORKS
    backends = bk_sync(root, locked || frozen ? was : pins, was, install, locked || frozen);
#endif
    TlWritten files[2] = {{0}, {0}};   /* the lock and the manifest */
    if (!current) {
        CliJson *out = tl_json('o'), *packages = tl_json('o'), *one = tl_json('n');
        one->num = w->workspace ? 2 : 1;
        tl_set(out, "tlasm", one);
        tl_set(out, "requires", deps);
        if (dev->n) tl_set(out, "devRequires", dev);
        CliJson *__single members = tl_member_requires(w);
        if (members->n) tl_set(out, "members", members);
        tl_set(out, "packages", packages);
        if (backends) tl_set(out, "backends", backends);
        for (int i = 0; i < ps.n; i++) {
            TlPackage *__single p = tl_package(&ps, i);
            CliJson *j = tl_json('o'), *files = tl_json('a');
            for (int k = 0; k < p->nfiles; k++) tl_set(files, NULL, tl_string(tl_file_of(p, k)));
            if (p->path) {
                tl_set(j, "path", tl_string(p->path));
                if (p->version) tl_set(j, "version", tl_string(p->version));
            } else {
                tl_set(j, "git", tl_string(p->git));
                tl_set(j, "commit", tl_string(p->commit));
                if (p->tag) tl_set(j, "tag", tl_string(p->tag));
            }
            tl_set(j, "files", files);
            tl_set(j, "hash", tl_string(cli_string(p->hash)));
            tl_set(packages, p->name, j);
        }
        files[0].path = lock_path, files[0].text = tl_json_text(out);
    }
    if (edited) files[1].path = edited, files[1].text = tl_json_text(manifest);
    if (install) tl_install(dir, root, &ps, &old, current, files, 2);
    else
        for (int i = 0; i < 2; i++) if (files[i].path) tl_save_text(files[i].path, &files[i].text);
    if (current && stale && lock) {
        if (backends) tl_set(lock, "backends", backends);
        CliJson *__single written = lock;
            if (!backends) written = tl_without(lock, "backends");
            tl_save_json(lock_path, written);
    }
    const char *__null_terminated did = "locked", *__null_terminated many = "";
    if (install) did = "installed";
    if (ps.n != 1) many = "s";
    printf("tlasm: %s %d package%s\n", did, ps.n, many);
    for (int i = 0; !current && i < old.n; i++) tl_change('-', tl_package(&old, i), &ps);
    /* what the lock gains, or all of a current one's, as it is installed */
    for (int i = 0; i < ps.n; i++) tl_change('+', tl_package(&ps, i), current ? &(TlPackages){0} : &old);
}
/* "version" for a new dependency of version tag, v?N(.N(.N)?)?: "^" from the
   third number, else ">=". */
static char *__null_terminated tl_at_least(const char *__null_terminated tag) {
    const char *__null_terminated digits = *tag == 'v' ? cli_next(tag) : tag;
    size_t first = cli_cspan(digits, ".");
    const char *__null_terminated rest = cli_drop(digits, first);
    return tl_cat("%s%s", *rest && *cli_drop(rest, 1 + cli_cspan(cli_next(rest), ".")) ? "^" : ">=", digits);
}

/* The dependency -add writes for url, at tag if given: a version tag's
   range, another tag, or a commit; and its name, the package's own or the
   URL's last part. */
static CliJson *tl_new_dependency(const char *__null_terminated url, const char *__null_terminated _Nullable tag, const char *__null_terminated _Nullable *name) {
    if (!tl_url(url, 1)) tl_die("not an https://, ssh://, file:// or user@host:path URL: %s", url);
    TlRepo *r = tl_repo(url);
    CliJson *d = tl_json('o');
    tl_set(d, "git", tl_string(url));
    char *__null_terminated _Nullable commit = NULL, *__null_terminated _Nullable found = NULL, *__null_terminated _Nullable t, *__null_terminated _Nullable c;
    long long v[3], best[3];
    size_t len = tag ? strlen(tag) : 0;
    if (tag && (len == 40 || len == 64) && cli_span(tag, "0123456789abcdef") == len) commit = tl_cat("%s", tag), tag = NULL;
    else if (tag) {
        if (!(commit = tl_tag_commit(r, tag))) tl_die("no tag %s in %s", tag, url);
        found = tl_cat("%s", tag);
    } else
        for (const char *__null_terminated at = tl_tags(r); tl_next_tag(&at, &t, &c);)
            if (t && tl_version(t, v) && (!found || tl_compare(v, best) > 0)) found = t, commit = c, memcpy(best, v, sizeof v);
    if (!commit) {
        commit = tl_head(r);
    }
    if (found && tl_version(found, v)) {
        tl_set(d, "version", tl_string(tl_at_least(found)));
    } else if (found) tl_set(d, "tag", tl_string(found));
    else if (commit) tl_set(d, "commit", tl_string(commit));
    *name = commit ? cli_json_str(tl_manifest(r, commit), "name") : NULL;
    if (!*name) {
        /* the URL's last part, without trailing slashes and ".git" */
        size_t n = strlen(url);
        while (n && *cli_drop(url, n - 1) == '/') n--;
        if (n > 4 && cli_after(cli_drop(url, n - 4), ".git")) n -= 4;
        size_t from = 0, i = 0;
        for (const char *__null_terminated p = url; i < n && *p; p = cli_next(p), i++)
            if (*p == '/' || *p == ':') from = i + 1;
        CliBuf last = {0};
        put_string(&last, "");
        for (const char *__null_terminated p = cli_drop(url, from); from < n && *p; p = cli_next(p), from++) put_format(&last, "%c", *p);
        *name = cli_ended(last.s);
    }
    return d;
}
/* The path from the directory from to to, both from the workspace's root. */
static const char *__null_terminated tl_relative(const char *__null_terminated from, const char *__null_terminated to) {
    size_t common = 0, i = 0;
    for (const char *__null_terminated f = from, *__null_terminated t = to;; f = cli_next(f), t = cli_next(t), i++) {
        if ((!*f || *f == '/') && (!*t || *t == '/')) common = i;
        if (!*f || *f != *t) break;
    }
    CliBuf b = {0};
    put_string(&b, "");
    for (const char *__null_terminated p = cli_drop(from, common); *p;) {
        if (*p == '/') { p = cli_next(p); continue; }
        put_string(&b, "../");
        p = cli_drop(p, cli_cspan(p, "/"));
    }
    const char *__null_terminated rest = cli_drop(to, common);
    if (*rest == '/') rest = cli_next(rest);
    put_string(&b, rest);
    __unsafe { if (b.n && __unsafe_forge_bidi_indexable(char *, b.s, b.n + 1)[b.n - 1] == '/') __unsafe_forge_bidi_indexable(char *, b.s, b.n + 1)[--b.n] = 0; }
    return b.n ? cli_ended(b.s) : ".";
}

/* The dependency -add writes, from the member cur, for the member at the
   directory dir; and its name. */
static CliJson *tl_new_path_dependency(const TlWorkspace *w, int cur, const char *__null_terminated dir, const char *__null_terminated _Nullable *name) {
    if (!w->workspace) tl_die("%s: a path dependency needs a workspace that lists both", dir);
    int i = tl_member_at(w, dir);
    if (i < 0) tl_die("%s is not a member of the workspace", dir);
    const char *__null_terminated rel = tl_rel(w, i);
    *name = cli_json_str(tl_member(w, i)->manifest, "name");
    if (!*name && *rel) *name = tl_name(rel);
    if (!*name) tl_die("%s: the workspace's root needs a \"name\" to be a dependency", dir);
    CliJson *d = tl_json('o');
    tl_set(d, "path", tl_string(tl_relative(tl_rel(w, cur), rel)));
    const char *v = cli_json_str(tl_member(w, i)->manifest, "version");
    long long x[3];
    if (v && tl_version(v, x)) {
        tl_set(d, "version", tl_string(tl_at_least(v)));
    }
    return d;
}

/* A model of the manifest's "models", checked: its files, the status its
   result is, and its options. */
typedef struct { const char *__null_terminated spec; const char *__null_terminated config; int status; CliJson *options; } TlModel;

static const struct { const char *__null_terminated result; int status; } TL_RESULTS[] = {
    {"success", MANYAN_OK}, {"assumption failure", MANYAN_VIOLATION_ASSUMPTION}, {"deadlock failure", MANYAN_VIOLATION_DEADLOCK},
    {"safety failure", MANYAN_VIOLATION_SAFETY}, {"liveness failure", MANYAN_VIOLATION_LIVENESS}};

/* A decimal number, at least 1. */
static int tl_count(const char *__null_terminated s) { return *s >= '1' && *s <= '9' && !*cli_drop(s, cli_span(s, "0123456789")); }

/* Entry i of "models", or an error that names it. Its options are only those
   that write no file and give the spec no access to the machine. */
static TlModel tl_model(const char *__null_terminated root, const char *__null_terminated in, CliJson *m, int i) {
    const char *__null_terminated _Nullable spec = m->kind == 'o' ? cli_json_str(m, "spec") : NULL;
    struct stat st;
    if (!spec || !tl_module_file(spec)) tl_die("%stlasm.json: models[%d]: \"spec\" is not the path of a module", in, i);
    TlModel t = {.spec = spec, .options = cli_json_get(m, "options")};
    CliJson *config = cli_json_get(m, "config");
    if (config && (config->kind != 's' || !tl_file(cli_ended(config->s)))) tl_die("%stlasm.json: models[%d]: \"config\" is not a path in the package", in, i);
    t.config = config ? cli_ended(config->s) : tl_cat("%.*s.cfg", (int)strlen(spec) - 4, spec);
    const char *__null_terminated files[] = {spec, t.config};
    for (int k = 0; k < 2; k++)
        if (lstat(tl_cat("%s%s", root, files[k]), &st) || !S_ISREG(st.st_mode)) tl_die("%stlasm.json: models[%d]: there is no file %s", in, i, files[k]);
    CliJson *result = cli_json_get(m, "result");
    const char *__null_terminated is = !result ? "success" : result->kind == 's' ? cli_ended(result->s) : "";
    t.status = -1;
    for (size_t k = 0; k < sizeof TL_RESULTS / sizeof *TL_RESULTS; k++)
        if (!strcmp(is, TL_RESULTS[k].result)) t.status = TL_RESULTS[k].status;
    if (t.status < 0) tl_die("%stlasm.json: models[%d]: \"result\" is not one of success, assumption failure, deadlock failure, safety failure or liveness failure", in, i);
    CliJson *o = t.options;
    if (o && o->kind != 'a') tl_die("%stlasm.json: models[%d]: \"options\" is not an array", in, i);
    for (int k = 0; o && k < o->n; k++) {
        CliJson *__single at = cli_item(o->v, k), *__single after = k + 1 < o->n ? cli_item(o->v, k + 1) : at;
        const char *__null_terminated a = at->kind == 's' ? cli_ended(at->s) : "", *__null_terminated next = after != at && after->kind == 's' ? cli_ended(after->s) : "";
        const char *__null_terminated _Nullable num = cli_after(next, "num=");
        if (!strcmp(a, "-deadlock")) continue;
        if ((!strcmp(a, "-workers") || !strcmp(a, "-depth")) && tl_count(next)) k++;
        else if (!strcmp(a, "-simulate") && num && tl_count(num)) k++;
        else tl_die("%stlasm.json: models[%d]: the options are -deadlock, -workers N, -simulate num=N and -depth N, not %s", in, i, a);
    }
    return t;
}

/* manyan -test: checks each of the root package's models with this program,
   writing nothing, and compares what it gives with its "result". */
/* -DTLA-Library= of the package's own modules, at dir, after those of the
   user's JAVA_TOOL_OPTIONS: the directories of its manifest's "modules", else
   modules/, else its root (#1590). Models may lie elsewhere. */
static char *__null_terminated tl_library(const char *__null_terminated dir, CliJson *manifest) {
    const char *__null_terminated _Nullable given = cli_env("JAVA_TOOL_OPTIONS");
    given = given ? strstr(given, "-DTLA-Library=") : NULL;
    CliBuf b = {0};
    put_string(&b, "-DTLA-Library=");
    if (given) {
        const char *__null_terminated path = cli_drop(given, 14);
        for (size_t left = cli_cspan(path, " \t\n"); left; left--, path = cli_next(path)) put_format(&b, "%c", *path);
        put_string(&b, ":");
    }
    CliJson *files = cli_json_get(manifest, "modules");
    int n = files && files->kind == 'a' ? files->n : 0;
    struct stat st;
    for (int i = 0; i < (n ? n : 1); i++) {
        char *__null_terminated path;
        if (n) {
            CliJson *__single item = cli_item(files->v, i);
            const char *__null_terminated file = item->kind == 's' ? cli_ended(item->s) : "";
            if (!tl_module_file(file)) tl_die("%stlasm.json: not a module's path: %s", dir, file);
            size_t slash = 0, at = 0;   /* to the last '/' */
            for (const char *__null_terminated p = file; *p; p = cli_next(p), at++) if (*p == '/') slash = at;
            path = tl_cat("%s%.*s", dir, (int)slash, file);
        } else {
            path = tl_cat("%smodules", dir);
            if (stat(path, &st) || !S_ISDIR(st.st_mode)) path = tl_cat("%s", dir);
        }
        if (!*path) path = tl_cat(".");
        if (strchr(path, ':')) tl_die("TLA-Library cannot name a directory with a ':': %s", path);
        put_string(&b, i ? ":" : ""), put_string(&b, path);
    }
    return cli_ended(b.s);
}

__unsafe static int tl_test(const TlWorkspace *w, int cur) { __unsafe {
    /* the models of the project it is run in; from a workspace's root, each
       member's too */
    int first = cur, last = cur ? cur : w->n - 1, total = 0;
    for (int i = first; i <= last; i++) {
        CliJson *models = cli_json_get(tl_member(w, i)->manifest, "models");
        if (models && models->kind == 'a') total += models->n;
        else if (models) total = -1;
        if (total < 0) break;
    }
    if (total <= 0) tl_die("tlasm.json: no \"models\" to test");
    const char *__null_terminated root = __unsafe_forge_null_terminated(const char *, w->root);
    char *__null_terminated _Nullable text = tl_read_manifest(tl_cat("%stlasm.lock", root));
    int needs = 0;
    for (int m = 0; m < 2 * w->n; m++) needs |= tl_table(tl_member(w, m / 2)->manifest, m % 2 ? "devDependencies" : "dependencies")->n;
    if (text || needs) {
        if (!text) tl_die("there is no tlasm.lock; run manyan -sync");
        CliJson *lock = tl_parse(text, "tlasm.lock");
        TlPackages ps = tl_locked(lock, root);
        if (!tl_current(lock, w) || !tl_paths_current(w, &ps)) tl_die("tlasm.lock is out of date with tlasm.json; run manyan -sync");
        if (!tl_installed(tl_cat("%stlasm_modules", root), root, &ps)) tl_die("tlasm_modules does not match tlasm.lock; run manyan -sync");
    }
    size_t m = (size_t)total;
    TlModel *t = __unsafe_forge_bidi_indexable(TlModel *, cli_calloc(m, sizeof(TlModel)), m * sizeof(TlModel));
    const char *__null_terminated *dirs = __unsafe_forge_bidi_indexable(const char *__null_terminated *, cli_calloc(m, sizeof(char *)), m * sizeof(char *));
    const char *__null_terminated *in = __unsafe_forge_bidi_indexable(const char *__null_terminated *, cli_calloc(m, sizeof(char *)), m * sizeof(char *));
    char *__null_terminated *library = __unsafe_forge_bidi_indexable(char *__null_terminated *, cli_calloc(m, sizeof(char *)), m * sizeof(char *));
    int n = 0;
    for (int i = first; i <= last; i++) {
        CliJson *models = cli_json_get(tl_member(w, i)->manifest, "models");
        for (int k = 0; models && k < models->n; k++, n++) {
            const char *__null_terminated rel = tl_rel(w, i);
            dirs[n] = *rel ? tl_cat("%s%s/", root, rel) : root, in[n] = i == cur ? "" : tl_cat("%s/", rel);
            t[n] = tl_model(dirs[n], in[n], cli_item(models->v, k), k);
            library[n] = tl_library(dirs[n], tl_member(w, i)->manifest);
        }
    }
    char self[4096];
    cli_own_path(self, sizeof self);
    int failed = 0;
    for (int i = 0; i < total; i++) {
        int nopts = t[i].options ? t[i].options->n : 0, k = 0;
        char **argv = __unsafe_forge_bidi_indexable(char **, cli_calloc((size_t)nopts + 7, sizeof(char *)), ((size_t)nopts + 7) * sizeof(char *));
        argv[k++] = self, argv[k++] = __unsafe_forge_single(char *, tl_cat("%s%s", dirs[i], t[i].spec)), argv[k++] = "-noTE";
        argv[k++] = "-config", argv[k++] = __unsafe_forge_single(char *, tl_cat("%s%s", dirs[i], t[i].config));
        argv[k++] = __unsafe_forge_single(char *, library[i]);
        for (int a = 0; a < nopts; a++) argv[k++] = cli_item(t[i].options->v, a)->s;
        CliBuf out = {0};
        int status = run_program(argv, &out, 1);
        failed += status != t[i].status;
        const char *__null_terminated want = "", *__null_terminated _Nullable got = NULL;
        for (size_t r = 0; r < sizeof TL_RESULTS / sizeof *TL_RESULTS; r++) {
            if (t[i].status == TL_RESULTS[r].status) want = TL_RESULTS[r].result;
            if (status == TL_RESULTS[r].status) got = TL_RESULTS[r].result;
        }
        if (status == t[i].status) printf("ok    %s%s %s%s: %s\n", in[i], t[i].spec, in[i], t[i].config, want);
        else printf("FAIL  %s%s %s%s: expected %s, got %s (exit %d)\n%.*s", in[i], t[i].spec, in[i], t[i].config, want, got ? got : "an error", status, (int)out.n, out.s ? cli_ended(out.s) : "");
        /* a model's output may be a long trace: freed, for many models not to
           add up */
        cli_free(out.s), cli_free(argv);
    }
    printf("tlasm: %d model%s, %d failed\n", total, total == 1 ? "" : "s", failed);
    return failed ? MANYAN_ERROR : 0;
}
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
    int why = errno;
    fprintf(stderr, "tlasm: cannot lock the project, so run no other command on it at once: ");
    errno = why;
    perror(NULL);
}
#endif

#if FORKS
__unsafe static void cli_git_environment(void) {
    /* no transport that runs a command, and no repository of the caller's, as
       in a git hook */
    setenv("GIT_ALLOW_PROTOCOL", "file:https:ssh", 1);
    unsetenv("GIT_DIR"), unsetenv("GIT_WORK_TREE"), unsetenv("GIT_INDEX_FILE"), unsetenv("GIT_OBJECT_DIRECTORY");
}
/* The @ past url's host, which starts a tag, or NULL. */
static const char *__null_terminated _Nullable cli_tag_at(const char *__null_terminated url) {
    const char *__null_terminated _Nullable scheme = strstr(url, "://");
    const char *__null_terminated _Nullable path = scheme ? strchr(cli_next(cli_next(cli_next(scheme))), '/') : strchr(url, ':');
    return path ? strchr(path, '@') : NULL;
}
__unsafe static CliJson *cli_manifest_of(const TlWorkspace *w, int i) { return __unsafe_forge_bidi_indexable(TlMember *, w->v, sizeof *w->v * (size_t)w->n)[i].manifest; }
/* Takes j's member k out, k within it. */
__unsafe static void cli_json_remove(CliJson *j, int k) {
    size_t after = sizeof *j->v * (size_t)(j->n - k - 1);
    CliJson *__single *values = __unsafe_forge_bidi_indexable(CliJson *__single *, j->v, sizeof *j->v * (size_t)j->n);
    CliJson *__single *keys = __unsafe_forge_bidi_indexable(CliJson *__single *, j->keys, sizeof *j->keys * (size_t)j->n);
    memmove(values + k, values + k + 1, after);
    memmove(keys + k, keys + k + 1, after);
    j->n--;
}
#endif

static int tlasm_command(int argc, char **__counted_by(argc) argv) {
    const char *__null_terminated verb = cli_arg(argc, argv, 1);
#if FORKS
    int add = !strcmp(verb, "-add"), removing = !strcmp(verb, "-remove"), sync = !strcmp(verb, "-sync");
    int test = !strcmp(verb, "-test"), to_dev = add && argc == 4 && !strcmp(cli_arg(argc, argv, 2), "-dev");
    int flag = !add && !removing && !test && argc == 3;
    int locked = flag && !strcmp(cli_arg(argc, argv, 2), "-locked"), frozen = flag && sync && !strcmp(cli_arg(argc, argv, 2), "-frozen");
    if (argc != 2 + (add || removing) + (locked || frozen) + to_dev) {
        fprintf(stderr, "usage: manyan -add [-dev] URL[@TAG] | DIR | -remove NAME | -lock [-locked] | -sync [-locked | -frozen] | -test\n");
        return MANYAN_ERROR;
    }
    cli_git_environment();
    char *found = cli_tlasm_nearest("");
    if (!found && !add) tl_die("no tlasm.json here or above");
    const char *__null_terminated here = found ? cli_string(found) : "";
    const char *__null_terminated root = cli_string(cli_tlasm_workspace(here, tl_peek)), *__null_terminated path = tl_cat("%stlasm.json", here);
    if (!test) tl_lock_project(root);
    CliJson *__single _Nullable top = tl_peek(root);
    if (!top) top = tl_parse("{\"tlasm\": 1}", path);
    TlWorkspace w = tl_workspace(root, top);
    int cur = tl_member_at(&w, here);
    if (cur < 0) tl_die("%s: not a member of the workspace above it", path);
    CliJson *manifest = cli_manifest_of(&w, cur);
    CliJson *deps = cli_json_get(manifest, "dependencies");
    if (!deps) deps = tl_json('o'), tl_set(manifest, "dependencies", deps);
    if (deps->kind != 'o') tl_die("%s: \"dependencies\" is not an object", path);
    CliJson *dev = cli_json_get(manifest, "devDependencies");
    if (to_dev && !dev) dev = tl_json('o'), tl_set(manifest, "devDependencies", dev);
    if (dev && dev->kind != 'o') tl_die("%s: \"devDependencies\" is not an object", path);
    if (add) {
        CliJson *table = to_dev && dev ? dev : deps;
        /* an @ past the URL's host starts the tag */
        const char *__null_terminated given = cli_arg(argc, argv, 2 + to_dev);
        const char *__null_terminated name = "";
        /* a directory, written as one, is a member to take by path */
        int dir = *given == '/' || !strcmp(given, ".") || !strcmp(given, "..") || !strncmp(given, "./", 2) || !strncmp(given, "../", 3);
        const char *__null_terminated _Nullable at = dir ? NULL : cli_tag_at(given);
        size_t length = 0;   /* the URL's, before the tag */
        for (const char *__null_terminated q = given; *q && q != at; q = cli_next(q)) length++;
        char *url = cli_strndup(given, length);
        if (at) at = cli_next(at);
        CliJson *__single d = dir ? tl_new_path_dependency(&w, cur, given, &name) : tl_new_dependency(cli_string(url), at, &name), *__single _Nullable files = cli_json_get(cli_json_get(table, name), "modules");
        CliJson *version = cli_json_get(manifest, "tlasm");
        if (dir && version && version->num != 2) {
            CliJson *two = tl_json('n');
            two->num = 2;
            tl_set(manifest, "tlasm", two);
        }
        if (files) tl_set(d, "modules", files);
        tl_set(table, name, d);
    } else if (removing) {
        CliJson *table = deps;
        const char *__null_terminated gone = cli_arg(argc, argv, 2);
        int name_length = (int)strlen(gone), k = cli_json_index(table, gone, name_length);
        if (k == table->n && dev) table = dev, k = cli_json_index(table, gone, name_length);
        if (k == table->n) tl_die("%s: no dependency %s", path, gone);
        cli_json_remove(table, k);
    }
    for (int i = 0; dev && i < dev->n; i++)
        if (cli_json_get(deps, cli_json_key(dev, i))) tl_die("%s: %s is in both \"dependencies\" and \"devDependencies\"", path, cli_json_key(dev, i));
    if (test) return tl_test(&w, cur);
    tl_sync(&w, add || removing ? path : NULL, manifest, strcmp(verb, "-lock") != 0, locked, frozen);
    return 0;
#else
    (void)argc;
    fprintf(stderr, "manyan: %s needs a system with fork, which this build's has not\n", verb);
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
typedef struct { const char *__null_terminated name, *__null_terminated version, *__null_terminated release, *__null_terminated sha, *__null_terminated where; CliJson *_Nullable up; int exits_zero; } BkChecker;   /* up: an upstream's own file, its registry entry */
typedef struct { BkChecker *__counted_by(n) v; int n; const char *__null_terminated _Nullable release; int local; CliJson *_Nullable all; } BkList;   /* all: an index's artifacts, every system's */

__unsafe static int bk_mkdir(const char *__counted_by(n) path, int n) { return (void)n, mkdir(path, 0777); }   /* a 0 within n */
/* The directory made from template, its X's filled in, NULL if none was. */
__unsafe static const char *__null_terminated _Nullable bk_mkdtemp(const char *__null_terminated template) {
    return mkdtemp((char *)template) ? template : NULL;
}
__unsafe static const char *__null_terminated bk_entry(struct dirent *e) { return e->d_name; }
/* n bytes of fd mapped to read them, NULL if it cannot be. */
__unsafe static const char *__counted_by_or_null(n) bk_map(int fd, size_t n) {
    void *__single data = mmap(NULL, n, PROT_READ, MAP_PRIVATE, fd, 0);
    return data == MAP_FAILED ? NULL : __unsafe_forge_bidi_indexable(const char *, data, n);
}
__unsafe static void bk_unmap(const char *__counted_by_or_null(n) _Nullable data, size_t n) { munmap((void *)data, n); }
/* l with c after its last. */
__unsafe static _Noreturn void bk_die(const char *fmt, ...);
__unsafe static void bk_add(BkList *l, BkChecker c) {
    size_t size = sizeof *l->v * (size_t)(l->n + 1);
    BkChecker *v = __unsafe_forge_bidi_indexable(BkChecker *, cli_realloc(l->v, size), size);
    v[l->n] = c;
    l->v = v, l->n++;
}

#if defined(__GNUC__)
__attribute__((format(printf, 1, 2)))
#endif
__unsafe static _Noreturn void bk_die(const char *fmt, ...) {   /* va_list has no rule in safe-c */
    va_list ap;
    va_start(ap, fmt);
    fputs("manyan: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(MANYAN_ERROR);
}

static const char *_Static __null_terminated bk_target(void) {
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
#endif
}

/* Whether s is safe as a path component: a checker's name or a version. */
static int bk_word(const char *s) {
    if (!*s || *s == '.' || *s == '-') return 0;
    for (; *s; s++) if (!isalnum((unsigned char)*s) && !strchr("._+-", *s)) return 0;
    return 1;
}

/* $MANYAN_HOME/backends, else under the user's data directory. */
static const char *__null_terminated bk_dir_named(void) {
    /* a getenv's string is read before the next call, which may reuse it */
    const char *home = getenv("MANYAN_HOME");
    if (home && *home) return tl_cat("%s/backends", home);
    const char *xdg = getenv("XDG_DATA_HOME");
    if (xdg && *xdg) return tl_cat("%s/manyan/backends", xdg);
    const char *h = getenv("HOME");
    if (h && *h) return tl_cat(
#ifdef __APPLE__
        "%s/Library/Application Support/manyan/backends",
#else
        "%s/.local/share/manyan/backends",
#endif
        h);
    bk_die("set MANYAN_HOME: there is no home directory");
}

static const char *__null_terminated bk_dir(void) {
    static _Thread_local const char *__null_terminated _Nullable dir;
    const char *__null_terminated _Nullable had = dir;
    if (had) return had;
    const char *__null_terminated d = bk_dir_named();
    if (*d != '/') d = tl_cat("./%s", d);   /* to tar, a name with a colon is on another host */
    dir = d;
    return d;
}

/* argv run, its standard output dropped and its errors shown; its status. */
static void bk_mkdirs(const char *path) {
    char p[PATH_MAX];
    int n = snprintf(p, sizeof p, "%s", path);
    if (n < 0 || n >= (int)sizeof p) bk_die("cannot make %s", path);
    for (int i = 1; i < n && i < (int)sizeof p; i++)
        if (p[i] == '/') p[i] = 0, bk_mkdir(p, sizeof p), p[i] = '/';
    if (bk_mkdir(p, sizeof p) && errno != EEXIST) bk_die("cannot make %s", path);
}

static const char *__null_terminated _Nullable bk_made[4];
static int bk_nmade;
static void bk_sweep(void) {
    for (int i = 0; i < bk_nmade && i < 4; i++) {
        const char *__null_terminated _Nullable made = bk_made[i];
        if (made) cli_remove(made);
    }
}

/* A new directory in where, removed as this process exits. */
static const char *__null_terminated bk_scratch(const char *where) {
    if (!bk_nmade) atexit(bk_sweep), manyan_scratch_on_signal(bk_sweep);
    int n = bk_nmade;
    if (n < 0 || n >= 4) bk_die("too many scratch directories");
    const char *__null_terminated _Nullable d = bk_mkdtemp(tl_cat("%s/.tmp-XXXXXX", where));
    if (!d) bk_die("cannot make a directory in %s", where);
    bk_made[n] = d;
    bk_nmade = n + 1;
    return d;
}

static const char *__null_terminated bk_tmp(void) {
    const char *__null_terminated _Nullable t = cli_env("TMPDIR");
    return bk_scratch(t && *t ? t : "/tmp");
}

/* The registry being read, its credentials ("user:password" or NULL), and
   whether -backend-insecure was given. */
static _Thread_local const char *__null_terminated _Nullable reg_base, *__null_terminated _Nullable reg_auth;
static _Thread_local int reg_insecure;

/* "scheme://host[:port]" of url; a URL with a user in it is refused, unsaid. */
static const char *__null_terminated reg_origin(const char *__null_terminated url) {
    const char *__null_terminated _Nullable at = strstr(url, "://");
    if (!at) bk_die("a registry's URLs are absolute");
    const char *__null_terminated host = cli_drop(at, 3);
    size_t end = cli_cspan(host, "/?#");
    if (cli_cspan(host, "@") < end) bk_die("a URL holds a user name: give credentials as docs/backend-registry.md says, not in a URL");
    return cli_ended(cli_strndup(url, strlen(url) - strlen(host) + end));
}

/* url's content in file; whether it was had. Only https; file:// too where the
   index came from one. Of a registry: http:// too, without credentials, and
   its credentials to its own scheme, host and port only. */
static int bk_try_fetch(const char *__null_terminated url, const char *__null_terminated file, int local) {
    const char *__null_terminated _Nullable base = reg_base;
    if (!base) {
        if (strncmp(url, "https://", 8) && !(local && !strncmp(url, "file://", 7))) bk_die("%s is not an https:// URL", url);
        return cli_fetch(url, file, local, NULL);
    }
    int http = !strncmp(url, "http://", 7);
    if (strncmp(url, "https://", 8) && !http && !(local && !strncmp(url, "file://", 7))) bk_die("%s is not an https:// URL", url);
    const char *__null_terminated _Nullable auth = reg_auth && !strcmp(reg_origin(url), reg_origin(base)) ? reg_auth : NULL;
    cli_no_netrc = 1, cli_http_ok = !strncmp(base, "http://", 7);
    int had = cli_fetch(url, file, local, auth);
    cli_no_netrc = cli_http_ok = 0;
    return had;
}

static void bk_fetch(const char *__null_terminated url, const char *__null_terminated file, int local) {
    if (!bk_try_fetch(url, file, local)) bk_die("cannot download %s", url);
}

/* SHA-256 of the file. */
static void bk_sha_file(const char *path, char hex[65]) {
    int fd = open(path, O_RDONLY);
    struct stat st;
    if (fd < 0 || fstat(fd, &st)) bk_die("cannot read %s", path);
    size_t size = (size_t)st.st_size;
    if (!size) tl_sha256("", 0, hex);
    else {
        const char *data = bk_map(fd, size);
        if (!data) bk_die("cannot read %s", path);
        tl_sha256(data, size, hex);
        bk_unmap(data, size);
    }
    close(fd);
}

static const char *_Static __null_terminated bk_releases(void) {
    const char *__null_terminated _Nullable releases = cli_env("MANYAN_BACKENDS_RELEASES");
    return releases && *releases ? releases : BK_RELEASES;
}

static const char *__null_terminated bk_index_url(const char *_Nullable release) {
    if (release) return tl_cat("%s/%s/index.json", bk_releases(), release);
    const char *url = getenv("MANYAN_BACKENDS_INDEX");
    return url && *url ? url : BK_INDEX;
}

/* The scratch directory of what is read of the releases, one of the few a run has. */
static _Thread_local const char *__null_terminated _Nullable bk_read_scratch;
static const char *_Static __null_terminated bk_read_dir(void) {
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
static BkList bk_index_if(const char *_Nullable release, int need) {
    const char *__null_terminated url = bk_index_url(release);
    const char *__null_terminated file = tl_cat("%s/index.json", bk_read_dir());
    BkList l = {0};
    l.local = !strncmp(url, "file://", 7);
    if (need) bk_fetch(url, file, l.local);
    else if (!bk_try_fetch(url, file, l.local)) return l;
    char *read = cli_read_file(file);
    CliJson *__single _Nullable j = NULL;
    if (read) {
        const char *__null_terminated p = cli_string(read);
        j = cli_json_parse(&p, 0);
    }
    CliJson *__single _Nullable a = cli_json_get(j, "artifacts");
    const char *__null_terminated _Nullable named = cli_json_str(j, "release");
    if (!j || !a || a->kind != 'a' || !named) bk_die("%s is not a release index", url);
    const char *__null_terminated got = cli_string(cli_strdup(named));
    if (!bk_word(got)) bk_die("%s has a bad release", url);   /* written into installed.json and a pin */
    l.release = got;
    l.all = a;
    for (int i = 0; i < a->n; i++) {
        CliJson *__single e = cli_json_at(a, i);
        const char *__null_terminated _Nullable c = cli_json_str(e, "checker"), *__null_terminated _Nullable v = cli_json_str(e, "version"),
                   *__null_terminated _Nullable t = cli_json_str(e, "target"), *__null_terminated _Nullable u = cli_json_str(e, "url"), *__null_terminated _Nullable s = cli_json_str(e, "sha256");
        if (!c || !v || !t || !u || !s) bk_die("%s has an entry with no checker, version, target, url or sha256", url);
        if (strcmp(t, bk_target())) continue;
        if (!bk_word(c) || !bk_word(v) || strlen(s) != 64 || strspn(s, "0123456789abcdef") != 64) bk_die("%s has a bad entry for %s", url, c);
        bk_add(&l, (BkChecker){cli_string(cli_strdup(c)), cli_string(cli_strdup(v)), l.release, cli_string(cli_strdup(s)), cli_string(cli_strdup(u)), NULL, bk_exits_zero(e)});
    }
    return l;
}

static BkList bk_index(const char *_Nullable release) { return bk_index_if(release, 1); }

static BkChecker *_Nullable bk_find(BkList *l, const char *name, const char *_Nullable version) {
    for (int i = 0; i < l->n; i++) if (!strcmp(l->v[i].name, name) && (!version || !strcmp(l->v[i].version, version))) return &l->v[i];
    return NULL;
}

static const char *__null_terminated bk_where(const char *name, const char *version) { return tl_cat("%s/%s/%s-%s", bk_dir(), name, version, bk_target()); }

/* l's checkers by release, newest first. */
static void bk_sort(BkList *l) {
    for (int i = 1; i < l->n; i++)
        for (int k = i; k > 0 && k < l->n; k--) {
            int n = l->n;
            BkChecker *__counted_by(n) v = l->v;
            if (k >= n) break;
            BkChecker x = v[k - 1], y = v[k];
            long long a[3], b[3];
            tl_version(x.release, a), tl_version(y.release, b);
            if (tl_compare(a, b) >= 0) break;
            v[k - 1] = y, v[k] = x;
        }
}

/* The installed checkers, the one released last first; name, if given, only. */
static BkList bk_installed(const char *_Nullable name) {
    BkList l = {0};
    DIR *top = opendir(bk_dir());
    const char *__null_terminated target = tl_cat("-%s", bk_target());
    for (struct dirent *t; top && (t = readdir(top));) {
        const char *__null_terminated checker = bk_entry(t);
        if (*checker == '.' || (name && strcmp(name, checker))) continue;
        DIR *d = opendir(tl_cat("%s/%s", bk_dir(), checker));
        for (struct dirent *e; d && (e = readdir(d));) {
            const char *__null_terminated entry = bk_entry(e);
            if (strlen(entry) <= strlen(target) || !cli_ends(entry, target)) continue;
            const char *__null_terminated dir = tl_cat("%s/%s/%s", bk_dir(), checker, entry);
            char *text = cli_read_file(tl_cat("%s/installed.json", dir));
            if (!text) continue;
            const char *__null_terminated p = cli_string(text);
            CliJson *j = cli_json_parse(&p, 0);
            if (!j) continue;
            const char *__null_terminated _Nullable c = cli_json_str(j, "checker"), *__null_terminated _Nullable v = cli_json_str(j, "version"),
                       *__null_terminated _Nullable r = cli_json_str(j, "release"), *__null_terminated _Nullable s = cli_json_str(j, "sha256");
            if (!c || !v || !r || !s || strcmp(c, checker)) continue;
            bk_add(&l, (BkChecker){cli_string(cli_strdup(c)), cli_string(cli_strdup(v)), cli_string(cli_strdup(r)), cli_string(cli_strdup(s)), dir, NULL, bk_exits_zero(j)});
        }
        if (d) closedir(d);
    }
    if (top) closedir(top);
    bk_sort(&l);
    return l;
}

#ifdef MANYAN_DEPS
/* Whether the archive unpacked at dir, which left nothing outside it, is its
   one directory, name/. */
static void bk_check_top(const char *dir, const char *name) {
    DIR *d = opendir(dir);
    if (!d) bk_die("cannot read %s", dir);
    for (struct dirent *e; (e = readdir(d));)
    {
        const char *__null_terminated entry = bk_entry(e);
        if (strcmp(entry, ".") && strcmp(entry, "..") && strcmp(entry, name))
            bk_die("the archive of %s has %s outside of %s/; nothing installed", name, entry, name);
    }
    closedir(d);
}
#else
/* Whether the archive's entries are all inside its one directory, name/; with
   no top, all inside where it is unpacked. It cuts tar's listing into lines
   where they lie, so safe-c takes it on trust. */
__unsafe static void bk_check_entries(const char *archive, const char *name, int top) {
    CliBuf b = {0};
    if (run_program((char *[]){"tar", "-tzf", (char *)archive, NULL}, &b, -1)) bk_die("cannot read the archive of %s", name);
    put(&b, "", 1);
    size_t len = strlen(name);
    for (char *line = b.s, *next; *line; line = next) {
        next = line + strcspn(line, "\n");
        if (*next) *next++ = 0;
        int ok = top ? !strncmp(line, name, len) && (!line[len] || line[len] == '/') : *line != '/';
        for (const char *__null_terminated c = cli_string(line); ok && *c;) {
            ok = strncmp(c, "../", 3) && strcmp(c, "..");
            const char *__null_terminated _Nullable slash = strchr(c, '/');
            c = slash ? cli_next(slash) : "";
        }
        if (!ok) bk_die("the archive of %s has %s outside of %s/; nothing installed", name, line, name);
    }
}
#endif

/* Takes the last part off path. */
__unsafe static void bk_up(char *path) {
    char *slash = strrchr(path, '/');
    if (slash) *slash = 0;
    else *path = 0;
}

/* Moves at, a path under root ("" is root itself), along target, following
   the links on the way, *left of them at most; whether it stays under root.
   What does not exist is followed by name. safe-c takes it and bk_safe on
   trust: they edit paths in place and call what it cannot check. */
__unsafe static int bk_follow(const char *root, char at[PATH_MAX], const char *target, int *left) {
    if (*target == '/') return 0;
    for (const char *__null_terminated c = target, *__null_terminated next = target; *c; c = next) {
        size_t n = strcspn(c, "/"), was = strlen(at);
        next = c;
        for (size_t k = 0; k < n; k++) next = cli_next(next);
        if (*next == '/') next = cli_next(next);
        if (!n || (n == 1 && *c == '.')) continue;
        if (n == 2 && *c == '.' && *cli_next(c) == '.') {
            if (!was) return 0;
            bk_up(at);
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
__unsafe static int bk_safe(const char *root, const char *dir) {
    DIR *d = opendir(*dir ? tl_cat("%s/%s", root, dir) : root);
    int ok = d != NULL;
    for (struct dirent *e; ok && (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        const char *__null_terminated name = *dir ? tl_cat("%s/%s", dir, e->d_name) : tl_cat("%s", e->d_name), *__null_terminated path = tl_cat("%s/%s", root, name);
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
static BkChecker *_Nullable bk_have(BkChecker *c) {
    BkList have = bk_installed(c->name);
    for (int i = 0; i < have.n; i++) if (!strcmp(have.v[i].version, c->version) && !strcmp(have.v[i].sha, c->sha)) return &have.v[i];
    return NULL;
}

/* e's string at key, "" where it has none: of an entry checked to have it. */
static const char *__null_terminated cli_field(const CliJson *_Nullable e, const char *__null_terminated key) {
    const char *__null_terminated _Nullable v = cli_json_str(e, key);
    return v ? v : "";
}

/* The last component of url's path, safe as a file's name. */
static const char *__null_terminated tl_url_name(const char *__null_terminated url) {
    size_t n = cli_cspan(url, "?#"), start = 0, i = 0;
    for (const char *__null_terminated p = url; i < n; p = cli_next(p), i++) if (*p == '/') start = i + 1;
    const char *__null_terminated name = cli_ended(cli_strndup(cli_drop(url, start), n - start));
    return bk_word(name) ? name : "file";
}

static _Thread_local const char *__null_terminated _Nullable bk_fetched;   /* the download bk_install is given, had and checked already */

/* What errno e says: no other thread of the command line writes one. */
__unsafe static const char *__null_terminated bk_error(int e) { return strerror(e); }

/* c of the index, downloaded, checked and installed (or already there). */
static BkChecker bk_install(BkList *index, BkChecker *c) {
    const char *__null_terminated where = bk_where(c->name, c->version);
    BkChecker *have = bk_have(c);   /* once: another process may remove it before a second look (#667) */
    if (have) return *have;
    fprintf(stderr, "manyan: installing %s %s for %s\n", c->name, c->version, bk_target());
    bk_mkdirs(bk_dir());
    const char *__null_terminated tmp = bk_scratch(bk_dir());
    char *archive = tl_cat("%s/archive.tar.gz", tmp), hex[65];
    if (bk_fetched) { if (rename(bk_fetched, archive)) bk_die("cannot move %s", bk_fetched); }
    else bk_fetch(c->where, archive, index->local);
    bk_sha_file(archive, hex);
    const char *__null_terminated got = cli_string(hex);
    if (strcmp(got, c->sha)) bk_die("%s has SHA-256 %s, not the index's %s; nothing installed", c->where, got, c->sha);
    const char *__null_terminated x = tl_cat("%s/x", tmp);
    const char *__null_terminated _Nullable program = NULL;
    bk_mkdirs(x);
    if (!c->up) {
#ifndef MANYAN_DEPS
        bk_check_entries(archive, c->name, 1);   /* tar is not asked to hold to the directory */
#endif
        if (!cli_unpack(archive, x) || !bk_safe(x, "")) bk_die("cannot unpack %s", archive);
#ifdef MANYAN_DEPS
        bk_check_top(x, c->name);
#endif
        const char *__null_terminated exe = tl_cat("%s/%s/bin/%s", x, c->name, c->name);
        if (access(exe, X_OK)) bk_die("the archive of %s has no bin/%s; nothing installed", c->name, c->name);
    } else {   /* an upstream's file, the program its registry entry names */
        const char *__null_terminated top = tl_cat("%s/%s", x, c->name);
        bk_mkdirs(top);
        const char *__null_terminated format = cli_field(c->up, "format"), *__null_terminated path = cli_field(c->up, "path");
        int binary = !strcmp(format, "binary"), single = !strcmp(format, "file");
        /* our own layout stays where it was, for the jre/ and lib/ beside bin/ */
        int own = !binary && !single && !strcmp(path, tl_cat("%s/bin/%s", c->name, c->name));
        if (own) top = x;
        const char *__null_terminated stored = single ? tl_url_name(c->where) : "program";
        const char *__null_terminated made = own ? path : tl_cat("%s/%s", c->name, binary || single ? stored : path);
        program = made;
        const char *__null_terminated exe = tl_cat("%s/%s", x, made);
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
        put_string(&marker, ", \"program\": "), put_json_string(&marker, program ? program : "");
        put_string(&marker, ", \"format\": "), put_json_string(&marker, cli_field(c->up, "format"));
        if (reg_base) put_string(&marker, ", \"registry\": "), put_json_string(&marker, reg_base);
        put_string(&marker, ", \"run\": [");
        for (int i = 0; run && run->kind == 'a' && i < run->n; i++) {
            if (cli_json_at(run, i)->kind != 's') continue;
            if (i) put_string(&marker, ", ");
            put_json_string(&marker, tl_string_at(run, i));
        }
        put_string(&marker, "]");
    }
    if (c->exits_zero) put_string(&marker, ", \"violation_exit_code\": 0");
    put_string(&marker, "}\n");
    tl_save_text(tl_cat("%s/installed.json", x), &marker);
    bk_mkdirs(tl_cat("%s/%s", bk_dir(), c->name));
    for (int tries = 0; rename(x, where); tries++) {   /* where is the whole install or none: rename is atomic */
        int e = errno;
        if ((have = bk_have(c))) return *have;   /* an install of the same made meanwhile (#320) */
        if (tries || (e != EEXIST && e != ENOTEMPTY)) bk_die("cannot move the install to %s: %s", where, bk_error(e));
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
static const char *__null_terminated _Nullable bk_pin_read(CliJson *p, const char *name, const char *path, const char *__null_terminated _Nullable *release, CliJson *__single _Nullable *hashes) {
    if (p->kind == 's') return cli_string(p->s);
    if (p->kind != 'o') tl_die("%s: backends.%s is neither a version nor an object", path, name);
    *release = cli_json_str(p, "release");
    CliJson *__single _Nullable h = cli_json_get(p, "sha256");
    *hashes = h && h->kind == 'o' ? h : NULL;
    return cli_json_str(p, "version");
}

static const char *__null_terminated _Nullable bk_pin(const char *_Nullable dir, const char *name, const char *__null_terminated _Nullable *release, const char *__null_terminated _Nullable *sha) {
    char *root = dir ? cli_tlasm_root(dir) : NULL;
    if (!root) return NULL;
    const char *__null_terminated path = tl_cat("%stlasm.json", cli_string(root));
    char *text = tl_read_manifest(path);
    if (!text) return NULL;
    CliJson *__single m = tl_parse(text, path), *__single _Nullable b = cli_json_get(m, "backends"), *__single _Nullable p = b && b->kind == 'o' ? cli_json_get(b, name) : NULL;
    if (b && b->kind != 'o') tl_die("%s: \"backends\" is not an object", path);
    if (!p) return NULL;
    CliJson *__single _Nullable hashes = NULL;
    const char *__null_terminated _Nullable version = bk_pin_read(p, name, path, release, &hashes);
    *sha = cli_json_str(hashes, bk_target());
    return version;
}

/* How much of url there is before its last part, its '/' counted; 0 with no '/'. */
__unsafe static int bk_up_to_name(const char *url) {
    const char *slash = strrchr(url, '/');
    return slash ? (int)(slash + 1 - url) : 0;
}

/* The URL of the file named beside the latest index, or NULL. */
static const char *__null_terminated _Nullable bk_beside(const char *__null_terminated file) {
    const char *__null_terminated index = bk_index_url(NULL);
    int before = bk_up_to_name(index);
    return before ? tl_cat("%.*s%s", before, index, file) : NULL;
}

static _Thread_local int bk_latest_published;   /* the one bk_registry read has "latest" */

/* The builds of the latest release's registry.json, which lists every build of
   every checker (#1756), or NULL where it cannot be had. */
static CliJson *_Nullable bk_registry(int *local) {
    const char *__null_terminated _Nullable url = bk_beside("registry.json");
    const char *__null_terminated file = tl_cat("%s/registry.json", bk_read_dir());
    if (!url) return NULL;
    *local = !strncmp(url, "file://", 7);
    cli_quiet_fetch = 1;   /* a mirror with none: versions.json and the indexes do */
    char *_Nullable text = bk_try_fetch(url, file, *local) ? cli_read_file(file) : NULL;
    cli_quiet_fetch = 0;
    const char *__null_terminated p = text ? cli_string(text) : "";
    CliJson *_Nullable j = text ? cli_json_parse(&p, 0) : NULL;
    CliJson *__single _Nullable a = cli_json_get(j, "artifacts");
    bk_latest_published = cli_json_get(j, "latest") != NULL;
    if (!a || a->kind != 'a') return NULL;
    return a;
}

/* The release of ours that url is an asset of; "upstream" for another's file. */
static const char *__null_terminated bk_url_release(const char *__null_terminated url) {
    const char *__null_terminated _Nullable rest = cli_after(url, bk_releases());
    if (!rest || *rest != '/') return "upstream";
    const char *__null_terminated tag = cli_next(rest);
    const char *__null_terminated _Nullable end = strchr(tag, '/');
    const char *__null_terminated release = end ? cli_ended(cli_strndup(tag, strlen(tag) - strlen(end))) : "";
    return bk_word(release) ? release : "upstream";
}

/* A path that stays under where it is taken from. */
static int bk_inside(const char *__null_terminated path) {
    if (!*path || *path == '/') return 0;
    for (const char *__null_terminated _Nullable c = path; c;) {
        if (!strncmp(c, "..", 2) && (!*cli_drop(c, 2) || *cli_drop(c, 2) == '/')) return 0;
        const char *__null_terminated _Nullable slash = strchr(c, '/');
        c = slash ? cli_next(slash) : NULL;
    }
    return 1;
}

/* Whether a is a registry's build of name for this system, well formed. */
static int bk_listed(const CliJson *a, const char *__null_terminated name) {
    const char *__null_terminated _Nullable f = cli_json_str(a, "format");
    if (f && strcmp(f, "tar.gz") && strcmp(f, "binary")) return 0;   /* a kind the default registry without "latest" cannot install */
    const char *__null_terminated _Nullable c = cli_json_str(a, "checker"), *__null_terminated _Nullable v = cli_json_str(a, "version"), *__null_terminated _Nullable t = cli_json_str(a, "target"), *__null_terminated _Nullable u = cli_json_str(a, "url"), *__null_terminated _Nullable sum = cli_json_str(a, "sha256");
    return c && v && t && u && sum && !strcmp(c, name) && !strcmp(t, bk_target()) && bk_word(v) && strlen(sum) == 64 && cli_span(sum, "0123456789abcdef") == 64;
}

static const char *__null_terminated _Nullable reg_cannot(const CliJson *e);

/* The registry's build of name's version with the SHA-256 sha; with none, the
   last of our own that is listed, else the last of an upstream's (which may lack
   licenses and what we bundle). NULL with no such build, or no registry. */
static BkChecker *_Nullable bk_registered(BkList *index, const char *__null_terminated name, const char *__null_terminated version, const char *__null_terminated _Nullable sha) {
    const char *__null_terminated _Nullable why = NULL;
    int local = 0;
    CliJson *_Nullable a = bk_registry(&local);
    CliJson *__single _Nullable found = NULL;
    int hosted = 0;
    for (int i = 0; a && i < a->n; i++) {
        CliJson *__single e = cli_json_at(a, i);
        if (!bk_listed(e, name) || strcmp(cli_field(e, "version"), version)) continue;
        if (sha && strcmp(cli_field(e, "sha256"), sha)) continue;
        const char *__null_terminated _Nullable cannot = reg_cannot(e);
        if (cannot) { why = cannot; continue; }
        int ours = strcmp(bk_url_release(cli_field(e, "url")), "upstream") != 0;
        if (ours >= hosted) found = e, hosted = ours;
    }
    if (!found && why) bk_die("%s", why);
    if (!found) return NULL;
    const char *__null_terminated url = cli_field(found, "url"), *__null_terminated release = bk_url_release(url), *__null_terminated _Nullable format = cli_json_str(found, "format"), *__null_terminated _Nullable path = cli_json_str(found, "path");
    if (!hosted && !(format && path && ((!strcmp(format, "binary") && !*path) || (!strcmp(format, "tar.gz") && bk_inside(path)))))
        bk_die("the registry's %s %s has a format or path this manyan cannot install", name, version);
    *index = (BkList){0};
    index->release = release, index->local = local;
    bk_add(index, (BkChecker){name, version, release, cli_field(found, "sha256"), url, hosted ? NULL : found, bk_exits_zero(found)});
    if (index->n > 0) return &index->v[0];
    return NULL;
}

/* ---- registries (docs/backend-registry.md, specs/backend-registry) ----
   Read here: the registries a project or a run names, and any registry whose
   registry.json has "latest". The default one without it is read as before,
   above and below. */
typedef struct { CliJson *__single _Nullable v; } RegList;   /* an array of base URLs, in the order they are asked */

static _Thread_local const char *__null_terminated _Nullable reg_flag;   /* -backend-registry's */

static void reg_add(RegList *l, const char *__null_terminated b) {
    if (strncmp(b, "https://", 8) && strncmp(b, "http://", 7) && strncmp(b, "file://", 7)) bk_die("a registry is an https:// base URL, not %s", strchr(b, '@') ? "that" : b);
    reg_origin(b);
    if (*cli_drop(b, strlen(b) - 1) != '/') bk_die("a registry's base URL ends in /, which %s does not", b);
    CliJson *__single list = l->v ? l->v : tl_json('a');
    l->v = list;
    tl_set(list, NULL, tl_string(b));
}

static void reg_add_commas(RegList *l, const char *__null_terminated list) {
    for (const char *__null_terminated p = list; *p;) {
        size_t n = cli_cspan(p, ",");
        reg_add(l, cli_ended(cli_strndup(p, n)));
        p = cli_drop(p, n);
        if (*p == ',') p = cli_next(p);
    }
}

/* The registries the run is to ask: -backend-registry's, else
   MANYAN_BACKENDS_REGISTRY's, else those of the tlasm.json at or above dir.
   Empty: the default one. */
static RegList reg_list(const char *_Nullable dir) {
    RegList l = {0};
    const char *__null_terminated _Nullable env = cli_env("MANYAN_BACKENDS_REGISTRY");
    if (reg_flag) reg_add_commas(&l, reg_flag);
    else if (env && *env) reg_add_commas(&l, env);
    if (reg_flag || (env && *env)) return l;
    char *root = cli_tlasm_root(dir ? dir : "");
    if (!root) return l;
    const char *__null_terminated path = tl_cat("%stlasm.json", cli_string(root));
    char *text = tl_read_manifest(path);
    if (!text) return l;
    CliJson *__single m = tl_parse(text, path), *__single _Nullable one = cli_json_get(m, "registry"), *__single _Nullable all = cli_json_get(m, "registries");
    if (one && all) tl_die("%s: it has both \"registry\" and \"registries\"", path);
    if (one) {
        if (one->kind != 's') tl_die("%s: \"registry\" is not a URL", path);
        reg_add(&l, cli_string(one->s));
    }
    if (all && all->kind != 'a') tl_die("%s: \"registries\" is not a list", path);
    for (int i = 0; all && i < all->n; i++) {
        if (cli_json_at(all, i)->kind != 's') tl_die("%s: \"registries\" holds a non-URL", path);
        reg_add(&l, tl_string_at(all, i));
    }
    return l;
}

/* The next word of *p, or NULL. */
static const char *__null_terminated _Nullable reg_word(const char *__null_terminated *p) {
    *p = cli_skip(*p, " \t\r\n");
    size_t n = cli_cspan(*p, " \t\r\n");
    if (!n) return NULL;
    const char *__null_terminated w = cli_ended(cli_strndup(*p, n));
    *p = cli_drop(*p, n);
    return w;
}

/* host's "login:password" in the netrc text, or NULL. */
static const char *__null_terminated _Nullable reg_netrc(const char *__null_terminated _Nullable text, const char *__null_terminated host) {
    const char *__null_terminated _Nullable login = NULL, *__null_terminated _Nullable password = NULL;
    const char *__null_terminated rest = text ? text : "";
    int here = 0;
    for (const char *__null_terminated _Nullable w; (w = reg_word(&rest));) {
        if (!strcmp(w, "machine") || !strcmp(w, "default")) {
            if (here && login && password) break;
            const char *__null_terminated _Nullable m = *w == 'm' ? reg_word(&rest) : NULL;
            here = *w == 'd' || (m && !cli_casecmp(m, host));
            login = password = NULL;
        } else if (!strcmp(w, "login") || !strcmp(w, "password") || !strcmp(w, "account")) {
            const char *__null_terminated _Nullable v = reg_word(&rest);
            if (here && *w == 'l') login = v;
            if (here && *w == 'p') password = v;
        } else if (!strcmp(w, "macdef")) break;
    }
    return here && login && password ? tl_cat("%s:%s", login, password) : NULL;
}

/* The user and password for the registry at base, or NULL: from
   MANYAN_BACKENDS_AUTH_<HOST>, ~/.netrc or the user's manyan/backends-auth.
   Never printed. */
static const char *__null_terminated _Nullable reg_credentials(const char *__null_terminated base) {
    if (!strncmp(base, "file://", 7)) return NULL;
    const char *__null_terminated _Nullable at = strstr(base, "://");
    if (!at) return NULL;
    const char *__null_terminated host = cli_drop(at, 3);
    const char *__null_terminated hostport = cli_ended(cli_strndup(host, cli_cspan(host, "/?#")));
    CliBuf upper = {0};
    put(&upper, "", 0);
    for (const char *__null_terminated c = hostport; *c; c = cli_next(c)) {
        char one = strchr(".-:", *c) ? '_' : (char)toupper((unsigned char)*c);
        put(&upper, &one, 1);
    }
    const char *__null_terminated name = cli_ended(upper.s);
    const char *__null_terminated _Nullable auth = cli_env(tl_cat("MANYAN_BACKENDS_AUTH_%s", name));
    if (auth && *auth) {
        if (!strchr(auth, ':')) bk_die("MANYAN_BACKENDS_AUTH_%s is not user:password", name);
    } else {
        const char *__null_terminated _Nullable home = cli_env("HOME"), *__null_terminated _Nullable xdg = cli_env("XDG_CONFIG_HOME");
        const char *__null_terminated machine = cli_ended(cli_strndup(hostport, cli_cspan(hostport, ":")));
        auth = NULL;
        if (home && *home) {
            char *text = cli_read_file(tl_cat("%s/.netrc", home));
            auth = reg_netrc(text ? cli_string(text) : NULL, machine);
        }
        const char *__null_terminated _Nullable file = xdg && *xdg ? tl_cat("%s/manyan/backends-auth", xdg) : home && *home ? tl_cat("%s/.config/manyan/backends-auth", home) : NULL;
        struct stat st;
        if (!auth && file && !stat(file, &st)) {
            if (st.st_mode & 077) bk_die("%s can be read by others than you: run chmod 600 on it", file);
            char *text = cli_read_file(file);
            auth = reg_netrc(text ? cli_string(text) : NULL, machine);
        }
    }
    if (auth && !*auth) auth = NULL;
    if (auth && !strncmp(base, "http://", 7) && !reg_insecure)
        bk_die("there is a password for %s, which is not sent over http://: use https://, or -backend-insecure", base);
    return auth;
}

static void reg_use(const char *__null_terminated base) {
    reg_base = NULL;
    reg_auth = reg_credentials(base);
    reg_base = base;
}

/* The registry.json of the registry in use; NULL if it cannot be had. */
static CliJson *_Nullable reg_load(void) {
    static _Thread_local int count;
    const char *__null_terminated base = reg_base ? reg_base : "";
    const char *__null_terminated url = tl_cat("%sregistry.json", base), *__null_terminated file = tl_cat("%s/registry%d.json", bk_read_dir(), count++);
    char *text = bk_try_fetch(url, file, !strncmp(base, "file://", 7)) ? cli_read_file(file) : NULL;
    if (!text) return NULL;
    const char *__null_terminated p = cli_string(text);
    CliJson *_Nullable j = cli_json_parse(&p, 0), *_Nullable format = cli_json_get(j, "format"), *_Nullable a = cli_json_get(j, "artifacts");
    if (!j || !a || a->kind != 'a') bk_die("%sregistry.json is not a registry", base);
    if (!format || format->kind != 'n' || format->num < 1 || format->num != (double)(long long)format->num)
        bk_die("%sregistry.json has no whole \"format\" of 1 or more; nothing installed from %s", base, base);
    if (format->num > 1) bk_die("the registry %s has format %s, and this manyan reads 1; nothing installed from it", base, cli_string(format->s));
    return j;
}

#ifdef __linux__
/* The system's glibc, "2.39", or NULL where the C library is another. Asked of
   the system: a static manyan would report the glibc it was built with. */
static const char *_Static __null_terminated _Nullable reg_glibc(void) {
    static _Thread_local const char *__null_terminated _Nullable version;
    static _Thread_local int asked;
    if (asked++) return version;
    CliBuf out = {0};
    /* tl_git runs any program; quiet, its errors are dropped and are no part of
       the answer */
    if (tl_git(&out, 1, (const char *__null_terminated _Nullable[]){"getconf", "GNU_LIBC_VERSION", NULL})) return NULL;
    put(&out, "", 1);
    const char *__null_terminated _Nullable v = cli_after(cli_ended(out.s), "glibc ");
    if (!v) return NULL;
    return version = cli_ended(cli_strndup(v, cli_cspan(v, " \r\n")));
}

/* Whether dotted version a is lower than b, part by part as numbers. */
static int reg_older(const char *__null_terminated a, const char *__null_terminated b) {
    for (;;) {
        long long i, k;
        const char *__null_terminated x = cli_integer(a, &i), *__null_terminated y = cli_integer(b, &k);
        if (i != k) return i < k;
        if (*x != '.' && *y != '.') return 0;
        a = *x == '.' ? cli_next(x) : "0", b = *y == '.' ? cli_next(y) : "0";
    }
}
#endif

/* Why this system cannot run the entry, or NULL: its glibc, or a program it
   requires that is not on the PATH. Asked before anything is downloaded. */
static const char *__null_terminated _Nullable reg_cannot(const CliJson *e) {
    const char *__null_terminated name = cli_field(e, "checker"), *__null_terminated version = cli_field(e, "version");
#ifdef __linux__
    const char *__null_terminated _Nullable need = cli_json_str(e, "glibc");
    if (need) {
        const char *__null_terminated _Nullable has = reg_glibc();
        if (!has) return tl_cat("%s %s needs glibc %s; this system's C library is not glibc", name, version, need);
        if (reg_older(has, need)) return tl_cat("%s %s needs glibc %s; this system has %s", name, version, need, has);
    }
#endif
    CliJson *_Nullable requires = cli_json_in(e, "requires");
    for (int i = 0; requires && requires->kind == 'a' && i < requires->n; i++) {
        const char *__null_terminated program = cli_json_at(requires, i)->kind == 's' ? tl_string_at(requires, i) : "";
        if (!bk_word(program) || !cli_on_path(program)) return tl_cat("%s %s needs %s, which is not on the PATH", name, version, program);
    }
    return NULL;
}

/* Whether e is an entry of name this client knows, for target: others are
   skipped, never refused (#1927). */
static int reg_entry(const CliJson *e, const char *__null_terminated name, const char *__null_terminated target) {
    const char *__null_terminated _Nullable c = cli_json_str(e, "checker"), *__null_terminated _Nullable v = cli_json_str(e, "version"), *__null_terminated _Nullable t = cli_json_str(e, "target"), *__null_terminated _Nullable u = cli_json_str(e, "url"),
      *__null_terminated _Nullable sum = cli_json_str(e, "sha256"), *__null_terminated _Nullable f = cli_json_str(e, "format"), *__null_terminated _Nullable path = cli_json_str(e, "path");
    if (!c || !v || !t || !u || !sum || !f || strcmp(c, name) || strcmp(t, target) || !bk_word(v)) return 0;
    if (strlen(sum) != 64 || cli_span(sum, "0123456789abcdef") != 64) return 0;
    if (!strcmp(f, "tar.gz")) return path && bk_inside(path);
    if (path && *path) return 0;
    CliJson *_Nullable run = cli_json_in(e, "run");
    return !strcmp(f, "binary") || (!strcmp(f, "file") && run && run->kind == 'a' && run->n);
}

/* The entry's URL, of the registry's where it is relative. */
static const char *__null_terminated reg_url(const char *__null_terminated url) {
    if (strstr(url, "://")) return url;
    const char *__null_terminated base = reg_base ? reg_base : "";
    return *url == '/' ? tl_cat("%s%s", reg_origin(base), url) : tl_cat("%s%s", base, url);
}

static _Thread_local const char *__null_terminated _Nullable reg_from;   /* the registry that listed what was installed last */

/* The download of entry e, installed: whether its bytes were had, the listed
   ones. */
static int reg_try(CliJson *e, BkChecker *installed) {
    static _Thread_local const char *__null_terminated _Nullable scratch;
    static _Thread_local int count;
    const char *__null_terminated url = reg_url(cli_field(e, "url")), *__null_terminated sha = cli_field(e, "sha256"), *__null_terminated base = reg_base ? reg_base : "";
    BkChecker c = {cli_field(e, "checker"), cli_field(e, "version"), "registry", sha, url, e, bk_exits_zero(e)};
    BkChecker *_Nullable have = bk_have(&c);
    if (have) return *installed = *have, reg_from = reg_base, 1;
    if (!scratch) bk_mkdirs(bk_dir()), scratch = bk_scratch(bk_dir());
    const char *__null_terminated file = tl_cat("%s/download%d", scratch, count++);
    char hex[65];
    if (!bk_try_fetch(url, file, !strncmp(base, "file://", 7))) return fprintf(stderr, "manyan: cannot download %s\n", url), 0;
    bk_sha_file(file, hex);
    const char *__null_terminated got = cli_string(hex);
    if (strcmp(got, sha)) return fprintf(stderr, "manyan: %s has SHA-256 %s, not the listed %s\n", url, got, sha), 0;
    BkList index = {0};
    index.release = "registry", index.local = !strncmp(base, "file://", 7);
    bk_fetched = file;
    *installed = bk_install(&index, &c);
    bk_fetched = NULL;
    reg_from = reg_base;
    return 1;
}

/* The entries of j this system can run of name (version and sha where given),
   the best first: its own target before "any", the version before another of
   the same bytes, the last listed before those above. *why, what kept one out. */
static CliJson *reg_candidates(CliJson *j, const char *__null_terminated name, const char *__null_terminated _Nullable version, const char *__null_terminated _Nullable sha, const char *__null_terminated _Nullable *why) {
    CliJson *_Nullable a = cli_json_get(j, "artifacts");
    CliJson *__single out = tl_json('a');
    for (int any = 0; any < 2; any++)
        for (int other = 0; other < (sha && version ? 2 : 1); other++)
            for (int i = a ? a->n - 1 : -1; a && i >= 0; i--) {
                CliJson *__single e = cli_json_at(a, i);
                if (!reg_entry(e, name, any ? "any" : bk_target())) continue;
                if (sha && strcmp(cli_field(e, "sha256"), sha)) continue;
                if (version && (strcmp(cli_field(e, "version"), version) == 0) == other) continue;   /* with a sha, another name of the bytes comes second */
                const char *__null_terminated _Nullable cannot = reg_cannot(e);
                if (cannot) *why = cannot;
                else tl_set(out, NULL, e);
            }
    return out;
}

static int reg_lists(CliJson *j, const char *__null_terminated name) {
    CliJson *_Nullable a = cli_json_get(j, "artifacts");
    for (int i = 0; a && i < a->n; i++) if (reg_entry(cli_json_at(a, i), name, bk_target()) || reg_entry(cli_json_at(a, i), name, "any")) return 1;
    return 0;
}

/* The version a bare name gets of j: "latest"'s, else the only one listed;
   NULL where name is not listed. */
static const char *__null_terminated _Nullable reg_latest(CliJson *j, const char *__null_terminated name) {
    CliJson *_Nullable a = cli_json_get(j, "artifacts");
    const char *__null_terminated _Nullable latest = cli_json_str(cli_json_in(j, "latest"), name), *__null_terminated _Nullable only = NULL;
    CliBuf has = {0};
    int several = 0;
    for (int i = 0; a && i < a->n; i++) {
        CliJson *__single e = cli_json_at(a, i);
        if (!reg_entry(e, name, bk_target()) && !reg_entry(e, name, "any")) continue;
        const char *__null_terminated v = cli_field(e, "version");
        if (only && strcmp(only, v)) several = 1;
        only = v;
        put_format(&has, " %s@%s", name, v);
    }
    if (!only) return NULL;
    if (latest) return latest;
    if (several) bk_die("%s lists several versions of %s and no \"latest\": say which, as %s@VERSION, or pin one; it has:%s", reg_base ? reg_base : "", name, name, cli_ended(has.s));
    return only;
}

/* The registry the lock of the project at dir has for name, or NULL. */
static const char *__null_terminated _Nullable reg_locked(const char *_Nullable dir, const char *__null_terminated name) {
    char *root = dir ? cli_tlasm_root(dir) : NULL;
    if (!root) return NULL;
    const char *__null_terminated path = tl_cat("%stlasm.lock", cli_string(root));
    char *text = tl_read_manifest(path);
    return text ? cli_json_str(cli_json_get(cli_json_get(tl_parse(text, path), "backends"), name), "registry") : NULL;
}

/* name installed from the registries of l: with a pin's sha, any that has and
   serves those bytes, the lock's first; else the first in order that lists the
   checker, and one that cannot be read ends it. */
static BkChecker reg_install(const RegList *l, const char *_Nullable dir, const char *__null_terminated name, const char *__null_terminated _Nullable version, const char *__null_terminated _Nullable sha) {
    BkChecker done = {0};
    const char *__null_terminated _Nullable why = NULL, *__null_terminated _Nullable locked = sha ? reg_locked(dir, name) : NULL;
    int first = -1, n = l->v ? l->v->n : 0;
    for (int i = 0; locked && l->v && i < n; i++) if (!strcmp(tl_string_at(l->v, i), locked)) first = i;
    for (int k = first < 0 ? 0 : -1; l->v && k < n; k++) {
        if (k >= 0 && k == first) continue;
        const char *__null_terminated base = tl_string_at(l->v, k < 0 ? first : k);
        reg_use(base);
        CliJson *_Nullable j = reg_load();
        if (!j) {
            if (!sha) bk_die("cannot read the registry %s; nothing installed, as a later one may list another build of %s", base, name);
            fprintf(stderr, "manyan: cannot read the registry %s\n", base);
            continue;
        }
        const char *__null_terminated _Nullable want = version ? version : sha || !reg_lists(j, name) ? NULL : reg_latest(j, name);
        if (!sha && !reg_lists(j, name)) continue;
        CliJson *__single c = reg_candidates(j, name, want, sha, &why);
        for (int i = 0; i < c->n; i++)
            if ((sha || !strcmp(cli_field(cli_json_at(c, i), "sha256"), cli_field(cli_json_at(c, 0), "sha256"))) && reg_try(cli_json_at(c, i), &done)) return done;
        if (!sha) {
            const char *__null_terminated asked = want ? want : "";
            if (why) bk_die("%s", why);
            if (c->n) bk_die("cannot install %s %s from %s", name, asked, base);
            bk_die("%s has no %s %s for %s", base, name, asked, bk_target());
        }
    }
    if (why) bk_die("%s", why);
    if (sha) bk_die("no registry serves %s with the pinned SHA-256 %s; nothing installed", name, sha);
    bk_die("no registry lists %s for %s", name, bk_target());
    return done;
}

/* The first registry of l that lists name's version with the SHA-256 sha for
   this system, or NULL. */
static const char *__null_terminated _Nullable reg_listed(const RegList *l, const char *__null_terminated name, const char *__null_terminated version, const char *__null_terminated sha) {
    for (int k = 0; l->v && k < l->v->n; k++) {
        const char *__null_terminated base = tl_string_at(l->v, k);
        reg_use(base);
        CliJson *_Nullable j = reg_load(), *_Nullable a = cli_json_get(j, "artifacts");
        for (int i = 0; a && i < a->n; i++) {
            CliJson *__single e = cli_json_at(a, i);
            if ((reg_entry(e, name, bk_target()) || reg_entry(e, name, "any"))
                && !strcmp(cli_field(e, "version"), version) && !strcmp(cli_field(e, "sha256"), sha)) return base;
        }
    }
    return NULL;
}

/* Whether the run reads registries as here: it or the project names some, or
   the default one has "latest". */
static int reg_active(const char *_Nullable dir, RegList *l) {
    *l = reg_list(dir ? dir : "");
    if (l->v) return 1;
    const char *__null_terminated _Nullable base = bk_beside("");
    if (!base) return 0;
    int local = 0;
    CliJson *_Nullable a = bk_registry(&local);
    if (!a || !bk_latest_published) return 0;
    reg_add(l, base);
    return 1;
}


/* The checkers of the latest release's versions.json, which lists every
   version ever released, beside its index: {checker: {version: [{release,
   sha256: {target: hash}}, ...newest first]}}. NULL, *unread its URL, where it
   cannot be had. */
static CliJson *_Nullable bk_versions(const char *__null_terminated _Nullable *unread) {
    const char *__null_terminated index = bk_index_url(NULL);
    int before = bk_up_to_name(index);
    if (!before) return NULL;
    const char *__null_terminated url = tl_cat("%.*sversions.json", before, index), *__null_terminated file = tl_cat("%s/versions.json", bk_read_dir());
    char *text = bk_try_fetch(url, file, !strncmp(url, "file://", 7)) ? cli_read_file(file) : NULL;
    const char *__null_terminated p = text ? cli_string(text) : "";
    CliJson *j = text ? cli_json_parse(&p, 0) : NULL, *c = cli_json_get(j, "checkers");
    if (!c || c->kind != 'o') { *unread = url; return NULL; }
    return c;
}

/* The release that had name's version, by versions.json; the one whose archive
   for this system has sha, if given. NULL, *unread the file's URL, where it
   cannot be had. */
static const char *__null_terminated _Nullable bk_release_of(const char *name, const char *version, const char *__null_terminated _Nullable sha, const char *__null_terminated _Nullable *unread) {
    CliJson *c = bk_versions(unread);
    if (!c) return NULL;
    CliJson *v = cli_json_get(cli_json_get(c, name), version);
    for (int i = 0; v && v->kind == 'a' && i < v->n; i++) {   /* newest first */
        CliJson *had = cli_json_at(v, i);
        const char *__null_terminated _Nullable r = cli_json_str(had, "release"), *__null_terminated _Nullable h = cli_json_str(cli_json_in(had, "sha256"), bk_target());
        if (r && bk_word(r) && h && (!sha || !strcmp(h, sha))) return r;
    }
    return NULL;
}

/* name's version (NULL: the latest) in release's index, or with no release in
   the latest; else, or where the hash there is not sha, the registry's build,
   else in the release versions.json names; index, the one it is of. A pin of an
   upstream's build names no release: "upstream". */
static BkChecker *bk_locate(BkList *index, const char *__null_terminated name, const char *__null_terminated _Nullable version, const char *__null_terminated _Nullable release, const char *__null_terminated _Nullable sha) {
    int upstream = release && !strcmp(release, "upstream");
    BkList other_list = {0};
    BkChecker *__single _Nullable c = NULL, *__single _Nullable built = upstream && version ? bk_registered(&other_list, name, version, sha) : NULL;
    if (built) return *index = other_list, built;
    /* with a hash, the registry does where the release's index cannot be had */
    *index = bk_index_if(upstream ? NULL : release, !sha);
    if (!upstream) c = bk_find(index, name, version);
    if (version && !upstream && (sha ? !c || strcmp(c->sha, sha) : !c && !release))
        if ((built = bk_registered(&other_list, name, version, sha))) return *index = other_list, built;
    if (!index->release) *index = bk_index(upstream ? NULL : release);   /* say what cannot be had */
    const char *__null_terminated _Nullable unread = NULL;
    const char *__null_terminated _Nullable had = !c && version && !release ? bk_release_of(name, version, sha, &unread) : NULL;
    if (had) {
        BkList old = bk_index(had);
        if ((c = bk_find(&old, name, version))) *index = old;
    }
    if (c) return c;
    CliBuf has = {0};
    for (int i = 0; i < index->n; i++) put_format(&has, " %s@%s", index->v[i].name, index->v[i].version);
    BkChecker *other = bk_find(index, name, NULL);
    const char *__null_terminated space = "", *__null_terminated asked = "", *__null_terminated listed = "";
    const char *__null_terminated pin = "", *__null_terminated one = "", *__null_terminated older = "", *__null_terminated url = "";
    if (version) space = " ", asked = version;
    if (has.s) listed = cli_string(has.s);
    if (other) pin = "\nmanyan: to pin one: manyan -backend-pin ", one = tl_cat("%s@%s", name, other->version);
    if (unread) older = "\nmanyan: an older release may have it, but cannot read ", url = unread;
    bk_die("no %s%s%s for %s in release %s; it has:%s%s%s%s%s", name, space, asked, bk_target(), index->release ? index->release : "", listed, pin, one, older, url);
}

/* name's version, or any with no version, with the hash and release of its pin
   where it has them: the one installed, else installed first. */
static BkChecker bk_obtain(const char *_Nullable dir, const char *__null_terminated name, const char *__null_terminated _Nullable version, const char *__null_terminated _Nullable release, const char *__null_terminated _Nullable sha) {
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
static BkChecker bk_resolve(const char *_Nullable dir, const char *__null_terminated name, const char *__null_terminated _Nullable version, int warn) {
    const char *__null_terminated _Nullable release = NULL, *__null_terminated _Nullable sha = NULL;
    const char *__null_terminated _Nullable pinned = bk_pin(dir, name, &release, &sha);
    if (!version) version = pinned;
    if (!pinned || !version || strcmp(pinned, version)) release = sha = NULL;   /* the pin's release and hash are of its version */
    if (release && !bk_word(release)) bk_die("not a release: %s", release);
    if (warn && pinned && version && !strcmp(pinned, version) && (!sha || (!release && !reg_locked(dir, name) && !reg_list(dir).v)))
    {
        const char *__null_terminated missing = "release", *__null_terminated target = "";
        if (release) missing = "hash for ", target = bk_target();
        fprintf(stderr, "manyan: %s %s pin has no %s%s; run `manyan -backend-pin %s@%s` to complete it\n", name, version, missing, target, name, version);
    }
    return bk_obtain(dir, name, version, release, sha);
}

/* Manyan's own: no other checker has them. */
static const char *__null_terminated _Nullable const bk_own[] = {"-coordinator", "-join", "-partitions", "-jit", "-symbolic", "-length", "-cinit", "-max-error", "-run-dir", "-typecheck", "-lint", "-fmt", "-allow-io", "-vacuity",
    "-strict", "-minimize", "-stack", "-integers", "-validateTrace", "-mcp", "-result", "-timeout", "-memory", "-fpwidth", "-fpstop", NULL};

/* Apalache's spelling of what Manyan's flags mean there; "" takes the flag and
   passes nothing, as -symbolic, which Apalache always is. */
static const struct { const char *__null_terminated const flag; int arity; const char *__null_terminated const to; } bk_apalache[] = {
    {"-config", 1, "--config=%s"}, {"-deadlock", 0, "--no-deadlock"}, {"-length", 1, "--length=%s"}, {"-inv", 1, "--inv=%s"},
    {"-cinit", 1, "--cinit=%s"}, {"-max-error", 1, "--max-error=%s"}, {"-run-dir", 1, "--run-dir=%s"}, {"-symbolic", 0, ""}};

__unsafe static void bk_pop(BkArgs *a) { a->v[--a->n] = NULL; }
/* t with the first key in it, if any, replaced by with. */
__unsafe static const char *__null_terminated bk_replace(const char *t, const char *key, const char *with) {
    const char *at = strstr(t, key);
    if (!at) return __unsafe_forge_null_terminated(const char *, t);
    uintptr_t from = (uintptr_t)at;
    return tl_cat("%.*s%s%s", (int)(from - (uintptr_t)t), t, with, __unsafe_forge_null_terminated(const char *, (const char *)(from + strlen(key))));
}
static int bk_only(const char *s, const char *set) { return strspn(s, set) == strlen(s); }
/* The i-th of run's arguments, "" for one that is not a string. */
static const char *__null_terminated bk_run_arg(const CliJson *run, int i) {
    CliJson *__single v = cli_json_at(run, i);
    return v->kind == 's' ? cli_string(v->s) : "";
}

/* The checker's arguments for Manyan's: what -config, -workers and the like
   mean to it, and what follows a -- as written. A flag it has no counterpart for ends the run here, exit 255.
   family: 1 takes TLC's command line, 2 is Apalache's, 0 has only what its
   checker.json says, and -config. The last argument is the module. */
__unsafe static BkArgs bk_translate(const char *__null_terminated name, int family, CliJson *_Nullable run, int argc, char **__counted_by(argc) argv, const char *__null_terminated tmp, int *scan) { __unsafe {
    BkArgs a = {0};
    const char *__null_terminated _Nullable config = NULL, *__null_terminated _Nullable metadir = NULL;
    const char *__null_terminated spec = cli_arg(argc, argv, argc - 1);
    if (!argc || *spec == '-') bk_die("%s: no module to check", name);
    int module = family, takes = family;   /* checker.json's run takes the module, and a config (#323) */
    for (int i = 0; !family && run && i < run->n; i++)
        module |= !!strstr(bk_run_arg(run, i), "{module}"), takes |= !!strstr(bk_run_arg(run, i), "{config}");
    if (!module) bk_die("%s: its checker.json has no \"run\" that takes {module}; nothing was run", name);
    for (int i = 0; run && i < run->n; i++) {
        const char *__null_terminated word = bk_run_arg(run, i);
        if (cli_json_at(run, i)->kind != 's' || *word == '-' || strchr(word, '{')) break;
        bk_push(&a, word);
    }
    int prefix = a.n;
    for (int i = 0; i < argc - 1; i++) {
        const char *__null_terminated f = cli_arg(argc, argv, i);
        if (!strcmp(f, "--")) {   /* the rest is the checker's, as written */
            for (; ++i < argc - 1; bk_push(&a, cli_arg(argc, argv, i)))
                if (!strcmp(cli_arg(argc, argv, i), "-metadir") && i + 1 < argc - 1) metadir = cli_arg(argc, argv, i + 1);
            break;
        }
        if (family == 1) {
            if (*f != '-') {   /* an option's value, as -config MDP.cfg's (#324) */
                bk_push(&a, f);
                continue;
            }
            for (int k = 0; k < (int)(sizeof bk_own / sizeof *bk_own) && bk_own[k]; k++) if (!strcmp(f, bk_own[k])) bk_die("%s is Manyan's own, which %s has no counterpart of; nothing was run", f, name);
            if (!strncmp(f, "-D", 2)) bk_die("%s is a Java option: set JAVA_TOOL_OPTIONS=%s for a Java checker; nothing was run", f, f);
            if (i + 1 < argc - 1 && !strcmp(f, "-metadir")) metadir = cli_arg(argc, argv, i + 1);
            bk_push(&a, !strcmp(f, "-noTE") ? "-noGenerateSpecTE" : !strcmp(f, "-noTEBin") ? "-noGenerateSpecTEBin" : f);
            continue;
        }
        int k = 0, arity = 1;
        if (family == 2) {
            while (k < 8 && strcmp(bk_apalache[k].flag, f)) k++;
            if (k < 8) arity = bk_apalache[k].arity;
        } else k = strcmp(f, "-config") || !takes ? 8 : 0;
        if (k >= 8) bk_die("%s has no counterpart of %s; nothing was run", name, f);
        if (i + arity > argc - 2) bk_die("%s takes an argument", f);
        const char *__null_terminated next = cli_arg(argc, argv, i + 1);
        if (!strcmp(f, "-inv") && family == 2 && !bk_only(next, "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_,"))
            bk_die("%s: Apalache's --inv takes operator names, as Inv or InvA,InvB, not %s; nothing was run", name, next);
        if (!strcmp(f, "-config")) config = next;
        else if (family == 2 && *bk_apalache[k].to) bk_push(&a, arity ? tl_cat(bk_apalache[k].to, next) : bk_apalache[k].to);
        i += arity;
    }
    size_t length = strlen(spec);
    int tla = length > 4 && cli_ends(spec, ".tla");
    if (!config && family != 1) {   /* as Manyan's, the module's .cfg */
        const char *__null_terminated cfg = tl_cat("%.*s.cfg", (int)(tla ? length - 4 : length), spec);
        if (!access(cfg, R_OK)) config = cfg;
    }
    if (family == 2) {
        if (config) bk_push(&a, tl_cat("--config=%s", config));
        bk_push(&a, tla ? spec : tl_cat("%s.tla", spec));
        *scan = 1;
    } else if (family == 1) {
        if (!metadir) bk_push(&a, "-metadir"), bk_push(&a, tmp);   /* or the states are kept in ./states */
        bk_push(&a, spec);
    } else {   /* checker.json's arguments, the config's left out where there is none */
        for (int i = prefix; run && i < run->n; i++) {
            const char *__null_terminated s = bk_run_arg(run, i);
            if (strstr(s, "{config}") && !config) {
                if (strstr(s, "{module}")) bk_die("%s: its checker.json takes the module and the config in one argument; nothing was run", name);
                const char *__null_terminated before = i > prefix ? bk_run_arg(run, i - 1) : "";
                if (!strcmp(s, "{config}") && a.n > prefix && *before == '-' && !strchr(before, '=') && !strstr(before, "{module}")) {   /* its flag */
                    bk_pop(&a);
                }
                continue;
            }
            const char *__null_terminated t = bk_replace(s, "{config}", config ? config : "");
            t = bk_replace(bk_replace(t, "{module}", spec), "{tmp}", tmp);
            bk_push(&a, t);
        }
    }
    return a;
}}

/* The status Manyan reports for the checker's: those it has, and as TLC's
   where the checker is TLC's; any other is 255. */
static int bk_status(const char *__null_terminated name, int family, int status, int deadlock) {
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

/* argv run, its output going on as it comes; with scan, its last lines are
   kept for the caller, in tail. The exit status, minus the signal for a signal. */
__unsafe static void bk_execv(const char *__null_terminated _Nullable const *argv) {
    execvp(argv[0], (void *)argv);   /* a "file" entry's command names its program, as java; execvp changes none */
}

/* The default for signal, unless it is ignored. */
__unsafe static void bk_default(int number) {
    struct sigaction act;
    if (!sigaction(number, NULL, &act) && act.sa_handler != SIG_IGN) signal(number, SIG_DFL);
}
/* got more bytes of chunk after the n in tail, which keeps the last 8191 and a 0: how many it has. */
static size_t bk_keep(char *__counted_by(8192) tail, size_t n, const char *__counted_by(got) chunk, size_t got) {
    __unsafe {
    if (n + got > 8191) {
        size_t drop = n + got - 8191;
        memmove(tail, tail + drop, n - drop), n -= drop;
    }
    memcpy(tail + n, chunk, got), n += got;
    tail[n] = 0;
    }
    return n;
}

/* Signal calls, which safe-c has no rule for. */
__unsafe static void bk_block(sigset_t *was) {
    sigset_t ends;
    sigemptyset(&ends), sigaddset(&ends, SIGTERM), sigaddset(&ends, SIGHUP);
    sigprocmask(SIG_BLOCK, &ends, was);
}
__unsafe static void bk_unblock(const sigset_t *was) { sigprocmask(SIG_SETMASK, was, NULL); }
__unsafe static void bk_ignore(int number) { signal(number, SIG_IGN); }

static int bk_exec(const BkArgs *a, int scan, char tail[8192]) {
    int cap = a->cap;
    const char *__null_terminated _Nullable *__counted_by(cap) argv = a->v;
    int fd[2] = {-1, -1};
    if (scan && pipe(fd)) bk_die("cannot make a pipe");
    fflush(NULL);
    sigset_t was;   /* neither SIGTERM nor SIGHUP between the fork and bk_child */
    bk_block(&was);
    pid_t pid = fork();
    if (!pid) {
        signal(SIGINT, SIG_DFL);
        bk_default(SIGTERM), bk_default(SIGHUP);   /* ended_by is Manyan's: the child takes a signal by default */
        bk_unblock(&was);
        if (scan) dup2(fd[1], 1), close(fd[0]), close(fd[1]);
        if (cap > 0) bk_execv(argv);
        fprintf(stderr, "manyan: cannot run %s\n", cap > 0 ? argv[0] : "");
        _exit(MANYAN_ERROR);
    }
    bk_ignore(SIGINT);   /* the checker is interrupted; this goes on to clean up */
    manyan_child_on_signal(pid);
    bk_unblock(&was);
    size_t n = 0;
    if (scan) {
        close(fd[1]);
        char chunk[4096];
        for (ssize_t got; (got = read(fd[0], chunk, sizeof chunk)) > 0;) {
            fwrite(chunk, 1, (size_t)got, stdout), fflush(stdout);
            n = bk_keep(tail, n, chunk, (size_t)got);
        }
        close(fd[0]);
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
__unsafe static void tl_sort_names(TlNames *names) { qsort((void *)names->v, (size_t)names->n, sizeof *names->v, tl_by_name); }
static const char *__null_terminated bk_jars(const char *dir) {
    char *found = cli_tlasm_root(dir);
    if (!found) return "";
    const char *__null_terminated root = cli_string(found);
    const char *__null_terminated _Nullable text = tl_read_manifest(tl_cat("%stlasm.lock", root)), *__null_terminated _Nullable manifest_text = tl_read_manifest(tl_cat("%stlasm.json", root));
    if (!text || !manifest_text) return "";
    TlPackages ps = tl_locked(tl_parse(text, "tlasm.lock"), root);
    TlWorkspace w = tl_workspace(root, tl_parse(manifest_text, "tlasm.json"));
    TlNames jars = {0};
    for (int i = 0; i < ps.n; i++) {
        int named = 0;
        for (int m = 0; m < 2 * w.n; m++) named |= !!cli_json_get(cli_json_get(tl_manifest_of(&w, m / 2), m % 2 ? "devDependencies" : "dependencies"), tl_package(&ps, i)->name);
        if (!named) continue;
        const TlPackage *__single p = tl_package(&ps, i);
        for (int k = 0; k < p->nfiles; k++)
            if (tl_ends(tl_file_of(p, k), ".jar")) tl_add_name(&jars, tl_file_of(p, k));
    }
    if (!jars.n) return "";
    const char *__null_terminated modules = tl_cat("%stlasm_modules", root);
    if (!tl_installed(modules, root, &ps)) bk_die("tlasm_modules does not match tlasm.lock; run manyan -sync");
    tl_sort_names(&jars);
    CliBuf path = {0};
    TlNames sorted = jars;   /* whose count nothing writes through a pointer */
    for (int i = 0; i < sorted.n; i++) {
        const char *__null_terminated name = tl_cat("%s", tl_name(sorted.v[i]));
        if (strchr(modules, ':') || strchr(name, ':')) bk_die("a class path cannot hold %s/%s", modules, name);
        put_format(&path, ":%s/%s", modules, name);
    }
    return cli_string(path.s);
}

/* The project's tlasm_modules, which TLC is to search as Manyan does, or
   NULL: none, or the user gives TLC a TLA-Library. */
static const char *__null_terminated _Nullable bk_library(const char *dir) {
    char *root = cli_tlasm_root(dir);
    const char *__null_terminated _Nullable modules = root ? tl_cat("%stlasm_modules", cli_string(root)) : NULL;
    const char *given = getenv("JAVA_TOOL_OPTIONS");
    if (given && strstr(given, "-DTLA-Library=")) return NULL;
    struct stat st;
    return modules && !stat(modules, &st) && S_ISDIR(st.st_mode) ? modules : NULL;
}

/* NAME[@VERSION]: *name is left the NAME, and the VERSION is returned. */
__unsafe static const char *__null_terminated _Nullable bk_split(const char *__null_terminated *name) {
    char *copy = cli_strndup(*name, SIZE_MAX), *at = strchr(copy, '@');
    if (at) *at++ = 0;
    *name = __unsafe_forge_null_terminated(const char *, copy);
    return at ? __unsafe_forge_null_terminated(const char *, at) : NULL;
}
/* The directory of the file path names, with its '/', or "". */
__unsafe static const char *__null_terminated bk_dir_of(const char *path) {
    const char *slash = strrchr(path, '/');
    return slash ? __unsafe_forge_null_terminated(const char *, cli_strndup(path, (size_t)(slash - path) + 1)) : "";
}
/* The checker.json at path, NULL if there is none. */
__unsafe static CliJson *_Nullable bk_checker_json(const char *path) {
    const char *p = cli_read_file(path);
    return p ? cli_json_parse(&p, 0) : NULL;
}

__unsafe static int bk_run(int argc, char **__counted_by(argc) argv) { __unsafe {
    if (argc < 4) bk_die("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC");
    const char *__null_terminated name = cli_arg(argc, argv, 2), *__null_terminated _Nullable version = bk_split(&name);
    if (!bk_word(name) || (version && !bk_word(version))) bk_die("not a checker NAME[@VERSION]: %s", cli_arg(argc, argv, 2));
    const char *__null_terminated spec = cli_arg(argc, argv, argc - 1), *__null_terminated dir = bk_dir_of(spec);
    BkChecker c = bk_resolve(dir, name, version, 1);
    CliJson *_Nullable meta = bk_checker_json(tl_cat("%s/installed.json", c.where));
    const char *__null_terminated _Nullable program = cli_json_str(meta, "program");   /* an upstream's build */
    if (!program) meta = bk_checker_json(tl_cat("%s/%s/checker.json", c.where, name));
    CliJson *run = cli_json_get(meta, "run");
    int family = !strcmp(name, "tlc") || !strcmp(name, "tlc-rs") || !strcmp(name, "bbcvc-tla-rs") ? 1 : !strcmp(name, "apalache") ? 2 : 0;
    const char *__null_terminated tmp = bk_tmp();
    int scan = 0;
    const char *__null_terminated _Nullable format = cli_json_str(meta, "format");
    int single = format && !strcmp(format, "file");
    const char *__null_terminated exe = program ? tl_cat("%s/%s", c.where, program) : tl_cat("%s/%s/bin/%s", c.where, name, name);
    /* TLC's own script gives it its jar alone and no property: with a
       project's jars or tlasm_modules, run its Java as the script does */
    int tlc = !strcmp(name, "tlc");
    const char *__null_terminated jars = tlc ? bk_jars(dir) : "", *__null_terminated _Nullable library = tlc ? bk_library(dir) : NULL;
    /* a "file" entry's run is the whole command, its program first; for a
       checker whose options are translated, what it says of the module, the
       config and tmp is left to the translation */
    CliJson *command = tl_json('a');
    for (int i = 0; single && run && i < run->n; i++) {
        const char *__null_terminated w = cli_json_at(run, i)->kind == 's' ? tl_string_at(run, i) : "";
        const char *__null_terminated _Nullable at = strstr(w, "{file}");
        if (family && (strstr(w, "{module}") || strstr(w, "{config}") || strstr(w, "{tmp}"))) {
            if (*w == '{' && command->n && *tl_string_at(command, command->n - 1) == '-') command->n--;   /* its flag */
            continue;
        }
        tl_set(command, NULL, tl_string(at ? tl_cat("%.*s%s%s%s", (int)(strlen(w) - strlen(at)), w, exe, jars, cli_drop(at, 6)) : w));
    }
    BkArgs a = bk_translate(name, family, single && !family ? command : !single && run && run->kind == 'a' ? run : NULL, argc - 3, argv + 3, tmp, &scan);
    BkArgs args = {0};
    if (single) {
        for (int i = 0; family && i < command->n; i++) {
            bk_push(&args, tl_string_at(command, i));
            if (!i && library) bk_push(&args, tl_cat("-DTLA-Library=%s", library));
        }
    } else if (*jars || library) {
        if (program && strcmp(program, tl_cat("%s/bin/%s", name, name))) bk_die("an upstream's build of tlc takes no jars and no TLA-Library");
        if (library && strchr(library, ':')) bk_die("TLA-Library cannot name a directory with a ':': %s", library);
        bk_push(&args, tl_cat("%s/%s/jre/bin/java", c.where, name));
        bk_push(&args, "-XX:+UseParallelGC");
        if (library) bk_push(&args, tl_cat("-DTLA-Library=%s", library));
        bk_push(&args, "-cp");
        bk_push(&args, tl_cat("%s/%s/lib/tla2tools.jar%s", c.where, name, jars));
        bk_push(&args, "tlc2.TLC");
    } else bk_push(&args, exe);
    for (int i = 0; i < a.n; i++) {
        const char *__null_terminated _Nullable word = a.v[i];
        if (word) bk_push(&args, word);
    }
    bk_warn_exit(&c);
    fprintf(stderr, "manyan: running %s %s\n", name, c.version);
    char tail[8192] = "";
    int status = bk_exec(&args, scan, tail);
    return bk_status(name, family, status, scan && strstr(tail, "The outcome is: Deadlock"));
}}

/* Whether a and b are both none, or the same text. */
static int bk_same_text(const char *__null_terminated _Nullable a, const char *__null_terminated _Nullable b) {
    return a && b ? !strcmp(a, b) : !a && !b;
}

/* Whether tlasm.lock's "backends" record the pins: each one's version, release
   and hashes, whatever registry it came from. */
static int bk_recorded(CliJson *_Nullable pins, CliJson *_Nullable lock) {
    int n = pins && pins->kind == 'o' ? pins->n : 0;
    if (!lock) return !n;
    if (lock->kind != 'o' || lock->n != n) return 0;
    for (int i = 0; pins && i < n; i++) {
        const char *__null_terminated name = cli_json_key(pins, i);
        const char *__null_terminated _Nullable release = NULL, *__null_terminated _Nullable had_release = NULL;
        CliJson *__single _Nullable hashes = NULL, *__single _Nullable had_hashes = NULL, *__single _Nullable e = cli_json_get(lock, name);
        if (!e || e->kind != 'o') return 0;
        const char *__null_terminated _Nullable v = bk_pin_read(cli_json_at(pins, i), name, "tlasm.json", &release, &hashes);
        const char *__null_terminated _Nullable had = bk_pin_read(e, name, "tlasm.lock", &had_release, &had_hashes);
        if (!v || !had || strcmp(v, had) || !bk_same_text(release, had_release)) return 0;
        if (!hashes != !had_hashes || (hashes && had_hashes && !tl_same(hashes, had_hashes))) return 0;
    }
    return 1;
}

/* 0.39.0's -backend-pin records only a pin's registry and hashes, in a lock of
   the pins it made, or in a later one's beside its entries. Such an entry is
   read as the one recorded now: the version and release of its pin where their
   hashes are the same; one of other hashes stays, and so is out of date; one of
   no pin is dropped. NULL with no entry left; a lock with no such entry as it
   is. */
static CliJson *_Nullable bk_old_lock(CliJson *_Nullable pins, CliJson *_Nullable lock) {
    if (!lock || lock->kind != 'o') return lock;
    int old = 0;
    CliJson *__single out = tl_json('o');
    for (int i = 0; i < lock->n; i++) {
        const char *__null_terminated name = cli_json_key(lock, i);
        const char *__null_terminated _Nullable release = NULL;
        CliJson *__single _Nullable pin = cli_json_get(pins, name), *__single _Nullable hashes = NULL;
        CliJson *__single e = cli_json_at(lock, i);
        if (!cli_json_get(e, "version")) {
            old = 1;
            if (!pin) continue;
            const char *__null_terminated _Nullable version = bk_pin_read(pin, name, "tlasm.json", &release, &hashes);
            CliJson *__single _Nullable had = cli_json_get(e, "sha256");
            if (version && hashes && had && tl_same(had, hashes)) {
                CliJson *__single now = tl_json('o');
                CliJson *__single _Nullable registry = cli_json_get(e, "registry");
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
static CliJson *bk_pins_of(CliJson *_Nullable pins, CliJson *_Nullable lock) {
    CliJson *__single out = tl_json('o');
    for (int i = 0; pins && pins->kind == 'o' && i < pins->n; i++) {
        const char *__null_terminated name = cli_json_key(pins, i);
        if (cli_json_get(lock, name)) tl_set(out, name, cli_json_at(pins, i));
    }
    return out;
}

/* manyan -sync's backends (specs/sync-pinned-backends): each of pins installed
   by its hash for this system, never without one, and what tlasm.lock is to
   record of them, or NULL with none. was: what it records now. strict
   (-locked, -frozen): a pin with no hash here fails. */
static CliJson *_Nullable bk_sync(const char *__null_terminated root, CliJson *_Nullable pins, CliJson *_Nullable was, int install, int strict) {
    const char *__null_terminated file = "json", *__null_terminated whole = "tlasm.json";
    if (strict) file = "lock", whole = "tlasm.lock";
    if (pins && pins->kind != 'o') tl_die("%stlasm.%s: \"backends\" is not an object", root, file);
    CliJson *__single out = tl_json('o');
    for (int i = 0; pins && i < pins->n; i++) {
        const char *__null_terminated name = cli_json_key(pins, i);
        const char *__null_terminated _Nullable release = NULL;
        CliJson *__single _Nullable hashes = NULL;
        const char *__null_terminated _Nullable version = bk_pin_read(cli_json_at(pins, i), name, whole, &release, &hashes);
        if (strict && !version) tl_die("tlasm.lock: backends.%s has no version and is not of tlasm.json's pin; run manyan -sync", name);
        if (!bk_word(name) || !version || !bk_word(version) || (release && !bk_word(release))) tl_die("backends.%s is not a checker's pin", name);
        const char *__null_terminated _Nullable sha = cli_json_str(hashes, bk_target());
        CliJson *__single _Nullable old = cli_json_get(was, name), *__single e = tl_json('o');
        CliJson *__single _Nullable had = cli_json_get(old, "sha256");
        const char *__null_terminated _Nullable registry = hashes && had && tl_same(had, hashes) ? cli_json_str(old, "registry") : NULL;
        if (!sha) {
            if (strict && install) bk_die("%s %s has no sha256 for %s in tlasm.lock; nothing installed", name, version, bk_target());
            if (install) fprintf(stderr, "manyan: %s %s has no sha256 for %s, so it is not installed; run `manyan -backend-pin %s@%s`\n", name, version, bk_target(), name, version);
        } else if (install) {
            BkChecker c = bk_obtain(root, name, version, release, sha);
            bk_warn_exit(&c);
            CliJson *_Nullable installed = bk_checker_json(tl_cat("%s/installed.json", c.where));
            const char *__null_terminated _Nullable from = cli_json_str(installed, "registry");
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
static void reg_lock_write(const char *__null_terminated root, CliJson *manifest, const char *__null_terminated name, const char *__null_terminated version, const char *__null_terminated _Nullable registry, CliJson *pin) {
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
    CliJson *__single _Nullable release = cli_json_get(pin, "release"), *__single _Nullable sums = cli_json_get(pin, "sha256");
    if (release) tl_set(one, "release", release);
    tl_set(one, "registry", tl_string(registry));
    if (sums) tl_set(one, "sha256", sums);
    tl_set(b, name, one);
    tl_save_json(path, lock);
}

/* manyan -backend-pin NAME[@VERSION]: its version into the project's tlasm.json. */
static void bk_pin_write(const char *__null_terminated name, const char *__null_terminated _Nullable version) {
    char *found = cli_tlasm_root("");
    const char *__null_terminated root = found ? cli_string(found) : "", *__null_terminated path = tl_cat("%stlasm.json", root);
#if FORKS
    tl_lock_project(found ? cli_string(found) : "");   /* as -add, which writes it too */
#endif
    char *text = tl_read_manifest(path);
    const char *__null_terminated _Nullable from = NULL;   /* of registries read as such, the one that lists what is pinned */
    BkChecker c = {0};
    BkList index = {0};
    RegList l;
    if (reg_active(root ? root : "", &l)) {
        /* NAME@VERSION pins an installed build only if one of these registries
           lists it; a bare name, the version they give it (#1682) */
        const char *__null_terminated _Nullable release = NULL, *__null_terminated _Nullable sha = NULL, *__null_terminated _Nullable pinned = bk_pin(root, name, &release, &sha);
        if (!version || !pinned || strcmp(pinned, version)) sha = NULL;
        BkList have = {0};
        if (version) have = bk_installed(name);
        for (int i = 0; i < have.n && !c.name; i++)
            if (version && !strcmp(have.v[i].version, version) && (!sha || !strcmp(have.v[i].sha, sha))
                && (from = reg_listed(&l, name, have.v[i].version, have.v[i].sha))) c = have.v[i];
        if (!c.name) c = reg_install(&l, root ? root : "", name, version, sha), from = reg_from;
        reg_base = NULL;
    } else {
        index = bk_index_if(NULL, 0);
        /* @VERSION, from the pin's release if it is the pin's (#318); a bare name,
           the latest release's version (#1682), with no index the installed one. */
        const char *__null_terminated _Nullable dir = root;
        BkChecker *newest = !version && index.release ? bk_find(&index, name, NULL) : NULL;
        if (newest) {
            const char *__null_terminated _Nullable release = NULL, *__null_terminated _Nullable sha = NULL;
            bk_pin(dir, name, &release, &sha);
            version = newest->version;
            if (release && index.release && strcmp(release, index.release)) dir = NULL;   /* a pin of another release's archive is replaced whole */
        } else if (!version) dir = NULL;
        c = bk_resolve(dir, name, version, 0);
        if (!strcmp(c.release, "registry"))
            bk_die("the installed %s %s is of a registry this project does not name: name it, or run -backend-remove %s@%s", name, c.version, name, c.version);
    }
    bk_warn_exit(&c);
    CliJson *__single m = text ? tl_parse(text, path) : tl_parse("{\"tlasm\": 1}", path), *__single _Nullable b = cli_json_get(m, "backends");
    if (!b) {
        CliJson *__single empty = tl_json('o');
        tl_set(m, "backends", empty), b = empty;
    }
    if (!b || b->kind != 'o') tl_die("%s: \"backends\" is not an object", path);
    CliJson *__single _Nullable old = cli_json_get(b, name), *__single p = tl_json('o'), *__single h = tl_json('o');
    const char *__null_terminated _Nullable ov = old && old->kind == 'o' ? cli_json_str(old, "version") : NULL, *__null_terminated _Nullable orel = ov ? cli_json_str(old, "release") : NULL;
    CliJson *__single _Nullable oh = ov && !strcmp(ov, c.version) && (!orel || (!from && !strcmp(orel, c.release))) ? cli_json_get(old, "sha256") : NULL;   /* of this archive: same release (#319) */
    for (int i = 0; oh && oh->kind == 'o' && i < oh->n; i++) {   /* other systems' */
        CliJson *__single hash = cli_json_at(oh, i);
        if (hash->kind == 's') tl_set(h, cli_json_key(oh, i), hash);
    }
    const char *__null_terminated _Nullable kept = cli_json_str(h, bk_target());   /* also of an install the pin was not asked about (#1659) */
    if (kept && strcmp(kept, c.sha)) bk_die("%s %s is installed with SHA-256 %s, not the pin's %s; %s is left as it was", name, c.version, c.sha, kept, path);
    /* every system's hash in the release's index, so a pin made here protects
       the others; none it has is changed */
    int listed = from != NULL, upstream = !listed && !strcmp(c.release, "upstream"), local = 0;
    if (listed) {   /* for each system, the last listed of its own, else of "any" */
        static const char *__null_terminated const targets[] = {"linux-x86_64", "linux-arm64", "macos-arm64", "macos-x86_64"};
        reg_use(from);
        CliJson *_Nullable j = reg_load(), *_Nullable a = cli_json_get(j, "artifacts");
        if (!a) fprintf(stderr, "manyan: cannot read the registry %s: only %s's hash is pinned\n", from, bk_target());
        for (int k = 0; a && k < 4; k++)
            for (int any = 0; any < 2 && !cli_json_get(h, targets[k]); any++)
                for (int i = a->n - 1; i >= 0; i--)
                    if (reg_entry(cli_json_at(a, i), name, any ? "any" : targets[k]) && !strcmp(cli_field(cli_json_at(a, i), "version"), c.version)) {
                        tl_set(h, targets[k], tl_string(cli_field(cli_json_at(a, i), "sha256")));
                        break;
                    }
        reg_base = NULL;
    }
    CliJson *_Nullable builds = upstream ? bk_registry(&local) : NULL;
    if (upstream && !builds) fprintf(stderr, "manyan: cannot read registry.json: only %s's hash is pinned\n", bk_target());
    CliJson *fresh = tl_json('o');
    for (int i = 0; builds && i < builds->n; i++) {   /* the last listed of each */
        CliJson *__single e = cli_json_at(builds, i);
        const char *__null_terminated _Nullable n = cli_json_str(e, "checker"), *__null_terminated _Nullable v = cli_json_str(e, "version"), *__null_terminated _Nullable t = cli_json_str(e, "target"), *__null_terminated _Nullable u = cli_json_str(e, "url"), *__null_terminated _Nullable sum = cli_json_str(e, "sha256");
        if (n && v && t && u && sum && !strcmp(n, name) && !strcmp(v, c.version) && bk_word(t) && !strcmp(bk_url_release(u), "upstream")
            && strlen(sum) == 64 && cli_span(sum, "0123456789abcdef") == 64) tl_set(fresh, t, tl_string(sum));
    }
    for (int i = 0; i < fresh->n; i++) if (!cli_json_get(h, cli_json_key(fresh, i))) tl_set(h, cli_json_key(fresh, i), cli_json_at(fresh, i));
    if (upstream || listed) index = (BkList){0};
    else if (!index.release || strcmp(index.release, c.release)) index = bk_index_if(c.release, 0);
    if (!upstream && !listed && !index.release) fprintf(stderr, "manyan: cannot read the index of release %s: only %s's hash is pinned\n", c.release, bk_target());
    for (int i = 0; index.release && index.all && i < index.all->n; i++) {
        CliJson *e = cli_json_at(index.all, i);
        const char *__null_terminated _Nullable n = cli_json_str(e, "checker"), *__null_terminated _Nullable v = cli_json_str(e, "version"),
                   *__null_terminated _Nullable t = cli_json_str(e, "target"), *__null_terminated _Nullable sum = cli_json_str(e, "sha256");
        if (!n || !v || !t || !sum) continue;   /* bk_index_if refused such an index */
        if (strcmp(n, name) || strcmp(v, c.version) || !bk_word(t) || strlen(sum) != 64 || strspn(sum, "0123456789abcdef") != 64) continue;
        const char *__null_terminated _Nullable was = strcmp(t, bk_target()) ? cli_json_str(h, t) : c.sha;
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
    const char *__null_terminated _Nullable beside = from ? from : bk_beside("");
    reg_lock_write(root ? root : "", m, name, c.version, beside, p);
}

/* Versions newest first: runs of digits as numbers, and a version before
   those that add a "-..." to it, as 1.8.0 before 1.8.0-pre. */
static int bk_newer(const char *__null_terminated a, const char *__null_terminated b) {
    while (*a && *b) {
        if (isdigit((unsigned char)*a) && isdigit((unsigned char)*b)) {
            unsigned long long m = 0, n = 0;   /* ULLONG_MAX past it, as strtoull */
            for (; *a; a++) {
                if (*a < '0' || *a > '9') break;
                unsigned long long d = (unsigned long long)(*a - '0');
                m = m > (ULLONG_MAX - d) / 10 ? ULLONG_MAX : m * 10 + d;
            }
            for (; *b; b++) {
                if (*b < '0' || *b > '9') break;
                unsigned long long d = (unsigned long long)(*b - '0');
                n = n > (ULLONG_MAX - d) / 10 ? ULLONG_MAX : n * 10 + d;
            }
            if (m != n) return m < n ? 1 : -1;
        } else if (*a != *b) return (unsigned char)*a < (unsigned char)*b ? 1 : -1;
        else a++, b++;
    }
    if (*a) return *a == '-' ? 1 : -1;
    if (*b) return *b == '-' ? -1 : 1;
    return 0;
}

static void bk_print_offered(const char *__null_terminated name, const char *__null_terminated version, const BkList *have) {
    int installed = 0;
    for (int j = 0; j < have->n; j++) installed |= !strcmp(have->v[j].version, version);
    const char *__null_terminated mark = "";
    if (installed) mark = " (installed)";
    printf("%s %s%s\n", name, version, mark);
}

/* Newest first; equal versions keep the order listed, as a libc's qsort does
   for a list this short, though no standard says that it must. */
static void bk_newest_first(TlNames *list) {
    for (int i = 1; i < list->n; i++)
        for (int k = i; k > 0 && bk_newer(tl_name_at(list, k - 1), tl_name_at(list, k)) > 0; k--) {
            if (k >= list->n) break;   /* never: for safecc's proof */
            const char *__null_terminated later = list->v[k - 1];
            list->v[k - 1] = list->v[k], list->v[k] = later;
        }
}

static void bk_offer(TlNames *list, const char *__null_terminated s) {
    for (int i = 0; i < list->n; i++) if (!strcmp(tl_name_at(list, i), s)) return;
    tl_add_name(list, s);
}

/* The registry's versions with a build for this system; whether it was read. */
static void bk_list_builds(CliJson *a) {
    TlNames names = {0};
    for (int i = 0; i < a->n; i++) {
        CliJson *__single e = cli_json_at(a, i);
        const char *__null_terminated _Nullable c = cli_json_str(e, "checker");
        if (c && bk_word(c) && (reg_base ? cli_json_str(e, "version") != NULL : bk_listed(e, c))) bk_offer(&names, c);
    }
    tl_sort_names(&names);   /* checker names have no '/' */
    for (int k = 0; k < names.n; k++) {
        const char *__null_terminated name = tl_name_at(&names, k);
        TlNames versions = {0};
        for (int i = 0; i < a->n; i++) {
            CliJson *__single e = cli_json_at(a, i);
            if (reg_base ? !strcmp(cli_field(e, "checker"), name) : bk_listed(e, name)) bk_offer(&versions, cli_field(e, "version"));
        }
        bk_newest_first(&versions);
        BkList have = bk_installed(name);
        for (int i = 0; i < versions.n; i++) bk_print_offered(name, tl_name_at(&versions, i), &have);
    }
}

/* The versions the registries of l list with a build for this system. */
static void reg_list_all(const RegList *l) {
    CliJson *__single all = tl_json('a');
    for (int k = 0; l->v && k < l->v->n; k++) {
        const char *__null_terminated base = tl_string_at(l->v, k);
        reg_use(base);
        CliJson *_Nullable j = reg_load(), *_Nullable a = cli_json_get(j, "artifacts");
        if (!j) fprintf(stderr, "manyan: cannot read the registry %s\n", base);
        for (int i = 0; a && i < a->n; i++) {
            CliJson *__single e = cli_json_at(a, i);
            const char *__null_terminated _Nullable c = cli_json_str(e, "checker");
            if (!c || !bk_word(c)) continue;
            if (reg_entry(e, c, bk_target())) tl_set(all, NULL, e);
            else if (reg_entry(e, c, "any")) tl_set(e, "target", tl_string(bk_target())), tl_set(all, NULL, e);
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
    CliJson *_Nullable a = bk_registry(&local);
    if (a) { bk_list_builds(a); return; }
    const char *__null_terminated _Nullable unread = NULL;
    CliJson *_Nullable c = bk_versions(&unread);
    if (!c) {
        fprintf(stderr, "manyan: cannot read %s: listing the latest release's versions only\n", unread ? unread : "");
        BkList latest = bk_index(NULL);
        for (int i = 0; i < latest.n; i++) {
            BkList have = bk_installed(latest.v[i].name);
            bk_print_offered(latest.v[i].name, latest.v[i].version, &have);
        }
        return;
    }
    for (int i = 0; i < c->n; i++) {
        const char *__null_terminated name = cli_json_key(c, i);
        CliJson *__single versions = cli_json_at(c, i);
        if (!bk_word(name) || versions->kind != 'o') continue;
        TlNames here = {0};
        for (int k = 0; k < versions->n; k++) {
            CliJson *__single builds = cli_json_at(versions, k);
            int built = 0;
            for (int b = 0; builds->kind == 'a' && b < builds->n; b++)
                built |= cli_json_str(cli_json_get(cli_json_at(builds, b), "sha256"), bk_target()) != NULL;
            const char *__null_terminated version = cli_json_key(versions, k);
            if (built && bk_word(version)) tl_add_name(&here, version);
        }
        bk_newest_first(&here);
        BkList have = bk_installed(name);
        for (int k = 0; k < here.n; k++) bk_print_offered(name, tl_name_at(&here, k), &have);
    }
}

__unsafe static int bk_command(int argc, char **__counted_by(argc) argv) { __unsafe {
    /* -backend-registry URL and -backend-insecure, anywhere after the verb and
       before a -- */
    int kept = argc < 2 ? argc : 2, rest = 0;
    for (int i = 2; i < argc; i++) {
        rest |= !strcmp(argv[i], "--");
        if (!rest && !strcmp(argv[i], "-backend-insecure")) reg_insecure = 1;
        else if (!rest && !strcmp(argv[i], "-backend-registry")) {
            if (++i == argc) bk_die("-backend-registry takes a URL");
            reg_flag = cli_string(argv[i]);
        } else argv[kept++] = argv[i];
    }
    if (kept < argc) argv[kept] = NULL;
    char **same = argv;
    argc = kept, argv = same;
    const char *__null_terminated _Nullable verb = cli_after(cli_arg(argc, argv, 1), "-backend");
    if (!verb || !*verb) return bk_run(argc, argv);
    const char *__null_terminated _Nullable name = argc > 2 ? cli_arg(argc, argv, 2) : NULL;
    const char *__null_terminated _Nullable version = name ? bk_split(&name) : NULL;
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
                const char *__null_terminated _Nullable release = NULL, *__null_terminated _Nullable sha = NULL, *__null_terminated _Nullable pinned = bk_pin("", name, &release, &sha), *__null_terminated _Nullable want = version ? version : pinned;
                if (!pinned || !want || strcmp(pinned, want)) sha = NULL;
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
            const char *__null_terminated where = version ? bk_where(name, version) : tl_cat("%s/%s", bk_dir(), name);
            if (access(where, F_OK)) {
                const char *__null_terminated space = "", *__null_terminated asked = "";
                if (version) space = " ", asked = version;
                bk_die("%s%s%s is not installed", name, space, asked);
            }
            /* out of place whole first, as an install comes: a removal stopped part-way leaves none */
            const char *__null_terminated gone = bk_scratch(bk_dir());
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
}}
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

static int run(int argc, char **__counted_by(argc) argv) {
#ifdef __GLIBC__
    /* A state's evaluation frees its chunks as the next one asks for them
       again, hundreds of MB late in a long trace: kept, or each state faults
       its pages in anew (#169). The peak has been paid for by then. */
    __unsafe { mallopt(M_TRIM_THRESHOLD, 1 << 30), mallopt(M_MMAP_THRESHOLD, 32 << 20); }   /* before any thread */
#endif
#ifdef _WIN32
    _setmode(_fileno(stdout), _O_BINARY), _setmode(_fileno(stderr), _O_BINARY);   /* lines end in \n, as elsewhere */
#endif
    if (manyan_std_init()) { fprintf(stderr, "manyan: out of memory\n"); return MANYAN_ERROR; }
    __unsafe {   /* main's strings, handed on to each command */
    if (argc == 2 && !strcmp(argv[1], "-mcp")) return mcp_serve(argv[0]);
    if (argc >= 2 && !strcmp(argv[1], "-join")) return manyan_join(argc, argv, command_options);
    if (argc >= 2 && !strncmp(argv[1], "-backend", 8)) return bk_command(argc, argv);
    if (argc >= 2 && (!strcmp(argv[1], "-add") || !strcmp(argv[1], "-remove") || !strcmp(argv[1], "-lock") || !strcmp(argv[1], "-sync") || !strcmp(argv[1], "-test"))) return tlasm_command(argc, argv);
    }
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
    status = manyan_check(&o);
    manyan_set_memory_default(0);   /* a process may check again (tests/again.c) */
    if (result_file) status = write_result(status);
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
    int status;
    __unsafe { status = run(argc, __unsafe_forge_bidi_indexable(char **, argv, (size_t)argc * sizeof(char *))); }   /* argv holds argc strings */
    /* What was printed is output too: a full disk loses it as it does a file's. */
    int e = fflush(stdout) ? errno : 0;
    if (!e && !ferror(stdout)) return status;
    __unsafe { fprintf(stderr, "manyan: writing standard output%s%s\n", e ? ": " : " failed", e ? strerror(e) : ""); }   /* one thread is left */
    return status == MANYAN_OK ? MANYAN_ERROR_SYSTEM : status;
}

/* manyan_explore with the options of a command line, for a caller with no
   ManyanOptions to fill, as JavaScript's of WebAssembly. */
int manyan_explore_args(int argc, char **argv) {
    if (manyan_std_init()) return MANYAN_ERROR;
    ManyanOptions o;
    int status;
    __unsafe { status = command_options(argc, argv, &o); }   /* the caller's argc strings */
    return status < 0 ? manyan_explore(&o) : MANYAN_ERROR;   /* as -version: no model */
}

/* manyan_check_ir with the options of a command line, its SPEC any name,
   and -result written as the executable writes it: JavaScript's IR. */
int manyan_check_ir_args(const ManyanIR *ir, int argc, char **argv) {
    if (manyan_std_init()) return MANYAN_ERROR;
    ManyanOptions o;
    int status;
    __unsafe { status = command_options(argc, argv, &o); }   /* the caller's argc strings */
    if (status >= 0) return status;
    status = manyan_check_ir(ir, &o);
    if (result_file) status = write_result(status);
    return status;
}
