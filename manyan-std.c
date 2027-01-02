/* manyan-std: the operators TLC computes in Java for its modules and for
   CommunityModules', written on manyan.h's native operators. Each is TLC's
   Java, error messages included (docs/std.md). */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#define __USE_MINGW_ANSI_STDIO 1
#include "manyan-std.h"

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#ifndef _WIN32
#include <poll.h>
#include <regex.h>
#include <sys/wait.h>
extern char **environ;
#else
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <direct.h>
#include <io.h>
#define mkdir(path, mode) _mkdir(path)
#define popen(command, mode) _popen(command, *(mode) == 'w' ? "wb" : "rb")
#define pclose _pclose
#define open(path, flags, mode) _open(path, (flags) | _O_BINARY, mode)
#define O_DSYNC 0
#define O_SYNC 0
static FILE *fopen_posix(const char *path, const char *mode) {   /* "" names no file, as on POSIX */
    if (!*path) return errno = ENOENT, NULL;
    return fopen(path, mode);
}
#define fopen fopen_posix

/* Windows has no POSIX regular expressions. These are those CSVRead
   splits by, as Java matches them: characters, escapes, `.` and
   `[...]`, each perhaps followed by *, + or ?, after ^ and before $. A
   pattern with groups, alternatives or counts fails. */
typedef struct { const char *re; } regex_t;
typedef struct { ptrdiff_t rm_so, rm_eo; } regmatch_t;
#define REG_EXTENDED 1
#define REG_NOTBOL 1

/* The end of the atom at re, or NULL if it has none. */
static const char *atom_end(const char *re) {
    if (*re == '\\') return re[1] ? re + 2 : NULL;
    if (*re != '[') return re + 1;
    const char *p = re + 1 + (re[1] == '^');
    for (p += *p == ']'; *p && *p != ']'; p++) p += *p == '\\' && p[1];
    return *p ? p + 1 : NULL;
}

static int atom_matches(const char *re, const char *end, char c) {
    if (*re == '.') return c != '\n';
    if (*re == '\\') return re[1] == c;
    if (*re != '[') return *re == c;
    int negated = re[1] == '^', in = 0;
    for (const char *p = re + 1 + negated; p < end - 1;) {
        char lo = *p == '\\' ? *++p : *p, hi = lo;
        if (*++p == '-' && p + 1 < end - 1) hi = *++p == '\\' ? *++p : *p, p++;
        in |= lo <= c && c <= hi;
    }
    return in != negated;
}

static int regcomp(regex_t *r, const char *re, int flags) {
    (void)flags;
    for (const char *p = re + (*re == '^'); *p && !(*p == '$' && !p[1]);) {
        if (strchr("(){}|*+?^$", *p) || !(p = atom_end(p))) return 1;
        p += *p && strchr("*+?", *p);
    }
    r->re = re;
    return 0;
}

/* The end of the match of re at s, the first Java finds, or NULL;
   bol is where ^ matches. */
static const char *match_at(const char *re, const char *s, const char *bol) {
    if (!*re) return s;
    if (*re == '^') return s == bol ? match_at(re + 1, s, bol) : NULL;
    if (*re == '$') return *s ? NULL : s;
    const char *end = atom_end(re), *t = s;
    if (!*end || !strchr("*+?", *end)) return *s && atom_matches(re, end, *s) ? match_at(end, s + 1, bol) : NULL;
    while (*t && (*end != '?' || t == s) && atom_matches(re, end, *t)) t++;
    for (;; t--) {
        const char *m = t > s || *end != '+' ? match_at(end + 1, t, bol) : NULL;
        if (m || t == s) return m;
    }
}

static int regexec(const regex_t *r, const char *s, size_t n, regmatch_t *m, int flags) {
    (void)n;
    for (const char *p = s;; p++) {
        const char *e = match_at(r->re, p, flags & REG_NOTBOL ? NULL : s);
        if (e) return m->rm_so = p - s, m->rm_eo = e - s, 0;
        if (!*p) return 1;
    }
}

static void regfree(regex_t *r) { (void)r; }
#endif

#define J_V "tlc2.value.impl.Value"
#define J_S "tlc2.value.impl.StringValue"
#define J_I "tlc2.value.impl.IntValue"
#define J_OP "tlc2.value.impl.OpValue"
#define J_EVAL "tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context," \
               "tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel"

static ManyanValue *str(const char *s) { return manyan_string(s, strlen(s)); }

/* Memory of the check's: freed here, or, where the check is cut short past
   the free, as the next starts. */
static void *xrealloc(void *p, size_t n) { return manyan_std_realloc(p, n ? n : 1); }
static void *xmalloc(size_t n) { return xrealloc(NULL, n); }
static void xfree(void *p) { manyan_std_free(p); }

static void *xcalloc(size_t n, size_t size) {
    n = n ? n : 1;
    if (size && n > SIZE_MAX / size) { fputs("manyan: out of memory\n", stderr); exit(MANYAN_ERROR); }
    return memset(xmalloc(n * size), 0, n * size);
}

/* A function whose keys are strings, as <<>> is: a record. */
static int is_record(ManyanValue *v) {
    if (manyan_kind(v) != MANYAN_FUNCTION && manyan_kind(v) != MANYAN_TUPLE) return 0;
    for (size_t i = 0; i < manyan_size(v); i++) if (manyan_kind(manyan_key(v, i)) != MANYAN_STRING) return 0;
    return 1;
}

/* TLC's error taking a function over an infinite domain as a tuple, or
   counting it, which would otherwise look empty. */
static void finite_tuple(ManyanCall *call, ManyanValue *v) {
    if (manyan_std_infinite(v))
        manyan_throw(call, "To convert a function of form [x \\in S |-> f(x)] to a tuple, the set S must be enumerable.");
}

static void finite_count(ManyanCall *call, ManyanValue *v) {
    ManyanValue *domain = manyan_std_infinite(v);
    if (domain) manyan_throw(call, "Attempted to compute the number of elements in the overridden value %s.", manyan_print(domain));
}

/* A function on 1..n as the tuple it is, as TLC's toTuple; NULL for another value. */
static ManyanValue *to_tuple(ManyanValue *v) {
    if (manyan_kind(v) == MANYAN_TUPLE) return v;
    if (manyan_kind(v) != MANYAN_FUNCTION) return NULL;
    size_t n = manyan_size(v);
    for (size_t i = 0; i < n; i++)
        if (manyan_kind(manyan_key(v, i)) != MANYAN_INT || manyan_int_value(manyan_key(v, i)) != (int64_t)i + 1) return NULL;
    ManyanValue **elems = xcalloc(n + 1, sizeof *elems);
    for (size_t i = 0; i < n; i++) elems[i] = manyan_value(v, i);
    ManyanValue *t = manyan_tuple(n, elems);
    xfree(elems);
    return t;
}

/* A growing array of values. */
typedef struct { ManyanValue **v; size_t n, cap; } Values;

static void add(Values *l, ManyanValue *v) {
    if (l->n == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 8;
        l->v = xrealloc(l->v, sizeof(ManyanValue *) * l->cap);
    }
    l->v[l->n++] = v;
}

/* The path a value names, or NULL for one not a string. */
static const char *path_of(ManyanValue *v) { return manyan_kind(v) == MANYAN_STRING ? manyan_string_value(v, NULL) : NULL; }

/* ---------------------------------------------------------------- IOUtils */

static ManyanValue *io_env(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, NULL);
    (void)call, (void)a;
    Values names = {0}, values = {0};
    for (char **e = environ; *e; e++) {
        const char *eq = strchr(*e, '=');
        if (!eq) continue;
        add(&names, manyan_string(*e, (size_t)(eq - *e)));
        add(&values, str(eq + 1));
    }
    ManyanValue *r = manyan_record(names.n, names.v, values.v);
    xfree(names.v), xfree(values.v);
    return r;
}

/* The digit 0 to 9 that the UTF-8 at *s is, moving *s past it, or -1: as
   Java's parseInt, any decimal digit of the Basic Multilingual Plane. */
static int decimal_digit(const char **s) {
    static const unsigned short zeros[] = {   /* each the first of ten */
        0x30, 0x660, 0x6F0, 0x7C0, 0x966, 0x9E6, 0xA66, 0xAE6, 0xB66, 0xBE6, 0xC66, 0xCE6, 0xD66, 0xDE6, 0xE50, 0xED0,
        0xF20, 0x1040, 0x1090, 0x17E0, 0x1810, 0x1946, 0x19D0, 0x1A80, 0x1A90, 0x1B50, 0x1BB0, 0x1C40, 0x1C50, 0xA620,
        0xA8D0, 0xA900, 0xA9D0, 0xA9F0, 0xAA50, 0xABF0, 0xFF10};
    const unsigned char *u = (const unsigned char *)*s;
    int n = *u < 0x80 ? 1 : *u < 0xE0 ? 2 : *u < 0xF0 ? 3 : 0;
    if (!n) return -1;
    unsigned c = n == 1 ? *u : *u & (0xFFu >> (n + 1));
    for (int i = 1; i < n; i++) {
        if ((u[i] & 0xC0) != 0x80) return -1;
        c = c << 6 | (u[i] & 0x3F);
    }
    for (size_t i = 0; i < sizeof zeros / sizeof *zeros; i++)
        if (c >= zeros[i] && c <= zeros[i] + 9u) return *s += n, (int)(c - zeros[i]);
    return -1;
}

static ManyanValue *atoi_(ManyanCall *call, ManyanValue **a) {
    if (manyan_kind(a[0]) == MANYAN_STRING) {   /* Java's Integer.parseInt */
        const char *t = manyan_string_value(a[0], NULL), *d = t + (*t == '-' || *t == '+');
        long long i = 0, limit = *t == '-' ? -(long long)INT32_MIN : INT32_MAX;
        int digits = 0;
        for (int v; *d && (v = decimal_digit(&d)) >= 0 && i <= limit; digits++) i = 10 * i + v;
        if (digits && !*d && i <= limit) return manyan_int(*t == '-' ? -i : i);
    }
    manyan_fail(call, "The argument of atoi should be a string, but instead it is:\n%s", manyan_print(a[0]));
}

/* The command's words, each a string, as IOExec takes them. */
static char **command_words(ManyanCall *call, ManyanValue *v, const char *op) {
    if (manyan_kind(v) != MANYAN_TUPLE) manyan_fail(call, "The argument of %s should be a sequence, but instead it is:\n%s", op, manyan_print(v));
    if (manyan_size(v) == 0) manyan_throw(call, "Index 0 out of bounds for length 0");
    for (size_t i = 0; i < manyan_size(v); i++)
        if (manyan_kind(manyan_value(v, i)) != MANYAN_STRING)
            manyan_fail(call, "The argument of IOExec should be a sequence, but instead it is:\n%s", manyan_print(manyan_value(v, i)));
    char **argv = xcalloc(manyan_size(v) + 1, sizeof(char *));
    for (size_t i = 0; i < manyan_size(v); i++) argv[i] = (char *)manyan_string_value(manyan_value(v, i), NULL);
    return argv;
}

/* What IOExec and Serialize give: [exitValue, stdout, stderr]. */
static ManyanValue *exec_record(int64_t code, const char *out, size_t nout, const char *err) {
    ManyanValue *keys[] = {str("exitValue"), str("stdout"), str("stderr")};
    ManyanValue *vals[] = {manyan_int(code), manyan_string(out, nout), str(err)};
    return manyan_record(3, keys, vals);
}

#ifndef _WIN32
/* Runs argv with env's variables added, its standard input empty. */
static ManyanValue *run_process(ManyanCall *call, char **argv, ManyanValue *env) {
    manyan_io(call, NULL);
    int out[2], err[2], ex[2];   /* ex: the error exec gave, closed by one that ran */
    fflush(stdout);
    if (pipe(out) || pipe(err) || pipe(ex) || fcntl(ex[1], F_SETFD, FD_CLOEXEC)) manyan_fail(call, "Cannot run program \"%s\": %s", argv[0], strerror(errno));
    pid_t pid = fork();
    if (pid < 0) {   /* as WebAssembly's always does */
        int e = errno;
        close(out[0]), close(out[1]), close(err[0]), close(err[1]), close(ex[0]), close(ex[1]);
        manyan_fail(call, "Cannot run program \"%s\": %s", argv[0], strerror(e));
    }
    if (pid == 0) {
        int in = open("/dev/null", O_RDONLY);
        dup2(in, 0), dup2(out[1], 1), dup2(err[1], 2);
        close(out[0]), close(err[0]), close(ex[0]);
        for (size_t i = 0; env && i < manyan_size(env); i++) {
            ManyanValue *v = manyan_value(env, i);
            setenv(manyan_string_value(manyan_key(env, i), NULL), manyan_kind(v) == MANYAN_STRING ? manyan_string_value(v, NULL) : manyan_print(v), 1);
        }
        execvp(argv[0], argv);
        int e = errno;
        if (write(ex[1], &e, sizeof e)) _exit(127);
        _exit(127);
    }
    const char *program = argv[0];
    xfree(argv);
    close(out[1]), close(err[1]), close(ex[1]);
    int e = 0;
    ssize_t failed = read(ex[0], &e, sizeof e);
    close(ex[0]);
    if (failed == sizeof e) {   /* as Java's ProcessBuilder */
        close(out[0]), close(err[0]), waitpid(pid, NULL, 0);
        manyan_throw(call, "Cannot run program \"%s\": Exec failed, error: %d (%s) ", program, e, strerror(e));
    }
    char *text[2] = {NULL, NULL};
    size_t len[2] = {0, 0};
    struct pollfd fds[2] = {{out[0], POLLIN, 0}, {err[0], POLLIN, 0}};
    for (int open = 2; open;) {
        if (poll(fds, 2, -1) < 0) continue;   /* a signal: the revents are the last ones */
        for (int i = 0; i < 2; i++) {
            if (fds[i].fd < 0 || !fds[i].revents) continue;
            char chunk[4096];
            ssize_t n = read(fds[i].fd, chunk, sizeof chunk);
            if (n <= 0) { close(fds[i].fd), fds[i].fd = -1, open--; continue; }
            text[i] = xrealloc(text[i], len[i] + (size_t)n + 1);
            memcpy(text[i] + len[i], chunk, (size_t)n);
            text[i][len[i] += (size_t)n] = 0;
        }
    }
    int status = 0;
    waitpid(pid, &status, 0);
    ManyanValue *r = exec_record(WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status),
                              text[0] ? text[0] : "", len[0], text[1] ? text[1] : "");
    xfree(text[0]), xfree(text[1]);
    return r;
}
#else
/* A file a process writes, inherited, gone as it is closed. */
static HANDLE temp_file(void) {
    char dir[MAX_PATH], path[MAX_PATH];
    SECURITY_ATTRIBUTES sa = {sizeof sa, NULL, TRUE};
    if (!GetTempPathA(sizeof dir, dir) || !GetTempFileNameA(dir, "mny", 0, path)) return INVALID_HANDLE_VALUE;
    return CreateFileA(path, GENERIC_READ | GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, &sa,
                       CREATE_ALWAYS, FILE_ATTRIBUTE_TEMPORARY | FILE_FLAG_DELETE_ON_CLOSE, NULL);
}

/* What was written to the file h, which is closed. */
static char *written(HANDLE h, size_t *n) {
    LARGE_INTEGER size = {0};
    DWORD got = 0;
    GetFileSizeEx(h, &size);
    char *s = xmalloc((size_t)size.QuadPart + 1);
    SetFilePointer(h, 0, NULL, FILE_BEGIN);
    ReadFile(h, s, (DWORD)size.QuadPart, &got, NULL);
    CloseHandle(h);
    s[*n = got] = 0;
    return s;
}

/* argv as one command line, quoted as a Windows program splits it. */
static char *command_line(char **argv) {
    size_t cap = 1;
    for (char **a = argv; *a; a++) cap += 2 * strlen(*a) + 3;
    char *s = xmalloc(cap), *t = s;
    for (char **a = argv; *a; a++) {
        int quoted = !**a || strpbrk(*a, " \t\"");
        if (a != argv) *t++ = ' ';
        if (quoted) *t++ = '"';
        for (const char *p = *a;; p++) {
            size_t slashes = 0;
            while (*p == '\\') slashes++, p++;
            if (*p == '"' || (!*p && quoted)) slashes = 2 * slashes + (*p == '"');   /* each doubled before a quote */
            memset(t, '\\', slashes), t += slashes;
            if (!*p) break;
            *t++ = *p;
        }
        if (quoted) *t++ = '"';
    }
    *t = 0;
    return s;
}

/* Runs argv with env's variables added, its standard input empty. */
static ManyanValue *run_process(ManyanCall *call, char **argv, ManyanValue *env) {
    manyan_io(call, NULL);
    fflush(stdout);
    SECURITY_ATTRIBUTES sa = {sizeof sa, NULL, TRUE};
    STARTUPINFOA si = {.cb = sizeof si, .dwFlags = STARTF_USESTDHANDLES, .hStdOutput = temp_file(), .hStdError = temp_file(),
                       .hStdInput = CreateFileA("NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, NULL)};
    size_t nenv = env ? manyan_size(env) : 0;
    char **was = xcalloc(nenv + 1, sizeof *was);
    for (size_t i = 0; i < nenv; i++) {   /* set while it starts, as it inherits them */
        const char *name = manyan_string_value(manyan_key(env, i), NULL);
        ManyanValue *v = manyan_value(env, i);
        DWORD n = GetEnvironmentVariableA(name, NULL, 0);
        if (n) GetEnvironmentVariableA(name, was[i] = xmalloc(n), n);
        SetEnvironmentVariableA(name, manyan_kind(v) == MANYAN_STRING ? manyan_string_value(v, NULL) : manyan_print(v));
    }
    char *line = command_line(argv);
    PROCESS_INFORMATION pi;
    DWORD code = 127, e = 0;
    if (si.hStdOutput != INVALID_HANDLE_VALUE && si.hStdError != INVALID_HANDLE_VALUE && si.hStdInput != INVALID_HANDLE_VALUE &&
        CreateProcessA(NULL, line, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) {
        WaitForSingleObject(pi.hProcess, INFINITE);
        GetExitCodeProcess(pi.hProcess, &code);
        CloseHandle(pi.hProcess), CloseHandle(pi.hThread);
    } else e = GetLastError();
    for (size_t i = 0; i < nenv; i++) SetEnvironmentVariableA(manyan_string_value(manyan_key(env, i), NULL), was[i]), xfree(was[i]);
    const char *program = argv[0];
    xfree(was), xfree(line), xfree(argv);
    CloseHandle(si.hStdInput);
    if (e) {   /* the error as POSIX names it, as on the other systems */
        int n = e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND ? ENOENT : e == ERROR_ACCESS_DENIED ? EACCES : (int)e;
        if (si.hStdOutput != INVALID_HANDLE_VALUE) CloseHandle(si.hStdOutput);
        if (si.hStdError != INVALID_HANDLE_VALUE) CloseHandle(si.hStdError);
        manyan_throw(call, "Cannot run program \"%s\": Exec failed, error: %d (%s) ", program, n, strerror(n));
    }
    size_t nout = 0, nerr = 0;
    char *out = si.hStdOutput == INVALID_HANDLE_VALUE ? NULL : written(si.hStdOutput, &nout);
    char *err = si.hStdError == INVALID_HANDLE_VALUE ? NULL : written(si.hStdError, &nerr);
    ManyanValue *r = exec_record(code, out ? out : "", nout, err ? err : "");
    xfree(out), xfree(err);
    return r;
}
#endif

static ManyanValue *io_exec(ManyanCall *call, ManyanValue **a) { return run_process(call, command_words(call, a[0], "IOExec"), NULL); }

static ManyanValue *io_env_exec(ManyanCall *call, ManyanValue **a) {
    if (!is_record(a[0])) manyan_fail(call, "The argument of IOEnvExec should be a record, but instead it is:\n%s", manyan_print(a[0]));
    return run_process(call, command_words(call, a[1], "IOEnvExec"), a[0]);
}

/* IOExecTemplate's words: each of template's, String.format with the
   parameters, strings each as IOExec's words are. */
static char **template_words(ManyanCall *call, ManyanValue *t, ManyanValue *p, const char *op) {
    for (int i = 0; i < 2; i++)
        if (manyan_kind(i ? p : t) != MANYAN_TUPLE)
            manyan_fail(call, "The argument of %s should be a sequence, but instead it is:\n%s", op, manyan_print(i ? p : t));
    char **words = command_words(call, t, op);
    size_t n = manyan_size(p);
    const char **args = manyan_alloc(sizeof *args * (n + 1));
    for (size_t i = 0; i < n; i++) {
        ManyanValue *v = manyan_value(p, i);
        if (manyan_kind(v) != MANYAN_STRING) manyan_fail(call, "The argument of IOExec should be a sequence, but instead it is:\n%s", manyan_print(v));
        args[i] = manyan_string_value(v, NULL);
    }
    for (size_t i = 0; words[i]; i++) words[i] = (char *)manyan_string_value(manyan_format(call, words[i], n, args), NULL);
    return words;
}

static ManyanValue *io_exec_template(ManyanCall *call, ManyanValue **a) { return run_process(call, template_words(call, a[0], a[1], "IOExecTemplate"), NULL); }

static ManyanValue *io_env_exec_template(ManyanCall *call, ManyanValue **a) {
    if (!is_record(a[0])) manyan_fail(call, "The argument of IOEnvExecTemplate should be a record, but instead it is:\n%s", manyan_print(a[0]));
    return run_process(call, template_words(call, a[1], a[2], "IOEnvExecTemplate"), a[0]);
}

/* IOSerialize and IODeserialize write and read a value as TLC's
   ValueOutputStream does: a kind byte, then its parts, big-endian; gzip'd
   if asked, by the gzip program, as -gzip's checkpoints. Manyan writes no
   reference back to a part written before, and its sets and records as not
   normalized, which TLC sorts as it reads them; it reads TLC's own too. A
   model value is written as its index in the table of the run that wrote
   it, which another run does not share: neither writes or reads one. */
enum { TV_BOOL = 0, TV_INT = 1, TV_STRING = 3, TV_RECORD = 4, TV_SET = 5, TV_TUPLE = 7, TV_FCN = 9, TV_MODEL = 21, TV_INTERVAL = 23, TV_REF = 26 };

typedef struct { unsigned char *s; size_t n, cap; } Bytes;

static void put_u8(Bytes *b, unsigned x) {
    if (b->n == b->cap) {
        unsigned char *t = manyan_alloc(b->cap = b->cap ? 2 * b->cap : 256);
        if (b->n) memcpy(t, b->s, b->n);
        b->s = t;
    }
    b->s[b->n++] = (unsigned char)x;
}
static void put_u32(Bytes *b, uint32_t x) { for (int i = 24; i >= 0; i -= 8) put_u8(b, x >> i & 0xff); }
static void put_nat(Bytes *b, size_t n) {   /* writeNat: a short, or the negated int past one */
    if (n > 32767) put_u32(b, (uint32_t)-(int64_t)n);
    else put_u8(b, (unsigned)n >> 8), put_u8(b, n & 0xff);
}

/* A string as TLC's UniqueString writes it: its token, no variable, its
   length and each UTF-16 unit's low byte, as Java's String.getBytes. */
static void put_string(Bytes *b, ManyanValue *v) {
    size_t n, units = 0;
    const unsigned char *t = (const unsigned char *)manyan_string_value(v, &n);
    unsigned char *low = manyan_alloc(2 * n + 1);
    for (size_t i = 0; i < n;) {
        uint32_t c = t[i];
        int k = c >= 0xf0 ? 3 : c >= 0xe0 ? 2 : c >= 0xc0 ? 1 : 0;
        if (k && i + (size_t)k < n) {
            c &= 0x3f >> k;
            for (int j = 1; j <= k; j++) c = c << 6 | (t[i + j] & 0x3f);
        } else k = 0;
        i += (size_t)k + 1;
        if (c >= 0x10000) low[units++] = (unsigned char)(0xd800 + ((c - 0x10000) >> 10)), c = 0xdc00 + (c & 0x3ff);
        low[units++] = (unsigned char)c;
    }
    put_u8(b, TV_STRING), put_u32(b, 0), put_u32(b, UINT32_MAX), put_u32(b, (uint32_t)units);
    for (size_t i = 0; i < units; i++) put_u8(b, low[i]);
}

static void put_value(ManyanCall *call, Bytes *b, ManyanValue *v) {
    ManyanKind k = manyan_kind(v);
    ManyanValue *elems = k == MANYAN_SET ? manyan_elements(v) : NULL;
    size_t n = elems ? manyan_size(elems) : k == MANYAN_TUPLE || k == MANYAN_FUNCTION ? manyan_size(v) : 0;
    int record = k == MANYAN_FUNCTION && !strcmp(manyan_class(v), "RecordValue");
    switch (k) {
    case MANYAN_BOOL: put_u8(b, TV_BOOL), put_u8(b, (unsigned)manyan_is_true(v)); return;
    case MANYAN_INT:
        if (manyan_int_value(v) != (int32_t)manyan_int_value(v)) break;
        put_u8(b, TV_INT), put_u32(b, (uint32_t)manyan_int_value(v));
        return;
    case MANYAN_STRING: put_string(b, v); return;
    case MANYAN_TUPLE:
        put_u8(b, TV_TUPLE), put_nat(b, n);
        for (size_t i = 0; i < n; i++) put_value(call, b, manyan_value(v, i));
        return;
    case MANYAN_FUNCTION:
        if (record) put_u8(b, TV_RECORD), put_u32(b, (uint32_t)-(int64_t)n);
        else put_u8(b, TV_FCN), put_nat(b, n), put_u8(b, 2);
        for (size_t i = 0; i < n; i++) {
            size_t j = record ? manyan_kept(v, i) : i;
            put_value(call, b, manyan_key(v, j));
            put_value(call, b, manyan_value(v, j));
        }
        return;
    case MANYAN_SET:
        if (!elems) break;
        put_u8(b, TV_SET), put_u32(b, (uint32_t)-(int64_t)n);
        for (size_t i = 0; i < n; i++) put_value(call, b, manyan_element(elems, i));
        return;
    default: break;
    }
    manyan_fail(call, "IOSerialize cannot write the value\n%s\nin TLC's binary form%s", manyan_print(v),
                k == MANYAN_MODEL ? ": a model value is TLC's index in the run that writes it" : "");
}

/* The command running gzip on path, quoted for the shell. */
static char *gzip_command(const char *path, int writing) {
    char *c = manyan_alloc(4 * strlen(path) + 32);
#ifdef _WIN32
    sprintf(c, writing ? "gzip -c > \"%s\"" : "gzip -dc < \"%s\"", path);   /* no Windows path holds a quote */
#else
    char *q = c + sprintf(c, writing ? "gzip -c > '" : "gzip -dc < '");
    for (const char *p = path; *p; p++) q += *p == '\'' ? sprintf(q, "'\\''") : sprintf(q, "%c", *p);
    strcpy(q, "'");
#endif
    return c;
}

static ManyanValue *io_serialize(ManyanCall *call, ManyanValue **a) {
    if (manyan_kind(a[1]) != MANYAN_STRING || manyan_kind(a[2]) != MANYAN_BOOL)
        manyan_fail(call, "IOSerialize takes a value, a file's name and whether to compress it, but instead it was given:\n%s\nand\n%s",
                    manyan_print(a[1]), manyan_print(a[2]));
    const char *path = manyan_string_value(a[1], NULL);
    manyan_io(call, path);
    Bytes b = {0};
    put_value(call, &b, a[0]);
    int zip = manyan_is_true(a[2]);
    /* Opened first also for gzip: what cannot be written is told as such, not
       by the shell. */
    FILE *f = fopen(path, "wb");
    if (zip && f) fclose(f), f = popen(gzip_command(path, 1), "w");
#ifdef SIGPIPE
    void (*pipe_was)(int) = signal(SIGPIPE, SIG_IGN);   /* a gzip that stopped fails a write, as a full disk */
#endif
    int ok = f && fwrite(b.s, 1, b.n, f) == b.n, err = errno;
    if (f) {
        int status = zip ? pclose(f) : fclose(f);
        if (status && ok) ok = 0, err = zip && status != -1 ? EIO : errno;   /* gzip's failure sets no errno */
    }
#ifdef SIGPIPE
    signal(SIGPIPE, pipe_was);
#endif
    if (!ok) manyan_throw(call, "%s (%s)", path, strerror(err));
    return manyan_bool(1);
}

typedef struct { ManyanCall *call; const unsigned char *p, *end; ManyanValue **h; size_t nh, caph; } Reader;

static unsigned get_u8(Reader *r) {
    if (r->p == r->end) manyan_throw(r->call, "java.io.EOFException");
    return *r->p++;
}
static int32_t get_i32(Reader *r) {
    uint32_t x = 0;
    for (int i = 0; i < 4; i++) x = x << 8 | get_u8(r);
    return (int32_t)x;
}
static unsigned get_u16(Reader *r) {
    unsigned hi = get_u8(r);
    return hi << 8 | get_u8(r);
}
static size_t get_nat(Reader *r) {   /* readNat */
    int32_t s = (int16_t)get_u16(r);
    if (s >= 0) return (size_t)s;
    return (size_t)-(int64_t)(int32_t)((uint32_t)s << 16 | get_u16(r));
}
static size_t get_count(Reader *r, int64_t n) {   /* each part takes a byte at least */
    if (n < 0) n = -n;
    if (n > r->end - r->p) manyan_throw(r->call, "java.io.EOFException");
    return (size_t)n;
}
/* A handle as TLC's reader numbers them, a string, record, set, tuple or
   function each as it starts, for a reference back to it. */
static size_t handle(Reader *r) {
    if (r->nh == r->caph) {
        ManyanValue **h = manyan_alloc(sizeof *h * (r->caph = r->caph ? 2 * r->caph : 64));
        if (r->nh) memcpy(h, r->h, sizeof *h * r->nh);
        r->h = h;
    }
    r->h[r->nh] = NULL;
    return r->nh++;
}
static ManyanValue *referred(Reader *r) {
    size_t i = get_nat(r);
    if (i >= r->nh || !r->h[i]) manyan_fail(r->call, "IODeserialize read a reference to no value: %zu", i);
    return r->h[i];
}
static ManyanValue *get_string(Reader *r) {
    size_t at = handle(r);
    (void)get_i32(r), (void)get_i32(r);   /* TLC's token and variable */
    size_t n = get_count(r, get_i32(r));
    char *s = manyan_alloc(2 * n + 1), *q = s;
    for (size_t i = 0; i < n; i++) {   /* each byte a character, as Latin-1 */
        unsigned c = get_u8(r);
        if (c < 0x80) *q++ = (char)c;
        else *q++ = (char)(0xc0 | c >> 6), *q++ = (char)(0x80 | (c & 0x3f));
    }
    return r->h[at] = manyan_string(s, (size_t)(q - s));
}

static ManyanValue *get_value(Reader *r) {
    unsigned k = get_u8(r);
    size_t at = k == TV_RECORD || k == TV_SET || k == TV_TUPLE || k == TV_FCN ? handle(r) : 0, n = 0;
    ManyanValue *v, **keys = NULL, **vals = NULL;
    switch (k) {
    case TV_BOOL: return manyan_bool(get_u8(r) != 0);
    case TV_INT: return manyan_int(get_i32(r));
    case TV_STRING: return get_string(r);
    case TV_REF: return referred(r);
    case TV_INTERVAL: {
        int64_t lo = get_i32(r), hi = get_i32(r);
        if (hi - lo >= 1 << 24) manyan_fail(r->call, "IODeserialize cannot read the interval %lld..%lld: too many elements", (long long)lo, (long long)hi);
        n = hi < lo ? 0 : (size_t)(hi - lo + 1);
        vals = manyan_alloc(sizeof *vals * (n + 1));
        for (size_t i = 0; i < n; i++) vals[i] = manyan_int(lo + (int64_t)i);
        return manyan_set(n, vals);
    }
    case TV_RECORD:
        n = get_count(r, get_i32(r));
        keys = manyan_alloc(sizeof *keys * (n + 1)), vals = manyan_alloc(sizeof *vals * (n + 1));
        for (size_t i = 0; i < n; i++) {
            keys[i] = get_u8(r) == TV_REF ? referred(r) : get_string(r);
            if (manyan_kind(keys[i]) != MANYAN_STRING) manyan_fail(r->call, "IODeserialize read a field name that is not a string");
            vals[i] = get_value(r);
        }
        v = manyan_record(n, keys, vals);
        break;
    case TV_SET: case TV_TUPLE:
        n = get_count(r, k == TV_SET ? get_i32(r) : (int64_t)get_nat(r));
        vals = manyan_alloc(sizeof *vals * (n + 1));
        for (size_t i = 0; i < n; i++) vals[i] = get_value(r);
        v = k == TV_SET ? manyan_set(n, vals) : manyan_tuple(n, vals);
        break;
    case TV_FCN: {
        n = get_count(r, (int64_t)get_nat(r));
        int interval = get_u8(r) == 0;
        int64_t lo = interval ? get_i32(r) : 0;
        if (interval) (void)get_i32(r);
        keys = manyan_alloc(sizeof *keys * (n + 1)), vals = manyan_alloc(sizeof *vals * (n + 1));
        for (size_t i = 0; i < n; i++) {
            keys[i] = interval ? manyan_int(lo + (int64_t)i) : get_value(r);
            vals[i] = get_value(r);
        }
        v = manyan_function(n, keys, vals);
        break;
    }
    case TV_MODEL: manyan_fail(r->call, "IODeserialize cannot read a model value: TLC's index in the run that wrote it");
    default: manyan_fail(r->call, "IODeserialize read a value of kind %u, which TLC does not write", k);
    }
    return r->h[at] = v;
}

static ManyanValue *io_deserialize(ManyanCall *call, ManyanValue **a) {
    if (manyan_kind(a[0]) != MANYAN_STRING || manyan_kind(a[1]) != MANYAN_BOOL)
        manyan_fail(call, "IODeserialize takes a file's name and whether it is compressed, but instead it was given:\n%s\nand\n%s",
                    manyan_print(a[0]), manyan_print(a[1]));
    const char *path = manyan_string_value(a[0], NULL);
    manyan_io(call, path);
    int zip = manyan_is_true(a[1]);
    FILE *f = zip ? popen(gzip_command(path, 0), "r") : fopen(path, "rb");
    if (!f) manyan_throw(call, "%s (%s)", path, strerror(errno));
    Bytes b = {0};
    for (int c; (c = getc(f)) != EOF;) put_u8(&b, (unsigned)c);
    if (zip ? pclose(f) != 0 : fclose(f) != 0) manyan_throw(call, "java.io.IOException: %s cannot be read", path);
    Reader r = {call, b.s, b.s + b.n, NULL, 0, 0};
    return get_value(&r);
}

/* "Serialize error invalid parameters: " and as TLC's Java names the cast
   of v, which is no string. */
static ManyanValue *not_string(const char *op, ManyanValue *v) {
    char message[512];
    const char *c = manyan_class(v);
    snprintf(message, sizeof message, "%s error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.%s "
             "cannot be cast to class tlc2.value.impl.StringValue (tlc2.value.impl.%s and tlc2.value.impl.StringValue "
             "are in unnamed module of loader 'app')", op, c, c);
    return exec_record(1, "", 0, message);
}

/* And of options without a charset. */
static ManyanValue *no_charset(const char *op, ManyanValue *opts) {
    const char *record = manyan_print(opts);
    size_t n = strlen(record) + 200;
    char *message = manyan_alloc(n);
    snprintf(message, n, "%s error invalid parameters: util.Assert$TLCRuntimeException: Attempted to access nonexistent "
             "field 'charset' of record\n%s", op, record);
    return exec_record(1, "", 0, message);
}

/* The character at s's n bytes as Java's charset decodes it, into *c, and
   the bytes it takes; -m where m bytes are malformed. */
enum { CS_UTF8, CS_ASCII, CS_LATIN1, CS_UTF16BE, CS_UTF16LE };
static int decode_char(int charset, const unsigned char *s, size_t n, long *c) {
    if (charset == CS_LATIN1 || charset == CS_ASCII) return charset == CS_ASCII && s[0] > 127 ? -1 : (*c = s[0], 1);
    if (charset != CS_UTF8) {
        int hi = charset == CS_UTF16BE ? 0 : 1;
        if (n < 2) return -1;
        long u = (long)s[hi] << 8 | s[!hi];
        if (u >= 0xDC00 && u < 0xE000) return -2;
        if (u < 0xD800 || u >= 0xDC00) return *c = u, 2;
        if (n < 4) return -(int)n;
        long v = (long)s[2 + hi] << 8 | s[2 + !hi];
        if (v < 0xDC00 || v >= 0xE000) return -4;
        return *c = 0x10000 + ((u - 0xD800) << 10) + (v - 0xDC00), 4;
    }
    if (s[0] < 0x80) return *c = s[0], 1;
    int len = s[0] >= 0xC2 && s[0] < 0xE0 ? 2 : s[0] >= 0xE0 && s[0] < 0xF0 ? 3 : s[0] >= 0xF0 && s[0] < 0xF5 ? 4 : 0;
    if (!len) return -1;
    long u = s[0] & (0x7F >> len);
    for (int k = 1; k < len; k++) {
        if ((size_t)k >= n) return -(int)n;
        int low = k == 1 && s[0] == 0xE0 ? 0xA0 : k == 1 && s[0] == 0xF0 ? 0x90 : 0x80;
        int high = k == 1 && s[0] == 0xF4 ? 0x8F : 0xBF;
        if (s[k] < low || s[k] > high) return -k;
        u = u << 6 | (s[k] & 0x3F);
    }
    if (u >= 0xD800 && u < 0xE000) return -3;
    return *c = u, len;
}

static size_t encode_utf8(char *o, long c) {
    if (c < 0x80) return o[0] = (char)c, 1;
    if (c < 0x800) return o[0] = (char)(0xC0 | c >> 6), o[1] = (char)(0x80 | (c & 63)), 2;
    if (c < 0x10000) return o[0] = (char)(0xE0 | c >> 12), o[1] = (char)(0x80 | (c >> 6 & 63)), o[2] = (char)(0x80 | (c & 63)), 3;
    return o[0] = (char)(0xF0 | c >> 18), o[1] = (char)(0x80 | (c >> 12 & 63)), o[2] = (char)(0x80 | (c >> 6 & 63)),
           o[3] = (char)(0x80 | (c & 63)), 4;
}

/* Deserialize(file, [format |-> "TXT", charset |-> ...]) reads file's text,
   as TLC; another format, or a charset not of these, is left to the
   definition. */
static ManyanValue *deserialize(ManyanCall *call, ManyanValue **a) {
    (void)a;
    ManyanValue *opts = manyan_arg(call, 1), *format = manyan_field(opts, "format");
    if (!format || manyan_kind(format) != MANYAN_STRING || strcmp(manyan_string_value(format, NULL), "TXT")) return NULL;
    ManyanValue *file = manyan_arg(call, 0), *charset = manyan_field(opts, "charset");
    if (manyan_kind(file) != MANYAN_STRING) return not_string("Deserialize", file);
    if (!charset) return no_charset("Deserialize", opts);
    if (manyan_kind(charset) != MANYAN_STRING) return not_string("Deserialize", charset);
    static const struct { const char *name; int charset; } charsets[] = {
        {"UTF-8", CS_UTF8}, {"US-ASCII", CS_ASCII}, {"ISO-8859-1", CS_LATIN1}, {"UTF-16", CS_UTF16BE},
        {"UTF-16BE", CS_UTF16BE}, {"UTF-16LE", CS_UTF16LE}, {NULL, 0}};
    const char *wanted = manyan_string_value(charset, NULL), *path = manyan_string_value(file, NULL);
    int k = 0;
    for (; charsets[k].name; k++) {
        const char *x = charsets[k].name, *y = wanted;   /* Java's names are of either case */
        while (*x && toupper((unsigned char)*y) == *x) x++, y++;
        if (!*x && !*y) break;
    }
    if (!charsets[k].name) return NULL;
    manyan_io(call, path);
    char message[4096];
    FILE *f = fopen(path, "rb");
    int err = errno, cs = charsets[k].charset;
    unsigned char *bytes = NULL;
    size_t n = 0, cap = 0;
    while (f) {
        if (n == cap) {
            unsigned char *more = realloc(bytes, cap = cap ? 2 * cap : 4096);
            if (!more) break;
            bytes = more;
        }
        size_t got = fread(bytes + n, 1, cap - n, f);
        if (!got) {
            err = ferror(f) ? errno : 0;
            break;
        }
        n += got;
    }
    if (f) fclose(f);
    if (!f || err) {
        const char *is = err == ENOENT ? "java.nio.file.NoSuchFileException" : err == EACCES ? "java.nio.file.AccessDeniedException"
                       : "java.io.IOException";
        free(bytes);
        snprintf(message, sizeof message, "Deserialize error reading from the file: %s: %s", is,
                 err == ENOENT || err == EACCES ? path : strerror(err));
        return exec_record(1, "", 0, message);
    }
    size_t i = 0, out = 0;
    if (!strcmp(charsets[k].name, "UTF-16") && n >= 2) {   /* its byte order mark says which */
        if (bytes[0] == 0xFF && bytes[1] == 0xFE) cs = CS_UTF16LE, i = 2;
        else if (bytes[0] == 0xFE && bytes[1] == 0xFF) i = 2;
    }
    char *text = manyan_alloc(2 * n + 1);
    while (i < n) {
        long c;
        int took = decode_char(cs, bytes + i, n - i, &c);
        if (took < 0) {
            free(bytes);
            snprintf(message, sizeof message, "Deserialize error reading from the file: "
                     "java.nio.charset.MalformedInputException: Input length = %d", -took);
            return exec_record(1, "", 0, message);
        }
        i += (size_t)took;
        out += encode_utf8(text + out, c);
    }
    free(bytes);
    return exec_record(0, text, out, "");
}

/* Serialize(payload, file, [format |-> "TXT", charset |-> ..., openOptions |-> ...])
   writes the string payload to file, with Java's StandardOpenOptions; TLC
   leaves another format to the definition. */
static ManyanValue *serialize(ManyanCall *call, ManyanValue **a) {
    (void)a;
    ManyanValue *opts = manyan_arg(call, 2), *format = manyan_field(opts, "format");
    if (!format || manyan_kind(format) != MANYAN_STRING || strcmp(manyan_string_value(format, NULL), "TXT")) return NULL;
    ManyanValue *payload = manyan_arg(call, 0), *file = manyan_arg(call, 1);
    manyan_io(call, path_of(file));
    ManyanValue *options = manyan_field(opts, "openOptions"), *charset = manyan_field(opts, "charset");
    if (manyan_kind(payload) != MANYAN_STRING) return not_string("Serialize", payload);
    if (manyan_kind(file) != MANYAN_STRING) return not_string("Serialize", file);
    if (!charset) return no_charset("Serialize", opts);
    if (manyan_kind(charset) != MANYAN_STRING) return not_string("Serialize", charset);
    int ok = options && manyan_kind(options) == MANYAN_TUPLE;
    int flags = ok && manyan_size(options) ? 0 : O_WRONLY | O_CREAT | O_TRUNC;
    static const struct { const char *name; int flags; } open_options[] = {
        {"READ", 0}, {"WRITE", O_WRONLY}, {"APPEND", O_WRONLY | O_APPEND}, {"TRUNCATE_EXISTING", O_TRUNC},
        {"CREATE", O_CREAT}, {"CREATE_NEW", O_CREAT | O_EXCL}, {"DSYNC", O_DSYNC}, {"SYNC", O_SYNC}, {NULL, 0}};
    for (size_t i = 0; ok && i < manyan_size(options); i++) {
        ManyanValue *o = manyan_value(options, i);
        int k = 0;
        if (manyan_kind(o) != MANYAN_STRING) return not_string("Serialize", o);
        while (open_options[k].name && strcmp(open_options[k].name, manyan_string_value(o, NULL))) k++;
        if (!open_options[k].name) {
            char message[512];
            snprintf(message, sizeof message, "Serialize error writing to the file: java.lang.IllegalArgumentException: "
                     "No enum constant java.nio.file.StandardOpenOption.%s", manyan_string_value(o, NULL));
            return exec_record(1, "", 0, message);
        }
        flags |= open_options[k].flags;
    }
    if (!ok) return exec_record(1, "", 0, "Serialize error invalid parameters");
    size_t n;
    const char *text = manyan_string_value(payload, &n), *path = manyan_string_value(file, NULL);
    int fd = open(path, flags, 0644);
    int err = fd < 0 ? errno : 0;
    /* A write cut short says why at the next. */
    for (size_t at = 0; !err && at < n; ) {
        ssize_t took = write(fd, text + at, n - at);
        if (took > 0) at += (size_t)took;
        else err = took < 0 ? errno : ENOSPC;
    }
    if (fd >= 0) close(fd);
    if (!err) return exec_record(0, "Finish writing to the file with success!", 40, "");
    /* TLC's: Java's exception, which names the file where it cannot open it */
    const char *is = err == ENOENT ? "NoSuchFileException" : err == EACCES || err == EPERM ? "AccessDeniedException"
                   : err == EEXIST ? "FileAlreadyExistsException" : "FileSystemException";
    char message[4096];
    if (fd >= 0)
        snprintf(message, sizeof message, "Serialize error writing to the file: java.io.IOException: %s", strerror(err));
    else
        snprintf(message, sizeof message, "Serialize error writing to the file: java.nio.file.%s: %s%s%s", is, path,
                 strcmp(is, "FileSystemException") ? "" : ": ", strcmp(is, "FileSystemException") ? "" : strerror(err));
    return exec_record(1, "", 0, message);
}

/* ---------------------------------------------------------------- SequencesExt */

/* A finite set's elements in order. */
static ManyanValue *set_to_seq(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[0]);
    if (!s) manyan_throw(call, "Cannot invoke \"tlc2.value.impl.Value.normalize()\" because the return value of "
                               "\"tlc2.value.impl.Value.toSetEnum()\" is null");   /* TLC's Java exception */
    Values l = {0};
    for (size_t i = 0; i < manyan_size(s); i++) add(&l, manyan_element(s, i));
    ManyanValue *t = manyan_tuple(l.n, l.v);
    xfree(l.v);
    return t;
}

/* A function's fold, as Functions' FoldFunction: op(f[k], acc) for each k
   of its domain in TLC's order, from base. */
static ManyanValue *fold_function(ManyanCall *call, ManyanValue **a) {
    ManyanKind k = manyan_kind(a[2]);
    if (k != MANYAN_TUPLE && k != MANYAN_FUNCTION)
        manyan_fail(call, "The third argument of FoldFunction should be a function, but instead it is:\n%s", manyan_print(a[2]));
    ManyanValue *acc = a[1], *domain = manyan_std_infinite(a[2]);
    if (domain) manyan_fail(call, "The fourth argument of FoldFunctionOnSet should be a set, but instead it is:\n%s", manyan_print(domain));
    for (size_t i = 0; i < manyan_size(a[2]); i++) {
        ManyanValue *args[2] = {manyan_value(a[2], i), acc};
        acc = manyan_apply(call, a[0], 2, args);
    }
    return acc;
}

/* f[x], or TLC's error applying f outside its domain. */
static ManyanValue *apply_at(ManyanCall *call, ManyanValue *f, ManyanValue *x) {
    if (!strcmp(manyan_class(f), "FcnLambdaValue")) return manyan_std_at(f, x);
    size_t lo = 0, hi = manyan_size(f);   /* its keys in TLC's order: sorted */
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        ManyanValue *key = manyan_key(f, mid);
        int c = manyan_kind(key) == manyan_kind(x) ? manyan_compare(key, x) : (int)manyan_kind(key) - (int)manyan_kind(x);
        if (!c) return manyan_value(f, mid);
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    if (!strcmp(manyan_class(f), "TupleValue")) {
        if (manyan_kind(x) != MANYAN_INT) manyan_throw(call, "Attempted to access tuple at a non integral index: %s", manyan_print(x));
        manyan_throw(call, "Attempted to access index %lld of tuple\n%s\nwhich is out of bounds.", (long long)manyan_int_value(x),
                     manyan_print(f));
    }
    manyan_throw(call, "Attempted to apply function:\n%s\nto argument %s, which is not in the domain of the function.",
                manyan_print(f), manyan_print(x));
}

/* FoldFunctionOnSet(op, base, f, S): FoldFunction's on the keys in S. */
static ManyanValue *fold_function_on_set(ManyanCall *call, ManyanValue **a) {
    ManyanKind k = manyan_kind(a[2]);
    if (k != MANYAN_TUPLE && k != MANYAN_FUNCTION)
        manyan_fail(call, "The third argument of FoldFunctionOnSet should be a function, but instead it is:\n%s", manyan_print(a[2]));
    ManyanValue *keys = manyan_elements(a[3]), *acc = a[1];
    if (!keys) manyan_fail(call, "The fourth argument of FoldFunctionOnSet should be a set, but instead it is:\n%s", manyan_print(a[3]));
    for (size_t i = 0; i < manyan_size(keys); i++) {
        ManyanValue *args[2] = {apply_at(call, a[2], manyan_element(keys, i)), acc};
        acc = manyan_apply(call, a[0], 2, args);
    }
    return acc;
}

/* SelectInSeq(s, Test), SelectInSubSeq(s, from, to, Test) and their Last
   forms: the index of the first (last) element of s, from..to, Test
   holds for, or 0; with TLC's errors, whose words differ from one to
   another. */
static ManyanValue *select_in(ManyanCall *call, ManyanValue **a, const char *op, int sub, int last) {
    finite_tuple(call, a[0]);
    ManyanValue *s = to_tuple(a[0]), *test = a[sub ? 3 : 1];
    if (!s) manyan_fail(call, "The first argument of %s should be a sequence, but instead it is:\n%s", op, manyan_print(a[0]));
    int64_t n = (int64_t)manyan_size(s), from = 1, to = n;
    for (int i = 1; sub && i <= 2; i++) {
        const char *pos = i == 1 ? "second" : "third";
        if (manyan_kind(a[i]) != MANYAN_INT)
            manyan_fail(call, "The %s argument of %s should be a natural, but instead it is:\n%s", pos, op, manyan_print(a[i]));
    }
    if (sub) {
        from = manyan_int_value(a[1]), to = manyan_int_value(a[2]);
        if (from > to) return manyan_int(0);
        for (int i = 1; i <= 2; i++) {
            int64_t k = i == 1 ? from : to;
            if (k < 1 || k > n)
                manyan_fail(call, "The %s argument of %s must be in the domain of its first argument:\n%s\n, but instead it is\n%s",
                            i == 1 ? "second" : "third", op, manyan_print(a[0]), manyan_print(a[i]));
        }
    }
    for (int64_t k = last ? to : from; last ? k >= from : k <= to; k += last ? -1 : 1) {
        ManyanValue *x = manyan_value(s, (size_t)(k - 1)), *r = manyan_apply(call, test, 1, &x);
        if (manyan_kind(r) != MANYAN_BOOL)
            manyan_fail(call, "The %s argument of %s should be a boolean-valued %s, but instead it is:\n%s",
                        sub ? "fourth" : "third", op, last ? "function" : "operator", manyan_print(test));
        if (manyan_is_true(r)) return manyan_int(k);
    }
    return manyan_int(0);
}
static ManyanValue *select_in_seq(ManyanCall *call, ManyanValue **a) { return select_in(call, a, "SelectInSeq", 0, 0); }
static ManyanValue *select_in_sub_seq(ManyanCall *call, ManyanValue **a) { return select_in(call, a, "SelectInSubSeq", 1, 0); }
static ManyanValue *select_last_in_seq(ManyanCall *call, ManyanValue **a) { return select_in(call, a, "SelectLastInSeq", 0, 1); }
static ManyanValue *select_last_in_sub_seq(ManyanCall *call, ManyanValue **a) { return select_in(call, a, "SelectLastInSubSeq", 1, 1); }

/* BagsExt's FoldBag(op, base, B): op(acc, e) for each copy of each
   element e of B, in TLC's order, from base. */
static ManyanValue *fold_bag(ManyanCall *call, ManyanValue **a) {
    ManyanKind k = manyan_kind(a[2]);
    if (k != MANYAN_TUPLE && k != MANYAN_FUNCTION)
        manyan_fail(call, "The third argument of FoldBag should be a bag, but instead it is:\n%s", manyan_print(a[2]));
    finite_count(call, a[2]);
    ManyanValue *acc = a[1];
    for (size_t i = 0; i < manyan_size(a[2]); i++) {
        ManyanValue *e = manyan_key(a[2], i), *c = manyan_value(a[2], i);
        if (manyan_kind(c) != MANYAN_INT || manyan_int_value(c) <= 0)
            manyan_fail(call, "Applying FoldBag to the following value,\nwhich is not an element of Nat:\n%s (in: %s:>%s)",
                        manyan_print(c), manyan_print(e), manyan_print(c));
        for (int64_t j = 0; j < manyan_int_value(c); j++) {
            ManyanValue *args[2] = {acc, e};
            acc = manyan_apply(call, a[0], 2, args);
        }
    }
    return acc;
}

/* IsPrefix(s, t): of strings, or of sequences, element by element. */
static ManyanValue *is_prefix(ManyanCall *call, ManyanValue **a) {
    if (manyan_kind(a[0]) == MANYAN_STRING && manyan_kind(a[1]) == MANYAN_STRING) {
        size_t m, n;
        const char *s = manyan_string_value(a[0], &m), *t = manyan_string_value(a[1], &n);
        return manyan_bool(m <= n && !memcmp(s, t, m));
    }
    finite_tuple(call, a[0]), finite_tuple(call, a[1]);
    ManyanValue *s = to_tuple(a[0]), *t = to_tuple(a[1]);
    if (!s || !t) manyan_throw(call, "Cannot invoke \"tlc2.value.impl.TupleValue.size()\" because \"<local%d>\" is null", !s ? 2 : 3);
    if (manyan_size(s) > manyan_size(t)) return manyan_bool(0);
    for (size_t i = 0; i < manyan_size(s); i++) {
        if (!manyan_equal(manyan_value(s, i), manyan_value(t, i))) return manyan_bool(0);
    }
    return manyan_bool(1);
}

/* s as a sequence, or TLC's error that the argument of op (its pos one, if given) is not one. */
static ManyanValue *seq_arg(ManyanCall *call, ManyanValue *s, const char *pos, const char *op) {
    finite_tuple(call, s);
    ManyanValue *t = to_tuple(s);
    if (t) return t;
    if (pos) manyan_fail(call, "The %s argument of %s should be a sequence, but instead it is:\n%s", pos, op, manyan_print(s));
    manyan_fail(call, "The argument of %s should be a sequence, but instead it is:\n%s", op, manyan_print(s));
}

/* SetToSeqs(S): each ordering of S's elements. */
static ManyanValue *set_to_seqs(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[0]);
    if (!s) manyan_fail(call, "Applying SetToSeqs to the following value,\nwhich is not a finite set:\n%s", manyan_print(a[0]));
    size_t n = manyan_size(s);
    size_t *at = manyan_alloc(sizeof *at * (n + 1));
    ManyanValue **elems = manyan_alloc(sizeof *elems * (n + 1));
    Values out = {0};
    for (size_t i = 0; i < n; i++) at[i] = i;
    for (;;) {   /* the permutations in lexicographic order */
        for (size_t i = 0; i < n; i++) elems[i] = manyan_element(s, at[i]);
        add(&out, manyan_tuple(n, elems));
        size_t i = n;
        while (i > 1 && at[i - 2] > at[i - 1]) i--;
        if (i <= 1) break;
        size_t j = n - 1, t;
        while (at[j] < at[i - 2]) j--;
        t = at[i - 2], at[i - 2] = at[j], at[j] = t;
        for (size_t l = i - 1, r = n - 1; l < r; l++, r--) t = at[l], at[l] = at[r], at[r] = t;
    }
    ManyanValue *r = manyan_set(out.n, out.v);
    xfree(out.v);
    return r;
}

/* Contains(s, e): e is an element of s, by TLC's equals. */
static ManyanValue *contains(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = seq_arg(call, a[0], NULL, "Contains");
    for (size_t i = 0; i < manyan_size(s); i++) if (manyan_equal(manyan_value(s, i), a[1])) return manyan_bool(1);
    return manyan_bool(0);
}

/* LongestCommonPrefix(S), of strings or of sequences: of the first in
   TLC's order, the shortest, with each other. */
static ManyanValue *longest_common_prefix(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[0]);
    if (!s || !manyan_size(s))
        manyan_fail(call, "The argument of LongestCommonPrefix should be a non-empty set, but instead it is:\n%s", manyan_print(a[0]));
    ManyanValue *p = manyan_element(s, 0);
    int strings = manyan_kind(p) == MANYAN_STRING;
    const char *ps = NULL, *os = NULL;
    size_t upper = 0, len = 0;
    for (size_t i = 0; i < manyan_size(s); i++) {
        ManyanValue *o = manyan_element(s, i);
        if (strings ? manyan_kind(o) != MANYAN_STRING : !(o = to_tuple(o)))
            manyan_fail(call, "The argument of LongestCommonPrefix should be a sequence, but instead it is:\n%s", manyan_print(a[0]));
        if (strings) os = manyan_string_value(o, &len);
        else len = manyan_size(o);
        if (!i) {
            p = o, ps = os, upper = len;
            continue;
        }
        for (size_t k = 0; k < upper; k++)
            if (k >= len || (strings ? ps[k] != os[k] : !manyan_equal(manyan_value(p, k), manyan_value(o, k)))) {
                upper = k;
                if (!upper) i = manyan_size(s);   /* nothing in common: TLC looks no further */
            }
    }
    if (strings)   /* a character's bytes all or none, as TLC's UTF-16 units */
        while (upper && (ps[upper] & 0xC0) == 0x80) upper--;
    if (strings) return manyan_string(ps, upper);
    ManyanValue **elems = manyan_alloc(sizeof *elems * (upper + 1));
    for (size_t k = 0; k < upper; k++) elems[k] = manyan_value(p, k);
    return manyan_tuple(upper, elems);
}

/* FoldLeft(op, base, s) and FoldLeftDomain: op(acc, x) for each element x
   of s, or its index, from the first; FoldRight(op, s, base) and
   FoldRightDomain: op(x, acc), from the last. */
static ManyanValue *fold_seq(ManyanCall *call, ManyanValue **a, int right, int domain, const char *op) {
    ManyanValue *s = seq_arg(call, a[right ? 1 : 2], right ? "second" : "third", op), *acc = a[right ? 2 : 1];
    size_t n = manyan_size(s);
    for (size_t i = 0; i < n; i++) {
        size_t k = right ? n - 1 - i : i;
        ManyanValue *x = domain ? manyan_int((int64_t)k + 1) : manyan_value(s, k);
        ManyanValue *args[2] = {right ? x : acc, right ? acc : x};
        acc = manyan_apply(call, a[0], 2, args);
    }
    return acc;
}
static ManyanValue *fold_left(ManyanCall *call, ManyanValue **a) { return fold_seq(call, a, 0, 0, "FoldLeft"); }
static ManyanValue *fold_right(ManyanCall *call, ManyanValue **a) { return fold_seq(call, a, 1, 0, "FoldRight"); }
static ManyanValue *fold_left_domain(ManyanCall *call, ManyanValue **a) { return fold_seq(call, a, 0, 1, "FoldLeftDomain"); }
static ManyanValue *fold_right_domain(ManyanCall *call, ManyanValue **a) { return fold_seq(call, a, 1, 1, "FoldRightDomain"); }

/* ReplaceFirstSubSeq(r, s, t) and ReplaceAllSubSeqs of strings: t with
   its first s, or each from the left, replaced by r, as Java's
   StringUtils; an empty s is r before t, or before each character of t.
   Of other values, the definition's. */
static ManyanValue *replace_sub_seq(ManyanCall *call, int all) {
    ManyanValue *v[3];
    /* r last, and only for strings: the definition may give it back with its entries unevaluated */
    for (int i = 1; i < 4; i++) if (manyan_kind(v[i % 3] = manyan_arg(call, i % 3)) != MANYAN_STRING) return NULL;
    size_t nr, ns, nt, i = 0;
    const char *r = manyan_string_value(v[0], &nr), *s = manyan_string_value(v[1], &ns), *t = manyan_string_value(v[2], &nt);
    char *out = manyan_alloc(nr * (nt + 1) + nt + 1), *o = out;
    if (!ns) memcpy(o, r, nr), o += nr;
    while (i < nt)
        if (ns && i + ns <= nt && !memcmp(t + i, s, ns)) {
            memcpy(o, r, nr), o += nr, i += ns;
            if (!all) break;
        } else {
            if (!ns && all && i) memcpy(o, r, nr), o += nr;
            do *o++ = t[i++];
            while (i < nt && (t[i] & 0xC0) == 0x80);   /* a character whole */
        }
    memcpy(o, t + i, nt - i), o += nt - i;
    return manyan_string(out, (size_t)(o - out));
}
static ManyanValue *replace_first_sub_seq(ManyanCall *call, ManyanValue **a) { (void)a; return replace_sub_seq(call, 0); }
static ManyanValue *replace_all_sub_seqs(ManyanCall *call, ManyanValue **a) { (void)a; return replace_sub_seq(call, 1); }

/* RemoveFirst(s, e) and RemoveFirstMatch(s, Test): s without its first
   element equal to e, or that Test holds for. */
static ManyanValue *remove_first(ManyanCall *call, ManyanValue **a, int match) {
    const char *op = match ? "RemoveFirstMatch" : "RemoveFirst";
    ManyanValue *s = seq_arg(call, a[0], "first", op);
    size_t n = manyan_size(s), k = 0;
    ManyanValue **elems = manyan_alloc(sizeof *elems * (n + 1));
    int found = 0;
    for (size_t i = 0; i < n; i++) {
        ManyanValue *x = manyan_value(s, i), *b;
        if (!found && match) {
            if (manyan_kind(b = manyan_apply(call, a[1], 1, &x)) != MANYAN_BOOL)
                manyan_fail(call, "The second argument of %s should be a boolean-valued function, but instead it is:\n%s", op,
                            manyan_print(a[1]));
            if ((found = manyan_is_true(b))) continue;
        } else if (!found && (found = manyan_equal(x, a[1])))
            continue;
        elems[k++] = x;
    }
    return manyan_tuple(k, elems);
}
static ManyanValue *remove_first_elem(ManyanCall *call, ManyanValue **a) { return remove_first(call, a, 0); }
static ManyanValue *remove_first_match(ManyanCall *call, ManyanValue **a) { return remove_first(call, a, 1); }

/* Suffixes(s), <<>> among them. */
static ManyanValue *suffixes(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = seq_arg(call, a[0], NULL, "Suffixes");
    size_t n = manyan_size(s);
    ManyanValue **elems = manyan_alloc(sizeof *elems * (n + 1)), **out = manyan_alloc(sizeof *out * (n + 1));
    for (size_t i = 0; i < n; i++) elems[i] = manyan_value(s, i);
    for (size_t i = 0; i <= n; i++) out[i] = manyan_tuple(n - i, elems + i);
    return manyan_set(n + 1, out);
}

/* AllSubSeqs(s): s's elements at each set of its indices, in order. */
static ManyanValue *all_sub_seqs(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = seq_arg(call, a[0], NULL, "AllSubSeqs");
    size_t n = manyan_size(s);
    if (n > 30) manyan_throw(call, "Java heap space");   /* TLC's array of 2^n */
    ManyanValue **elems = manyan_alloc(sizeof *elems * (n + 1)), **out = manyan_alloc(sizeof *out << n);
    for (size_t i = 0; i < (size_t)1 << n; i++) {
        size_t k = 0;
        for (size_t j = 0; j < n; j++) if (i >> j & 1) elems[k++] = manyan_value(s, j);
        out[i] = manyan_tuple(k, elems);
    }
    return manyan_set((size_t)1 << n, out);
}

/* ---------------------------------------------------------------- FiniteSetsExt */

/* FoldSet(op, base, S): op(x, acc) for each element x of S in TLC's order, from base. */
static ManyanValue *fold_set(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[2]), *acc = a[1];
    if (!s) manyan_fail(call, "Attempted to enumerate a set that is not enumerable:\n%s", manyan_print(a[2]));
    for (size_t i = 0; i < manyan_size(s); i++) {
        ManyanValue *args[2] = {manyan_element(s, i), acc};
        acc = manyan_apply(call, a[0], 2, args);
    }
    return acc;
}

/* Whether clock a happened before clock b: an entry one lacks is 0. Their
   keys come sorted. */
static int clock_before(ManyanValue *a, ManyanValue *b) {
    size_t i = 0, j = 0, n = manyan_size(a), m = manyan_size(b);
    int less = 0;
    while (i < n || j < m) {
        int c = i == n ? 1 : j == m ? -1 : manyan_compare(manyan_key(a, i), manyan_key(b, j));
        int64_t x = c <= 0 ? manyan_int_value(manyan_value(a, i++)) : 0;
        int64_t y = c >= 0 ? manyan_int_value(manyan_value(b, j++)) : 0;
        if (x > y) return 0;
        less |= x < y;
    }
    return less;
}

/* VectorClocks' CausalOrder(log, clock, node, domain): each time the least
   event, in TLC's order of values, whose causes are placed, which is what the
   definition's CHOOSE gives. It fails where TLC's Java does: a host of two
   events and one without its own entry, or a clock naming events the log does not have. */
static ManyanValue *causal_order(ManyanCall *call, ManyanValue **a) {
    ManyanValue *log = a[0];
    int seq = manyan_kind(log) == MANYAN_TUPLE || manyan_kind(log) == MANYAN_FUNCTION;
    size_t n = seq ? manyan_size(log) : 0;
    for (size_t i = 0; seq && i < n; i++)   /* a function on 1..n, its keys sorted */
        seq = manyan_kind(manyan_key(log, i)) == MANYAN_INT && manyan_int_value(manyan_key(log, i)) == (int64_t)i + 1;
    if (!seq) manyan_fail(call, "The first argument of CausalOrder should be a sequence, but instead it is:\n%s", manyan_print(log));
    ManyanValue **event = manyan_alloc(n * sizeof *event), **host = manyan_alloc(n * sizeof *host),
                **clock = manyan_alloc(n * sizeof *clock), **out = manyan_alloc(n * sizeof *out);
    for (size_t i = 0; i < n; i++) {
        event[i] = manyan_value(log, i);
        host[i] = manyan_apply(call, a[2], 1, &event[i]);
        clock[i] = manyan_apply(call, a[1], 1, &event[i]);
    }
    for (size_t i = 0; i < n; i++) {
        ManyanKind k = manyan_kind(clock[i]);
        if (k != MANYAN_FUNCTION && k != MANYAN_TUPLE)
            manyan_fail(call, "CausalOrder: a clock should be a function, but instead it is:\n%s", manyan_print(clock[i]));
        ManyanValue *keys = manyan_elements(manyan_apply(call, a[3], 1, &clock[i]));
        if (!keys) manyan_fail(call, "CausalOrder: the domain of this clock is not a set:\n%s", manyan_print(clock[i]));
        int own = 0;
        for (size_t j = 0; j < manyan_size(clock[i]); j++) {
            ManyanValue *h = manyan_key(clock[i], j), *t = manyan_value(clock[i], j);
            if (manyan_kind(t) != MANYAN_INT)
                manyan_fail(call, "CausalOrder: a clock's entries should be integers, but this one is not:\n%s", manyan_print(clock[i]));
            own |= manyan_equal(h, host[i]);
        }
        size_t same = 0;   /* TLC reads a host's own entries only to sort two or more */
        for (size_t e = 0; !own && e < n; e++) same += (size_t)manyan_equal(host[i], host[e]);
        if (same > 1) manyan_fail(call, "CausalOrder: this clock has no entry for its event's host:\n%s", manyan_print(clock[i]));
        for (size_t d = 0; d < manyan_size(keys); d++) {
            ManyanValue *h = manyan_element(keys, d);
            int64_t events = 0, time = 0;
            for (size_t e = 0; e < n; e++) events += manyan_equal(h, host[e]);
            for (size_t j = 0; j < manyan_size(clock[i]); j++)
                if (manyan_equal(h, manyan_key(clock[i], j))) time = manyan_int_value(manyan_value(clock[i], j));
            if (!events || (time > events && !manyan_equal(h, host[i])))
                manyan_fail(call, "CausalOrder: the log lacks events this clock names:\n%s", manyan_print(clock[i]));
        }
    }
    size_t *waits = manyan_alloc(n * sizeof *waits);   /* causes not placed; n once placed */
    char *before = manyan_alloc(n * n);
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++)
            if (clock_before(clock[i], clock[j])) before[i * n + j] = 1, waits[j]++;
    for (size_t k = 0; k < n; k++) {
        size_t next = n;
        for (size_t i = 0; i < n; i++)
            if (!waits[i] && (next == n || manyan_compare(event[i], event[next]) < 0)) next = i;
        out[k] = event[next];
        waits[next] = n;
        for (size_t j = 0; j < n; j++) waits[j] -= (size_t)before[next * n + j];
    }
    return manyan_tuple(n, out);
}

/* Quantify(S, P): how many elements of S P holds for. */
static ManyanValue *quantify(ManyanCall *call, ManyanValue **a) {
    ManyanValue *s = manyan_elements(a[0]);
    if (!s) manyan_fail(call, "The first argument of Quantify should be a set, but instead it is:\n%s", manyan_print(a[0]));
    int64_t n = 0;
    for (size_t i = 0; i < manyan_size(s); i++) {
        ManyanValue *x = manyan_element(s, i), *b = manyan_apply(call, a[1], 1, &x);
        if (manyan_kind(b) != MANYAN_BOOL)
            manyan_fail(call, "The second argument of Quantify should be a boolean-valued operator, but instead it is:\n%s",
                        manyan_print(a[1]));
        n += manyan_is_true(b);
    }
    return manyan_int(n);
}

/* ---------------------------------------------------------------- Functions */

static int is_function(ManyanValue *f) { return manyan_kind(f) == MANYAN_TUPLE || manyan_kind(f) == MANYAN_FUNCTION; }

ManyanValue *manyan_record_set_fields(ManyanValue *);   /* manyan.c's */

/* SVG's NodesOfDirectedMultiGraph(nodes, edges, options): TLC lays the
   graph out with a Java library, which Manyan has not; it gives TLC's
   error for options without the view's size, and the empty function for no
   nodes. */
static ManyanValue *directed_multi_graph(ManyanCall *call, ManyanValue **a) {
    ManyanValue *nodes = manyan_elements(a[0]);
    if (!nodes) manyan_fail(call, "Nodes must be a set. Value given is:\n%s", manyan_print(a[0]));
    static const char *const view[] = {"view_width", "view_height"};
    for (int i = 0; i < 2; i++)
        if (!manyan_field(a[2], view[i]))
            manyan_throw(call, "Attempted to access nonexistent field '%s' of record\n%s", view[i], manyan_size(a[2]) ? manyan_print(a[2]) : "[]");   /* TLC's empty record */
    if (manyan_size(nodes)) manyan_fail(call, "Manyan cannot lay out a graph, as NodesOfDirectedMultiGraph asks.");
    return manyan_tuple(0, NULL);
}

/* IsInjective(f): no two of its values equal. */
static ManyanValue *is_injective(ManyanCall *call, ManyanValue **a) {
    ManyanValue *f = manyan_record_set_fields(a[0]);   /* as TLC, a set of records' sets by field */
    if (!f) f = a[0];
    if (!is_function(f))
        manyan_fail(call, "The argument of IsInjective should be a function, but instead it is:\n%s", manyan_print(f));
    finite_tuple(call, f);
    for (size_t i = 0; i < manyan_size(f); i++)
        for (size_t j = i + 1; j < manyan_size(f); j++)
            if (manyan_equal(manyan_value(f, i), manyan_value(f, j))) return manyan_bool(0);
    return manyan_bool(1);
}

typedef struct { ManyanValue *value; size_t key; } Entry;

static int by_value(const void *x, const void *y) {   /* stable, as Java's sort of objects */
    const Entry *e = x, *f = y;
    int c = manyan_compare(e->value, f->value);
    return c ? c : (e->key > f->key) - (e->key < f->key);
}

/* AntiFunction(f): each value of f to the first key, in TLC's order, f has it at. */
static ManyanValue *anti_function(ManyanCall *call, ManyanValue **a) {
    ManyanValue *f = a[0];
    if (!is_function(f))
        manyan_fail(call, "The argument of AntiFunction should be a functions, but instead it is:\n%s", manyan_print(f));
    finite_count(call, f);
    size_t n = manyan_size(f), m = 0;
    Entry *e = manyan_alloc(sizeof *e * (n + 1));
    ManyanValue **keys = manyan_alloc(sizeof *keys * (n + 1)), **vals = manyan_alloc(sizeof *vals * (n + 1));
    for (size_t i = 0; i < n; i++) e[i] = (Entry){manyan_value(f, i), i};
    qsort(e, n, sizeof *e, by_value);
    for (size_t i = 0; i < n; i++)
        if (!m || !manyan_equal(e[i].value, keys[m - 1])) keys[m] = e[i].value, vals[m++] = manyan_key(f, e[i].key);
    return manyan_function(m, keys, vals);
}

/* ---------------------------------------------------------------- Combinatorics */

/* choose(n, k): n choose k, 0 for k > n. */
static ManyanValue *choose(ManyanCall *call, ManyanValue **a) {
    for (int i = 0; i < 2; i++)
        if (manyan_kind(a[i]) != MANYAN_INT || manyan_int_value(a[i]) < 0)
            manyan_fail(call, "The %s argument of choose should be a natural number, but instead it is:\n%s", i ? "second" : "first",
                        manyan_print(a[i]));
    int64_t n = manyan_int_value(a[0]), k = manyan_int_value(a[1]), r = 1;
    if (k > n) return manyan_int(0);
    for (int64_t i = 0; i < (k < n - k ? k : n - k); i++)   /* C(n, i + 1), at most the last */
        if ((r = r * (n - i) / (i + 1)) > 2147483647)
            manyan_fail(call, "Overflow when computing %lldchoose%lld", (long long)n, (long long)k);
    return manyan_int(r);
}

/* ---------------------------------------------------------------- Bitwise */

/* And(x, y, n, m), Or and Xor of x and y, as Java's ints; Not(x) of the
   bits up to x's highest; shiftR(n, pos) shifting zeros in. */
static uint32_t bits(ManyanValue *v) { return (uint32_t)manyan_int_value(v); }
static ManyanValue *int32(uint32_t x) { return manyan_int((int32_t)x); }
static ManyanValue *bit_and(ManyanCall *call, ManyanValue **a) { (void)call; return int32(bits(a[0]) & bits(a[1])); }
static ManyanValue *bit_or(ManyanCall *call, ManyanValue **a) { (void)call; return int32(bits(a[0]) | bits(a[1])); }
static ManyanValue *bit_xor(ManyanCall *call, ManyanValue **a) { (void)call; return int32(bits(a[0]) ^ bits(a[1])); }
static ManyanValue *shift_r(ManyanCall *call, ManyanValue **a) { (void)call; return int32(bits(a[0]) >> (bits(a[1]) & 31)); }
static ManyanValue *bit_not(ManyanCall *call, ManyanValue **a) {
    (void)call;
    uint32_t x = bits(a[0]), width = 0;
    while (width < 32 && x >> width) width++;
    return int32(width == 32 ? 0 : ~x & ((1u << width) - 1));   /* a negative x: none */
}

/* ---------------------------------------------------------------- SVG */

/* An element [name, attrs, children, innerText] as its markup. */
typedef struct { char *s; size_t n; } Text;

static void put(Text *t, const char *s, size_t n) {
    t->s = xrealloc(t->s, t->n + n + 1);
    memcpy(t->s + t->n, s, n);
    t->s[t->n += n] = 0;
}
static void puts_(Text *t, const char *s) { put(t, s, strlen(s)); }

static void svg_markup(ManyanCall *call, Text *t, ManyanValue *elem, int depth) {
    if (depth > 1000) manyan_fail(call, "SVG nesting too deep.");
    ManyanValue *name = manyan_field(elem, "name"), *attrs = manyan_field(elem, "attrs");
    ManyanValue *children = manyan_field(elem, "children"), *text = manyan_field(elem, "innerText");
    if (!name || manyan_kind(name) != MANYAN_STRING || !attrs || !children || !text || manyan_kind(text) != MANYAN_STRING
        || (manyan_kind(attrs) != MANYAN_FUNCTION && manyan_kind(attrs) != MANYAN_TUPLE)
        || (manyan_kind(children) != MANYAN_FUNCTION && manyan_kind(children) != MANYAN_TUPLE))
        manyan_fail(call, "An SVG element must be a record of name, attrs, children and innerText:\n%s", manyan_print(elem));
    puts_(t, "<"), puts_(t, manyan_string_value(name, NULL));
    for (size_t i = 0; manyan_kind(attrs) == MANYAN_FUNCTION && i < manyan_size(attrs); i++) {
        ManyanValue *k = manyan_key(attrs, i), *v = manyan_value(attrs, i);
        if (manyan_kind(k) != MANYAN_STRING || manyan_kind(v) != MANYAN_STRING) manyan_fail(call, "An SVG attribute must be a string:\n%s", manyan_print(attrs));
        puts_(t, " ");
        for (const char *c = manyan_string_value(k, NULL); *c; c++) put(t, *c == '_' ? "-" : c, 1);
        puts_(t, "='"), puts_(t, manyan_string_value(v, NULL)), puts_(t, "'");
    }
    puts_(t, ">");
    for (const char *c = manyan_string_value(text, NULL); *c; c++) {   /* a tuple <<1, 2>> in the text */
        if (!strncmp(c, "<<", 2)) puts_(t, "&lt;&lt;"), c++;
        else if (!strncmp(c, ">>", 2)) puts_(t, "&gt;&gt;"), c++;
        else put(t, c, 1);
    }
    for (size_t i = 0; i < manyan_size(children); i++) svg_markup(call, t, manyan_value(children, i), depth + 1);
    puts_(t, "</"), puts_(t, manyan_string_value(name, NULL)), puts_(t, ">");
}

static ManyanValue *svg_elem_to_string(ManyanCall *call, ManyanValue **a) {
    Text t = {0};
    svg_markup(call, &t, a[0], 0);
    ManyanValue *v = manyan_string(t.s ? t.s : "", t.n);
    xfree(t.s);
    return v;
}

/* Java's double to int: NaN 0, out of range the nearest int. */
static int64_t java_d2i(double d) { return d != d ? 0 : d >= 2147483647.0 ? INT32_MAX : d <= -2147483648.0 ? INT32_MIN : (int64_t)d; }

/* NodeOfRingNetwork(cx, cy, r, n, m): node n's place on a ring of m about (cx, cy). */
static ManyanValue *ring_network(ManyanCall *call, ManyanValue **a) {
    (void)call;
    double angle = 6.283185307179586 / (double)manyan_int_value(a[4]) * (double)manyan_int_value(a[3]), r = (double)manyan_int_value(a[2]);
    ManyanValue *names[] = {str("x"), str("y")};
    ManyanValue *at[] = {manyan_int(java_d2i((double)manyan_int_value(a[0]) + r * cos(angle))),
                      manyan_int(java_d2i((double)manyan_int_value(a[1]) + r * sin(angle)))};
    return manyan_record(2, names, at);
}

/* SVG's PointOnLine(from, to, segment): in doubles, as TLC's Java, then
   toward zero. */
static ManyanValue *point_on_line(ManyanCall *call, ManyanValue **a) {
    static const char *const fields[] = {"x", "y"};
    double segment = (double)manyan_int_value(a[2]);
    ManyanValue *names[2], *at[2];
    for (int i = 0; i < 2; i++) {
        ManyanValue *from = manyan_field(a[0], fields[i]), *to = manyan_field(a[1], fields[i]);
        if (!from || !to) manyan_throw(call, "null");
        int32_t f = (int32_t)manyan_int_value(from), t = (int32_t)manyan_int_value(to);
        names[i] = str(fields[i]);
        at[i] = manyan_int(java_d2i(f + (int32_t)((uint32_t)t - (uint32_t)f) / segment));
    }
    return manyan_record(2, names, at);
}

/* ---------------------------------------------------------------- DyadicRationals */

/* Reduce(p): p's num and den divided by their greatest common divisor, as
   TLC's Java: the definition's CHOOSE fails on a num of zero or less. */
static ManyanValue *dyadic_reduce(ManyanCall *call, ManyanValue **a) {
    if (!is_record(a[0])) manyan_fail(call, "The argument of Half should be a record, but instead it is:\n%s", manyan_print(a[0]));
    ManyanValue *den = manyan_field(a[0], "den"), *num = manyan_field(a[0], "num");
    if (!den || !num) manyan_throw(call, "null");
    int64_t d = manyan_int_value(den), n = manyan_int_value(num), g = n < 0 ? -n : n;
    for (int64_t r = d < 0 ? -d : d; r;) {
        int64_t next = g % r;
        g = r, r = next;
    }
    if (g == 1) return a[0];
    if (g == INT64_C(1) << 31)   /* n and d are each -2^31 or 0 */
        manyan_throw(call, "overflow: gcd(%s, %s) is 2^31", n ? "-2,147,483,648" : "0", d ? "-2,147,483,648" : "0");
    if (!g) manyan_throw(call, "/ by zero");
    ManyanValue *names[] = {str("den"), str("num")}, *values[] = {manyan_int(d / g), manyan_int(n / g)};
    return manyan_record(2, names, values);
}

/* ---------------------------------------------------------------- Json */

/* JSON text as Json's getValue makes it a value: an array a tuple, an
   object a record, a number Gson's getAsInt, true, false and strings
   themselves; null is no value. */
typedef struct { ManyanCall *call; const char *p, *end; int depth; } Json;

static void json_space(Json *j) {
    while (j->p < j->end && (*j->p == ' ' || *j->p == '\t' || *j->p == '\r' || *j->p == '\n')) j->p++;
}

static _Noreturn void json_bad(Json *j) {
    manyan_throw(j->call, "com.google.gson.JsonSyntaxException: malformed JSON at %.20s", j->p < j->end ? j->p : "end of input");
}

static void json_expect(Json *j, char c) {
    json_space(j);
    if (j->p == j->end || *j->p != c) json_bad(j);
    j->p++;
}

/* The UTF-8 of code point u, at t. */
static void utf8(Text *t, unsigned u) {
    char b[4];
    size_t n = u < 0x80 ? 1 : u < 0x800 ? 2 : u < 0x10000 ? 3 : 4;
    if (n == 1) b[0] = (char)u;
    else {
        for (size_t i = n - 1; i > 0; i--) b[i] = (char)(0x80 | (u & 0x3f)), u >>= 6;
        b[0] = (char)(((0xf00 >> n) & 0xff) | u);
    }
    put(t, b, n);
}

static unsigned json_hex4(Json *j) {
    unsigned u = 0;
    for (int i = 0; i < 4; i++, j->p++) {
        char c = j->p < j->end ? *j->p : 0;
        int d = c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1;
        if (d < 0) json_bad(j);
        u = u * 16 + (unsigned)d;
    }
    return u;
}

static ManyanValue *json_string(Json *j) {
    json_expect(j, '"');
    Text t = {0};
    put(&t, "", 0);
    while (j->p < j->end && *j->p != '"') {
        if (*j->p != '\\') { put(&t, j->p++, 1); continue; }
        if (++j->p == j->end) json_bad(j);
        char c = *j->p++;
        switch (c) {
        case '"': case '\\': case '/': put(&t, &c, 1); break;
        case 'b': put(&t, "\b", 1); break;
        case 'f': put(&t, "\f", 1); break;
        case 'n': put(&t, "\n", 1); break;
        case 'r': put(&t, "\r", 1); break;
        case 't': put(&t, "\t", 1); break;
        case 'u': {
            unsigned u = json_hex4(j);
            if (u >= 0xd800 && u < 0xdc00 && j->end - j->p >= 6 && j->p[0] == '\\' && j->p[1] == 'u') {   /* a surrogate pair */
                const char *save = j->p;
                j->p += 2;
                unsigned lo = json_hex4(j);
                if (lo >= 0xdc00 && lo < 0xe000) u = 0x10000 + ((u - 0xd800) << 10) + (lo - 0xdc00);
                else j->p = save;
            }
            utf8(&t, u);
            break;
        }
        default: json_bad(j);
        }
    }
    if (j->p == j->end) json_bad(j);
    j->p++;
    ManyanValue *v = manyan_string(t.s, t.n);
    xfree(t.s);
    return v;
}

/* Gson's getAsInt of a JSON number, Java's BigDecimal(text).intValue():
   the low 32 bits of its integer part, the fraction cut off. */
static uint32_t json_low_bits(const char *t) {
    int neg = *t == '-';
    t += neg || *t == '+';
    const char *e = t + strcspn(t, "eE");
    long long exp = *e ? strtoll(e + 1, NULL, 10) : 0, cap = 1LL << 40;
    long long point = (long long)strcspn(t, ".eE") + (exp < -cap ? -cap : exp > cap ? cap : exp), k = 0;   /* digits before it */
    uint32_t v = 0;
    for (const char *p = t; p < e && k < point; p++)
        if (*p != '.') v = v * 10 + (uint32_t)(*p - '0'), k++;
    for (; k < point && v; k++) v *= 10;   /* 10^32 is 0 mod 2^32: it ends */
    return neg ? 0u - v : v;
}

static ManyanValue *json_value(Json *j) {
    json_space(j);
    if (j->p == j->end) json_bad(j);
    if (*j->p == '"') return json_string(j);
    if (*j->p == '[' || *j->p == '{') {
        if (++j->depth > 1000) json_bad(j);
        int object = *j->p++ == '{';
        Values keys = {0}, values = {0};
        json_space(j);
        if (j->p < j->end && *j->p == (object ? '}' : ']')) j->p++;
        else for (;;) {
            if (object) {   /* Gson keeps a key's last value */
                ManyanValue *k = json_string(j);
                json_expect(j, ':');
                size_t i = 0;
                while (i < keys.n && manyan_compare(keys.v[i], k)) i++;
                if (i == keys.n) add(&keys, k), add(&values, NULL);
                values.v[i] = json_value(j);
            } else {
                add(&values, json_value(j));
            }
            json_space(j);
            if (j->p < j->end && *j->p == ',') { j->p++; continue; }
            json_expect(j, object ? '}' : ']');
            break;
        }
        j->depth--;
        ManyanValue *v = object ? manyan_record(keys.n, keys.v, values.v) : manyan_tuple(values.n, values.v);
        xfree(keys.v), xfree(values.v);
        return v;
    }
    const char *word = j->p;
    while (j->p < j->end && *j->p && !strchr(" \t\r\n,]}", *j->p)) j->p++;
    size_t n = (size_t)(j->p - word);
    if (n == 4 && !strncmp(word, "true", 4)) return manyan_bool(1);
    if (n == 5 && !strncmp(word, "false", 5)) return manyan_bool(0);
    if (n == 4 && !strncmp(word, "null", 4))
        manyan_throw(j->call, "java.io.IOException: Cannot convert value: unsupported JSON value null");
    char number[64], *end;
    if (n == 0 || n >= sizeof number) json_bad(j);
    memcpy(number, word, n), number[n] = 0;
    errno = 0;
    strtod(number, &end);
    if (*end) { j->p = word; json_bad(j); }
    return manyan_int((int32_t)json_low_bits(number));
}

/* The file at path, or TLC's error that it cannot be read. */
static char *json_file(ManyanCall *call, ManyanValue *path, size_t *n) {
    const char *name = manyan_string_value(path, NULL);
    FILE *f = fopen(name, "rb");
    if (!f) manyan_throw(call, "%s (%s)", name, strerror(errno));
    Text t = {0};
    put(&t, "", 0);
    char chunk[1 << 16];
    for (size_t got; (got = fread(chunk, 1, sizeof chunk, f)) > 0;) put(&t, chunk, got);
    fclose(f);
    *n = t.n;
    return t.s;
}

static ManyanValue *json_deserialize(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[0]));
    size_t n;
    char *text = json_file(call, a[0], &n);
    Json j = {call, text, text + n, 0};
    ManyanValue *v = json_value(&j);
    json_space(&j);
    if (j.p != j.end) json_bad(&j);
    xfree(text);
    return v;
}

/* Each line not blank a value: ndJSON. */
static ManyanValue *nd_json_deserialize(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[0]));
    size_t n;
    char *text = json_file(call, a[0], &n);
    Values lines = {0};
    for (const char *p = text, *end = text + n; p < end;) {
        const char *eol = memchr(p, '\n', (size_t)(end - p));
        Json j = {call, p, eol ? eol : end, 0};
        json_space(&j);
        if (j.p < j.end) {
            add(&lines, json_value(&j));
            json_space(&j);
            if (j.p != j.end) json_bad(&j);
        }
        p = eol ? eol + 1 : end;
    }
    ManyanValue *v = manyan_tuple(lines.n, lines.v);
    xfree(lines.v), xfree(text);
    return v;
}

/* A value as Json's getNode writes it, with Gson: a record an object, a
   tuple, a set or a function on 1..n an array, another function an object
   keyed by its keys, strings themselves and the others as TLC prints
   them; a model value its name. */
static void json_node(ManyanCall *call, Text *t, ManyanValue *v);

static _Noreturn void json_unsupported(ManyanCall *call, ManyanValue *v) {
    manyan_throw(call, "Cannot convert value: unsupported value type tlc2.value.impl.%s", manyan_class(v));
}

static void json_quote(Text *t, const char *s, size_t n) {
    put(t, "\"", 1);
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        const char *e = c == '"' ? "\\\"" : c == '\\' ? "\\\\" : c == '\t' ? "\\t" : c == '\b' ? "\\b"
                      : c == '\n' ? "\\n" : c == '\r' ? "\\r" : c == '\f' ? "\\f" : NULL;
        char u[8];
        if (!e && c < 0x20) snprintf(u, sizeof u, "\\u%04x", c), e = u;
        if (!e && c == 0xe2 && i + 2 < n && (unsigned char)s[i + 1] == 0x80 && ((unsigned char)s[i + 2] | 1) == 0xa9)   /* U+2028, U+2029 */
            snprintf(u, sizeof u, "\\u%04x", 0x2000 + ((unsigned char)s[i + 2] & 0x3f)), e = u, i += 2;
        if (e) puts_(t, e);
        else put(t, (const char *)&c, 1);
    }
    put(t, "\"", 1);
}

static int json_sequence(ManyanValue *f) {   /* isValidSequence: its domain 1..n */
    for (size_t i = 0; i < manyan_size(f); i++)
        if (manyan_kind(manyan_key(f, i)) != MANYAN_INT || manyan_int_value(manyan_key(f, i)) != (int64_t)i + 1) return 0;
    return 1;
}

static int is_class(ManyanValue *v, const char *c) { return !strcmp(manyan_class(v), c); }
static int is_fcn(ManyanValue *v) { return is_class(v, "FcnRcdValue") || is_class(v, "FcnLambdaValue"); }

static void json_values(ManyanCall *call, Text *t, ManyanValue *v, int set) {
    ManyanValue *elems = set ? manyan_elements(v) : v;
    size_t n = manyan_size(elems);
    put(t, "[", 1);
    for (size_t i = 0; i < n; i++) {
        if (i) put(t, ",", 1);
        json_node(call, t, set ? manyan_element(elems, i) : manyan_value(v, i));
    }
    put(t, "]", 1);
}

/* An object of v's keys, the key i of a tuple's element i (Gson keeps a
   key's place and its last value). */
static void json_fields(ManyanCall *call, Text *t, ManyanValue *v) {
    size_t n = manyan_size(v), m = 0;
    Text *keys = xcalloc(n + 1, sizeof *keys), *values = xcalloc(n + 1, sizeof *values);
    /* TLC puts a function's keys in order only where all are integers. */
    int ints = manyan_kind(v) != MANYAN_TUPLE;
    for (size_t i = 0; ints && i < n; i++) ints = manyan_kind(manyan_key(v, i)) == MANYAN_INT;
    for (size_t i = 0; i < n; i++) {
        Text key = {0}, value = {0};
        size_t at = ints || manyan_kind(v) == MANYAN_TUPLE ? i : manyan_kept(v, i);
        ManyanValue *k = manyan_kind(v) == MANYAN_TUPLE ? NULL : manyan_key(v, at);
        size_t len;
        char index[24];
        snprintf(index, sizeof index, "%zu", i);
        const char *name = !k ? index : manyan_kind(k) == MANYAN_STRING ? manyan_string_value(k, &len) : manyan_to_string(k);
        json_quote(&key, name, k && manyan_kind(k) == MANYAN_STRING ? len : strlen(name));
        json_node(call, &value, manyan_value(v, at));
        size_t j = 0;
        while (j < m && strcmp(keys[j].s, key.s)) j++;
        if (j < m) xfree(key.s), xfree(values[j].s), values[j] = value;
        else keys[m] = key, values[m++] = value;
    }
    put(t, "{", 1);
    for (size_t j = 0; j < m; j++) {
        if (j) put(t, ",", 1);
        put(t, keys[j].s, keys[j].n), put(t, ":", 1), put(t, values[j].s, values[j].n);
        xfree(keys[j].s), xfree(values[j].s);
    }
    put(t, "}", 1);
    xfree(keys), xfree(values);
}

static void json_fcn(ManyanCall *call, Text *t, ManyanValue *v) {   /* getObjectNode(FcnRcdValue) */
    if (json_sequence(v)) json_values(call, t, v, 0);
    else json_fields(call, t, v);
}

static void json_node(ManyanCall *call, Text *t, ManyanValue *v) {
    size_t len;
    const char *s;
    char number[24];
    if (is_class(v, "RecordValue")) json_fields(call, t, v);
    else if (is_class(v, "TupleValue")) json_values(call, t, v, 0);
    else if (manyan_kind(v) == MANYAN_STRING) s = manyan_string_value(v, &len), json_quote(t, s, len);
    else if (manyan_kind(v) == MANYAN_MODEL) json_quote(t, manyan_print(v), strlen(manyan_print(v)));
    else if (manyan_kind(v) == MANYAN_INT) snprintf(number, sizeof number, "%lld", (long long)manyan_int_value(v)), puts_(t, number);
    else if (manyan_kind(v) == MANYAN_BOOL) puts_(t, manyan_is_true(v) ? "true" : "false");
    else if (is_fcn(v)) json_fcn(call, t, v);
    else if (manyan_elements(v)) json_values(call, t, v, 1);
    else json_unsupported(call, v);
}

/* Fails as json_node would on v, before any text is made: a native's
   failure frees none of it. */
static void json_check(ManyanCall *call, ManyanValue *v) {
    finite_count(call, v);
    int k = manyan_kind(v), fields = is_class(v, "RecordValue") || (is_fcn(v) && !json_sequence(v));
    if (!fields && !is_class(v, "TupleValue") && (k == MANYAN_STRING || k == MANYAN_MODEL || k == MANYAN_INT || k == MANYAN_BOOL)) return;
    ManyanValue *elems = fields || is_class(v, "TupleValue") || is_fcn(v) ? NULL : manyan_elements(v);
    if (!elems && !fields && !is_class(v, "TupleValue") && !is_fcn(v)) json_unsupported(call, v);
    for (size_t i = 0, n = manyan_size(elems ? elems : v); i < n; i++)
        json_check(call, elems ? manyan_element(elems, i) : manyan_value(v, fields ? manyan_kept(v, i) : i));
}

static ManyanValue *json_result(Text *t) {
    ManyanValue *v = manyan_string(t->s ? t->s : "", t->n);
    xfree(t->s);
    return v;
}

static ManyanValue *to_json(ManyanCall *call, ManyanValue **a) {
    Text t = {0};
    json_check(call, a[0]);
    json_node(call, &t, a[0]);
    return json_result(&t);
}

static ManyanValue *to_json_array(ManyanCall *call, ManyanValue **a) {   /* getArrayNode */
    Text t = {0};
    ManyanValue *v = a[0];
    if (!is_class(v, "TupleValue") && !is_fcn(v) && !(manyan_kind(v) == MANYAN_SET && manyan_elements(v))) json_unsupported(call, v);
    json_check(call, v);
    if (is_class(v, "TupleValue")) json_values(call, &t, v, 0);
    else if (is_fcn(v)) json_sequence(v) ? json_values(call, &t, v, 0) : json_fields(call, &t, v);
    else json_values(call, &t, v, 1);
    return json_result(&t);
}

static ManyanValue *to_json_object(ManyanCall *call, ManyanValue **a) {   /* getObjectNode */
    Text t = {0};
    ManyanValue *v = a[0];
    if (!is_class(v, "RecordValue") && !is_class(v, "TupleValue") && !is_fcn(v)) json_unsupported(call, v);
    json_check(call, v);
    if (is_fcn(v)) json_fcn(call, &t, v);
    else json_fields(call, &t, v);
    return json_result(&t);
}

/* Writes text to the file at path, its directories made. */
static void json_write(ManyanCall *call, ManyanValue *path, Text *t) {
    const char *name = manyan_string_value(path, NULL);
    char *dir = strdup(name);
    if (*dir)
        for (char *p = strchr(dir + 1, '/'), *last = strrchr(dir, '/'); p && p <= last; p = strchr(p + 1, '/')) {
            *p = 0;
            mkdir(dir, 0777);
            *p = '/';
        }
    free(dir);
    FILE *f = fopen(name, "wb");
    if (!f) {
        int e = errno;
        xfree(t->s);
        manyan_throw(call, "%s (%s)", name, strerror(e));
    }
    int ok = fwrite(t->s ? t->s : "", 1, t->n, f) == t->n, e = errno;
    if (fclose(f) && ok) ok = 0, e = errno;
    xfree(t->s);
    if (!ok) manyan_throw(call, "%s (%s)", name, strerror(e));
}

static ManyanValue *json_serialize(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[0]));
    if (!to_tuple(a[1]) && !is_record(a[1]))
        manyan_fail(call, "The second argument of JsonSerialize should be a sequence or record, but instead it is:\n%s", manyan_print(a[1]));
    Text t = {0};
    json_check(call, a[1]);
    json_node(call, &t, a[1]);
    json_write(call, a[0], &t);
    return manyan_bool(1);
}

static ManyanValue *nd_json_serialize(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[0]));
    ManyanValue *v = to_tuple(a[1]);
    if (!v) manyan_fail(call, "The second argument of ndJsonSerialize should be a sequence, but instead it is:\n%s", manyan_print(a[1]));
    Text t = {0};
    json_check(call, v);
    for (size_t i = 0; i < manyan_size(v); i++) json_node(call, &t, manyan_value(v, i)), put(&t, "\n", 1);
    json_write(call, a[0], &t);
    return manyan_bool(1);
}

/* ---------------------------------------------------------------- Graphs, UndirectedGraphs */

static ManyanValue *graph_set(ManyanValue *g, const char *field) {
    ManyanValue *v = manyan_field(g, field);
    return v ? manyan_elements(v) : NULL;
}

/* G's nodes, enumerated, and edges, a set left as it is (graph_edges), if
   G is a graph record; else the error TLC gives for argument POS of OP, a
   KIND. */
static void to_nodes(ManyanCall *call, const char *op, const char *pos, const char *kind, ManyanValue *g,
                     ManyanValue **nodes, ManyanValue **edges) {
    const char *bad = !is_record(g) ? "record with a node and an edge field"
                    : !(*nodes = graph_set(g, "node")) ? "record whose node field is a set"
                    : !(*edges = manyan_field(g, "edge")) || manyan_kind(*edges) != MANYAN_SET ? "record whose edge field is a set" : NULL;
    if (bad) manyan_fail(call, "The %s argument of %s should be a %s %s, but instead it is:\n%s", pos, op, kind, bad, manyan_print(g));
}

/* The edges enumerated, which compares them: only once one is looked at,
   as TLC. */
static ManyanValue *graph_edges(ManyanCall *call, const char *op, const char *pos, const char *kind, ManyanValue *g) {
    ManyanValue *edges = graph_set(g, "edge");
    if (!edges) manyan_fail(call, "The %s argument of %s should be a %s record whose edge field is a set, but instead it is:\n%s", pos, op, kind, manyan_print(g));
    return edges;
}

static void to_graph(ManyanCall *call, const char *op, const char *pos, const char *kind, ManyanValue *g,
                     ManyanValue **nodes, ManyanValue **edges) {
    to_nodes(call, op, pos, kind, g, nodes, edges);
    *edges = graph_edges(call, op, pos, kind, g);
}

static long position(ManyanValue *set, ManyanValue *v) {
    for (long lo = 0, hi = (long)manyan_size(set) - 1; lo <= hi;) {
        long m = (lo + hi) / 2;
        int c = manyan_compare(manyan_element(set, (size_t)m), v);
        if (!c) return m;
        if (c < 0) lo = m + 1; else hi = m - 1;
    }
    return -1;
}

/* Whether v is in set, by the comparisons TLC's search makes, which an error
   names: v with the upper of two middle elements. */
static int member_as_tlc(ManyanValue *set, ManyanValue *v) {
    for (size_t lo = 0, hi = manyan_size(set); lo < hi;) {
        size_t m = lo + (hi - lo) / 2;
        int c = manyan_compare(v, manyan_element(set, m));
        if (!c) return 1;
        if (c > 0) lo = m + 1; else hi = m;
    }
    return 0;
}

static size_t root(size_t *parent, size_t i) {
    while (parent[i] != i) i = parent[i] = parent[parent[i]];
    return i;
}

/* The components as TLC's union-find finds them: an edge is a set of one
   or two nodes, and other edges, or those leaving the nodes, join nothing. */
static ManyanValue *connected_components(ManyanCall *call, ManyanValue **a) {
    ManyanValue *nodes, *edges;
    to_graph(call, "ConnectedComponents", "first", "undirected graph", a[0], &nodes, &edges);
    size_t n = manyan_size(nodes), *parent = xmalloc(sizeof(size_t) * (n + 1));
    for (size_t i = 0; i < n; i++) parent[i] = i;
    for (size_t k = 0; k < manyan_size(edges); k++) {
        ManyanValue *e = manyan_elements(manyan_element(edges, k));
        if (!e || manyan_size(e) == 0 || manyan_size(e) > 2) continue;
        long i = position(nodes, manyan_element(e, 0)), j = position(nodes, manyan_element(e, manyan_size(e) - 1));
        if (i >= 0 && j >= 0) parent[root(parent, (size_t)j)] = root(parent, (size_t)i);
    }
    Values *members = xcalloc(n + 1, sizeof(Values)), out = {0};
    for (size_t i = 0; i < n; i++) add(&members[root(parent, i)], manyan_element(nodes, i));
    for (size_t i = 0; i < n; i++)
        if (members[i].n) add(&out, manyan_set(members[i].n, members[i].v)), xfree(members[i].v);
    ManyanValue *r = manyan_set(out.n, out.v);
    xfree(out.v), xfree(members), xfree(parent);
    return r;
}

/* A directed graph's arcs, by the positions of its nodes: those of node i
   go to to[start[i]] .. to[start[i + 1] - 1]. An edge is a pair of nodes;
   another, or one leaving the nodes, is none, as in Graphs' definitions. */
typedef struct { size_t n, *start, *to; } Arcs;

static Arcs arcs_of(ManyanValue *nodes, ManyanValue *edges, int transpose, int undirected) {
    size_t n = manyan_size(nodes), m = manyan_size(edges) * (undirected ? 2 : 1), k = 0;
    long *from = xmalloc(sizeof(long) * (m + 1)), *to = xmalloc(sizeof(long) * (m + 1));
    Arcs a = {n, xcalloc(n + 2, sizeof(size_t)), xmalloc(sizeof(size_t) * (m + 1))};
    for (size_t i = 0; i < manyan_size(edges); i++) {
        ManyanValue *e = manyan_element(edges, i), *u, *v;
        if (undirected) {   /* a set of one or two nodes, an arc each way */
            ManyanValue *ends = manyan_elements(e);
            if (!ends || manyan_size(ends) == 0 || manyan_size(ends) > 2) continue;
            u = manyan_element(ends, 0), v = manyan_element(ends, manyan_size(ends) - 1);
        } else {
            if (manyan_kind(e) != MANYAN_TUPLE || manyan_size(e) != 2) continue;
            u = manyan_value(e, transpose), v = manyan_value(e, !transpose);
        }
        long f = position(nodes, u), t = position(nodes, v);
        if (f < 0 || t < 0) continue;
        from[k] = f, to[k] = t, a.start[f + 2]++, k++;
        if (undirected && f != t) from[k] = t, to[k] = f, a.start[t + 2]++, k++;
    }
    for (size_t i = 2; i <= n + 1; i++) a.start[i] += a.start[i - 1];
    for (size_t i = 0; i < k; i++) a.to[a.start[from[i] + 1]++] = (size_t)to[i];   /* start[f + 1]: f's next arc */
    xfree(from), xfree(to);
    return a;
}

static void arcs_free(Arcs a) { xfree(a.start), xfree(a.to); }

/* How many nodes are reachable from node s, each marked in seen. */
static size_t reach(Arcs a, size_t s, char *seen) {
    size_t *queue = xmalloc(sizeof(size_t) * (a.n + 1)), head = 0, tail = 0;
    seen[s] = 1, queue[tail++] = s;
    while (head < tail)
        for (size_t i = queue[head++], k = a.start[i]; k < a.start[i + 1]; k++)
            if (!seen[a.to[k]]) seen[a.to[k]] = 1, queue[tail++] = a.to[k];
    xfree(queue);
    return tail;
}

static ManyanValue *connected(ManyanCall *call, ManyanValue **a, int undirected) {
    ManyanValue *nodes, *edges;
    const char *kind = undirected ? "undirected graph" : "graph";
    to_nodes(call, "AreConnectedIn", "third", kind, a[2], &nodes, &edges);
    if (!member_as_tlc(nodes, a[0]) || !member_as_tlc(nodes, a[1])) return manyan_bool(0);
    long m = position(nodes, a[0]), n = position(nodes, a[1]);
    if (m == n) return manyan_bool(1);
    edges = graph_edges(call, "AreConnectedIn", "third", kind, a[2]);
    Arcs arcs = arcs_of(nodes, edges, 0, undirected);
    char *seen = xcalloc(arcs.n, 1);
    reach(arcs, (size_t)m, seen);
    int r = seen[n];
    xfree(seen), arcs_free(arcs);
    return manyan_bool(r);
}

/* Every node reaches the first, and the first every node. */
static ManyanValue *is_strongly_connected(ManyanCall *call, ManyanValue **a) {
    ManyanValue *nodes, *edges;
    to_nodes(call, "IsStronglyConnected", "first", "graph", a[0], &nodes, &edges);
    if (manyan_size(nodes)) edges = graph_edges(call, "IsStronglyConnected", "first", "graph", a[0]);
    int r = 1;
    for (int transpose = 0; transpose < 2 && r && manyan_size(nodes); transpose++) {
        Arcs arcs = arcs_of(nodes, edges, transpose, 0);
        char *seen = xcalloc(arcs.n, 1);
        r = reach(arcs, 0, seen) == arcs.n;
        xfree(seen), arcs_free(arcs);
    }
    return manyan_bool(r);
}

/* Each simple path that path, of n nodes, starts. */
static void simple_paths(Arcs a, size_t *path, size_t n, char *on, ManyanValue *nodes, Values *out) {
    ManyanValue **elems = xmalloc(sizeof(ManyanValue *) * n);
    for (size_t i = 0; i < n; i++) elems[i] = manyan_element(nodes, path[i]);
    add(out, manyan_tuple(n, elems));
    xfree(elems);
    for (size_t k = a.start[path[n - 1]]; k < a.start[path[n - 1] + 1]; k++)
        if (!on[a.to[k]]) {
            on[path[n] = a.to[k]] = 1;
            simple_paths(a, path, n + 1, on, nodes, out);
            on[a.to[k]] = 0;
        }
}

static ManyanValue *paths(ManyanCall *call, ManyanValue **a, int undirected) {
    ManyanValue *nodes, *edges;
    to_graph(call, "SimplePath", "first", undirected ? "undirected graph" : "graph", a[0], &nodes, &edges);
    Arcs arcs = arcs_of(nodes, edges, 0, undirected);
    size_t *path = xmalloc(sizeof(size_t) * (arcs.n + 1));
    char *on = xcalloc(arcs.n + 1, 1);
    Values out = {0};
    for (size_t s = 0; s < arcs.n; s++) on[path[0] = s] = 1, simple_paths(arcs, path, 1, on, nodes, &out), on[s] = 0;
    ManyanValue *r = manyan_set(out.n, out.v);
    xfree(out.v), xfree(on), xfree(path), arcs_free(arcs);
    return r;
}

static ManyanValue *are_connected_in(ManyanCall *call, ManyanValue **a) { return connected(call, a, 0); }
static ManyanValue *simple_path(ManyanCall *call, ManyanValue **a) { return paths(call, a, 0); }
static ManyanValue *undirected_connected_in(ManyanCall *call, ManyanValue **a) { return connected(call, a, 1); }
static ManyanValue *undirected_simple_path(ManyanCall *call, ManyanValue **a) { return paths(call, a, 1); }

/* ---------------------------------------------------------------- CSV */

/* Appends text and a line to the file, as Files.write with CREATE and APPEND. */
static void append_line(ManyanCall *call, ManyanValue *file, const char *text) {
    const char *path = manyan_string_value(file, NULL);
    FILE *f = fopen(path, "ab");
    int ok = f && fprintf(f, "%s\n", text) >= 0;
    if (f && fclose(f)) ok = 0;
    if (!ok) manyan_throw(call, "%s", path);
}

/* CSVWrite(template, val, file): val's elements, as TLC writes them,
   put in the template by Java's String.format. */
static ManyanValue *csv_write(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[2]));
    ManyanValue *vals = to_tuple(a[1]);
    if (!vals) manyan_fail(call, "The argument of CSVWrite should be a sequence, but instead it is:\n%s", manyan_print(a[1]));
    size_t n = manyan_size(vals);
    const char **args = manyan_alloc(sizeof *args * (n + 1));
    for (size_t i = 0; i < n; i++) args[i] = manyan_to_string(manyan_value(vals, i));
    ManyanValue *line = manyan_format(call, manyan_string_value(a[0], NULL), n, args);
    append_line(call, a[2], manyan_string_value(line, NULL));
    return manyan_bool(1);
}

/* A line of the record's names, or of its values as TLC writes them, between delimiters. */
static void write_fields(ManyanCall *call, ManyanValue *file, ManyanValue *r, int names, const char *delim) {
    Text t = {0};
    put(&t, "", 0);
    for (size_t i = 0; i < manyan_size(r); i++) {
        if (i) puts_(&t, delim);
        puts_(&t, names ? manyan_string_value(manyan_key(r, i), NULL) : manyan_to_string(manyan_value(r, i)));
    }
    append_line(call, file, t.s);
    xfree(t.s);
}

/* CSVWriteRecord(record, delimiter, headers, file): its fields in order,
   after a line of their names if headers. */
static ManyanValue *csv_write_record(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[3]));
    if (!is_record(a[0])) manyan_fail(call, "The argument of CSVWriteRecord should be a record, but instead it is:\n%s", manyan_print(a[0]));
    if (manyan_is_true(a[2])) write_fields(call, a[3], a[0], 1, manyan_string_value(a[1], NULL));
    write_fields(call, a[3], a[0], 0, manyan_string_value(a[1], NULL));
    return manyan_bool(1);
}

/* The file's lines, as Files.readAllLines: NULL if it does not exist. */
static char **lines_of(ManyanCall *call, ManyanValue *file, size_t *n) {
    const char *path = manyan_string_value(file, NULL);
    FILE *f = fopen(path, "rb");
    if (!f) {
        if (errno == ENOENT) return NULL;
        manyan_throw(call, "%s", path);
    }
    Text t = {0};
    put(&t, "", 0);
    char chunk[1 << 16];
    for (size_t got; (got = fread(chunk, 1, sizeof chunk, f)) > 0;) put(&t, chunk, got);
    fclose(f);
    char **lines = xmalloc(sizeof(char *) * (t.n + 2));
    *n = 0;
    for (char *p = t.s, *end = t.s + t.n; p < end;) {
        char *eol = p + strcspn(p, "\r\n");
        lines[(*n)++] = p;
        p = eol + (eol < end && *eol == '\r' && eol[1] == '\n') + 1;
        *eol = 0;
    }
    lines[*n] = t.s;   /* the text, to free */
    return lines;
}

static ManyanValue *csv_records(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[0]));
    size_t n = 0;
    char **lines = lines_of(call, a[0], &n);
    if (lines) xfree(lines[n]), xfree(lines);
    return manyan_int((int64_t)n);
}

static size_t length(ManyanValue *s) {
    size_t n;
    manyan_string_value(s, &n);
    return n;
}

/* Java's line.split(delimiter), a regular expression: its trailing empty
   fields dropped. */
static void split(ManyanCall *call, const char *line, const char *delimiter, Values *fields) {
    regex_t re;
    if (regcomp(&re, delimiter, REG_EXTENDED)) manyan_throw(call, "%s", delimiter);
    regmatch_t m;
    const char *p = line, *from = line;
    int matched = 0;
    while (!regexec(&re, p, 1, &m, p > line ? REG_NOTBOL : 0)) {
        const char *start = p + m.rm_so, *end = p + m.rm_eo;
        matched = 1;
        if (end > line) add(fields, manyan_string(from, (size_t)(start - from))), from = end;   /* none before an empty match at 0 */
        if (end > start) p = end;
        else if (*end) p = end + 1;
        else break;
    }
    regfree(&re);
    add(fields, str(from));
    while (matched && fields->n && !length(fields->v[fields->n - 1])) fields->n--;
}

/* CSVRead(columns, delimiter, file): a record of each line, its fields
   named by columns. */
static ManyanValue *csv_read(ManyanCall *call, ManyanValue **a) {
    manyan_io(call, path_of(a[2]));
    ManyanValue *columns = to_tuple(a[0]);
    if (!columns) manyan_fail(call, "The argument of CSVRead should be a sequence, but instead it is:\n%s", manyan_print(a[0]));
    size_t n = 0, ncols = manyan_size(columns);
    char **lines = lines_of(call, a[2], &n);
    if (!lines) return manyan_tuple(0, NULL);
    ManyanValue **names = xcalloc(ncols + 1, sizeof *names);
    for (size_t i = 0; i < ncols; i++) {
        names[i] = manyan_value(columns, i);
        if (manyan_kind(names[i]) != MANYAN_STRING)
            manyan_throw(call, "class tlc2.value.impl.%s cannot be cast to class tlc2.value.impl.StringValue (tlc2.value.impl.%s and "
                            "tlc2.value.impl.StringValue are in unnamed module of loader 'app')", manyan_class(names[i]), manyan_class(names[i]));
    }
    Values records = {0};
    for (size_t i = 0; i < n; i++) {
        Values fields = {0};
        split(call, lines[i], manyan_string_value(a[1], NULL), &fields);
        if (fields.n < ncols) manyan_throw(call, "Index %zu out of bounds for length %zu", fields.n, fields.n);
        add(&records, manyan_record(ncols, names, fields.v));
        xfree(fields.v);
    }
    xfree(lines[n]), xfree(lines);
    ManyanValue *r = manyan_tuple(records.n, records.v);
    xfree(records.v), xfree(names);
    return r;
}

/* ---------------------------------------------------------------- Statistics */

/* A number as Java's MessageFormat gives it: #,##0.### */
static const char *java_number(double d) {
    if (isnan(d)) return "NaN";
    if (isinf(d)) return d < 0 ? "-\xe2\x88\x9e" : "\xe2\x88\x9e";
    char digits[512];
    int n = snprintf(digits, sizeof digits, "%.3f", d);
    if (n < 0 || (size_t)n >= sizeof digits) {
        char *out = manyan_alloc(64);
        snprintf(out, 64, "%g", d);
        return out;
    }
    char *dot = strchr(digits, '.'), *e = digits + n;
    if (dot) {
        while (e > dot + 1 && e[-1] == '0') *--e = 0;
        if (e == dot + 1) *dot = 0;
    }
    if (!strcmp(digits, "-0")) strcpy(digits, "0");
    const char *p = digits, *end = strchr(digits, '.');
    size_t ints = (end ? (size_t)(end - digits) : strlen(digits)) - (*p == '-'), k = 0;
    char *out = manyan_alloc(strlen(digits) + ints / 3 + 2);
    if (*p == '-') out[k++] = *p++;
    for (size_t i = 0; i < ints; i++) {
        if (i && (ints - i) % 3 == 0) out[k++] = ',';
        out[k++] = *p++;
    }
    strcpy(out + k, p);
    return out;
}

/* Commons Math's regularized gamma functions, P(a, x) and Q(a, x). */
static double gamma_q(double a, double x);

static double gamma_p(double a, double x) {
    if (x == 0) return 0;
    if (x >= a + 1) return 1 - gamma_q(a, x);
    double an = 1 / a, sum = an;
    for (double n = 1; fabs(an / sum) > 1e-14 && sum < INFINITY; n++) an *= x / (a + n), sum += an;
    return exp(-x + a * log(x) - lgamma(a)) * sum;
}

static double gamma_q(double a, double x) {   /* x >= a + 1: its continued fraction, by Lentz */
    if (x < a + 1) return 1 - gamma_p(a, x);
    double h = 1 - a + x, small = 1e-50, d = 0, c;
    if (fabs(h) <= small) h = small;
    c = h;
    for (double n = 1;; n++) {
        double an = 2 * n + 1 - a + x, bn = n * (a - n);
        d = an + bn * d;
        if (fabs(d) <= small) d = small;
        c = an + bn / c;
        if (fabs(c) <= small) c = small;
        d = 1 / d;
        double delta = c * d;
        h *= delta;
        if (fabs(delta - 1) < 1e-14) break;
    }
    return exp(-x + a * log(x) - lgamma(a)) / h;
}

/* A function's values, each an integer, in order, as TLC casts them. */
static double *counts(ManyanCall *call, ManyanValue *f) {
    double *v = manyan_alloc(sizeof *v * (manyan_size(f) + 1));
    for (size_t i = 0; i < manyan_size(f); i++) {
        ManyanValue *x = manyan_value(f, i);
        if (manyan_kind(x) != MANYAN_INT)
            manyan_throw(call, "class tlc2.value.impl.%s cannot be cast to class tlc2.value.impl.IntValue (tlc2.value.impl.%s and "
                            "tlc2.value.impl.IntValue are in unnamed module of loader 'app')", manyan_class(x), manyan_class(x));
        v[i] = (double)manyan_int_value(x);
    }
    return v;
}

/* ChiSquare(expected, actual, alpha): whether Commons Math's chi-square
   test keeps that actual is distributed as expected, at the significance
   level alpha, a string. */
static ManyanValue *chi_square(ManyanCall *call, ManyanValue **a) {
    for (int i = 0; i < 2; i++)   /* TLC's error that it is not a function fails itself */
        if (manyan_kind(a[i]) != MANYAN_FUNCTION && manyan_kind(a[i]) != MANYAN_TUPLE)
            manyan_throw(call, "Cannot invoke \"tlc2.value.impl.Value.toString()\" because \"<local%d>\" is null", i);
    if (manyan_kind(a[2]) != MANYAN_STRING)
        manyan_fail(call, "The third argument of ChiSquare should be a StringValue representing a double in (0, .5], but instead it is:\n%s",
                 manyan_print(a[2]));
    double *e = counts(call, a[0]), *o = counts(call, a[1]);
    size_t n = manyan_size(a[0]), m = manyan_size(a[1]);
    const char *s = manyan_string_value(a[2], NULL);   /* Double.valueOf */
    while (*s && (unsigned char)*s <= ' ') s++;
    size_t len = strlen(s);
    while (len && (unsigned char)s[len - 1] <= ' ') len--;
    char *text = manyan_alloc(len + 1), *end;
    memcpy(text, s, len);
    double alpha = strtod(text, &end);
    if (end > text && strchr("fFdD", *end) && *end) end++;
    int number = end > text && !*end && (isdigit((unsigned char)*text) || strchr("+-.", *text) || !strncmp(text, "NaN", 3) || !strncmp(text, "Infinity", 8));
    if (!number) manyan_throw(call, len ? "For input string: \"%s\"" : "empty String", text);
    if (alpha <= 0 || alpha > 0.5) manyan_throw(call, "out of bounds significance level %s, must be between 0 and 0.5", java_number(alpha));
    double shape = ((double)n - 1) / 2;
    if (shape <= 0) manyan_throw(call, "shape (%s)", java_number(shape));
    if (n != m) manyan_throw(call, "%zu != %zu", n, m);
    for (size_t i = 0; i < n; i++)
        if (e[i] <= 0) manyan_throw(call, "%s is smaller than, or equal to, the minimum (0)", java_number(e[i]));
    for (size_t i = 0; i < n; i++)
        if (o[i] < 0) manyan_throw(call, "%s is smaller than the minimum (0)", java_number(o[i]));
    double sum_e = 0, sum_o = 0, ratio = 1, chi = 0;
    for (size_t i = 0; i < n; i++) sum_e += e[i], sum_o += o[i];
    if (fabs(sum_e - sum_o) > 1e-5) ratio = sum_o / sum_e;
    for (size_t i = 0; i < n; i++) chi += (o[i] - ratio * e[i]) * (o[i] - ratio * e[i]) / (ratio * e[i]);
    double p = 1 - (chi <= 0 ? 0 : gamma_p(shape, chi / 2));
    return manyan_bool(!(p < alpha));
}

/* ---------------------------------------------------------------- Apalache */

/* The modules Apalache's manual documents, as they are in an explicit check:
   values have no types there, so each operator is what the manual says of
   its value (docs/std.md). The text is a module file too: -backend gives it
   to a checker that has no such module (manyan_std_source). */
static const char apalache[] =
    "---- MODULE Apalache ----\n"
    "LOCAL INSTANCE Integers\n"
    "LOCAL INSTANCE Sequences\n"
    "LOCAL INSTANCE TLC\n"
    "\\* The operators of Apalache's manual, on values.\n"
    "__x := __e == __x = __e\n"
    "\\* A value of a type Apalache infers: explicit state has no types.\n"
    "Gen(__size) == Assert(FALSE, \"Gen makes a value of the type its use has, and a check of explicit state has no types: use -symbolic\")\n"
    "\\* An element of the set, the same one each time; an empty set has none.\n"
    "Guess(__S) == CHOOSE __x \\in __S: TRUE\n"
    "SetAsFun(__S) ==\n"
    "    LET __Dom == { __x: <<__x, __y>> \\in __S }\n"
    "        __Rng == { __y: <<__x, __y>> \\in __S }\n"
    "    IN [ __x \\in __Dom |-> CHOOSE __y \\in __Rng: <<__x, __y>> \\in __S ]\n"
    "MkSeq(__N, __F(_)) == [ __i \\in (1..__N) |-> __F(__i) ]\n"
    "FunAsSeq(__fn, __len, __capacity) ==\n"
    "    LET __n == IF __len < __capacity THEN __len ELSE __capacity\n"
    "        __elem(__i) == __fn[__i]\n"
    "    IN MkSeq(__n, __elem)\n"
    "Skolem(__e) == __e\n"
    "Expand(__S) == __S\n"
    "ConstCardinality(__cardExpr) == __cardExpr\n"
    "RECURSIVE ApaFoldSet(_, _, _)\n"
    "ApaFoldSet(__Op(_,_), __v, __S) ==\n"
    "    IF __S = {} THEN __v\n"
    "    ELSE LET __w == CHOOSE __x \\in __S: TRUE IN\n"
    "         ApaFoldSet(__Op, __Op(__v, __w), __S \\ {__w})\n"
    "RECURSIVE ApaFoldSeqLeft(_, _, _)\n"
    "ApaFoldSeqLeft(__Op(_,_), __v, __seq) ==\n"
    "    IF __seq = <<>> THEN __v\n"
    "    ELSE ApaFoldSeqLeft(__Op, __Op(__v, Head(__seq)), Tail(__seq))\n"
    "RECURSIVE Repeat(_, _, _)\n"
    "Repeat(__F(_,_), __N, __x) ==\n"
    "    IF __N <= 0 THEN __x ELSE __F(Repeat(__F, __N - 1, __x), __N)\n"
    "====\n";

/* A variant is a record of one field, named by its tag. */
static const char variants[] =
    "---- MODULE Variants ----\n"
    "\\* The unit value, for a variant that carries nothing.\n"
    "UNIT == \"U_OF_UNIT\"\n"
    "Variant(__tagName, __value) == [ __t \\in { __tagName } |-> __value ]\n"
    "VariantTag(__variant) == CHOOSE __t \\in DOMAIN __variant: TRUE\n"
    "\\* The value under the tag; a variant of another tag has none, as a record has no field.\n"
    "VariantGetUnsafe(__tagName, __variant) == __variant[__tagName]\n"
    "VariantGetOrElse(__tagName, __variant, __default) ==\n"
    "    IF __tagName \\in DOMAIN __variant THEN __variant[__tagName] ELSE __default\n"
    "VariantFilter(__tagName, __S) ==\n"
    "    { __f[__tagName]: __f \\in { __e \\in __S: __tagName \\in DOMAIN __e } }\n"
    "====\n";

/* The modules of this file that are a file of a module too. */
static const struct { const char *name, *text; } modules[] = {{"Apalache", apalache}, {"Variants", variants}};

const char *manyan_std_source(const char *name) {
    for (size_t i = 0; i < sizeof modules / sizeof *modules; i++)
        if (!strcmp(modules[i].name, name)) return modules[i].text;
    return NULL;
}

/* Apalache's internal modules, which its rewirings of the community
   modules use, with the meanings Apalache gives their operators. */
static const char apalache_folds[] =
    "---- MODULE __apalache_folds ----\n"
    "LOCAL INSTANCE Integers\n"
    "LOCAL INSTANCE Sequences\n"
    "RECURSIVE __ApalacheFoldSet(_, _, _)\n"
    "__ApalacheFoldSet(__Op(_,_), __v, __S) ==\n"
    "    IF __S = {} THEN __v\n"
    "    ELSE LET __w == CHOOSE __x \\in __S: TRUE IN\n"
    "         __ApalacheFoldSet(__Op, __Op(__v, __w), __S \\ {__w})\n"
    "RECURSIVE __ApalacheFoldSeq(_, _, _)\n"
    "__ApalacheFoldSeq(__Op(_,_), __v, __seq) ==\n"
    "    IF __seq = <<>> THEN __v\n"
    "    ELSE __ApalacheFoldSeq(__Op, __Op(__v, Head(__seq)), Tail(__seq))\n"
    "__ApalacheMkSeq(__N, __F(_)) == [ __i \\in (1..__N) |-> __F(__i) ]\n"
    "====\n";

static const char apalache_internal[] =
    "---- MODULE __apalache_internal ----\n"
    "LOCAL INSTANCE Sequences\n"
    "LOCAL INSTANCE TLC\n"
    "__ApalacheSeqCapacity(__seq) == Len(__seq)\n"
    "__NotSupportedByModelChecker(__msg) == Assert(FALSE, __msg)\n"
    "====\n";

/* ---------------------------------------------------------------- the table */

#define OVERRIDE(module, method) "public static " J_V " tlc2.overrides." module "." method
#define BITWISE(method) "public static " J_I " tlc2.overrides.Bitwise." method

int manyan_std_init(void) {
    static int done;
    if (done) return 0;
    static const struct { const char *module, *name; int arity; ManyanNative fn; const char *java; } natives[] = {
        {"IOUtils", "IOEnv", 0, io_env, OVERRIDE("IOUtils", "ioEnv()")},
        {"IOUtils", "atoi", 1, atoi_, OVERRIDE("IOUtils", "atoi(" J_V ")")},
        {"IOUtils", "IOExec", 1, io_exec, OVERRIDE("IOUtils", "ioExec(" J_V ") throws java.io.IOException,java.lang.InterruptedException")},
        {"IOUtils", "IOEnvExec", 2, io_env_exec, OVERRIDE("IOUtils", "ioEnvExec(" J_V "," J_V ") throws java.io.IOException,java.lang.InterruptedException")},
        {"IOUtils", "IOSerialize", 3, io_serialize,
         "public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioSerialize(tlc2.value.IValue,tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue) throws java.io.IOException"},
        {"IOUtils", "IODeserialize", 2, io_deserialize,
         "public static final tlc2.value.IValue tlc2.overrides.IOUtils.ioDeserialize(tlc2.value.impl.StringValue,tlc2.value.impl.BoolValue) throws java.io.IOException"},
        {"IOUtils", "IOExecTemplate", 2, io_exec_template, OVERRIDE("IOUtils", "ioExecTemplate(" J_V "," J_V ") throws java.io.IOException,java.lang.InterruptedException")},
        {"IOUtils", "IOEnvExecTemplate", 3, io_env_exec_template,
         OVERRIDE("IOUtils", "ioEnvExecTemplate(" J_V "," J_V "," J_V ") throws java.io.IOException,java.lang.InterruptedException")},
        {"IOUtils", "Deserialize", MANYAN_LAZY, deserialize,
         "public static synchronized " J_V " tlc2.overrides.IOUtils.textDeserialize(" J_EVAL ")"},
        {"IOUtils", "Serialize", MANYAN_LAZY, serialize,
         "public static synchronized " J_V " tlc2.overrides.IOUtils.textSerialize(" J_EVAL ")"},
        {"_TLAPlusCounterExample", "Serialize", MANYAN_LAZY, serialize,   /* -dumpTrace tla's, IOUtils' */
         "public static synchronized " J_V " tlc2.overrides.IOUtils.textSerialize(" J_EVAL ")"},
        {"SequencesExt", "SetToSeq", 1, set_to_seq, OVERRIDE("SequencesExt", "SetToSeq(" J_V ")")},
        {"SequencesExt", "FoldSeq", 3, fold_function, OVERRIDE("SequencesExt", "foldSeq(" J_OP "," J_V "," J_V ")")},
        {"SequencesExt", "SelectInSeq", 2, select_in_seq, OVERRIDE("SequencesExt", "selectInSeq(" J_V "," J_OP ")")},
        {"SequencesExt", "SelectInSubSeq", 4, select_in_sub_seq,
         OVERRIDE("SequencesExt", "SelectInSubSeq(" J_V "," J_V "," J_V "," J_OP ")")},
        {"SequencesExt", "SelectLastInSeq", 2, select_last_in_seq, OVERRIDE("SequencesExt", "selectLastInSeq(" J_V "," J_OP ")")},
        {"SequencesExt", "SelectLastInSubSeq", 4, select_last_in_sub_seq,
         OVERRIDE("SequencesExt", "SelectLastInSubSeq(" J_V "," J_V "," J_V "," J_OP ")")},
        {"SequencesExt", "IsPrefix", 2, is_prefix, OVERRIDE("SequencesExt", "isPrefix(" J_V "," J_V ")")},
        {"SequencesExt", "SetToSeqs", 1, set_to_seqs, OVERRIDE("SequencesExt", "SetToSeqs(" J_V ")")},
        {"SequencesExt", "Contains", 2, contains, OVERRIDE("SequencesExt", "Contains(" J_V "," J_V ")")},
        {"SequencesExt", "LongestCommonPrefix", 1, longest_common_prefix, OVERRIDE("SequencesExt", "longestCommonPrefix(" J_V ")")},
        {"SequencesExt", "FoldLeft", 3, fold_left, OVERRIDE("SequencesExt", "foldLeft(" J_OP "," J_V "," J_V ")")},
        {"SequencesExt", "FoldRight", 3, fold_right, OVERRIDE("SequencesExt", "foldRight(" J_OP "," J_V "," J_V ")")},
        {"SequencesExt", "FoldLeftDomain", 3, fold_left_domain, OVERRIDE("SequencesExt", "foldLeftDomain(" J_OP "," J_V "," J_V ")")},
        {"SequencesExt", "FoldRightDomain", 3, fold_right_domain, OVERRIDE("SequencesExt", "foldRightDomain(" J_OP "," J_V "," J_V ")")},
        {"SequencesExt", "ReplaceFirstSubSeq", MANYAN_LAZY, replace_first_sub_seq, OVERRIDE("SequencesExt", "replaceFirstSubSeq(" J_EVAL ")")},
        {"SequencesExt", "ReplaceAllSubSeqs", MANYAN_LAZY, replace_all_sub_seqs, OVERRIDE("SequencesExt", "replaceAllSubSeq(" J_EVAL ")")},
        {"SequencesExt", "RemoveFirst", 2, remove_first_elem, OVERRIDE("SequencesExt", "removeFirst(" J_V "," J_V ")")},
        {"SequencesExt", "RemoveFirstMatch", 2, remove_first_match, OVERRIDE("SequencesExt", "removeFirstMatch(" J_V "," J_OP ")")},
        {"SequencesExt", "Suffixes", 1, suffixes, OVERRIDE("SequencesExt", "Suffixes(" J_V ")")},
        {"SequencesExt", "AllSubSeqs", 1, all_sub_seqs, OVERRIDE("SequencesExt", "AllSubSeqs(" J_V ")")},
        {"FiniteSetsExt", "FoldSet", 3, fold_set, OVERRIDE("FiniteSetsExt", "foldSet(" J_OP "," J_V ",tlc2.value.impl.Enumerable)")},
        {"FiniteSetsExt", "Quantify", 2, quantify, OVERRIDE("FiniteSetsExt", "quantify(" J_V "," J_OP ")")},
        {"SVG", "NodesOfDirectedMultiGraph", 3, directed_multi_graph,
         OVERRIDE("SVG", "directedMultiGraph(" J_V "," J_V "," J_V ") throws java.lang.Exception")},
        {"Functions", "IsInjective", 1, is_injective,
         "public static tlc2.value.impl.BoolValue tlc2.overrides.Functions.IsInjective(" J_V ")"},
        {"Functions", "AntiFunction", 1, anti_function, OVERRIDE("Functions", "antiFunction(" J_V ")")},
        {"Combinatorics", "choose", 2, choose, OVERRIDE("Combinatorics", "chse(" J_V "," J_V ")")},
        {"Bitwise", "And", 4, bit_and, BITWISE("And(" J_I "," J_I "," J_I "," J_I ")")},
        {"Bitwise", "Or", 4, bit_or, BITWISE("Or(" J_I "," J_I "," J_I "," J_I ")")},
        {"Bitwise", "Xor", 4, bit_xor, BITWISE("Xor(" J_I "," J_I "," J_I "," J_I ")")},
        {"Bitwise", "Not", 1, bit_not, BITWISE("NotR(" J_I ")")},
        {"Bitwise", "shiftR", 2, shift_r, BITWISE("shiftR(" J_I "," J_I ")")},
        {"BagsExt", "FoldBag", 3, fold_bag, OVERRIDE("BagsExt", "foldBag(" J_OP "," J_V "," J_V ")")},
        {"Functions", "FoldFunction", 3, fold_function, OVERRIDE("Functions", "foldFunction(" J_OP "," J_V "," J_V ")")},
        {"Functions", "FoldFunctionOnSet", 4, fold_function_on_set,
         OVERRIDE("Functions", "foldFunctionOnSet(" J_OP "," J_V "," J_V "," J_V ")")},
        {"VectorClocks", "CausalOrder", 4, causal_order,
         OVERRIDE("VectorClocks", "causalOrder(" J_V "," J_OP "," J_OP "," J_OP ")")},
        {"SVG", "SVGElemToString", 1, svg_elem_to_string, OVERRIDE("SVG", "SVGElemToString(" J_V ")")},
        {"SVG", "NodeOfRingNetwork", 5, ring_network, OVERRIDE("SVG", "ringNetwork(" J_I "," J_I "," J_I "," J_I "," J_I ")")},
        {"SVG", "PointOnLine", 3, point_on_line, OVERRIDE("SVG", "pointOnLine(tlc2.value.impl.RecordValue,tlc2.value.impl.RecordValue," J_I ") throws java.lang.Exception")},
        {"DyadicRationals", "Reduce", 1, dyadic_reduce, OVERRIDE("DyadicRationals", "reduce(" J_V ")")},
        {"Json", "JsonDeserialize", 1, json_deserialize,
         "public static tlc2.value.IValue tlc2.overrides.Json.deserialize(tlc2.value.impl.StringValue) throws java.io.IOException"},
        {"Json", "ndJsonDeserialize", 1, nd_json_deserialize,
         "public static tlc2.value.IValue tlc2.overrides.Json.ndDeserialize(tlc2.value.impl.StringValue) throws java.io.IOException"},
        {"Json", "ToJson", 1, to_json, "public static " J_S " tlc2.overrides.Json.toJson(tlc2.value.IValue) throws java.io.IOException"},
        {"Json", "ToJsonArray", 1, to_json_array, "public static " J_S " tlc2.overrides.Json.toJsonArray(tlc2.value.IValue) throws java.io.IOException"},
        {"Json", "ToJsonObject", 1, to_json_object, "public static " J_S " tlc2.overrides.Json.toJsonObject(tlc2.value.IValue) throws java.io.IOException"},
        {"Json", "JsonSerialize", 2, json_serialize,
         "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize(tlc2.value.impl.StringValue," J_V ") throws java.io.IOException"},
        {"Json", "ndJsonSerialize", 2, nd_json_serialize,
         "public static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.ndSerialize(tlc2.value.impl.StringValue," J_V ") throws java.io.IOException"},
        {"Graphs", "SimplePath", 1, simple_path, OVERRIDE("Graphs", "simplePath(" J_V ")")},
        {"Graphs", "AreConnectedIn", 3, are_connected_in, OVERRIDE("Graphs", "areConnectedIn(" J_V "," J_V "," J_V ")")},
        {"Graphs", "IsStronglyConnected", 1, is_strongly_connected, OVERRIDE("Graphs", "isStronglyConnected(" J_V ")")},
        {"CSV", "CSVWrite", 3, csv_write,
         "public static " J_V " tlc2.overrides.CSV.write(" J_S "," J_V "," J_S ") throws java.io.IOException"},
        {"CSV", "CSVWriteRecord", 4, csv_write_record,
         "public static " J_V " tlc2.overrides.CSV.writeRecord(" J_V "," J_S ",tlc2.value.impl.BoolValue," J_S ") throws java.io.IOException"},
        {"CSV", "CSVRead", 3, csv_read,
         "public static " J_V " tlc2.overrides.CSV.read(" J_V "," J_S "," J_S ") throws java.io.IOException"},
        {"CSV", "CSVRecords", 1, csv_records, "public static " J_V " tlc2.overrides.CSV.records(" J_S ") throws java.io.IOException"},
        {"Statistics", "ChiSquare", 3, chi_square, OVERRIDE("Statistics", "chiSquare(" J_V "," J_V "," J_V ")")},
        {"UndirectedGraphs", "ConnectedComponents", 1, connected_components,
         OVERRIDE("UndirectedGraphs", "connectedComponents(" J_V ")")},
        {"UndirectedGraphs", "SimplePath", 1, undirected_simple_path, OVERRIDE("UndirectedGraphs", "simplePath(" J_V ")")},
        {"UndirectedGraphs", "AreConnectedIn", 3, undirected_connected_in,
         OVERRIDE("UndirectedGraphs", "areConnectedIn(" J_V "," J_V "," J_V ")")},
    };
    /* Those that read or write the environment or a file (manyan_io); the others are pure. */
    static const ManyanNative io[] = {io_env, io_exec, io_env_exec, json_deserialize, nd_json_deserialize, json_serialize,
                                      nd_json_serialize, csv_write, csv_write_record, csv_read, csv_records};
    for (size_t i = 0; i < sizeof natives / sizeof *natives; i++) {
        int pure = natives[i].arity != MANYAN_LAZY;
        for (size_t k = 0; k < sizeof io / sizeof *io; k++) pure &= natives[i].fn != io[k];
        if (manyan_define(natives[i].module, natives[i].name, natives[i].arity | (pure ? MANYAN_PURE : 0), natives[i].fn, natives[i].java)) return -1;
    }
    if (manyan_module("__apalache_folds", apalache_folds) || manyan_module("__apalache_internal", apalache_internal)) return -1;
    for (size_t i = 0; i < sizeof modules / sizeof *modules; i++)
        if (manyan_module(modules[i].name, modules[i].text)) return -1;
    done = 1;
    return 0;
}
