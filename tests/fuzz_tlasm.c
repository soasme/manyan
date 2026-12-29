/* Fuzzes the parsers of tlasm's manifest, tlasm.json, and lockfile,
   tlasm.lock, which read what the network and a repository give (#1544): no
   input may crash, hang or leave a sanitizer report, only give tlasm's own
   error. A libFuzzer target (-fsanitizer=fuzzer), of the manifest's parser,
   or of the lock's if built with -DFUZZ_LOCK; built without libFuzzer, it
   runs the inputs named: fuzz_tlasm FILE... `make fuzz-tlasm`.

   An input is the file, then after a NUL a second: of the manifest, the
   tlasm.json of the workspace's member m/; of the lock, the manifest it is
   compared with. Nothing is run that fetches a package, and no file is
   written but in a directory of its own in /tmp. */
#define _DEFAULT_SOURCE   /* manyan.c's, before the first header */
#define _DARWIN_C_SOURCE
#include <stdlib.h>
#undef _DEFAULT_SOURCE   /* for manyan.c to define */

/* tlasm ends the process at an error: here, it ends the input. */
static _Noreturn void fuzz_exit(int status);
#define exit(status) fuzz_exit(status)
#define main manyan_main
#include "../manyan.c"

/* The command keeps what it allocates until it ends, and an input is not its
   end: what manyan-cli.c allocates for one is noted, and freed after it. */
static void **fz_held;
static size_t fz_n, fz_cap;

static void *fz_note(void *p) {
    if (!p) return p;
    if (fz_n == fz_cap) {
        fz_held = realloc(fz_held, sizeof *fz_held * (fz_cap = fz_cap ? 2 * fz_cap : 1024));
        if (!fz_held) abort();
    }
    return fz_held[fz_n++] = p;
}
/* p is no longer to be freed, if it was noted: not all that is freed was. */
static void fz_forget(const void *p) {
    for (size_t i = fz_n; p && i--;)
        if (fz_held[i] == p) { fz_held[i] = fz_held[--fz_n]; return; }
}
static void *fz_malloc(size_t n) { return fz_note(malloc(n)); }
static void *fz_calloc(size_t n, size_t size) { return fz_note(calloc(n, size)); }
static void fz_free(void *p) { fz_forget(p); free(p); }
static void *fz_realloc(void *p, size_t n) {
    fz_forget(p);
    return fz_note(realloc(p, n));
}
#define malloc(n) fz_malloc(n)
#define calloc(n, size) fz_calloc(n, size)
#define realloc(p, n) fz_realloc(p, n)
#define free(p) fz_free(p)
#include "../manyan-cli.c"
#undef malloc
#undef calloc
#undef realloc
#undef free
#undef main
#undef exit

static _Noreturn void fuzz_exit(int status) {
    if (quit) siglongjmp(*quit, 1);
    exit(status);
}

static char fixture[64];   /* a workspace's directory, with a "/" */
static long whole;       /* inputs every stage of which ran to its end */

static void seed_file(const char *name, const char *text) {
    char path[128];
    snprintf(path, sizeof path, "%s%s", fixture, name);
    FILE *f = fopen(path, "wb");
    if (!f || fputs(text, f) == EOF || fclose(f)) abort();
}

static const char MEMBER[] = "{\"tlasm\": 2, \"name\": \"m\", \"version\": \"0.1.0\", \"dependencies\": {\"n\": {\"path\": \"../n\"}}}";

static void cleanup(void) {
    const char *names[] = {"m/tlasm.json", "m/M.tla", "n/tlasm.json", "modules/R.tla", "M.tla", "M.cfg",
                           "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "modules", "m", "n", ""};
    for (size_t i = 0; i < sizeof names / sizeof *names; i++) {
        char path[128];
        snprintf(path, sizeof path, "%s%s", fixture, names[i]);
        remove(path);
    }
}

static void setup(void) {
    char dir[] = "/tmp/fuzz-tlasm-XXXXXX";
    if (!mkdtemp(dir)) abort();
    snprintf(fixture, sizeof fixture, "%s/", dir);
    atexit(cleanup);
    char path[128];
    const char *dirs[] = {"m", "n", "modules", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"};
    for (int i = 0; i < 4; i++) {
        snprintf(path, sizeof path, "%s%s", fixture, dirs[i]);
        if (mkdir(path, 0700)) abort();
    }
    seed_file("M.tla", "---- MODULE M ----\n====\n");
    seed_file("M.cfg", "");
    seed_file("m/tlasm.json", MEMBER);
    seed_file("m/M.tla", "---- MODULE M ----\n====\n");
    seed_file("modules/R.tla", "---- MODULE R ----\n====\n");
    seed_file("n/tlasm.json", "{\"tlasm\": 1, \"name\": \"n\", \"version\": \"1.2.3\"}");
}

/* What a stage leaves to the next: static, for a longjmp to keep it. */
static CliJson *m, *l;
static TlWorkspace w;
static TlPackages ps;
static TlReqs q;
static int clean, failed;   /* every stage so far ran to its end; the last did not */

/* Runs a stage: tlasm's error ends it alone. */
#define STAGE(...) do { sigjmp_buf here; quit = &here; failed = 0; if (!sigsetjmp(here, 0)) { __VA_ARGS__; } else failed = 1, clean = 0; quit = NULL; } while (0)

static const char *const TABLES[] = {"dependencies", "devDependencies"};

/* What tlasm does with a manifest before it fetches anything. */
__attribute__((unused)) static int manifest(const char *text) {
    clean = 1, m = NULL, w = (TlWorkspace){0};
    STAGE(m = tl_parse(text, "tlasm.json"));
    if (!m) return 0;
    STAGE(w = tl_workspace(fixture, m));
    if (!w.n) {
        STAGE(w = (TlWorkspace){.root = fixture, .v = xmalloc(sizeof *w.v), .n = 1}; w.v[0] = (TlMember){"", m});
    }
    for (int i = 0; i < w.n; i++)
        for (int k = 0; k < 2; k++) {
            q = (TlReqs){0};
            STAGE(tl_require(&q, w.v[i].manifest, TABLES[k], "tlasm.json", 1, &w, i));
            if (failed && q.n) q.n--;   /* the one it stopped at is not filled in */
            /* a version's range is read once its repository's tags are fetched */
            for (int r = 0; r < q.n; r++)
                if (!strcmp(q.v[r].how, "version")) STAGE(tl_in_range(q.v[r].spec, (long long[3]){1, 2, 3}));
        }
    STAGE(q = (TlReqs){0}; tl_require(&q, m, "dependencies", "a package", 0, &w, -1));   /* a fetched one's */
    STAGE(CliJson *models = cli_json_get(m, "models");
          for (int i = 0; models && models->kind == 'a' && i < models->n; i++) tl_model(fixture, "", models->v[i], i));
    STAGE(tl_member_requires(&w));
    /* -add writes it back: as what reads the same */
    STAGE(CliBuf a = {0}; CliBuf b = {0}; tl_write(&a, m, 0); tl_write(&b, tl_parse(a.s, "tlasm.json written back"), 0);
          if (a.n != b.n || memcmp(a.s, b.s, a.n)) abort());
    return clean;
}

/* What tlasm does with a lock before it fetches or installs anything. */
__attribute__((unused)) static int lock(const char *text, const char *of) {
    clean = 1, l = m = NULL, w = (TlWorkspace){0}, ps = (TlPackages){0};
    if (*of) STAGE(m = tl_parse(of, "tlasm.json"));
    if (!m) STAGE(m = tl_parse("{\"tlasm\": 1}", "tlasm.json"));
    STAGE(w = tl_workspace(fixture, m));
    if (!w.n) STAGE(w = tl_workspace(fixture, tl_parse("{\"tlasm\": 1}", "tlasm.json")));
    STAGE(l = tl_parse(text, "tlasm.lock"));
    if (!l) return 0;
    STAGE(tl_current(l, &w));
    STAGE(ps = tl_locked(l, fixture));
    STAGE(tl_paths_current(&w, ps); tl_listed(ps, "M.tla"));
    return clean;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (!*fixture) setup();
    /* of its own size, for a read past its end to be seen */
    char *text = malloc(size + 1);
    if (!text) return 0;
    if (size) memcpy(text, data, size);
    text[size] = 0;
    size_t n = strlen(text);
    const char *second = n < size ? text + n + 1 : "";
#ifdef FUZZ_LOCK
    whole += lock(text, second);
#else
    if (*second) seed_file("m/tlasm.json", second);
    whole += manifest(text);
    if (*second) {
        seed_file("m/tlasm.json", MEMBER);
    }
#endif
    free(text);
    while (blocks.link.next != &blocks) xfree(blocks.link.next + 1);
    while (fz_n) free(fz_held[--fz_n]);
    return 0;
}

#ifndef FUZZING
int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        static uint8_t buf[1 << 20];
        if (!f) { perror(argv[i]); return 1; }
        size_t n = fread(buf, 1, sizeof buf, f);
        fclose(f);
        LLVMFuzzerTestOneInput(buf, n);
    }
    fprintf(stderr, "fuzz_tlasm: %d inputs, %ld accepted whole\n", argc - 1, whole);
    return 0;
}
#endif
