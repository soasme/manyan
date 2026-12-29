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
