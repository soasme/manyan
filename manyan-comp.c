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

ManyanCompBuild *manyan_comp_build(const char *src, size_t n) { (void)src, (void)n; return NULL; }
int manyan_comp_load(ManyanCompBuild *b, int wait, void **lib) { (void)b, (void)wait; *lib = NULL; return 1; }
void manyan_comp_abandon(ManyanCompBuild *b) { (void)b; }
void manyan_comp_stop(ManyanCompBuild *b) { (void)b; }
void *manyan_comp_symbol(void *lib, const char *name) { (void)lib, (void)name; return NULL; }

#else
#include <dlfcn.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

struct ManyanCompBuild {
    pid_t pid, owner;
    char dir[4096], src[4200], lib[4200];
};

static void files_gone(ManyanCompBuild *b) {
    if (!getenv("MANYAN_JIT_KEEP")) unlink(b->src), unlink(b->lib), rmdir(b->dir);
}

ManyanCompBuild *manyan_comp_build(const char *src, size_t n) {
    ManyanCompBuild *b = calloc(1, sizeof *b);
    if (!b) return NULL;
    const char *tmp = getenv("TMPDIR");
    snprintf(b->dir, sizeof b->dir, "%s/manyan-jit-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    if (!mkdtemp(b->dir)) { free(b); return NULL; }
    snprintf(b->src, sizeof b->src, "%s/jit.c", b->dir);
    snprintf(b->lib, sizeof b->lib, "%s/jit.so", b->dir);
    FILE *fp = fopen(b->src, "w");
    int written = fp && fwrite(src, 1, n, fp) == n;
    if (fp && fclose(fp)) written = 0;   /* closed even when its flush fails, as on a full disk */
    pid_t pid = written ? fork() : -1;
    if (pid == 0) {
        setpgid(0, 0);
        const char *cc = getenv("MANYAN_JIT_CC");
        if (!cc || !*cc) cc = "cc";
#ifdef __linux__   /* no libc of its own, nor its headers: a static Manyan's glibc loads no other (#146) */
        execlp(cc, cc, "-O1", "-fPIC", "-shared", "-nostdlib", "-ffreestanding", "-w", "-o", b->lib, b->src, (char *)NULL);
#else
        execlp(cc, cc, "-O1", "-fPIC", "-shared", "-w", "-o", b->lib, b->src, (char *)NULL);
#endif
        _exit(127);
    }
    if (pid < 0) { files_gone(b); free(b); return NULL; }
    setpgid(pid, pid);
    b->pid = pid, b->owner = getpid();
    return b;
}

int manyan_comp_load(ManyanCompBuild *b, int wait, void **lib) {
    int status;
    *lib = NULL;
    if (waitpid(b->pid, &status, wait ? 0 : WNOHANG) != b->pid) return 0;
    if (WIFEXITED(status) && !WEXITSTATUS(status)) *lib = dlopen(b->lib, RTLD_NOW | RTLD_LOCAL);
    files_gone(b);
    free(b);
    return 1;
}

void manyan_comp_stop(ManyanCompBuild *b) {
    if (!b || b->owner != getpid()) return;   /* a worker's copy */
    if (kill(-b->pid, SIGTERM)) kill(b->pid, SIGTERM);   /* cc's own, which remove their files */
    waitpid(b->pid, NULL, 0);
    files_gone(b);
}

void manyan_comp_abandon(ManyanCompBuild *b) {
    if (!b || b->owner != getpid()) return;
    manyan_comp_stop(b);
    free(b);
}

void *manyan_comp_symbol(void *lib, const char *name) { return dlsym(lib, name); }
#endif

