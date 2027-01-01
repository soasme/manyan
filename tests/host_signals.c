/* A host that handles signals of its own: a worker that dies still ends the
   check (#1738). Run in tests/host_signals. */
#define _DEFAULT_SOURCE   /* sigaction, setitimer and setenv, under -std=c11 */
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/time.h>
#include <unistd.h>
#include "../manyan.h"
#include "../manyan-std.h"

static volatile sig_atomic_t ticks;

static void tick(int sig) {
    if (sig != SIGALRM) return;
    if (++ticks == 3000) {   /* a minute: the check waits for ever */
        static const char late[] = "host_signals: a check did not end\n";
        if (write(2, late, sizeof late - 1)) _exit(1);
        _exit(1);
    }
}

int main(void) {
    if (manyan_std_init() || !freopen("/dev/null", "w", stdout)) return 1;
    struct sigaction own = {.sa_handler = tick, .sa_flags = SA_RESTART};
    sigaction(SIGALRM, &own, NULL);
    sigaction(SIGCHLD, &own, NULL);
    setitimer(ITIMER_REAL, &(struct itimerval){{0, 20000}, {0, 20000}}, NULL);

    setenv("MANYAN_DIE_CLAIMED", "1", 1);   /* as tests/worker_death.py */
    ManyanOptions dies = {.spec = "Die", .workers = 4, .coverage = 999, .coverage_given = 1};
    for (int i = 0; i < 3; i++) {
        ticks = 0;
        int status = manyan_check(&dies);
        if (status != MANYAN_ERROR) return fprintf(stderr, "host_signals: a check with a worker that died: status %d\n", status), 1;
    }
    fputs("host_signals: passed\n", stderr);
    return 0;
}
