/* manyan_cancel: with no check running it does nothing (#1479), and one
   that comes as a check starts stops it (#1480), as does one from a signal
   handler while TLCSet("pause") waits (#1673). Run in tests/cancel. */
#define _DEFAULT_SOURCE   /* sigaction and setitimer, under -std=c11 */
#include <signal.h>
#include <stdio.h>
#include <sys/time.h>
#include <unistd.h>
#include "../manyan.h"
#include "../manyan-std.h"

static void cancel(int sig) { (void)sig, manyan_cancel(); }

static void cancel_once(int sig) {
    static volatile sig_atomic_t calls;
    if (++calls == 1) { cancel(sig); return; }
    if (write(2, "cancel: a paused check was not cancelled\n", 41) < 0) {}
    _exit(1);
}

int main(void) {
    if (manyan_std_init() || !freopen("/dev/null", "w", stdout)) return 1;
    ManyanOptions o = {.spec = "Big"};
    manyan_cancel();
    for (int i = 0; i < 4000000; i++) manyan_int(i);   /* a limit left set ends the process here */
    sigaction(SIGALRM, &(struct sigaction){.sa_handler = cancel, .sa_flags = SA_RESTART}, NULL);
    for (int i = 0; i < 5; i++) {
        int status = manyan_check(&o);
        if (status != MANYAN_OK) return fprintf(stderr, "cancel: a check after none was running: status %d\n", status), 1;
        /* by a signal, on this thread, so never before the check is entered: it lands as the last is freed */
        setitimer(ITIMER_REAL, &(struct itimerval){.it_value = {0, 100}}, NULL);
        status = manyan_check(&o);
        if (status != MANYAN_CANCELLED) return fprintf(stderr, "cancel: a check cancelled as it starts: status %d\n", status), 1;
    }
    int in[2];   /* stdin open and silent */
    if (pipe(in) || dup2(in[0], 0)) return 1;
    o.spec = "Pause";
    sigaction(SIGALRM, &(struct sigaction){.sa_handler = cancel_once}, NULL);
    /* the second signal, long after, ends a check the first did not cancel */
    setitimer(ITIMER_REAL, &(struct itimerval){.it_value = {0, 300000}, .it_interval = {10, 0}}, NULL);
    int paused = manyan_check(&o);
    if (paused != MANYAN_CANCELLED) return fprintf(stderr, "cancel: a paused check: status %d\n", paused), 1;
    fputs("cancel: passed\n", stderr);
    return 0;
}
