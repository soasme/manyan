/* manyan_cancel: with no check running it does nothing (#1479), and one
   that comes as a check starts stops it (#1480). Run in tests/cancel. */
#define _DEFAULT_SOURCE   /* sigaction and setitimer, under -std=c11 */
#include <signal.h>
#include <stdio.h>
#include <sys/time.h>
#include "../manyan.h"
#include "../manyan-std.h"

static void cancel(int sig) { (void)sig, manyan_cancel(); }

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
    fputs("cancel: passed\n", stderr);
    return 0;
}
