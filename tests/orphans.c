/* A wait for what another process left half made ends: in a worker once the
   search is gone, in the search once a worker is. Each wait is put where its
   writer died. The engine of `make test-orphans`. */
#define main manyan_main
#include "../manyan.c"
#undef main

static void string_wait(void) {
    static _Atomic int slots[16];
    static atomic_int count;
    for (int i = 0; i < 16; i++) slots[i] = -1;
    str_table = (int *)slots, str_table_size = 16, shared_nstrs = &count;
    intern_shared("a", 1, 0);
}

static void value_wait(void) {
    static ISlot slots[4];
    for (int i = 0; i < 4; i++) atomic_store(&slots[i].key, 1);
    islots = slots, nislots = 4, in_worker = 1;
    int found;
    intern_value("a", 1, 0, &found);
}

static void claim_wait(void) {
    static Claim c;
    atomic_store(&c.owner, (uint64_t)WRITING);
    own(&c);
}

static const struct { const char *name; void (*wait)(void); } waits[] = {
    {"a string", string_wait}, {"a value", value_wait}, {"a claim", claim_wait}};

/* Whether the other end of the pipe is closed within 10 s. */
static int closed(int fd) {
    struct pollfd p = {fd, POLLIN, 0};
    char c;
    return poll(&p, 1, 10000) == 1 && read(fd, &c, 1) == 0;
}

int main(void) {
    int failed = 0;
    for (size_t w = 0; w < sizeof waits / sizeof *waits; w++) {
        /* a worker, whose search is killed as it waits */
        int up[2];
        pid_t worker;
        if (pipe(up)) return 2;
        pid_t search = fork();
        if (!search) {
            search_pid = getpid();
            if (!fork()) {
                forked = 1, worker = getpid();
                if (write(up[1], &worker, sizeof worker) != sizeof worker) _exit(2);
                waits[w].wait();
                _exit(2);
            }
            for (;;) pause();
        }
        close(up[1]);
        if (read(up[0], &worker, sizeof worker) != sizeof worker) return 2;
        usleep(100000);
        kill(search, SIGKILL);
        waitpid(search, NULL, 0);
        if (!closed(up[0])) {
            fprintf(stderr, "test-orphans: a worker still waits for %s\n", waits[w].name);
            kill(worker, SIGKILL);
            failed = 1;
        }
        close(up[0]);

        /* the search, one of whose workers has died */
        if (pipe(up)) return 2;
        search = fork();
        if (!search) {
            static pid_t pids[1];
            if (!(pids[0] = fork())) _exit(0);
            worker_pids = pids, nforked = 1;
            dup2(up[1], 2);
            waits[w].wait();
            _exit(2);
        }
        close(up[1]);
        struct pollfd p = {up[0], POLLIN, 0};
        char said[64] = "";
        int status = 0;
        if (poll(&p, 1, 10000) != 1) kill(search, SIGKILL);
        else if (read(up[0], said, sizeof said - 1) < 0) return 2;
        waitpid(search, &status, 0);
        if (!WIFEXITED(status) || WEXITSTATUS(status) != MANYAN_ERROR || !strstr(said, "a worker stopped")) {
            fprintf(stderr, "test-orphans: the search still waits for %s\n", waits[w].name);
            failed = 1;
        }
        close(up[0]);
    }
    if (!failed) puts("orphans                    ok");
    return failed;
}
