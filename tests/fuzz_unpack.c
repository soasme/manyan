/* libFuzzer over deps/unpack.h: no archive, whatever its bytes, writes or
 * links outside the directory it is unpacked into, and one refused leaves no
 * link. make fuzz-unpack-libfuzzer. */
#include <dirent.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <sys/resource.h>

#include "../deps/unpack.h"

static char top[PATH_MAX], out[PATH_MAX], file[PATH_MAX];

#define CHECK(x) ((x) ? (void)0 : (fprintf(stderr, "fuzz_unpack: %s\n", #x), abort()))

static void join(char to[PATH_MAX], const char *dir, const char *name) {
    CHECK((size_t)snprintf(to, PATH_MAX, "%s/%s", dir, name) < PATH_MAX);
}

/* Removes what is under dir, checking each link: where it resolves at all,
 * under out; after a refusal, none is there. */
static void clear(const char *dir, int failed) {
    CHECK(chmod(dir, 0700) == 0); /* an archive's modes may forbid it */
    DIR *d = opendir(dir);
    CHECK(d);
    for (struct dirent *e; (e = readdir(d));) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, ".."))
            continue;
        char path[PATH_MAX], real[PATH_MAX];
        join(path, dir, e->d_name);
        struct stat st;
        CHECK(lstat(path, &st) == 0);
        if (S_ISDIR(st.st_mode)) {
            clear(path, failed);
            CHECK(rmdir(path) == 0);
            continue;
        }
        if (S_ISLNK(st.st_mode)) {
            CHECK(!failed);
            size_t n = strlen(out);
            if (realpath(path, real))
                CHECK(!strncmp(real, out, n) && (!real[n] || real[n] == '/'));
        }
        CHECK(unlink(path) == 0);
    }
    closedir(d);
}

/* dir has these two names and no other: nothing was written beside out. */
static void only(const char *dir, const char *a, const char *b) {
    DIR *d = opendir(dir);
    CHECK(d);
    for (struct dirent *e; (e = readdir(d));)
        CHECK(!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..") || !strcmp(e->d_name, a) || !strcmp(e->d_name, b));
    closedir(d);
}

/* The descriptor the next open would take. */
static int next_fd(void) {
    int fd = open("/dev/null", O_RDONLY);
    CHECK(fd >= 0 && close(fd) == 0);
    return fd;
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc, (void)argv;
    char made[] = "/tmp/fuzz-unpack-XXXXXX", real[PATH_MAX], dir[PATH_MAX];
    CHECK(mkdtemp(made) && realpath(made, real));
    join(top, real, "top");
    join(dir, top, "in");
    join(out, dir, "out");
    join(file, top, "archive");
    CHECK(mkdir(top, 0700) == 0 && mkdir(dir, 0700) == 0);
    /* an entry of a huge size or offset is not to fill the disk */
    struct rlimit big = {1 << 26, 1 << 26};
    CHECK(signal(SIGXFSZ, SIG_IGN) != SIG_ERR && setrlimit(RLIMIT_FSIZE, &big) == 0);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    char dir[PATH_MAX], error[512];
    join(dir, top, "in");
    int fd = open(file, O_WRONLY | O_CREAT | O_TRUNC, 0600);
    CHECK(fd >= 0 && write(fd, data, size) == (ssize_t)size && close(fd) == 0);
    CHECK(mkdir(out, 0700) == 0);
    int free_fd = next_fd();
    int failed = unpack(file, out, error, sizeof error);
    CHECK(next_fd() == free_fd); /* unpack left nothing open */
    only(top, "in", "archive");
    only(dir, "out", "out");
    clear(out, failed);
    CHECK(rmdir(out) == 0);
    return 0;
}
