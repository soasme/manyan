#pragma clang safe_c types
/* What POSIX declares and safe-c's headers do not: safecc believes these
   declarations (types.md), and no other compiler includes this file. */
extern int renameat(int, const char *, int, const char *);
int flock(int, int);
/* manyan.h's, which a legacy header does not say any thread may call. They
   cannot drift from manyan.h: manyan-cli.c includes both, so safecc
   (tests/safec/check.sh) rejects a declaration that differs from its. */
#include <sys/types.h>
#include <stdint.h>
void manyan_set_vacuity(int on);
void manyan_set_fp_width(int bits);
void manyan_set_fp_stop(int on);
void manyan_set_ir_roundtrip(void);
void manyan_set_partitions(int n);
void manyan_set_jit(long after);
void manyan_child_on_signal(long pid);
void manyan_set_memory_default(int on);
