/* manyan-comp: Manyan's compiler. The checker gives it C it generated for
   a spec (-jit); it builds the C with the system's C compiler into a
   library, in the background, and loads it. */
#ifndef MANYAN_COMP_H
#define MANYAN_COMP_H

#include <stddef.h>
#include "manyan-safec.h"

/* A build cc is making. */
typedef struct ManyanCompBuild ManyanCompBuild;

/* Starts cc on the n bytes of src, in a directory of its own; NULL if it
   cannot (no fork here, a file not written). The build runs in a process
   group of its own, which manyan_comp_stop ends whole. */
ManyanCompBuild *_Owned _Nullable manyan_comp_build(const char *__counted_by(n) src, size_t n);

/* Whether cc is done with b (wait: until it is). */
int manyan_comp_done(ManyanCompBuild *b, int wait);

/* The library b built, loaded; NULL if it was not built or loaded. Once
   cc is done; b is freed. */
void *_Owned _Nullable manyan_comp_load(ManyanCompBuild *_Owned b);

/* Stops a build not loaded, removes its files and frees it: only in the
   process that started it, which a forked worker is not. */
void manyan_comp_abandon(ManyanCompBuild *_Owned b);

/* As manyan_comp_abandon, from a signal handler: nothing freed. */
void manyan_comp_stop(ManyanCompBuild *_Nullable b);

/* The symbol name of a library loaded. */
void *_Nullable manyan_comp_symbol(void *lib, const char *__null_terminated name);

#endif
