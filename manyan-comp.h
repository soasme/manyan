/* manyan-comp: Manyan's compiler. The checker gives it C it generated for
   a spec (-jit); it builds the C with the system's C compiler into a
   library, in the background, and loads it. */
#ifndef MANYAN_COMP_H
#define MANYAN_COMP_H

#include <stddef.h>

/* A build cc is making. */
typedef struct ManyanCompBuild ManyanCompBuild;

/* Starts cc on the n bytes of src, in a directory of its own; NULL if it
   cannot (no fork here, a file not written). The build runs in a process
   group of its own, which manyan_comp_stop ends whole. */
ManyanCompBuild *manyan_comp_build(const char *src, size_t n);

/* Whether cc is done with b (wait: until it is); once done, *lib is the
   library loaded, or NULL if it was not built or loaded, and b is freed. */
int manyan_comp_load(ManyanCompBuild *b, int wait, void **lib);

/* Stops a build not loaded, removes its files and frees it: only in the
   process that started it, which a forked worker is not. */
void manyan_comp_abandon(ManyanCompBuild *b);

/* As manyan_comp_abandon, from a signal handler: nothing freed. */
void manyan_comp_stop(ManyanCompBuild *b);

/* The symbol name of a library loaded. */
void *manyan_comp_symbol(void *lib, const char *name);

#endif
