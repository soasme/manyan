/* manyan-std: the operators TLC computes in Java for its modules and for
   CommunityModules', as native operators of manyan.h. See docs/std.md. */
#ifndef MANYAN_STD_H
#define MANYAN_STD_H

#include "manyan.h"

/* Defines them all with manyan_define, once however often it is called.
   Returns 0, or -1 when out of memory. */
int manyan_std_init(void);

/* The text of the module NAME that is built in (Apalache or Variants), as a
   module file, or NULL. Call manyan_std_init first. manyan.c's. */
const char *manyan_std_source(const char *name);

/* f[x] for f a function kept as its definition, as one over Nat, which has
   no table to search. manyan.c's. */
ManyanValue *manyan_std_at(ManyanValue *f, ManyanValue *x);

/* The domain of a function over an infinite one; NULL for another value.
   manyan.c's. */
ManyanValue *manyan_std_infinite(ManyanValue *f);
/* realloc and free of a block that the check frees as the next one starts
   where nothing has freed it before. manyan.c's. */
void *manyan_std_realloc(void *p, size_t n);
void manyan_std_free(void *p);

#endif
