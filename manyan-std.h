/* manyan-std: the operators TLC computes in Java for its modules and for
   CommunityModules', as native operators of manyan.h. See docs/std.md. */
#ifndef MANYAN_STD_H
#define MANYAN_STD_H

#include "manyan.h"

/* Defines them all with manyan_define, once however often it is called.
   Returns 0, or -1 when out of memory. */
int manyan_std_init(void);

/* f[x] for f a function kept as its definition, as one over Nat, which has
   no table to search. manyan.c's. */
ManyanValue *manyan_std_at(ManyanValue *f, ManyanValue *x);

/* The domain of a function over an infinite one; NULL for another value.
   manyan.c's. */
ManyanValue *manyan_std_infinite(ManyanValue *f);

#endif
