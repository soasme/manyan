/* safe-c's annotations (https://github.com/safe-c-project/safe-c) for the C
   that its compiler, safecc, checks (#1543): empty for every other
   compiler. safecc predefines __SAFE_C__ and includes its own safec.h,
   which defines them. */
#ifndef MANYAN_SAFEC_H
#define MANYAN_SAFEC_H

#ifndef __SAFE_C__
#ifndef _Owned            /* this pointer frees what it points to */
#define _Owned
#endif
#ifndef __counted_by      /* points to n elements */
#define __counted_by(n)
#endif
#ifndef __unsafe          /* a block or function safecc takes on trust */
#define __unsafe
#endif
#ifndef __bounds_proven   /* every index of this function is proven in bounds */
#define __bounds_proven
#endif
#endif

#endif
