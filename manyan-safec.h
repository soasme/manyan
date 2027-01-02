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
#ifndef __unsafe_indexable   /* a plain C pointer with no bounds, read only inside __unsafe */
#define __unsafe_indexable
#endif
#ifndef __unsafe_forge_single   /* a pointer to one, which safecc takes on trust */
#define __unsafe_forge_single(T, P) ((T)(P))
#endif
#ifndef __unsafe_forge_bidi_indexable   /* a pointer safecc takes on trust to have the bytes stated */
#define __unsafe_forge_bidi_indexable(T, P, S) ((T)(P))
#endif
#ifndef __bounds_proven   /* every index of this function is proven in bounds */
#define __bounds_proven
#endif
#ifndef _Unchecked        /* kept for its value: stored, copied, compared, never followed */
#define _Unchecked
#endif
#ifndef _Take             /* an owner moved out of a field, which is then NULL */
#define _Take(lv) (lv)
#endif
#ifndef _Empties          /* a parameter whose owners the function frees */
#define _Empties
#endif
#ifndef __single          /* points to one */
#define __single
#endif
#ifndef __null_terminated /* a string: a 0 follows its bytes */
#define __null_terminated
#endif
#ifndef __unsafe_forge_null_terminated   /* a string safecc takes on trust */
#define __unsafe_forge_null_terminated(T, p) ((T)(p))
#endif
#ifdef __clang__          /* _Nullable, may be NULL, is Clang's own; a pointer without one is safe-c's nonnull */
#pragma clang diagnostic ignored "-Wnullability-extension"
#pragma clang diagnostic ignored "-Wnullability-completeness"
#elif !defined(_Nullable)
#define _Nullable
#endif
#endif

#endif
