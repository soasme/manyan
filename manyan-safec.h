/* safe-c's annotations (https://github.com/safe-c-project/safe-c) for the C
   that its compiler, safecc, checks (#1543): empty for every other
   compiler. safecc predefines __SAFE_C__ and includes its own safec.h,
   which defines them. */
#ifndef MANYAN_SAFEC_H
#define MANYAN_SAFEC_H

#ifdef __SAFE_C__
/* curl's type check of setopt's argument takes fread and fwrite by address,
   which safecc does not check; gcc and clang's builds keep it. */
#define CURL_DISABLE_TYPECHECK
#endif

#ifndef __SAFE_C__
#ifndef _Take             /* lv's pointer, which leaves lv NULL */
#define _Take(lv) (__extension__({ __typeof__(lv) *take_p = &(lv), take_v = *take_p; *take_p = 0; take_v; }))
#endif
#ifndef _Static           /* points only at literals and globals */
#define _Static
#endif
#ifndef _Empties          /* frees what the struct owns */
#define _Empties
#endif
#ifndef _Owned_by         /* owned, and f frees it */
#define _Owned_by(f)
#endif
#ifndef _Owned            /* this pointer frees what it points to */
#define _Owned
#endif
#ifndef __counted_by      /* points to n elements */
#define __counted_by(n)
#endif
#ifndef __counted_by_or_null   /* NULL, or n elements */
#define __counted_by_or_null(n)
#endif
#ifndef __unsafe          /* a block or function safecc takes on trust */
#define __unsafe
#endif
#ifndef __bounds_proven   /* every index of this function is proven in bounds */
#define __bounds_proven
#endif
#ifndef __bidi_indexable  /* points within known bounds */
#define __bidi_indexable
#endif
#ifndef __single          /* points to one */
#define __single
#endif
#ifndef __null_terminated /* a string: a 0 follows its bytes */
#define __null_terminated
#endif
#ifndef __unsafe_indexable   /* bounds safecc knows nothing of */
#define __unsafe_indexable
#endif
#ifndef __indexable       /* carries its own bounds */
#define __indexable
#endif
#ifndef __null_terminated_to_indexable   /* a string and its bounds, found */
#define __null_terminated_to_indexable(p) (p)
#endif
#ifndef __unsafe_forge_null_terminated   /* a string safecc takes on trust */
#define __unsafe_forge_null_terminated(T, p) ((T)(p))
#endif
#ifndef __unsafe_null_terminated_to_indexable   /* a string as bytes to index */
#define __unsafe_null_terminated_to_indexable(P) (P)
#endif
#ifndef __unsafe_forge_single   /* one, which safecc takes on trust */
#define __unsafe_forge_single(T, p) ((T)(p))
#endif
#ifndef __unsafe_forge_bidi_indexable   /* n bytes safecc takes on trust */
#define __unsafe_forge_bidi_indexable(T, p, n) ((T)(p))
#endif
#ifdef __clang__          /* _Nullable, may be NULL, is Clang's own */
#pragma clang diagnostic ignored "-Wnullability-extension"
#pragma clang diagnostic ignored "-Wnullability-completeness"
#elif !defined(_Nullable)
#define _Nullable
#endif
#endif

#endif
