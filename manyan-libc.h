#pragma clang safe_c types
/* What POSIX declares and safe-c's headers do not: safecc believes these
   declarations (types.md), and no other compiler includes this file. */
extern int renameat(int, const char *, int, const char *);
