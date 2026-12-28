/* Stands for manyan-cli.c in the safe-c check until it lands (#1540): uses
   each annotation of manyan-safec.h once. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include "../../manyan-safec.h"

__bounds_proven static int total(const int *__counted_by(n) a, size_t n) {
    int s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}

static void release(int *_Owned p) { free(p); }

int main(void) {
    int a[] = {1, 2, 3};
    int *_Owned p = malloc(sizeof *p);
    if (!p) return 1;
    *p = total(a, 3);
    uintptr_t at = (uintptr_t)p;
    int v;
    __unsafe {   /* a pointer made of an address: safecc takes it on trust */
        v = *(const int *)at;
    }
    printf("%d\n", v);
    release(p);
    return 0;
}
