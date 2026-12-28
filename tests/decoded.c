/* The decoded states' table with two ranges of states a capacity apart, as a
   liveness check of a wide, shallow graph decodes them: their slots do not run
   into one long run, which every probe would walk. The engine of
   `make test-decoded`. */
#define main manyan_main
#include "../manyan.c"
#undef main

int main(void) {
    enum { CAP = 1 << 16 };
    static Decoded table[CAP];
    static Value *values;
    for (int k = 0; k < 2; k++)
        for (int i = 0; i < CAP / 4; i++) *decoded_slot(table, CAP, k * CAP + i) = (Decoded){k * CAP + i, &values};
    int longest = 0;
    for (int j = 0, run = 0; j < CAP; j++) {
        run = table[j].values ? run + 1 : 0;
        if (run > longest) longest = run;
    }
    if (longest < 1024) return 0;
    printf("test-decoded: a run of %d slots\n", longest);
    return 1;
}
