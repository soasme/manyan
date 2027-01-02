/* TLC's fingerprint of integers, bytes and strings, which takes the bytes
   several at a time, against the definition that takes them one at a time,
   for each polynomial. The engine of `make test-tlcfp`. */
#define main manyan_main
#include "../manyan.c"
#undef main

static uint64_t by_byte_int(uint64_t fp, int64_t x) {
    for (int i = 0; i < 4; i++) fp = fp_byte(fp, (unsigned)((uint64_t)x >> (8 * i)));
    return fp;
}

/* A string as Java's: its length in UTF-16 units, then the low byte of each. */
static uint64_t by_byte_string(uint64_t fp, const char *s, int units, const unsigned *u) {
    (void)s;
    fp = by_byte_int(fp_byte(fp, FP_STRING), units);
    for (int i = 0; i < units; i++) fp = fp_byte(fp, u[i]);
    return fp;
}

int main(void) {
    uint64_t r = 88172645463325252ULL;
#define NEXT (r ^= r << 13, r ^= r >> 7, r ^= r << 17)
    for (int k = 0; k < (int)(sizeof fp_polys / sizeof *fp_polys); k++) {
        fp_init(k);
        for (int t = 0; t < 2000; t++) {
            uint64_t fp = NEXT;
            int64_t x = (int64_t)NEXT;
            unsigned tag = (unsigned)(NEXT % 80);
            unsigned char b[150];
            size_t n = (size_t)(NEXT % 150);
            uint64_t by = fp;
            for (size_t i = 0; i < n; i++) b[i] = (unsigned char)NEXT, by = fp_byte(by, b[i]);
            char s[64];
            unsigned u[64];
            int len = (int)(NEXT % 40);
            for (int i = 0; i < len; i++) s[i] = (char)(' ' + NEXT % 95), u[i] = (unsigned char)s[i];
            s[len] = 0;
            if (fp_int(fp, x) != by_byte_int(fp, x) || fp_tag_int(fp, tag, x) != by_byte_int(fp_byte(fp, tag), x) ||
                fp_bytes(fp, b, n) != by || fp_string(fp, s) != by_byte_string(fp, s, len, u)) {
                printf("test-tlcfp: polynomial %d differs\n", k);
                return 1;
            }
        }
        /* a char past ASCII is one unit (é), or two (U+1F600) */
        unsigned u[] = {'a', 0xE9, 'b', 0xD83D, 0xDE00};
        if (fp_string(0x123456789abcdefULL, "a\xC3\xA9" "b\xF0\x9F\x98\x80") != by_byte_string(0x123456789abcdefULL, NULL, 5, u)) {
            printf("test-tlcfp: polynomial %d differs on a string past ASCII\n", k);
            return 1;
        }
    }
    return 0;
}
