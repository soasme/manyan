/* The executable with a claim table of 2^12 entries and results of 2^16
   bytes a worker, which nearly every level the workers expand outgrows.
   With -given-back first, it prints on standard error, after the check,
   the states the workers gave back for the search to expand alone. The
   engine of `make test-claims`. */
#define CLAIMS_LOG2 12
#define RESULTS_LOG2 16
#define main manyan_main
#include "../manyan.c"
#include "../manyan-cli.c"
#undef main

int main(int argc, char **argv) {
    int told = argc > 1 && !strcmp(argv[1], "-given-back");
    if (told) argv[1] = argv[0], argv++, argc--;
    int status = manyan_main(argc, argv);
    if (told) fprintf(stderr, "given back %lld\n", (long long)given_back);
    return status;
}
