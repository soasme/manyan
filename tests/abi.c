/* manyan.h's ManyanOptions and ManyanResult keep their layout: a program
   built against an older header passes the structs it knows, so a field
   is never added, moved or resized; a new option is a new entry point.
   The values are of 64-bit platforms, as 0.34.0 has them. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "../manyan.h"

#define AT(T, f, n) bad += offsetof(T, f) != (n) && fprintf(stderr, "abi: %s.%s at %zu, not %d\n", #T, #f, offsetof(T, f), (n)) > 0
#define SIZE(T, n) bad += sizeof(T) != (n) && fprintf(stderr, "abi: %s of %zu bytes, not %d\n", #T, sizeof(T), (n)) > 0

int main(void) {
    int bad = 0;
#if UINTPTR_MAX == UINT64_MAX
    SIZE(ManyanOptions, 432); AT(ManyanOptions, spec, 0); AT(ManyanOptions, config, 8); AT(ManyanOptions, check_deadlock, 16);
    AT(ManyanOptions, lncheck_end, 20);
    AT(ManyanOptions, dump, 24); AT(ManyanOptions, dump_actions, 32); AT(ManyanOptions, dump_text, 36);
    AT(ManyanOptions, nowarning, 40); AT(ManyanOptions, difftrace, 44); AT(ManyanOptions, view, 48);
    AT(ManyanOptions, keep_going, 52); AT(ManyanOptions, stack, 56); AT(ManyanOptions, user_file, 64);
    AT(ManyanOptions, workers, 72); AT(ManyanOptions, simulate, 76); AT(ManyanOptions, generate, 80);
    AT(ManyanOptions, action_stats, 84);
    AT(ManyanOptions, traces, 88); AT(ManyanOptions, depth, 96); AT(ManyanOptions, depth_given, 104);
    AT(ManyanOptions, seed, 112); AT(ManyanOptions, seed_given, 120); AT(ManyanOptions, fp, 124); AT(ManyanOptions, aril, 128);
    AT(ManyanOptions, trace_file, 136); AT(ManyanOptions, properties, 144); AT(ManyanOptions, symbolic, 152);
    AT(ManyanOptions, length, 160); AT(ManyanOptions, length_given, 168); AT(ManyanOptions, cinit, 176);
    AT(ManyanOptions, max_error, 184); AT(ManyanOptions, run_dir, 192); AT(ManyanOptions, typecheck, 200);
    AT(ManyanOptions, lint, 204); AT(ManyanOptions, fmt, 208); AT(ManyanOptions, invariants, 216);
    AT(ManyanOptions, postconditions, 224); AT(ManyanOptions, dump_trace, 232); AT(ManyanOptions, dump_traces, 240);
    AT(ManyanOptions, no_te_spec, 248); AT(ManyanOptions, te_spec, 252); AT(ManyanOptions, no_te_json, 256);
    AT(ManyanOptions, te_spec_out, 264); AT(ManyanOptions, load_trace, 272); AT(ManyanOptions, metadir, 280);
    AT(ManyanOptions, fpmem, 288); AT(ManyanOptions, checkpoint, 296); AT(ManyanOptions, recover, 304);
    AT(ManyanOptions, gzip, 312); AT(ManyanOptions, messages_as_errors, 320); AT(ManyanOptions, suppress_messages, 328);
    AT(ManyanOptions, allow_io, 336); AT(ManyanOptions, max_set_size, 344); AT(ManyanOptions, max_set_size_given, 352);
    AT(ManyanOptions, dfid, 360); AT(ManyanOptions, dfid_given, 368); AT(ManyanOptions, terse, 372);
    AT(ManyanOptions, coverage, 376); AT(ManyanOptions, coverage_given, 380); AT(ManyanOptions, tool, 384);
    AT(ManyanOptions, integers, 388); AT(ManyanOptions, validate_trace, 392); AT(ManyanOptions, strict, 400); AT(ManyanOptions, minimize, 404);
    AT(ManyanOptions, timeout, 408); AT(ManyanOptions, memory, 416); AT(ManyanOptions, result, 424); SIZE(ManyanResult, 72);
    AT(ManyanResult, length, 0); AT(ManyanResult, states, 8); AT(ManyanResult, actions, 16); AT(ManyanResult, loop, 24);
    AT(ManyanResult, violated, 32); AT(ManyanResult, generated, 40); AT(ManyanResult, distinct, 48); AT(ManyanResult, left, 56);
    AT(ManyanResult, depth, 64);
#endif
    if (!bad) puts("abi: ManyanOptions and ManyanResult as in 0.34.0");
    return bad != 0;
}
