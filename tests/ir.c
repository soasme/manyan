/* The IR through its public calls (manyan.h): a model built in memory
   checked as its text is, what a check reports of it, and a builder
   misused failing with its first error. The engine of `make test-ir`,
   with tests/spec_runner.py --ir. */
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#include "../manyan.h"
#include "../manyan-std.h"

static int bad, checks;

#define EXPECT(c, ...) (checks++, (c) ? 0 : (fprintf(stderr, "ir:%d: ", __LINE__), fprintf(stderr, __VA_ARGS__), fputs("\n", stderr), bad = 1))

/* ---- MODULE counter ----
   EXTENDS Naturals
   VARIABLE x
   Init == x = 0
   Next == x' = x + 1         (x \div 0 to fail in the search)
   Inv == x < 3
   ASSUME 1 \div 0 = 0        (to fail)
   ==== */
static ManyanIR *counter(int failing) {
    ManyanIR *ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "counter");
    manyan_ir_extends(ir, "Naturals");
    manyan_ir_locate(ir, 3, 10, 3, 10);
    manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);
    manyan_ir_locate(ir, 4, 9, 4, 13);
    ManyanNode init[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)};
    manyan_ir_locate(ir, 4, 1, 4, 4);
    manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, init)), 0);
    manyan_ir_locate(ir, 5, 9, 5, 18);
    ManyanNode x = manyan_ir_name(ir, "x"), plus[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 1)};
    if (failing == 2) plus[1] = manyan_ir_int(ir, 0);
    ManyanNode next[] = {manyan_ir_op(ir, MANYAN_OP_PRIME, 1, &x), manyan_ir_call(ir, failing == 2 ? "\\div" : "+", 2, plus)};
    manyan_ir_locate(ir, 5, 1, 5, 4);
    manyan_ir_add(ir, manyan_ir_define(ir, "Next", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, next)), 0);
    manyan_ir_locate(ir, 6, 12, 6, 18);
    ManyanNode limit = manyan_ir_int(ir, 3);
    manyan_ir_locate(ir, 6, 8, 6, 18);
    ManyanNode lt[] = {manyan_ir_name(ir, "x"), limit};
    manyan_ir_locate(ir, 6, 1, 6, 3);
    manyan_ir_add(ir, manyan_ir_define(ir, "Inv", 0, NULL, manyan_ir_call(ir, "<", 2, lt)), 0);
    if (failing == 1) {
        manyan_ir_locate(ir, 7, 8, 7, 14);
        ManyanNode div[] = {manyan_ir_int(ir, 1), manyan_ir_int(ir, 0)};
        ManyanNode eq[] = {manyan_ir_call(ir, "\\div", 2, div), manyan_ir_int(ir, 0)};
        manyan_ir_locate(ir, 7, 8, 7, 18);
        manyan_ir_add(ir, manyan_ir_assume(ir, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, eq)), 0);
    }
    manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");
    manyan_ir_model(ir, MANYAN_MODEL_NEXT, "Next");
    manyan_ir_model(ir, MANYAN_MODEL_INVARIANT, "Inv");
    return ir;
}

/* ---- MODULE more ----
   EXTENDS Naturals
   ---- MODULE Inner ----
   EXTENDS Naturals
   CONSTANT K
   Twice == lab :: 2 * K
   ====
   I == INSTANCE Inner WITH K <- 21
   CONSTANT D(_)
   VARIABLE x
   AXIOM FALSE                           (not evaluated)
   ASSUME I!Twice!lab = \h2A /\ D(0) = 5
   THEOREM ASSUME x = 0 PROVE x < 1
   Init == x = 0
   Next == x' = 1 - x
   Reached == x = 1
   ====
   CONSTANT D(0) = 5
   _POSSIBLE Reached */
static ManyanIR *more(void) {
    ManyanIR *ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "more");
    manyan_ir_extends(ir, "Naturals");
    manyan_ir_nested(ir, "Inner");
    manyan_ir_extends(ir, "Naturals");
    manyan_ir_add(ir, manyan_ir_constant(ir, "K", 0), 0);
    ManyanNode twice[] = {manyan_ir_int(ir, 2), manyan_ir_name(ir, "K")};
    manyan_ir_add(ir, manyan_ir_define(ir, "Twice", 0, NULL, manyan_ir_label(ir, "lab", 0, NULL, manyan_ir_call(ir, "*", 2, twice))), 0);
    manyan_ir_end(ir);
    const char *k = "K";
    ManyanNode with = manyan_ir_int(ir, 21);
    manyan_ir_add(ir, manyan_ir_instance(ir, "I", 0, NULL, "Inner", 1, &k, &with), 0);
    manyan_ir_add(ir, manyan_ir_constant(ir, "D", 1), 0);
    manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);
    manyan_ir_add(ir, manyan_ir_axiom(ir, NULL, manyan_ir_bool(ir, 0)), 0);
    ManyanNode lab[] = {manyan_ir_through(ir, manyan_ir_through(ir, manyan_ir_name(ir, "I"), "Twice", 0, NULL), "lab", 0, NULL), manyan_ir_numeral(ir, "\\h2A")};
    ManyanNode zero = manyan_ir_int(ir, 0), row[] = {manyan_ir_call(ir, "D", 1, &zero), manyan_ir_int(ir, 5)};
    ManyanNode both[] = {manyan_ir_op(ir, MANYAN_OP_EQ, 2, lab), manyan_ir_op(ir, MANYAN_OP_EQ, 2, row)};
    manyan_ir_add(ir, manyan_ir_assume(ir, NULL, manyan_ir_op(ir, MANYAN_OP_AND, 2, both)), 0);
    ManyanNode is0[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)}, below[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 1)};
    ManyanNode a = manyan_ir_op(ir, MANYAN_OP_EQ, 2, is0);
    manyan_ir_add(ir, manyan_ir_theorem(ir, NULL, manyan_ir_assume_prove(ir, 1, &a, manyan_ir_call(ir, "<", 2, below))), 0);
    ManyanNode init[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)};
    manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, init)), 0);
    ManyanNode x = manyan_ir_name(ir, "x"), minus[] = {manyan_ir_int(ir, 1), manyan_ir_name(ir, "x")};
    ManyanNode next[] = {manyan_ir_op(ir, MANYAN_OP_PRIME, 1, &x), manyan_ir_call(ir, "-", 2, minus)};
    manyan_ir_add(ir, manyan_ir_define(ir, "Next", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, next)), 0);
    ManyanNode one[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 1)};
    manyan_ir_add(ir, manyan_ir_define(ir, "Reached", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, one)), 0);
    manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");
    manyan_ir_model(ir, MANYAN_MODEL_NEXT, "Next");
    manyan_ir_model(ir, MANYAN_MODEL_POSSIBLE, "Reached");
    ManyanNode arg = manyan_ir_int(ir, 0);
    manyan_ir_assign_in(ir, NULL, "D", 1, &arg, manyan_ir_int(ir, 5));
    return ir;
}

static int quiet_check(const ManyanIR *ir, ManyanOptions *o) {
    fflush(stdout);
    int saved = dup(1);
    freopen("/dev/null", "w", stdout);
    int status = manyan_check_ir(ir, o);
    fflush(stdout);
    dup2(saved, 1), close(saved);
    return status;
}

int main(void) {
    if (manyan_std_init()) return 1;
    ManyanResult r;
    ManyanOptions o = {.check_deadlock = 1, .result = &r};

    ManyanIR *ir = counter(0);
    EXPECT(!manyan_ir_error(ir), "the counter's builder failed: %s", manyan_ir_error(ir));
    for (int again = 0; again < 2; again++) {   /* a builder is checked any number of times */
        int status = quiet_check(ir, &o);
        EXPECT(status == MANYAN_VIOLATION_SAFETY, "the counter's status %d", status);
        EXPECT(r.length == 4 && r.distinct == 4, "the counter's trace of %zu states, %lld distinct", r.length, (long long)r.distinct);
        EXPECT(r.violated[0] && !strcmp(r.violated[0], "Inv"), "Inv not named violated");
        EXPECT(manyan_error() && strstr(manyan_error(), "Invariant Inv is violated"), "manyan_error: %s", manyan_error() ? manyan_error() : "NULL");
    }
    manyan_ir_free(ir);

    ir = counter(1);   /* 1 \div 0: an error located where the builder said */
    int status = quiet_check(ir, &o);
    ManyanLocation at = manyan_error_at();
    EXPECT(status == MANYAN_VIOLATION_ASSUMPTION, "the failing counter's status %d", status);
    EXPECT(at.module && !strcmp(at.module, "counter") && at.line == 7 && at.col == 8, "the error at %s line %d: %s", at.module ? at.module : "NULL", at.line, manyan_error() ? manyan_error() : "");
    manyan_ir_free(ir);

    ir = counter(2);   /* x \div 0 in Next: the search's error, which names no expression, at the innermost one TLC was evaluating */
    quiet_check(ir, &o);
    at = manyan_error_at();
    EXPECT(at.module && at.line == 5 && at.col == 9 && at.end_col == 18, "Next's error at %s line %d, col %d to %d", at.module ? at.module : "NULL", at.line, at.col, at.end_col);
    manyan_ir_free(ir);

    ir = manyan_ir_new(MANYAN_IR_VERSION);   /* refused: no error location of the check before */
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR && manyan_error() && !manyan_error_at().module, "refused at %s", manyan_error_at().module ? manyan_error_at().module : "nowhere");
    manyan_ir_free(ir);

    ir = counter(0);   /* stepped, as manyan_explore steps a model */
    fflush(stdout);
    int saved = dup(1);
    freopen("/dev/null", "w", stdout);
    status = manyan_explore_ir(ir, &(ManyanOptions){.check_deadlock = 1});
    const char *initial = manyan_initial();
    fflush(stdout);
    dup2(saved, 1), close(saved);
    EXPECT(!status && initial && strstr(initial, "\"x\":0"), "explored: %d %s", status, initial ? initial : "NULL");
    manyan_ir_free(ir);

    ir = more();   /* nested modules, labels, selectors, numerals, AXIOM, ASSUME ... PROVE, rows and _POSSIBLE */
    EXPECT(!manyan_ir_error(ir), "more's builder failed: %s", manyan_ir_error(ir));
    status = quiet_check(ir, &o);
    EXPECT(status == MANYAN_OK && r.distinct == 2, "more's status %d, %lld distinct", status, (long long)r.distinct);
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);   /* ASSUME ... PROVE as an expression */
    manyan_ir_module(ir, "M");
    ManyanNode goal = manyan_ir_bool(ir, 1);
    manyan_ir_add(ir, manyan_ir_assume(ir, NULL, manyan_ir_assume_prove(ir, 0, NULL, goal)), 0);
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR_PARSE && manyan_error() && strstr(manyan_error(), "ASSUME ... PROVE"), "ASSUME ... PROVE assumed: %s", manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = counter(0);   /* a constant ASSUME ... PROVE theorem as a PROPERTY: refused as TLC does, never evaluated (#452) */
    manyan_ir_add(ir, manyan_ir_theorem(ir, "T", manyan_ir_assume_prove(ir, 0, NULL, manyan_ir_bool(ir, 1))), 0);
    manyan_ir_model(ir, MANYAN_MODEL_PROPERTY, "T");
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR_CONFIG && manyan_error() && strstr(manyan_error(), "theorem that TLC cannot check"),
           "a theorem's ASSUME ... PROVE as a property: %s", manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = counter(0);   /* a constant past 64 bits without -strict: said, not TLC's crash (#296) */
    manyan_ir_add(ir, manyan_ir_constant(ir, "K", 0), 0);
    manyan_ir_assign(ir, "K", manyan_ir_numeral(ir, "1180591620717411303424"));
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR && manyan_error() && strstr(manyan_error(), "1180591620717411303424, of the constant K at line "),
           "a constant past 64 bits: %s", manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = counter(0);   /* past 480 bits, which -strict does not read either */
    char digits[201];
    memset(digits, '9', 200), digits[200] = 0;
    manyan_ir_add(ir, manyan_ir_constant(ir, "K", 0), 0);
    manyan_ir_assign(ir, "K", manyan_ir_numeral(ir, digits));
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR && manyan_error() && strstr(manyan_error(), "past TLC's integers.") && !strstr(manyan_error(), "-strict"),
           "a constant past 480 bits: %s", manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);   /* \in(a) by its name: SANY's arity check */
    manyan_ir_module(ir, "M");
    ManyanNode in = manyan_ir_int(ir, 1);
    manyan_ir_add(ir, manyan_ir_assume(ir, NULL, manyan_ir_call(ir, "\\in", 1, &in)), 0);
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR_PARSE, "\\in of one argument checked");
    manyan_ir_free(ir);

    /* Misuse: each call failing keeps the first error, and a check refuses the builder. */
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    EXPECT(!manyan_ir_new(MANYAN_IR_VERSION + 1), "a version past the library's read");
    EXPECT(!manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0) && manyan_ir_error(ir), "a unit added with no module begun");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "M");
    ManyanNode one = manyan_ir_int(ir, 1), two[] = {one, one};
    EXPECT(!manyan_ir_op(ir, MANYAN_OP_EQ, 2, two), "a node used twice");
    const char *first = manyan_ir_error(ir);
    EXPECT(first && strstr(first, "a part already"), "the first error: %s", first ? first : "NULL");
    EXPECT(!manyan_ir_int(ir, 2) && manyan_ir_error(ir) == first, "a call after an error made a node");
    memset(&r, 0xAA, sizeof r);
    EXPECT(quiet_check(ir, &o) == MANYAN_ERROR && manyan_error() && !strcmp(manyan_error(), first), "a misused builder checked");
    EXPECT(!r.length && r.violated && !r.violated[0] && r.generated == -1, "a misused builder's result unwritten");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    ManyanNode bogus[] = {12345};
    EXPECT(!manyan_ir_op(ir, MANYAN_OP_NOT, 1, bogus) && manyan_ir_error(ir), "a bad handle taken");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    ManyanNode m = manyan_ir_module(ir, "M");
    manyan_ir_extends(ir, "Naturals");
    manyan_ir_locate_part(ir, m, 0, 2, 9, 2, 16);
    EXPECT(manyan_ir_error(ir), "a part of a module located");   /* its names grow: they have no places */
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    ManyanNode t = manyan_ir_bool(ir, 1);
    EXPECT(!manyan_ir_op(ir, MANYAN_OP_AND, 1, &t) && manyan_ir_error(ir), "AND of one part");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);   /* a constant of -. of a numeral, as int gives -1, and below -2^63 not */
    manyan_ir_module(ir, "neg");
    manyan_ir_extends(ir, "Integers");
    manyan_ir_add(ir, manyan_ir_constant(ir, "C", 0), 0);
    manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);
    ManyanNode start[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)}, minus[] = {manyan_ir_name(ir, "C"), manyan_ir_int(ir, -1)}, same[2], x = manyan_ir_name(ir, "x");
    same[0] = manyan_ir_op(ir, MANYAN_OP_PRIME, 1, &x), same[1] = manyan_ir_name(ir, "x");
    manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, start)), 0);
    manyan_ir_add(ir, manyan_ir_define(ir, "Next", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, same)), 0);
    manyan_ir_add(ir, manyan_ir_define(ir, "Inv", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, minus)), 0);
    manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");
    manyan_ir_model(ir, MANYAN_MODEL_NEXT, "Next");
    manyan_ir_model(ir, MANYAN_MODEL_INVARIANT, "Inv");
    ManyanNode digit = manyan_ir_numeral(ir, "1");
    manyan_ir_assign(ir, "C", manyan_ir_call(ir, "-.", 1, &digit));
    int neg = quiet_check(ir, &o);
    EXPECT(neg == 0, "a constant of -. of a numeral: status %d, %s", neg, manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    EXPECT(!manyan_ir_call(ir, NULL, 0, NULL) && !manyan_ir_name(ir, "") && manyan_ir_error(ir), "a NULL or empty name");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "M");
    EXPECT(!manyan_ir_end(ir) && manyan_ir_error(ir), "an end with no nested module");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    EXPECT(!manyan_ir_numeral(ir, "\\h2G") && manyan_ir_error(ir), "a numeral of no base's digits");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "M");
    manyan_ir_nested(ir, "N");
    EXPECT(!manyan_ir_module(ir, "P") && manyan_ir_error(ir), "a module begun in a nested one");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "M");
    manyan_ir_nested(ir, "N");
    manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);
    manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_bool(ir, 1)), 0);
    manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");
    int open = quiet_check(ir, &o);
    EXPECT(open == MANYAN_ERROR && manyan_error() && strstr(manyan_error(), "a nested module not ended"), "a check of a nested module not ended: %d, %s",
           open, manyan_error() ? manyan_error() : "NULL");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "A");
    EXPECT(!manyan_ir_module(ir, "A") && manyan_ir_error(ir) && strstr(manyan_ir_error(ir), "A twice"), "a module name twice");
    manyan_ir_free(ir);
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    ManyanNode p = manyan_ir_param(ir, "p", 0);
    EXPECT(!manyan_ir_op(ir, MANYAN_OP_NOT, 1, &p) && manyan_ir_error(ir), "a parameter taken for an expression");
    manyan_ir_free(ir);
    manyan_ir_free(NULL);
    EXPECT(!manyan_ir_bool(NULL, 1) && quiet_check(NULL, &o) == MANYAN_ERROR, "no builder");

    if (!bad) printf("ir: %d checks passed\n", checks);
    return bad;
}
