/* A model built in memory and checked with no TLA+ text, through manyan.h's
   IR: x counts up from 0, and Inv says x < 3. docs/frontend.md walks
   through it. Build: cc -I. examples/ir/counter.c manyan.c manyan-std.c manyan-comp.c
   -DMANYAN_NO_MAIN -lm -lpthread */
#include <stdio.h>
#include "manyan.h"
#include "manyan-std.h"

int main(void) {
    ManyanIR *ir = manyan_ir_new(MANYAN_IR_VERSION);
    manyan_ir_module(ir, "Counter");          /* ---- MODULE Counter ---- */
    manyan_ir_extends(ir, "Naturals");        /* EXTENDS Naturals */
    manyan_ir_add(ir, manyan_ir_variable(ir, "x"), 0);   /* VARIABLE x */

    manyan_ir_locate(ir, 4, 1, 4, 13);        /* where the frontend's source has each part */
    ManyanNode init[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 0)};   /* Init == x = 0 */
    manyan_ir_add(ir, manyan_ir_define(ir, "Init", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, init)), 0);

    manyan_ir_locate(ir, 5, 1, 5, 18);
    ManyanNode x = manyan_ir_name(ir, "x"), sum[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 1)};
    ManyanNode next[] = {manyan_ir_op(ir, MANYAN_OP_PRIME, 1, &x), manyan_ir_call(ir, "+", 2, sum)};   /* Next == x' = x + 1 */
    manyan_ir_add(ir, manyan_ir_define(ir, "Next", 0, NULL, manyan_ir_op(ir, MANYAN_OP_EQ, 2, next)), 0);

    manyan_ir_locate(ir, 6, 1, 6, 12);
    ManyanNode less[] = {manyan_ir_name(ir, "x"), manyan_ir_int(ir, 3)};   /* Inv == x < 3 */
    manyan_ir_add(ir, manyan_ir_define(ir, "Inv", 0, NULL, manyan_ir_call(ir, "<", 2, less)), 0);

    manyan_ir_model(ir, MANYAN_MODEL_INIT, "Init");   /* the configuration */
    manyan_ir_model(ir, MANYAN_MODEL_NEXT, "Next");
    manyan_ir_model(ir, MANYAN_MODEL_INVARIANT, "Inv");
    if (manyan_ir_error(ir)) return fprintf(stderr, "%s\n", manyan_ir_error(ir)), 1;

    manyan_std_init();
    ManyanResult r;
    ManyanOptions o = {.check_deadlock = 1, .result = &r};
    int status = manyan_check_ir(ir, &o);     /* prints TLC's report */
    printf("status %d, %s violated, %zu states\n", status, r.violated[0], r.length);
    manyan_ir_free(ir);
    return 0;
}
