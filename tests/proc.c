/* The executable, reading what Linux's /proc gives of a process from the
   directory PROC_DIR names, its status and smaps_rollup, as a kernel would
   give them. The engine of tests/proc_memory.py. */
#include <stdio.h>
#include <stdlib.h>
#define PROC_PATH(b, n, pid, file) snprintf(b, n, "%s/%s", getenv("PROC_DIR"), file)
#include "../manyan.c"
#include "../manyan-cli.c"
