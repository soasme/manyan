# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure (AMD EPYC 9V45 96-Core Processor), best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.22 | 0.36 | 6.2x | 1.44 | 0.17 | 8.3x |
| counters | 823543 | 3.66 | 0.74 | 5.0x | 3.91 | 0.48 | 8.1x |
| liveness | 38880 | 4.43 | 0.24 | 18.8x | 2.96 | 0.15 | 19.9x |
| log | 31501 | 0.88 | 0.05 | 17.6x | 0.85 | 0.04 | 21.9x |
| mutex | 11365 | 0.69 | 0.02 | 30.2x | 0.65 | 0.02 | 40.1x |
| partition | 21147 | 1.16 | 0.18 | 6.3x | 1.05 | 0.09 | 12.1x |
| queue | 183680 | 1.15 | 0.15 | 7.6x | 1.19 | 0.11 | 10.7x |
| recursion | 78125 | 1.53 | 0.31 | 4.9x | 1.23 | 0.15 | 8.1x |
| refinement | 30618 | 0.93 | 0.06 | 15.7x | 0.89 | 0.03 | 28.5x |
| symmetry | 21123 | 1.53 | 0.16 | 9.6x | 1.15 | 0.08 | 13.9x |
| walk | 768 | 1.28 | 0.26 | 4.9x | 1.32 | 0.12 | 10.9x |

Against v0.37.4, the two run in turn on the same machine:

| spec | v0.37.4 | this | change | v0.37.4 (4) | this (4) | change |
|---|---:|---:|---:|---:|---:|---:|
| closure | 0.36 | 0.36 | -1% | 0.17 | 0.17 | -1% |
| counters | 0.74 | 0.74 | -1% | 0.46 | 0.48 | +5% |
| liveness | 0.24 | 0.24 | -0% | 0.16 | 0.15 | -10% |
| log | 0.05 | 0.05 | -0% | 0.04 | 0.04 | -0% |
| mutex | 0.02 | 0.02 | +1% | 0.02 | 0.02 | -0% |
| partition | 0.18 | 0.18 | -0% | 0.09 | 0.09 | -0% |
| queue | 0.15 | 0.15 | -1% | 0.11 | 0.11 | +2% |
| recursion | 0.31 | 0.31 | +0% | 0.15 | 0.15 | +0% |
| refinement | 0.06 | 0.06 | -2% | 0.03 | 0.03 | -1% |
| symmetry | 0.16 | 0.16 | -2% | 0.08 | 0.08 | -1% |
| walk | 0.26 | 0.26 | -1% | 0.12 | 0.12 | +1% |
