# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure (AMD EPYC 9V74 80-Core Processor), best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.82 | 0.51 | 5.6x | 1.84 | 0.23 | 7.8x |
| counters | 823543 | 4.60 | 1.16 | 4.0x | 4.38 | 0.64 | 6.9x |
| liveness | 38880 | 5.75 | 0.28 | 20.4x | 3.63 | 0.19 | 19.0x |
| log | 31501 | 1.01 | 0.07 | 14.0x | 1.02 | 0.05 | 20.7x |
| mutex | 11365 | 0.85 | 0.03 | 25.4x | 0.79 | 0.02 | 34.5x |
| partition | 21147 | 1.43 | 0.24 | 6.1x | 1.23 | 0.12 | 10.6x |
| queue | 183680 | 1.38 | 0.20 | 7.1x | 1.35 | 0.14 | 9.5x |
| recursion | 78125 | 1.75 | 0.44 | 4.0x | 1.39 | 0.21 | 6.7x |
| refinement | 30618 | 1.07 | 0.08 | 13.6x | 1.03 | 0.04 | 24.6x |
| symmetry | 21123 | 1.86 | 0.23 | 8.0x | 1.37 | 0.11 | 12.3x |
| walk | 768 | 1.58 | 0.35 | 4.5x | 1.60 | 0.16 | 10.2x |

Against v0.37.5, the two run in turn on the same machine:

| spec | v0.37.5 | this | change | v0.37.5 (4) | this (4) | change |
|---|---:|---:|---:|---:|---:|---:|
| closure | 0.51 | 0.51 | +0% | 0.23 | 0.23 | +0% |
| counters | 1.18 | 1.16 | -2% | 0.64 | 0.64 | +0% |
| liveness | 0.28 | 0.28 | -0% | 0.19 | 0.19 | +2% |
| log | 0.07 | 0.07 | +0% | 0.05 | 0.05 | -0% |
| mutex | 0.03 | 0.03 | +0% | 0.02 | 0.02 | -0% |
| partition | 0.24 | 0.24 | -1% | 0.12 | 0.12 | -0% |
| queue | 0.20 | 0.20 | -0% | 0.14 | 0.14 | -1% |
| recursion | 0.44 | 0.44 | -0% | 0.21 | 0.21 | -1% |
| refinement | 0.08 | 0.08 | +0% | 0.04 | 0.04 | -1% |
| symmetry | 0.23 | 0.23 | +1% | 0.11 | 0.11 | -0% |
| walk | 0.35 | 0.35 | +0% | 0.16 | 0.16 | -0% |
