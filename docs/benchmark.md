# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure (AMD EPYC 9V74 80-Core Processor), best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.04 | 0.53 | 5.7x | 1.97 | 0.24 | 8.1x |
| counters | 823543 | 5.11 | 1.20 | 4.3x | 5.07 | 0.67 | 7.6x |
| liveness | 38880 | 6.20 | 0.33 | 19.1x | 3.78 | 0.21 | 17.9x |
| log | 31501 | 1.15 | 0.07 | 15.5x | 1.11 | 0.05 | 21.1x |
| mutex | 11365 | 0.91 | 0.03 | 26.4x | 0.84 | 0.02 | 34.4x |
| partition | 21147 | 1.51 | 0.25 | 6.1x | 1.33 | 0.12 | 10.9x |
| queue | 183680 | 1.51 | 0.20 | 7.4x | 1.47 | 0.15 | 9.5x |
| recursion | 78125 | 1.90 | 0.45 | 4.3x | 1.53 | 0.22 | 7.1x |
| refinement | 30618 | 1.16 | 0.08 | 14.1x | 1.10 | 0.04 | 24.6x |
| symmetry | 21123 | 1.97 | 0.24 | 8.1x | 1.49 | 0.12 | 12.7x |
| walk | 768 | 1.62 | 0.35 | 4.6x | 1.70 | 0.16 | 10.5x |

Against v0.37.6, the two run in turn on the same machine:

| spec | v0.37.6 | this | change | v0.37.6 (4) | this (4) | change |
|---|---:|---:|---:|---:|---:|---:|
| closure | 0.53 | 0.53 | -0% | 0.24 | 0.24 | +1% |
| counters | 1.20 | 1.20 | -0% | 0.68 | 0.67 | -1% |
| liveness | 0.34 | 0.33 | -3% | 0.20 | 0.21 | +3% |
| log | 0.07 | 0.07 | +1% | 0.05 | 0.05 | +1% |
| mutex | 0.03 | 0.03 | -1% | 0.02 | 0.02 | -2% |
| partition | 0.25 | 0.25 | -1% | 0.12 | 0.12 | -0% |
| queue | 0.20 | 0.20 | +0% | 0.15 | 0.15 | +1% |
| recursion | 0.45 | 0.45 | -0% | 0.21 | 0.22 | +1% |
| refinement | 0.08 | 0.08 | +1% | 0.04 | 0.04 | +2% |
| symmetry | 0.25 | 0.24 | -0% | 0.12 | 0.12 | +0% |
| walk | 0.35 | 0.35 | -0% | 0.16 | 0.16 | -2% |
