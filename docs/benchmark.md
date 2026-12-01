# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.29 | 0.50 | 4.6x | 1.02 | 0.13 | 7.9x |
| counters | 823543 | 3.79 | 0.73 | 5.2x | 3.30 | 0.23 | 14.5x |
| liveness | 38880 | 4.59 | 0.16 | 27.9x | 3.07 | 0.08 | 40.1x |
| log | 31501 | 0.68 | 0.05 | 12.9x | 0.64 | 0.02 | 26.6x |
| mutex | 11365 | 0.51 | 0.03 | 16.2x | 0.48 | 0.02 | 24.9x |
| partition | 21147 | 1.00 | 0.18 | 5.7x | 0.78 | 0.06 | 14.1x |
| queue | 183680 | 1.06 | 0.17 | 6.4x | 1.01 | 0.06 | 16.7x |
| recursion | 78125 | 1.34 | 0.23 | 5.8x | 1.00 | 0.07 | 14.5x |
| refinement | 30618 | 0.74 | 0.08 | 9.9x | 0.65 | 0.03 | 23.2x |
| symmetry | 21123 | 1.35 | 0.19 | 7.3x | 0.86 | 0.06 | 15.3x |
