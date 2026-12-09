# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.19 | 0.47 | 4.6x | 1.01 | 0.13 | 7.9x |
| counters | 823543 | 3.62 | 0.73 | 5.0x | 2.81 | 0.28 | 10.1x |
| liveness | 38880 | 4.70 | 0.18 | 26.3x | 3.26 | 0.11 | 28.5x |
| log | 31501 | 0.72 | 0.06 | 12.1x | 0.61 | 0.03 | 21.8x |
| mutex | 11365 | 0.50 | 0.03 | 16.5x | 0.42 | 0.02 | 22.6x |
| partition | 21147 | 0.94 | 0.19 | 4.9x | 0.78 | 0.06 | 12.6x |
| queue | 183680 | 0.96 | 0.16 | 5.9x | 0.97 | 0.05 | 17.6x |
| recursion | 78125 | 1.20 | 0.23 | 5.3x | 0.83 | 0.06 | 13.3x |
| refinement | 30618 | 0.64 | 0.08 | 7.6x | 0.56 | 0.04 | 13.9x |
| symmetry | 21123 | 1.32 | 0.21 | 6.3x | 0.83 | 0.06 | 14.3x |
