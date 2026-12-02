# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.22 | 0.50 | 4.4x | 0.96 | 0.11 | 8.4x |
| counters | 823543 | 3.54 | 0.72 | 4.9x | 2.80 | 0.21 | 13.4x |
| liveness | 38880 | 4.32 | 0.19 | 23.2x | 2.89 | 0.11 | 25.3x |
| log | 31501 | 0.66 | 0.05 | 12.7x | 0.60 | 0.02 | 26.5x |
| mutex | 11365 | 0.48 | 0.03 | 16.6x | 0.43 | 0.02 | 24.9x |
| partition | 21147 | 0.93 | 0.17 | 5.3x | 0.69 | 0.05 | 13.0x |
| queue | 183680 | 0.96 | 0.16 | 6.0x | 0.83 | 0.05 | 15.2x |
| recursion | 78125 | 1.23 | 0.23 | 5.4x | 0.85 | 0.06 | 13.1x |
| refinement | 30618 | 0.66 | 0.07 | 9.5x | 0.58 | 0.02 | 23.3x |
| symmetry | 21123 | 1.25 | 0.19 | 6.7x | 0.70 | 0.05 | 13.4x |
