# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.16 | 0.50 | 4.4x | 0.97 | 0.11 | 8.6x |
| counters | 823543 | 3.47 | 0.69 | 5.0x | 2.72 | 0.19 | 14.2x |
| liveness | 38880 | 4.22 | 0.15 | 28.2x | 2.91 | 0.07 | 41.2x |
| log | 31501 | 0.65 | 0.05 | 12.8x | 0.58 | 0.02 | 26.0x |
| mutex | 11365 | 0.47 | 0.03 | 16.5x | 0.43 | 0.02 | 24.7x |
| partition | 21147 | 0.91 | 0.17 | 5.3x | 0.67 | 0.05 | 12.9x |
| queue | 183680 | 0.94 | 0.16 | 6.1x | 0.82 | 0.05 | 15.3x |
| recursion | 78125 | 1.20 | 0.23 | 5.4x | 0.83 | 0.06 | 13.7x |
| refinement | 30618 | 0.64 | 0.07 | 9.3x | 0.55 | 0.02 | 22.7x |
| symmetry | 21123 | 1.21 | 0.19 | 6.5x | 0.68 | 0.05 | 13.3x |
