# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.19 | 0.48 | 4.6x | 0.94 | 0.11 | 8.6x |
| counters | 823543 | 3.55 | 0.70 | 5.1x | 2.78 | 0.18 | 15.3x |
| liveness | 38880 | 4.38 | 0.18 | 24.6x | 3.03 | 0.10 | 29.1x |
| log | 31501 | 0.66 | 0.05 | 12.6x | 0.58 | 0.02 | 25.4x |
| mutex | 11365 | 0.45 | 0.03 | 15.7x | 0.41 | 0.02 | 21.7x |
| partition | 21147 | 0.91 | 0.18 | 5.0x | 0.69 | 0.06 | 12.2x |
| queue | 183680 | 0.95 | 0.16 | 5.9x | 0.83 | 0.06 | 14.2x |
| recursion | 78125 | 1.21 | 0.23 | 5.3x | 0.81 | 0.07 | 12.4x |
| refinement | 30618 | 0.64 | 0.07 | 9.2x | 0.54 | 0.03 | 20.7x |
| symmetry | 21123 | 1.23 | 0.19 | 6.5x | 0.70 | 0.05 | 13.1x |
