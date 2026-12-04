# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.28 | 0.51 | 4.5x | 1.05 | 0.13 | 8.3x |
| counters | 823543 | 3.64 | 0.74 | 4.9x | 3.04 | 0.22 | 13.9x |
| liveness | 38880 | 4.71 | 0.21 | 22.8x | 3.40 | 0.11 | 30.0x |
| log | 31501 | 0.83 | 0.06 | 13.8x | 0.75 | 0.03 | 27.2x |
| mutex | 11365 | 0.63 | 0.04 | 17.8x | 0.57 | 0.02 | 25.9x |
| partition | 21147 | 1.16 | 0.24 | 4.9x | 1.06 | 0.08 | 13.4x |
| queue | 183680 | 1.34 | 0.20 | 6.8x | 1.14 | 0.08 | 13.5x |
| recursion | 78125 | 1.42 | 0.26 | 5.5x | 1.04 | 0.08 | 13.3x |
| refinement | 30618 | 0.78 | 0.08 | 10.0x | 0.70 | 0.03 | 22.7x |
| symmetry | 21123 | 1.40 | 0.20 | 7.0x | 0.87 | 0.06 | 14.3x |
