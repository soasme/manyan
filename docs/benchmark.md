# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.19 | 0.48 | 4.6x | 0.91 | 0.11 | 8.2x |
| counters | 823543 | 3.52 | 0.73 | 4.8x | 2.73 | 0.19 | 14.1x |
| liveness | 38880 | 4.33 | 0.18 | 24.1x | 2.87 | 0.10 | 27.3x |
| log | 31501 | 0.65 | 0.05 | 12.3x | 0.56 | 0.02 | 23.1x |
| mutex | 11365 | 0.45 | 0.03 | 17.0x | 0.41 | 0.02 | 22.4x |
| partition | 21147 | 0.91 | 0.18 | 4.9x | 0.67 | 0.06 | 12.0x |
| queue | 183680 | 0.93 | 0.16 | 6.0x | 0.83 | 0.05 | 15.6x |
| recursion | 78125 | 1.20 | 0.23 | 5.1x | 0.82 | 0.06 | 13.2x |
| refinement | 30618 | 0.64 | 0.06 | 11.6x | 0.56 | 0.02 | 23.2x |
| symmetry | 21123 | 1.21 | 0.23 | 5.1x | 0.67 | 0.05 | 12.3x |
