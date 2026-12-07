# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.20 | 0.48 | 4.5x | 0.92 | 0.11 | 8.3x |
| counters | 823543 | 3.54 | 0.69 | 5.1x | 2.75 | 0.18 | 15.1x |
| liveness | 38880 | 4.32 | 0.18 | 24.4x | 2.91 | 0.10 | 29.0x |
| log | 31501 | 0.65 | 0.05 | 12.7x | 0.57 | 0.02 | 25.3x |
| mutex | 11365 | 0.47 | 0.03 | 16.1x | 0.42 | 0.02 | 22.9x |
| partition | 21147 | 0.91 | 0.18 | 5.1x | 0.68 | 0.05 | 12.9x |
| queue | 183680 | 0.95 | 0.16 | 5.9x | 0.82 | 0.06 | 14.4x |
| recursion | 78125 | 1.20 | 0.23 | 5.3x | 0.83 | 0.06 | 13.8x |
| refinement | 30618 | 0.64 | 0.07 | 9.3x | 0.54 | 0.03 | 21.4x |
| symmetry | 21123 | 1.22 | 0.18 | 6.7x | 0.67 | 0.05 | 13.4x |
