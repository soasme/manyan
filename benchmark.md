# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.17 | 0.53 | 4.1x | 0.93 | 0.12 | 7.7x |
| counters | 823543 | 3.44 | 0.76 | 4.5x | 2.80 | 0.21 | 13.6x |
| liveness | 38880 | 4.25 | 0.18 | 24.0x | 2.91 | 0.10 | 28.2x |
| log | 31501 | 0.64 | 0.06 | 11.2x | 0.58 | 0.02 | 24.0x |
| mutex | 11365 | 0.45 | 0.03 | 14.2x | 0.41 | 0.02 | 22.2x |
| partition | 21147 | 0.90 | 0.18 | 4.9x | 0.67 | 0.05 | 12.5x |
| queue | 183680 | 0.93 | 0.17 | 5.5x | 0.81 | 0.06 | 14.3x |
| recursion | 78125 | 1.19 | 0.25 | 4.8x | 0.83 | 0.07 | 12.6x |
| refinement | 30618 | 0.63 | 0.08 | 8.4x | 0.56 | 0.03 | 20.9x |
| symmetry | 21123 | 1.20 | 0.20 | 6.1x | 0.68 | 0.05 | 12.6x |
