# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.31 | 0.85 | 3.9x | 1.96 | 0.23 | 8.6x |
| counters | 823543 | 5.13 | 1.10 | 4.7x | 4.83 | 0.35 | 13.9x |
| liveness | 38880 | 6.88 | 0.26 | 26.0x | 4.35 | 0.17 | 25.2x |
| log | 31501 | 1.09 | 0.08 | 13.4x | 0.96 | 0.04 | 21.5x |
| mutex | 11365 | 0.79 | 0.05 | 17.2x | 0.70 | 0.03 | 22.2x |
| partition | 21147 | 1.38 | 0.34 | 4.0x | 1.30 | 0.12 | 10.8x |
| queue | 183680 | 1.59 | 0.25 | 6.3x | 1.44 | 0.10 | 13.9x |
| recursion | 78125 | 1.70 | 0.40 | 4.2x | 1.26 | 0.14 | 9.2x |
| refinement | 30618 | 1.09 | 0.10 | 10.7x | 0.85 | 0.05 | 17.0x |
| symmetry | 21123 | 1.56 | 0.26 | 5.9x | 1.09 | 0.08 | 14.0x |
