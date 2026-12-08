# Benchmark

<!-- results -->

Measured on arm64 Darwin 25.5.0, best of 10 runs, wall-clock seconds, with 1 worker and with 8.

| spec | distinct states | TLC | Manyan | speedup | TLC (8) | Manyan (8) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.19 | 0.48 | 4.6x | 0.93 | 0.11 | 8.4x |
| counters | 823543 | 3.60 | 0.69 | 5.2x | 2.79 | 0.18 | 15.2x |
| liveness | 38880 | 4.41 | 0.18 | 25.1x | 3.03 | 0.10 | 30.4x |
| log | 31501 | 0.65 | 0.05 | 12.7x | 0.57 | 0.02 | 25.1x |
| mutex | 11365 | 0.45 | 0.03 | 15.6x | 0.42 | 0.02 | 23.3x |
| partition | 21147 | 0.91 | 0.18 | 5.0x | 0.67 | 0.05 | 12.6x |
| queue | 183680 | 0.96 | 0.16 | 6.1x | 0.84 | 0.05 | 15.6x |
| recursion | 78125 | 1.21 | 0.23 | 5.3x | 0.83 | 0.06 | 13.7x |
| refinement | 30618 | 0.65 | 0.07 | 9.2x | 0.55 | 0.03 | 21.7x |
| symmetry | 21123 | 1.21 | 0.18 | 6.7x | 0.67 | 0.05 | 13.4x |
