# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.48 | 0.63 | 5.5x | 2.45 | 0.34 | 7.1x |
| counters | 823543 | 5.62 | 1.29 | 4.4x | 5.35 | 0.83 | 6.5x |
| liveness | 38880 | 5.94 | 0.37 | 16.2x | 4.19 | 0.23 | 18.5x |
| log | 31501 | 1.25 | 0.09 | 14.5x | 1.22 | 0.06 | 19.2x |
| mutex | 11365 | 1.01 | 0.04 | 26.9x | 0.96 | 0.03 | 37.8x |
| partition | 21147 | 1.72 | 0.30 | 5.8x | 1.58 | 0.17 | 9.1x |
| queue | 183680 | 1.68 | 0.24 | 7.1x | 1.62 | 0.19 | 8.6x |
| recursion | 78125 | 2.13 | 0.50 | 4.3x | 1.68 | 0.28 | 5.9x |
| refinement | 30618 | 1.29 | 0.09 | 14.5x | 1.25 | 0.06 | 22.7x |
| symmetry | 21123 | 2.25 | 0.26 | 8.7x | 1.69 | 0.13 | 13.1x |
| walk | 768 | 1.93 | 0.39 | 4.9x | 1.93 | 0.21 | 9.2x |
