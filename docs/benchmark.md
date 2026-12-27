# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.57 | 0.67 | 5.3x | 2.38 | 0.32 | 7.5x |
| counters | 823543 | 5.61 | 1.40 | 4.0x | 4.82 | 0.77 | 6.3x |
| liveness | 38880 | 6.83 | 0.36 | 19.0x | 4.25 | 0.23 | 18.3x |
| log | 31501 | 1.31 | 0.09 | 14.4x | 1.30 | 0.06 | 21.0x |
| mutex | 11365 | 1.09 | 0.04 | 27.7x | 1.03 | 0.03 | 39.5x |
| partition | 21147 | 1.79 | 0.33 | 5.4x | 1.56 | 0.16 | 9.7x |
| queue | 183680 | 1.74 | 0.25 | 7.1x | 1.66 | 0.18 | 9.3x |
| recursion | 78125 | 2.11 | 0.51 | 4.1x | 1.69 | 0.26 | 6.6x |
| refinement | 30618 | 1.35 | 0.09 | 14.3x | 1.33 | 0.05 | 25.7x |
| symmetry | 21123 | 2.31 | 0.29 | 8.1x | 1.79 | 0.14 | 13.0x |
| walk | 768 | 2.02 | 0.44 | 4.6x | 2.01 | 0.21 | 9.8x |
