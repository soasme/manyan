# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.54 | 0.69 | 5.1x | 2.35 | 0.32 | 7.4x |
| counters | 823543 | 5.59 | 1.42 | 3.9x | 4.96 | 0.77 | 6.4x |
| liveness | 38880 | 6.68 | 0.35 | 18.8x | 4.37 | 0.22 | 20.3x |
| log | 31501 | 1.32 | 0.09 | 14.7x | 1.28 | 0.06 | 20.9x |
| mutex | 11365 | 1.07 | 0.04 | 27.3x | 1.01 | 0.03 | 39.1x |
| partition | 21147 | 1.79 | 0.32 | 5.6x | 1.58 | 0.16 | 10.1x |
| queue | 183680 | 1.73 | 0.24 | 7.1x | 1.68 | 0.18 | 9.6x |
| recursion | 78125 | 2.11 | 0.51 | 4.1x | 1.71 | 0.26 | 6.6x |
| refinement | 30618 | 1.36 | 0.09 | 14.7x | 1.28 | 0.05 | 24.7x |
| symmetry | 21123 | 2.33 | 0.29 | 8.1x | 1.76 | 0.14 | 13.0x |
| walk | 768 | 2.11 | 0.43 | 4.9x | 1.94 | 0.21 | 9.4x |
