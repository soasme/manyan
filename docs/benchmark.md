# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.66 | 0.63 | 5.8x | 2.41 | 0.31 | 7.8x |
| counters | 823543 | 5.82 | 1.44 | 4.0x | 5.34 | 0.79 | 6.8x |
| liveness | 38880 | 7.18 | 0.37 | 19.2x | 4.55 | 0.24 | 19.1x |
| log | 31501 | 1.34 | 0.09 | 14.4x | 1.31 | 0.06 | 20.7x |
| mutex | 11365 | 1.13 | 0.04 | 28.2x | 1.05 | 0.03 | 38.6x |
| partition | 21147 | 1.87 | 0.34 | 5.6x | 1.64 | 0.16 | 10.2x |
| queue | 183680 | 1.77 | 0.25 | 7.2x | 1.71 | 0.18 | 9.6x |
| recursion | 78125 | 2.18 | 0.53 | 4.1x | 1.74 | 0.27 | 6.5x |
| refinement | 30618 | 1.39 | 0.10 | 14.2x | 1.36 | 0.05 | 25.5x |
| symmetry | 21123 | 2.37 | 0.29 | 8.2x | 1.80 | 0.14 | 12.6x |
| walk | 768 | 2.07 | 0.45 | 4.6x | 2.01 | 0.22 | 9.3x |
