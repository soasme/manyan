# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.66 | 0.66 | 5.6x | 2.41 | 0.32 | 7.5x |
| counters | 823543 | 5.81 | 1.38 | 4.2x | 5.04 | 0.77 | 6.6x |
| liveness | 38880 | 6.99 | 0.36 | 19.3x | 4.39 | 0.23 | 19.2x |
| log | 31501 | 1.38 | 0.09 | 15.4x | 1.26 | 0.06 | 20.4x |
| mutex | 11365 | 1.13 | 0.04 | 28.7x | 1.03 | 0.03 | 39.7x |
| partition | 21147 | 1.82 | 0.32 | 5.7x | 1.63 | 0.16 | 10.4x |
| queue | 183680 | 1.82 | 0.24 | 7.5x | 1.73 | 0.18 | 9.8x |
| recursion | 78125 | 2.21 | 0.51 | 4.3x | 1.79 | 0.26 | 7.0x |
| refinement | 30618 | 1.38 | 0.10 | 14.3x | 1.35 | 0.05 | 26.1x |
| symmetry | 21123 | 2.36 | 0.27 | 8.8x | 1.82 | 0.13 | 13.9x |
| walk | 768 | 1.99 | 0.41 | 4.8x | 2.00 | 0.19 | 10.4x |
