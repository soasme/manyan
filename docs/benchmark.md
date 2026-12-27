# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.39 | 0.63 | 5.4x | 2.32 | 0.34 | 6.8x |
| counters | 823543 | 5.51 | 1.31 | 4.2x | 5.19 | 0.83 | 6.2x |
| liveness | 38880 | 5.99 | 0.36 | 16.9x | 3.98 | 0.24 | 16.3x |
| log | 31501 | 1.24 | 0.09 | 14.1x | 1.21 | 0.06 | 19.0x |
| mutex | 11365 | 0.99 | 0.04 | 26.1x | 0.95 | 0.03 | 37.3x |
| partition | 21147 | 1.67 | 0.31 | 5.4x | 1.54 | 0.18 | 8.6x |
| queue | 183680 | 1.63 | 0.24 | 6.9x | 1.58 | 0.19 | 8.3x |
| recursion | 78125 | 2.04 | 0.51 | 4.0x | 1.64 | 0.29 | 5.7x |
| refinement | 30618 | 1.26 | 0.09 | 14.3x | 1.22 | 0.06 | 21.8x |
| symmetry | 21123 | 2.20 | 0.26 | 8.3x | 1.72 | 0.13 | 12.9x |
| walk | 768 | 1.90 | 0.41 | 4.6x | 1.92 | 0.22 | 8.8x |
