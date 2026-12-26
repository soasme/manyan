# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.56 | 0.64 | 5.5x | 2.41 | 0.31 | 7.8x |
| counters | 823543 | 5.68 | 1.41 | 4.0x | 5.18 | 0.77 | 6.7x |
| liveness | 38880 | 6.87 | 0.36 | 19.1x | 4.50 | 0.23 | 19.9x |
| log | 31501 | 1.32 | 0.09 | 14.6x | 1.28 | 0.06 | 21.0x |
| mutex | 11365 | 1.02 | 0.04 | 26.2x | 0.98 | 0.03 | 37.9x |
| partition | 21147 | 1.80 | 0.32 | 5.7x | 1.62 | 0.15 | 10.6x |
| queue | 183680 | 1.74 | 0.24 | 7.2x | 1.66 | 0.18 | 9.4x |
| recursion | 78125 | 2.14 | 0.53 | 4.0x | 1.73 | 0.26 | 6.6x |
| refinement | 30618 | 1.35 | 0.09 | 14.3x | 1.33 | 0.05 | 26.0x |
| symmetry | 21123 | 2.38 | 0.28 | 8.7x | 1.77 | 0.13 | 13.2x |
| walk | 768 | 1.98 | 0.44 | 4.5x | 2.00 | 0.20 | 9.8x |
