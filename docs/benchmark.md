# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.38 | 0.47 | 5.1x | 1.63 | 0.21 | 7.7x |
| counters | 823543 | 4.04 | 0.96 | 4.2x | 3.63 | 0.55 | 6.6x |
| liveness | 38880 | 4.41 | 0.28 | 16.0x | 3.00 | 0.17 | 17.5x |
| log | 31501 | 0.94 | 0.07 | 14.3x | 0.89 | 0.04 | 22.2x |
| mutex | 11365 | 0.72 | 0.03 | 25.2x | 0.74 | 0.02 | 41.3x |
| partition | 21147 | 1.23 | 0.23 | 5.3x | 1.13 | 0.11 | 10.4x |
| queue | 183680 | 1.27 | 0.18 | 7.1x | 1.21 | 0.12 | 9.9x |
| recursion | 78125 | 1.50 | 0.35 | 4.3x | 1.27 | 0.16 | 7.7x |
| refinement | 30618 | 0.93 | 0.06 | 14.7x | 0.94 | 0.03 | 28.1x |
| symmetry | 21123 | 1.65 | 0.20 | 8.0x | 1.20 | 0.09 | 12.8x |
| walk | 768 | 1.31 | 0.26 | 5.1x | 1.32 | 0.12 | 11.3x |
