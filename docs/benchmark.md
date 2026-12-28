# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.43 | 0.61 | 5.6x | 2.41 | 0.34 | 7.1x |
| counters | 823543 | 5.56 | 1.33 | 4.2x | 5.54 | 0.85 | 6.5x |
| liveness | 38880 | 6.06 | 0.37 | 16.5x | 4.22 | 0.24 | 17.8x |
| log | 31501 | 1.27 | 0.09 | 14.2x | 1.23 | 0.07 | 18.7x |
| mutex | 11365 | 1.01 | 0.04 | 25.8x | 1.01 | 0.03 | 38.2x |
| partition | 21147 | 1.75 | 0.31 | 5.7x | 1.52 | 0.18 | 8.4x |
| queue | 183680 | 1.67 | 0.24 | 6.9x | 1.68 | 0.20 | 8.6x |
| recursion | 78125 | 2.12 | 0.53 | 4.0x | 1.71 | 0.30 | 5.7x |
| refinement | 30618 | 1.29 | 0.09 | 13.9x | 1.26 | 0.06 | 22.4x |
| symmetry | 21123 | 2.25 | 0.28 | 8.2x | 1.73 | 0.14 | 12.3x |
| walk | 768 | 2.00 | 0.43 | 4.7x | 1.96 | 0.23 | 8.6x |
