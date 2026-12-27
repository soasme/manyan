# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.38 | 0.46 | 5.1x | 1.60 | 0.21 | 7.7x |
| counters | 823543 | 4.07 | 0.94 | 4.3x | 3.66 | 0.53 | 6.9x |
| liveness | 38880 | 4.33 | 0.27 | 15.8x | 3.03 | 0.16 | 18.6x |
| log | 31501 | 0.92 | 0.06 | 14.4x | 0.88 | 0.04 | 22.2x |
| mutex | 11365 | 0.72 | 0.03 | 25.4x | 0.74 | 0.02 | 42.0x |
| partition | 21147 | 1.26 | 0.23 | 5.4x | 1.11 | 0.11 | 10.5x |
| queue | 183680 | 1.24 | 0.17 | 7.3x | 1.20 | 0.12 | 10.3x |
| recursion | 78125 | 1.48 | 0.34 | 4.3x | 1.27 | 0.16 | 7.9x |
| refinement | 30618 | 0.92 | 0.06 | 15.1x | 0.91 | 0.03 | 27.8x |
| symmetry | 21123 | 1.61 | 0.20 | 8.0x | 1.19 | 0.09 | 12.9x |
| walk | 768 | 1.31 | 0.25 | 5.2x | 1.29 | 0.12 | 11.2x |
