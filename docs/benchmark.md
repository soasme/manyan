# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.36 | 0.47 | 5.0x | 1.61 | 0.21 | 7.7x |
| counters | 823543 | 4.01 | 0.91 | 4.4x | 3.52 | 0.51 | 6.9x |
| liveness | 38880 | 4.24 | 0.27 | 15.9x | 2.84 | 0.16 | 17.7x |
| log | 31501 | 0.90 | 0.06 | 14.6x | 0.89 | 0.04 | 23.4x |
| mutex | 11365 | 0.70 | 0.03 | 25.2x | 0.68 | 0.02 | 39.8x |
| partition | 21147 | 1.23 | 0.22 | 5.6x | 1.09 | 0.10 | 11.0x |
| queue | 183680 | 1.19 | 0.17 | 7.2x | 1.19 | 0.11 | 10.5x |
| recursion | 78125 | 1.43 | 0.34 | 4.2x | 1.26 | 0.16 | 8.0x |
| refinement | 30618 | 0.89 | 0.06 | 15.1x | 0.87 | 0.03 | 27.3x |
| symmetry | 21123 | 1.59 | 0.18 | 8.7x | 1.18 | 0.09 | 13.6x |
| walk | 768 | 1.28 | 0.24 | 5.4x | 1.26 | 0.11 | 11.5x |
