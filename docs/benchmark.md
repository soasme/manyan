# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.37 | 0.47 | 5.0x | 1.62 | 0.21 | 7.5x |
| counters | 823543 | 4.01 | 0.94 | 4.2x | 3.65 | 0.55 | 6.7x |
| liveness | 38880 | 4.36 | 0.28 | 15.7x | 3.06 | 0.16 | 18.6x |
| log | 31501 | 0.93 | 0.07 | 14.2x | 0.90 | 0.04 | 22.8x |
| mutex | 11365 | 0.74 | 0.03 | 26.1x | 0.67 | 0.02 | 38.2x |
| partition | 21147 | 1.25 | 0.23 | 5.4x | 1.14 | 0.11 | 10.7x |
| queue | 183680 | 1.16 | 0.17 | 6.8x | 1.19 | 0.12 | 10.3x |
| recursion | 78125 | 1.43 | 0.35 | 4.1x | 1.24 | 0.16 | 7.7x |
| refinement | 30618 | 0.90 | 0.06 | 14.9x | 0.88 | 0.03 | 27.3x |
| symmetry | 21123 | 1.60 | 0.20 | 8.1x | 1.18 | 0.09 | 12.8x |
| walk | 768 | 1.28 | 0.26 | 5.0x | 1.30 | 0.12 | 11.2x |
