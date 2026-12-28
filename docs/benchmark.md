# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.40 | 0.47 | 5.1x | 1.62 | 0.21 | 7.7x |
| counters | 823543 | 4.04 | 0.96 | 4.2x | 3.71 | 0.57 | 6.6x |
| liveness | 38880 | 4.39 | 0.28 | 15.8x | 3.03 | 0.17 | 18.3x |
| log | 31501 | 0.94 | 0.07 | 14.4x | 0.93 | 0.04 | 22.6x |
| mutex | 11365 | 0.74 | 0.03 | 25.6x | 0.77 | 0.02 | 42.0x |
| partition | 21147 | 1.29 | 0.24 | 5.4x | 1.15 | 0.11 | 10.4x |
| queue | 183680 | 1.27 | 0.18 | 7.1x | 1.25 | 0.13 | 9.9x |
| recursion | 78125 | 1.52 | 0.35 | 4.4x | 1.33 | 0.17 | 7.9x |
| refinement | 30618 | 0.95 | 0.07 | 14.6x | 0.93 | 0.03 | 27.3x |
| symmetry | 21123 | 1.67 | 0.20 | 8.2x | 1.23 | 0.10 | 12.9x |
| walk | 768 | 1.33 | 0.26 | 5.1x | 1.30 | 0.12 | 10.8x |
