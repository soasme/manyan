# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.27 | 0.39 | 5.9x | 1.55 | 0.19 | 8.2x |
| counters | 823543 | 3.86 | 0.77 | 5.0x | 4.17 | 0.48 | 8.7x |
| liveness | 38880 | 4.72 | 0.23 | 20.2x | 3.02 | 0.16 | 19.5x |
| log | 31501 | 0.93 | 0.05 | 17.9x | 0.88 | 0.04 | 22.7x |
| mutex | 11365 | 0.73 | 0.02 | 30.4x | 0.68 | 0.02 | 39.6x |
| partition | 21147 | 1.17 | 0.19 | 6.2x | 1.03 | 0.09 | 11.1x |
| queue | 183680 | 1.21 | 0.15 | 7.8x | 1.20 | 0.11 | 10.7x |
| recursion | 78125 | 1.51 | 0.31 | 4.9x | 1.29 | 0.15 | 8.5x |
| refinement | 30618 | 0.91 | 0.06 | 15.4x | 0.91 | 0.03 | 29.3x |
| symmetry | 21123 | 1.52 | 0.16 | 9.6x | 1.12 | 0.08 | 13.9x |
| walk | 768 | 1.25 | 0.25 | 5.0x | 1.23 | 0.12 | 10.7x |
