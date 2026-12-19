# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.36 | 0.38 | 6.2x | 1.60 | 0.19 | 8.3x |
| counters | 823543 | 4.09 | 0.79 | 5.2x | 4.67 | 0.53 | 8.8x |
| liveness | 38880 | 5.10 | 0.23 | 21.9x | 3.09 | 0.15 | 20.1x |
| log | 31501 | 0.92 | 0.05 | 18.1x | 0.95 | 0.05 | 20.5x |
| mutex | 11365 | 0.74 | 0.02 | 30.5x | 0.70 | 0.02 | 40.5x |
| partition | 21147 | 1.20 | 0.18 | 6.6x | 1.08 | 0.10 | 10.8x |
| queue | 183680 | 1.21 | 0.15 | 7.8x | 1.26 | 0.11 | 11.0x |
| recursion | 78125 | 1.56 | 0.31 | 5.0x | 1.31 | 0.17 | 7.6x |
| refinement | 30618 | 0.97 | 0.06 | 15.7x | 0.92 | 0.03 | 29.7x |
| symmetry | 21123 | 1.63 | 0.15 | 10.6x | 1.22 | 0.08 | 14.7x |
