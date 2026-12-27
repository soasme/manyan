# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.56 | 0.66 | 5.4x | 2.40 | 0.32 | 7.4x |
| counters | 823543 | 5.63 | 1.42 | 4.0x | 5.06 | 0.78 | 6.5x |
| liveness | 38880 | 6.92 | 0.36 | 19.3x | 4.40 | 0.23 | 19.0x |
| log | 31501 | 1.30 | 0.09 | 14.3x | 1.28 | 0.06 | 20.6x |
| mutex | 11365 | 1.08 | 0.04 | 27.2x | 1.07 | 0.03 | 40.3x |
| partition | 21147 | 1.81 | 0.33 | 5.5x | 1.60 | 0.16 | 9.9x |
| queue | 183680 | 1.74 | 0.25 | 7.0x | 1.70 | 0.18 | 9.3x |
| recursion | 78125 | 2.19 | 0.53 | 4.1x | 1.79 | 0.27 | 6.6x |
| refinement | 30618 | 1.42 | 0.10 | 14.3x | 1.37 | 0.05 | 25.7x |
| symmetry | 21123 | 2.39 | 0.29 | 8.2x | 1.84 | 0.14 | 12.9x |
| walk | 768 | 2.01 | 0.45 | 4.5x | 2.09 | 0.21 | 9.9x |
