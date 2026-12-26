# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.69 | 0.66 | 5.6x | 2.48 | 0.32 | 7.7x |
| counters | 823543 | 5.81 | 1.47 | 4.0x | 5.28 | 0.80 | 6.6x |
| liveness | 38880 | 7.02 | 0.37 | 19.0x | 4.47 | 0.23 | 19.6x |
| log | 31501 | 1.36 | 0.09 | 14.9x | 1.33 | 0.06 | 21.1x |
| mutex | 11365 | 1.11 | 0.04 | 28.1x | 1.06 | 0.03 | 39.8x |
| partition | 21147 | 1.80 | 0.33 | 5.4x | 1.63 | 0.16 | 10.2x |
| queue | 183680 | 1.79 | 0.25 | 7.3x | 1.73 | 0.18 | 9.7x |
| recursion | 78125 | 2.17 | 0.53 | 4.1x | 1.79 | 0.27 | 6.7x |
| refinement | 30618 | 1.35 | 0.10 | 14.2x | 1.30 | 0.05 | 24.8x |
| symmetry | 21123 | 2.32 | 0.29 | 8.0x | 1.79 | 0.14 | 12.7x |
| walk | 768 | 1.95 | 0.43 | 4.5x | 1.94 | 0.20 | 9.5x |
