# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.37 | 0.39 | 6.1x | 1.60 | 0.19 | 8.4x |
| counters | 823543 | 4.11 | 0.83 | 4.9x | 4.69 | 0.51 | 9.2x |
| liveness | 38880 | 5.36 | 0.29 | 18.5x | 3.32 | 0.19 | 17.9x |
| log | 31501 | 1.00 | 0.05 | 18.7x | 0.96 | 0.04 | 24.0x |
| mutex | 11365 | 0.80 | 0.03 | 31.6x | 0.76 | 0.02 | 41.9x |
| partition | 21147 | 1.28 | 0.18 | 7.1x | 1.18 | 0.09 | 12.8x |
| queue | 183680 | 1.32 | 0.16 | 8.1x | 1.29 | 0.12 | 10.7x |
| recursion | 78125 | 1.66 | 0.34 | 5.0x | 1.37 | 0.16 | 8.4x |
| refinement | 30618 | 1.01 | 0.06 | 15.7x | 0.96 | 0.03 | 28.5x |
| symmetry | 21123 | 1.66 | 0.16 | 10.1x | 1.27 | 0.08 | 15.1x |
| walk | 768 | 1.42 | 0.27 | 5.3x | 1.44 | 0.12 | 11.7x |
