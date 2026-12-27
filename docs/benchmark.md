# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.54 | 0.66 | 5.4x | 2.38 | 0.32 | 7.5x |
| counters | 823543 | 5.67 | 1.44 | 3.9x | 5.16 | 0.79 | 6.6x |
| liveness | 38880 | 6.78 | 0.36 | 18.6x | 4.36 | 0.23 | 19.1x |
| log | 31501 | 1.32 | 0.09 | 14.7x | 1.26 | 0.06 | 20.6x |
| mutex | 11365 | 1.08 | 0.04 | 27.1x | 1.01 | 0.03 | 38.3x |
| partition | 21147 | 1.80 | 0.34 | 5.4x | 1.63 | 0.16 | 10.0x |
| queue | 183680 | 1.77 | 0.25 | 7.2x | 1.69 | 0.18 | 9.4x |
| recursion | 78125 | 2.14 | 0.53 | 4.0x | 1.72 | 0.27 | 6.5x |
| refinement | 30618 | 1.34 | 0.09 | 14.2x | 1.30 | 0.05 | 25.1x |
| symmetry | 21123 | 2.36 | 0.28 | 8.3x | 1.79 | 0.14 | 12.8x |
| walk | 768 | 1.99 | 0.44 | 4.5x | 1.95 | 0.20 | 9.5x |
