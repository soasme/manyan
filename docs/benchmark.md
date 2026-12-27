# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.55 | 0.66 | 5.3x | 2.38 | 0.32 | 7.4x |
| counters | 823543 | 5.74 | 1.45 | 4.0x | 5.14 | 0.77 | 6.6x |
| liveness | 38880 | 6.93 | 0.36 | 19.3x | 4.45 | 0.23 | 19.5x |
| log | 31501 | 1.34 | 0.09 | 14.9x | 1.32 | 0.06 | 21.4x |
| mutex | 11365 | 1.08 | 0.04 | 27.2x | 0.99 | 0.03 | 37.7x |
| partition | 21147 | 1.81 | 0.34 | 5.3x | 1.60 | 0.16 | 9.9x |
| queue | 183680 | 1.77 | 0.25 | 7.2x | 1.67 | 0.18 | 9.3x |
| recursion | 78125 | 2.15 | 0.53 | 4.1x | 1.74 | 0.27 | 6.6x |
| refinement | 30618 | 1.37 | 0.10 | 14.1x | 1.32 | 0.05 | 24.8x |
| symmetry | 21123 | 2.33 | 0.29 | 8.1x | 1.82 | 0.14 | 12.8x |
| walk | 768 | 2.08 | 0.44 | 4.7x | 1.98 | 0.21 | 9.6x |
