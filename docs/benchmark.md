# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.26 | 0.63 | 5.2x | 2.25 | 0.29 | 7.7x |
| counters | 823543 | 5.44 | 1.20 | 4.5x | 5.60 | 0.77 | 7.2x |
| liveness | 38880 | 5.91 | 0.36 | 16.6x | 4.09 | 0.22 | 18.5x |
| log | 31501 | 1.22 | 0.09 | 14.2x | 1.22 | 0.06 | 20.8x |
| mutex | 11365 | 0.98 | 0.04 | 27.1x | 0.96 | 0.02 | 39.3x |
| partition | 21147 | 1.67 | 0.29 | 5.8x | 1.55 | 0.15 | 10.4x |
| queue | 183680 | 1.61 | 0.22 | 7.2x | 1.68 | 0.18 | 9.5x |
| recursion | 78125 | 2.01 | 0.45 | 4.4x | 1.68 | 0.24 | 7.1x |
| refinement | 30618 | 1.23 | 0.08 | 14.7x | 1.22 | 0.05 | 24.5x |
| symmetry | 21123 | 2.15 | 0.24 | 8.9x | 1.64 | 0.12 | 13.4x |
| walk | 768 | 1.77 | 0.32 | 5.5x | 1.78 | 0.17 | 10.5x |
