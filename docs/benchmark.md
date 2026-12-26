# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.16 | 0.60 | 5.3x | 2.23 | 0.28 | 7.8x |
| counters | 823543 | 5.25 | 1.25 | 4.2x | 5.59 | 0.78 | 7.2x |
| liveness | 38880 | 5.67 | 0.35 | 16.1x | 3.97 | 0.21 | 18.7x |
| log | 31501 | 1.20 | 0.09 | 14.0x | 1.20 | 0.06 | 20.5x |
| mutex | 11365 | 0.95 | 0.04 | 25.8x | 0.90 | 0.02 | 36.8x |
| partition | 21147 | 1.63 | 0.30 | 5.4x | 1.50 | 0.15 | 9.7x |
| queue | 183680 | 1.60 | 0.23 | 7.0x | 1.64 | 0.17 | 9.5x |
| recursion | 78125 | 1.98 | 0.46 | 4.3x | 1.67 | 0.24 | 7.0x |
| refinement | 30618 | 1.21 | 0.08 | 14.4x | 1.18 | 0.05 | 23.7x |
| symmetry | 21123 | 2.08 | 0.26 | 8.1x | 1.61 | 0.13 | 12.8x |
| walk | 768 | 1.72 | 0.34 | 5.1x | 1.73 | 0.18 | 9.8x |
