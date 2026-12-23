# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.40 | 0.44 | 5.4x | 1.67 | 0.21 | 8.1x |
| counters | 823543 | 4.23 | 0.90 | 4.7x | 5.33 | 0.56 | 9.5x |
| liveness | 38880 | 4.36 | 0.26 | 16.9x | 3.01 | 0.16 | 19.0x |
| log | 31501 | 0.92 | 0.06 | 15.4x | 0.92 | 0.04 | 24.7x |
| mutex | 11365 | 0.72 | 0.03 | 25.2x | 0.69 | 0.02 | 35.8x |
| partition | 21147 | 1.29 | 0.21 | 6.2x | 1.15 | 0.10 | 11.5x |
| queue | 183680 | 1.28 | 0.17 | 7.7x | 1.30 | 0.12 | 11.1x |
| recursion | 78125 | 1.57 | 0.32 | 4.9x | 1.41 | 0.16 | 9.1x |
| refinement | 30618 | 0.95 | 0.06 | 15.1x | 0.94 | 0.03 | 29.1x |
| symmetry | 21123 | 1.64 | 0.18 | 9.3x | 1.24 | 0.09 | 14.3x |
| walk | 768 | 1.35 | 0.22 | 6.0x | 1.32 | 0.11 | 12.5x |
