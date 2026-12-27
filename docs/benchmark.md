# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.66 | 0.52 | 5.1x | 1.90 | 0.24 | 7.8x |
| counters | 823543 | 4.51 | 1.03 | 4.4x | 4.85 | 0.63 | 7.7x |
| liveness | 38880 | 4.85 | 0.30 | 16.2x | 3.40 | 0.17 | 20.0x |
| log | 31501 | 1.03 | 0.07 | 14.6x | 0.99 | 0.05 | 20.8x |
| mutex | 11365 | 0.80 | 0.03 | 25.8x | 0.78 | 0.02 | 37.8x |
| partition | 21147 | 1.39 | 0.26 | 5.3x | 1.29 | 0.13 | 9.9x |
| queue | 183680 | 1.39 | 0.19 | 7.4x | 1.42 | 0.14 | 9.9x |
| recursion | 78125 | 1.63 | 0.39 | 4.2x | 1.41 | 0.20 | 7.1x |
| refinement | 30618 | 1.04 | 0.07 | 15.2x | 1.01 | 0.04 | 24.2x |
| symmetry | 21123 | 1.80 | 0.22 | 8.2x | 1.35 | 0.10 | 12.9x |
| walk | 768 | 1.49 | 0.29 | 5.1x | 1.51 | 0.15 | 10.0x |
