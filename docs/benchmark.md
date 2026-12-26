# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.90 | 0.50 | 5.8x | 1.90 | 0.24 | 8.1x |
| counters | 823543 | 4.69 | 1.14 | 4.1x | 4.40 | 0.63 | 7.0x |
| liveness | 38880 | 5.83 | 0.27 | 21.2x | 3.54 | 0.18 | 19.4x |
| log | 31501 | 1.05 | 0.07 | 14.7x | 1.00 | 0.05 | 20.7x |
| mutex | 11365 | 0.83 | 0.03 | 25.7x | 0.75 | 0.02 | 34.4x |
| partition | 21147 | 1.36 | 0.23 | 6.0x | 1.21 | 0.11 | 11.0x |
| queue | 183680 | 1.39 | 0.19 | 7.2x | 1.36 | 0.14 | 9.7x |
| recursion | 78125 | 1.76 | 0.42 | 4.2x | 1.36 | 0.20 | 6.9x |
| refinement | 30618 | 1.03 | 0.08 | 13.3x | 1.02 | 0.04 | 25.1x |
| symmetry | 21123 | 1.84 | 0.22 | 8.3x | 1.36 | 0.11 | 12.9x |
| walk | 768 | 1.56 | 0.32 | 4.8x | 1.56 | 0.15 | 10.6x |
