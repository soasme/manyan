# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.13 | 0.37 | 5.8x | 1.41 | 0.18 | 8.0x |
| counters | 823543 | 3.67 | 0.74 | 5.0x | 3.86 | 0.44 | 8.8x |
| liveness | 38880 | 4.45 | 0.20 | 21.8x | 2.74 | 0.14 | 19.9x |
| log | 31501 | 0.82 | 0.05 | 16.8x | 0.77 | 0.04 | 21.5x |
| mutex | 11365 | 0.64 | 0.02 | 27.9x | 0.63 | 0.02 | 40.1x |
| partition | 21147 | 1.09 | 0.18 | 6.1x | 0.98 | 0.09 | 11.4x |
| queue | 183680 | 1.09 | 0.14 | 7.8x | 1.14 | 0.10 | 11.1x |
| recursion | 78125 | 1.37 | 0.30 | 4.6x | 1.12 | 0.14 | 7.9x |
| refinement | 30618 | 0.84 | 0.05 | 15.3x | 0.80 | 0.03 | 27.1x |
| symmetry | 21123 | 1.39 | 0.15 | 9.2x | 1.03 | 0.08 | 13.8x |
| walk | 768 | 1.18 | 0.26 | 4.6x | 1.19 | 0.12 | 10.3x |
