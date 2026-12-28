# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 3.62 | 0.63 | 5.8x | 2.42 | 0.31 | 7.9x |
| counters | 823543 | 5.68 | 1.46 | 3.9x | 5.26 | 0.80 | 6.6x |
| liveness | 38880 | 7.30 | 0.37 | 19.8x | 4.58 | 0.25 | 18.3x |
| log | 31501 | 1.39 | 0.09 | 15.1x | 1.35 | 0.06 | 21.3x |
| mutex | 11365 | 1.16 | 0.04 | 28.5x | 1.07 | 0.03 | 38.9x |
| partition | 21147 | 1.89 | 0.33 | 5.6x | 1.64 | 0.16 | 10.0x |
| queue | 183680 | 1.82 | 0.26 | 7.1x | 1.77 | 0.18 | 9.6x |
| recursion | 78125 | 2.26 | 0.53 | 4.2x | 1.82 | 0.27 | 6.7x |
| refinement | 30618 | 1.43 | 0.10 | 14.5x | 1.35 | 0.05 | 25.1x |
| symmetry | 21123 | 2.43 | 0.30 | 8.1x | 1.88 | 0.15 | 12.9x |
| walk | 768 | 2.04 | 0.46 | 4.5x | 2.10 | 0.21 | 10.0x |
