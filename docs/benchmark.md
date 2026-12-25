# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.87 | 0.53 | 5.4x | 2.00 | 0.25 | 8.1x |
| counters | 823543 | 4.99 | 1.03 | 4.9x | 5.41 | 0.63 | 8.6x |
| liveness | 38880 | 5.08 | 0.30 | 17.1x | 3.46 | 0.18 | 18.8x |
| log | 31501 | 1.10 | 0.07 | 15.5x | 1.05 | 0.05 | 21.8x |
| mutex | 11365 | 0.89 | 0.03 | 29.1x | 0.88 | 0.02 | 42.7x |
| partition | 21147 | 1.52 | 0.24 | 6.3x | 1.36 | 0.13 | 10.9x |
| queue | 183680 | 1.52 | 0.20 | 7.7x | 1.52 | 0.15 | 10.4x |
| recursion | 78125 | 1.82 | 0.38 | 4.8x | 1.59 | 0.20 | 7.9x |
| refinement | 30618 | 1.11 | 0.07 | 16.0x | 1.10 | 0.04 | 26.4x |
| symmetry | 21123 | 1.97 | 0.20 | 9.7x | 1.47 | 0.10 | 14.2x |
| walk | 768 | 1.59 | 0.27 | 5.9x | 1.62 | 0.14 | 11.3x |
