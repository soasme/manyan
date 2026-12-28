# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1020-azure, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.89 | 0.50 | 5.8x | 1.85 | 0.23 | 7.9x |
| counters | 823543 | 4.64 | 1.20 | 3.9x | 4.42 | 0.64 | 6.9x |
| liveness | 38880 | 5.95 | 0.30 | 19.7x | 3.58 | 0.20 | 18.1x |
| log | 31501 | 1.09 | 0.07 | 15.0x | 1.00 | 0.05 | 20.3x |
| mutex | 11365 | 0.86 | 0.03 | 25.8x | 0.80 | 0.02 | 34.9x |
| partition | 21147 | 1.45 | 0.24 | 6.0x | 1.23 | 0.12 | 10.4x |
| queue | 183680 | 1.40 | 0.20 | 7.1x | 1.33 | 0.14 | 9.4x |
| recursion | 78125 | 1.74 | 0.44 | 3.9x | 1.37 | 0.21 | 6.6x |
| refinement | 30618 | 1.07 | 0.08 | 13.6x | 1.03 | 0.04 | 25.0x |
| symmetry | 21123 | 1.85 | 0.23 | 8.0x | 1.40 | 0.11 | 12.8x |
| walk | 768 | 1.54 | 0.35 | 4.4x | 1.53 | 0.16 | 9.5x |
