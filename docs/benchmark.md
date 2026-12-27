# Benchmark

<!-- results -->

Measured on x86_64 Linux 7.0.0-1018-aws, best of 10 runs, wall-clock seconds, with 1 worker and with 4.

| spec | distinct states | TLC | Manyan | speedup | TLC (4) | Manyan (4) | speedup |
|---|---:|---:|---:|---:|---:|---:|---:|
| closure | 65536 | 2.35 | 0.48 | 4.9x | 1.63 | 0.21 | 7.7x |
| counters | 823543 | 4.03 | 0.93 | 4.3x | 3.49 | 0.53 | 6.6x |
| liveness | 38880 | 4.33 | 0.28 | 15.7x | 2.88 | 0.17 | 17.3x |
| log | 31501 | 0.90 | 0.06 | 14.1x | 0.88 | 0.04 | 22.2x |
| mutex | 11365 | 0.71 | 0.03 | 25.0x | 0.74 | 0.02 | 42.0x |
| partition | 21147 | 1.23 | 0.23 | 5.3x | 1.13 | 0.11 | 10.5x |
| queue | 183680 | 1.21 | 0.17 | 7.1x | 1.19 | 0.12 | 10.2x |
| recursion | 78125 | 1.48 | 0.34 | 4.3x | 1.26 | 0.16 | 7.9x |
| refinement | 30618 | 0.91 | 0.06 | 15.2x | 0.88 | 0.03 | 27.0x |
| symmetry | 21123 | 1.58 | 0.20 | 7.9x | 1.21 | 0.09 | 13.0x |
| walk | 768 | 1.27 | 0.25 | 5.0x | 1.29 | 0.12 | 10.9x |
