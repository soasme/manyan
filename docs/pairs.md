# Pair coverage

`tests/pairs` builds small specifications that combine two features, and
three of errors, properties and configuration, from the feature model in
[features.toml](../tests/pairs/features.toml). Each runs in TLC and in Manyan:
with one worker, four, `-jit`, through the IR, twice in one process,
simulated, and with `-validateTrace` on a behavior TLC prints; `manyan-sem`
judges TLC's verdict where it gives one. A pair is covered when a
specification with both features ran in TLC and reached them, and failing when
a failure needs it. The [pairs workflow](../.github/workflows/pairs.yml) runs
them weekly and keeps `coverage.json`.

```sh
python3 tests/pairs/pairs.py run --tlc "java -cp tla2tools.jar tlc2.TLC" --shard 0/10 --out shard-0.json
python3 tests/pairs/pairs.py report shard-*.json --out coverage.json --docs docs/pairs.md
```

The table below is from the first run (commit c5e190e16, next-0.36 at
9d0b3348b). That run counted as covered some features an error had kept TLC from
reaching, and its failing pairs include differences since traced to the runner.

<!-- table -->

| groups | legal pairs | covered | failing |
|---|---:|---:|---:|
| config x config | 106 | 106 | 20 |
| config x engine | 128 | 126 | 45 |
| config x errors | 224 | 224 | 27 |
| config x language | 399 | 399 | 0 |
| config x place | 192 | 192 | 9 |
| config x properties | 256 | 240 | 12 |
| engine x errors | 112 | 91 | 29 |
| engine x language | 200 | 198 | 0 |
| engine x place | 96 | 94 | 25 |
| engine x properties | 128 | 120 | 10 |
| errors x language | 350 | 332 | 0 |
| errors x place | 168 | 154 | 22 |
| errors x properties | 224 | 210 | 10 |
| language x language | 136 | 134 | 0 |
| language x place | 300 | 298 | 0 |
| language x properties | 400 | 374 | 0 |
| place x properties | 189 | 175 | 5 |
| properties x properties | 28 | 26 | 1 |
| all | 3636 | 3493 | 215 |

1186 specs. Triples of errors, properties and configuration: 6707 of 7984 covered.
