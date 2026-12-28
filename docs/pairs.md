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

The table below is from commit 6fae7a570 (CI run 51412424033). Every failing
pair comes from a filed issue, listed in
[known.toml](../tests/pairs/known.toml). `manyan-sem` gave a verdict to compare
on 96 of the specs, and 82 had a behavior to validate. The exit status, the first
error, the distinct-state count and the counterexample (each state's
variables, and where a liveness one ends) are compared, not positions. With
four workers only the length of a breadth-first safety trace is compared,
and when simulating, no trace.

<!-- table -->

| groups | legal pairs | covered | failing |
|---|---:|---:|---:|
| config x config | 103 | 103 | 0 |
| config x engine | 128 | 126 | 4 |
| config x errors | 224 | 224 | 1 |
| config x language | 414 | 413 | 1 |
| config x place | 224 | 215 | 2 |
| config x properties | 256 | 255 | 0 |
| engine x errors | 112 | 86 | 20 |
| engine x language | 208 | 206 | 4 |
| engine x place | 112 | 109 | 24 |
| engine x properties | 128 | 126 | 0 |
| errors x language | 364 | 350 | 3 |
| errors x place | 196 | 171 | 20 |
| errors x properties | 224 | 215 | 0 |
| language x language | 153 | 153 | 0 |
| language x place | 364 | 357 | 3 |
| language x properties | 416 | 414 | 0 |
| place x properties | 215 | 191 | 0 |
| properties x properties | 28 | 28 | 0 |
| all | 3869 | 3742 | 82 |

1280 specs. Triples of errors, properties and configuration: 5967 of 7870 covered.
