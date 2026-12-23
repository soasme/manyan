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

The table below is from commit 3bffbf56d (CI run 51369757045). The nine specs
whose failures that run did not match to an issue were rerun after a fix to the
runner, and their rows replaced. Every failing pair comes from a filed issue,
listed in [known.toml](../tests/pairs/known.toml). `manyan-sem` gave a verdict
to compare on 79 of the specs, and 67 had a behavior to validate.

<!-- table -->

| groups | legal pairs | covered | failing |
|---|---:|---:|---:|
| config x config | 106 | 106 | 3 |
| config x engine | 128 | 126 | 20 |
| config x errors | 224 | 224 | 1 |
| config x language | 415 | 414 | 1 |
| config x place | 224 | 211 | 1 |
| config x properties | 256 | 255 | 0 |
| engine x errors | 112 | 86 | 20 |
| engine x language | 208 | 207 | 4 |
| engine x place | 112 | 109 | 32 |
| engine x properties | 128 | 126 | 0 |
| errors x language | 364 | 353 | 2 |
| errors x place | 196 | 181 | 19 |
| errors x properties | 224 | 217 | 0 |
| language x language | 153 | 153 | 0 |
| language x place | 364 | 361 | 2 |
| language x properties | 416 | 411 | 0 |
| place x properties | 215 | 189 | 0 |
| properties x properties | 28 | 28 | 0 |
| all | 3873 | 3757 | 105 |

1202 specs. Triples of errors, properties and configuration: 6300 of 7984 covered.
