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

<!-- table -->
