# Releasing

A tag `vX.Y.Z` runs `.github/workflows/release.yml`, which builds, tests and
publishes. AGENTS.md says what comes before the tag.

## Release notes and -jit

A release note's `-jit` claims quote the `-jit` section of `docs/benchmark.md`,
the one-line summary under it or a row of its tables, and link the bench run
(`.github/workflows/bench.yml`) that measured it. A claim with no row there,
or measured by hand, is not made.

## Names not yet published

The `npm-cli` job publishes `@soasme/manyan-cli`, and the `crates` job the
`manyan-cli` crate, by trusted publishing, which works only for a package that
exists. So both jobs fail at 0.38.0, the first release with them. Then, from a
clean worktree of the tag:

```sh
gh release download v0.38.0 --dir /tmp/manyan-dist
python3 npm/stage.py /tmp/manyan-dist /tmp/manyan-cli
(cd /tmp/manyan-cli && npm publish --access public)
cp /tmp/manyan-dist/SHA256SUMS crates/manyan-cli/SHA256SUMS
cargo publish --manifest-path crates/Cargo.toml -p manyan-cli --allow-dirty
```

and rerun the failed jobs (`gh run rerun RUN --failed`), which find the version
there. The owner then adds the workflow as each package's trusted publisher
(environments `npm` and `crates-io`), and no later release needs a hand.
