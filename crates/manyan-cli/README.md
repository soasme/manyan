# manyan-cli

[Manyan](https://github.com/soasme/manyan), a fast model checker for TLA⁺
compatible with TLC and Apalache, as a command.

```sh
cargo install manyan-cli
manyan -workers auto DieHard
```

The first run downloads the archive of this version's
[release](https://github.com/soasme/manyan/releases) for your platform (Linux,
macOS or Windows), checks it against the SHA-256 the release wrote into the
crate, and keeps the program in your cache directory, or `MANYAN_CLI_CACHE`.
Later runs use it. The crate carries no third-party code: the licences of
the libraries linked into the program are in the archive's
`THIRD-PARTY-NOTICES`, unpacked beside it. To check specs from Rust code, use the
[`manyan`](https://crates.io/crates/manyan) crate.
