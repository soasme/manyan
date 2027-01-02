# @soasme/manyan-cli

[Manyan](https://github.com/soasme/manyan), a fast model checker for TLA⁺
compatible with TLC and Apalache: the same native `manyan` a
[release](https://github.com/soasme/manyan/releases) ships, for Linux, macOS
and Windows.

```sh
npx @soasme/manyan-cli -workers auto DieHard
npm install -g @soasme/manyan-cli    # then: manyan DieHard
```

The package is a launcher. npm installs one optional package of the binary for your platform
(`@soasme/manyan-cli-linux-x64`, `-linux-arm64`, `-darwin-x64`, `-darwin-arm64` or `-win32-x64`),
and the launcher runs it, with no install script and nothing fetched later. Do not install with
`--no-optional`: it skips that package. For a web page, or to call
the checker from JavaScript, use [`@soasme/manyan`](https://www.npmjs.com/package/@soasme/manyan),
the WebAssembly build.
