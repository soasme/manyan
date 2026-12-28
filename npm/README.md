# @soasme/manyan-cli

[Manyan](https://github.com/soasme/manyan), a fast model checker for TLA⁺
compatible with TLC and Apalache: the same native `manyan` a
[release](https://github.com/soasme/manyan/releases) ships, for Linux, macOS
and Windows.

```sh
npx @soasme/manyan-cli -workers auto DieHard
npm install -g @soasme/manyan-cli    # then: manyan DieHard
```

The package carries every platform's binary and runs the one that matches,
with no install script and nothing fetched later. For a web page, or to call
the checker from JavaScript, use [`@soasme/manyan`](https://www.npmjs.com/package/@soasme/manyan),
the WebAssembly build.
