# @soasme/manyan

[Manyan](https://github.com/soasme/manyan), a fast model checker for TLA⁺
compatible with TLC and Apalache, compiled to WebAssembly: check a spec in a
web page or in Node.js with nothing else installed.

```sh
npm install @soasme/manyan
```

```js
import { run } from "@soasme/manyan";

const { status, output } = await run(["DieHard"], {
  files: { "DieHard.tla": tla, "DieHard.cfg": cfg },
});
console.log(output);  // what manyan prints, as TLC prints it
console.log(status);  // TLC's exit status: 12, an invariant is violated
```

`run(args, { files, stdin, signal })` runs manyan with the command line
`args` in a directory holding `files` (paths to text or bytes). It resolves
to the exit status, the output (standard output and error in order) and the
directory's files afterwards, so a counterexample written with
`-dumpTrace json trace.json` is `files["trace.json"]`. Aborting `signal`
stops the run and rejects; `-timeout 60` or `-memory 500M` among the `args`
stop it with a report and the counts so far, and the status 124 or 125.

It also resolves to `result`, what the check found as values, with no
text to parse:

```js
const { result } = await run(["DieHard"], { files });
result.violated;              // ["NotSolved"]
result.states.at(-1);         // { big: 4, small: 3 }
result.actions[1].name;       // "Next"
result.loop;                  // 0: the behavior ends; else the state it steps back to
result.distinct;              // 14
```

`states` holds the first counterexample the report prints whole, each a
record of the variables; `actions` the step into each, as
`TLCGet("action")` gives it, one more stepping back where there is a
loop. A TLA+ value is a boolean, number or string as itself, a tuple an
Array, a record (a function from names) an Object, another function a
Map, a set a Set, and any other, such as a model value, `{ "#tla": text }`,
TLC's text of it, which no record is: no name holds a `#`. See [index.d.ts](index.d.ts) and the manual's
[Library](https://github.com/soasme/manyan/blob/main/docs/manual.md#library).

Each run has a Worker of its own, so it does not block the page.
`npx manyan-wasm DieHard` runs it on the current directory's files.

## Model-based testing

A `Model` is a spec loaded in a Worker of its own, to step, and to generate
tests of the system it models from, as Python's `manyan.mbt` does:

```js
import { Model, replay, toItf } from "@soasme/manyan";

const model = await Model.load(["Queue"], { files });
const [init] = await model.initial();         // steps: { id, state, action, parameters, violated }
await model.next(init);                        // its successors
await model.eval(init, "Len(q)");              // an expression's value in it

for (const test of await model.sample("2 \\in got", { n: 3 })) {   // the shortest behaviors there
  await replay(test, new QueueDriver());       // rejects with a Mismatch where the system differs
  JSON.stringify(toItf(test));                 // ITF, with Quint's mbt::actionTaken and mbt::nondetPicks
}
await model.walk(new QueueDriver(), { depth: 20, seed: 1 });   // online: the spec and the system together
model.close();
```

A driver's method named as a step's action does it, given the action's
parameters (`\E v \in S : Send(v)` calls `Send({ v })`), or else its
`step(action, parameters)`; its `state()`, if it has one, shows some of the
variables, and each must be the spec's. `model.simulate({ n, depth, seed })`
gives random behaviors, and `fromItf` reads a test back.

## Other checkers: -backend

`manyan-wasm -backend tlc Spec.tla` runs another TLA+ checker, and
`-backend-install`, `-backend-pin`, `-backend-remove` and `-backend-list`
manage them, as the executable's do
([docs/backends.md](https://github.com/soasme/manyan/blob/main/docs/backends.md)):
the same cache, pin, messages and exit statuses. `-backend` runs outside
WebAssembly: Node.js downloads, checks and unpacks the checker, and runs it as
a native program. It needs no `curl` or `tar`, and Linux or macOS.
Proxies are taken from `https_proxy`, `all_proxy` and `no_proxy`; SOCKS
proxies do not work. `CURL_CA_BUNDLE` or `SSL_CERT_FILE` names the trusted
roots; without one, they are Node.js's, and from Node.js 22.15 the system's
too. On an older Node.js, add a company's CA with `NODE_EXTRA_CA_CERTS`.

## Packages: tlasm

`manyan-wasm -add`, `-remove`, `-lock` and `-sync` manage a project's TLA+
packages as the executable's do
([docs/tlasm.md](https://github.com/soasme/manyan/blob/main/docs/tlasm.md)):
the same `tlasm.json`, `tlasm.lock`, hashes, messages and exit statuses. They
run outside WebAssembly, in Node.js, and need no `git`: it reads a `file://`
repository itself, and asks an `https://` server with git's smart HTTP
protocol. Proxies and trusted roots are as for `-backend`. An `ssh://` or
`user@host:path` source is asked through the system's `ssh`, or what
`GIT_SSH_COMMAND` or `GIT_SSH` names, which has your keys and known hosts.

- Workspaces are there, `-add` of a member's directory too. Run checks from
  the workspace's root: `manyan-wasm` reads the current directory's files, so
  one started in a member does not see the root's `tlasm_modules/`.
- No git credential helper: a private https repository needs its user and
  token in the URL.
- SHA-1 repositories only.
- `manyan-wasm -test` is not there.
- Not in a browser: tlasm needs a file system and `ssh`, and git servers do
  not send the CORS headers a page would need to fetch from them.

## Differences from the executable

- One worker: WebAssembly cannot fork. `-workers` is accepted and the
  output is the same, as it is with any number of workers.
- `-allow-io` reads and writes the files given, in memory, and `IOEnv`
  is Emscripten's fixed one (`USER` is `web_user`), not the host's; `IOExec` and
  `IOEnvExec` cannot run a process, and fail.
- Memory is at most 4 GB. `-memory` counts what the heap grows by.
- A browser gives a Worker about 1 MB of stack, where Node.js gives each
  run 64 MB: it holds a recursion about a thousand calls deep (1,600 of
  one through arithmetic, as `Sum(n) == n + Sum(n - 1)`), where TLC and
  the executable hold 5000. Past that, as a runaway recursion goes, the
  run rejects instead of printing TLC's StackOverflowError; `-stack 300`
  makes manyan print that error at a depth the browser holds.

For the full command line, see [the manual](https://github.com/soasme/manyan/blob/main/docs/manual.md);
for the native executable, `pip install manyan` or a
[release](https://github.com/soasme/manyan/releases).
