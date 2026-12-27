# manyan

Check TLA⁺ specifications with [Manyan](https://github.com/soasme/manyan), in process, without a JVM or subprocess, and get what it found as Rust values.

```toml
[dependencies]
manyan = "0.36"
```

```rust
use std::path::Path;
use manyan::{Options, Status};

fn main() -> Result<(), manyan::Error> {
    let outcome = manyan::check(Path::new("DieHard.tla"), &Options::default())?;
    match outcome.status {
        Status::Ok => println!("ok ({} distinct states)", outcome.distinct.unwrap_or(0)),
        Status::Safety => {
            println!("violated: {:?}", outcome.violated);
            for (i, state) in outcome.states.iter().enumerate() {
                println!("state {}: {state}", i + 1);
            }
        }
        other => println!("{other:?}\n{}", outcome.output),
    }
    Ok(())
}
```

`Options::simulate` checks random behaviors instead of every state, as `-simulate` does.
`Options::timeout` and `Options::memory` end a check past them with `Status::Timeout` or `Status::Memory`, which is no verdict, and the counts so far.

`manyan` builds Manyan's C11 engine from source via [`manyan-sys`](https://crates.io/crates/manyan-sys). Checks in one process run one at a time; use `Options::workers` for parallel state exploration within a check.

## Other checkers

With the `backend` feature, `manyan::backend` installs, pins, removes and runs TLC, Apalache and other TLA⁺ checkers as `manyan -backend` does ([docs/backends.md](https://github.com/soasme/manyan/blob/main/docs/backends.md)): the same cache, `tlasm.json` pin, messages and exit statuses, with no `curl` or `tar`. Linux and macOS. It adds `ureq`, `tar`, `flate2` and `sha2`. The API can change before 1.0.

## The spec manager

With the `tlasm` feature, `manyan::tlasm::command` runs `-add`, `-remove`, `-lock` and `-sync` ([docs/tlasm.md](https://github.com/soasme/manyan/blob/main/docs/tlasm.md)) with `manyan`'s messages and the same manifest and lock, workspaces included, and no `git`: `file://`, `https://` and, through the system's `ssh`, SSH sources. It adds `sha1` to what `backend` does.

It is not in a release yet.

Limits:

- A proxy from `https_proxy` or `all_proxy` must be an HTTP proxy. A SOCKS proxy, or an `https://` proxy URL, is an error.
- macOS is tested only in CI.

```rust,ignore
let tlc = manyan::backend::install("tlc", None)?;
let status = manyan::backend::run("tlc", None, &["DieHard"])?;
```

See [the manual](https://manyan.julin.ai/manual/library/) for the options, exit statuses, and C API.
