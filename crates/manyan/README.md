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

See [the manual](https://manyan.julin.ai/manual/library/) for the options, exit statuses, and C API.
