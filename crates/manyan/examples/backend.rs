//! `manyan`'s `-backend` command line on [`manyan::backend`], which
//! tests/backends.py and tests/backends_parity.py hold against the executable.

#[cfg(unix)]
fn main() -> std::process::ExitCode {
    manyan::backend::command(std::env::args().skip(1)).into()
}

#[cfg(not(unix))]
fn main() {}
