# manyan-sys

Raw Rust FFI bindings to [Manyan](https://github.com/soasme/manyan), a fast TLA⁺ model checker written in C11.

`manyan-sys` compiles `manyan.c`, `manyan-std.c` and `manyan-comp.c` from source with `cc` and exposes `manyan.h` and `manyan-std.h` field for field.

For a safe, idiomatic Rust interface, use the [`manyan`](https://crates.io/crates/manyan) crate.
