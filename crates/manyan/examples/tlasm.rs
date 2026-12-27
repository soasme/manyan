//! manyan's tlasm command line: the shim of `tests/tlasm.py --impl rust`.

fn main() {
    std::process::exit(manyan::tlasm::command(std::env::args().skip(1)).into());
}
