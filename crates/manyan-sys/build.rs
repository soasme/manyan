use std::path::Path;

fn main() {
    let dir = if Path::new("../../manyan.c").exists() { Path::new("../..") } else { Path::new("manyan") };
    for f in ["manyan.c", "manyan-std.c", "manyan-comp.c", "manyan.h", "manyan-std.h", "manyan-comp.h", "manyan-safec.h"] {
        println!("cargo:rerun-if-changed={}", dir.join(f).display());
    }
    cc::Build::new()
        .std("c11")
        .files([dir.join("manyan.c"), dir.join("manyan-std.c"), dir.join("manyan-comp.c")])
        .opt_level(2)
        .warnings(false)
        .compile("manyan");
    if !cfg!(target_os = "windows") {
        println!("cargo:rustc-link-lib=m");
    }
}
