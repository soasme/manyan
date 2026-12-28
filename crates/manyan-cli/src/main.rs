//! `manyan` as a release ships it. The first run downloads this version's
//! archive for the platform, checks it against the SHA-256 the release wrote
//! into this crate, and keeps the programs; every run then runs them.

use std::error::Error;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Arc;

use sha2::{Digest, Sha256};

const VERSION: &str = env!("CARGO_PKG_VERSION");
/// The release's SHA256SUMS; empty outside a published crate.
const SUMS: &str = include_str!("../SHA256SUMS");
const RELEASES: &str = "https://github.com/soasme/manyan/releases/download";
// The programs, and what goes beside them: the licences (the binary links other
// projects' libraries), and the certificates it reads there on Windows.
const KEPT: [&str; 6] = ["manyan", "manyan.exe", "cygwin1.dll", "LICENSE", "THIRD-PARTY-NOTICES", "cacert.pem"];

/// The release's name for this platform and its archive's.
fn archive() -> Result<String, String> {
    let (os, arch) = (std::env::consts::OS, std::env::consts::ARCH);
    let build = match (os, arch) {
        ("linux", "x86_64") => "linux-x86_64.tar.gz",
        ("linux", "aarch64") => "linux-arm64.tar.gz",
        ("macos", "x86_64") => "macos-x86_64.tar.gz",
        ("macos", "aarch64") => "macos-arm64.tar.gz",
        // on Arm, emulated, as the release ships it
        ("windows", "x86_64" | "aarch64") => "windows-x86_64.zip",
        _ => return Err(format!("no build for {os} {arch}")),
    };
    Ok(format!("manyan-{VERSION}-{build}"))
}

fn cache() -> Result<PathBuf, String> {
    let var = |name| std::env::var_os(name).filter(|v| !v.is_empty()).map(PathBuf::from);
    if let Some(dir) = var("MANYAN_CLI_CACHE") {
        return Ok(dir);
    }
    let dir = if cfg!(windows) {
        var("LOCALAPPDATA")
    } else if cfg!(target_os = "macos") {
        var("HOME").map(|home| home.join("Library/Caches"))
    } else {
        var("XDG_CACHE_HOME").or_else(|| var("HOME").map(|home| home.join(".cache")))
    };
    dir.map(|dir| dir.join("manyan-cli")).ok_or_else(|| "no home directory: set MANYAN_CLI_CACHE to a directory to keep manyan in".into())
}

// ring's provider is deprecated for having no post-quantum key exchange: the
// archive is public, and its SHA-256 is what vouches for it.
#[allow(deprecated)]
fn download(url: &str) -> Result<Vec<u8>, ureq::Error> {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let tls = ureq::tls::TlsConfig::builder().unversioned_rustls_crypto_provider(provider).build();
    let agent: ureq::Agent = ureq::Agent::config_builder().tls_config(tls).build().into();
    agent.get(url).call()?.body_mut().with_config().limit(100 << 20).read_to_vec()
}

/// The archive's bytes, from the release, or from the directory
/// `MANYAN_CLI_DIST` names; either way they must have the recorded sum.
fn fetch(name: &str) -> Result<Vec<u8>, Box<dyn Error>> {
    let want = SUMS
        .lines()
        .filter_map(|line| line.split_once("  "))
        .find(|(_, file)| *file == name)
        .map(|(sum, _)| sum)
        .ok_or_else(|| format!("this build records no SHA-256 for {name}"))?;
    let bytes = match std::env::var_os("MANYAN_CLI_DIST") {
        Some(dir) => fs::read(Path::new(&dir).join(name))?,
        None => {
            let url = format!("{RELEASES}/v{VERSION}/{name}");
            eprintln!("manyan: downloading {url}");
            download(&url)?
        }
    };
    let got: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    if got != want {
        return Err(format!("{name} has SHA-256 {got}, not {want}").into());
    }
    Ok(bytes)
}

/// Writes the archive's KEPT files, and nothing else of it, into `dir`.
fn unpack(name: &str, bytes: &[u8], dir: &Path) -> Result<(), Box<dyn Error>> {
    let keep = |path: &Path, from: &mut dyn Read| -> Result<(), Box<dyn Error>> {
        let Some(file) = path.file_name().and_then(|f| f.to_str()) else {
            return Ok(());
        };
        if !KEPT.contains(&file) {
            return Ok(());
        }
        let mut data = Vec::new();
        from.read_to_end(&mut data)?;
        fs::write(dir.join(file), data)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(dir.join(file), fs::Permissions::from_mode(0o755))?;
        }
        Ok(())
    };
    #[cfg(windows)]
    if name.ends_with(".zip") {
        let mut zip = zip::ZipArchive::new(std::io::Cursor::new(bytes))?;
        for i in 0..zip.len() {
            let mut entry = zip.by_index(i)?;
            let path = PathBuf::from(entry.name());
            keep(&path, &mut entry)?;
        }
        return Ok(());
    }
    let _ = name;
    let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(bytes));
    for entry in tar.entries()? {
        let mut entry = entry?;
        if entry.header().entry_type().is_file() {
            let path = entry.path()?.into_owned();
            keep(&path, &mut entry)?;
        }
    }
    Ok(())
}

/// The program, fetched if the cache has none: unpacked aside and renamed, so
/// that a run sees all of it or none.
fn program() -> Result<PathBuf, Box<dyn Error>> {
    let name = archive()?;
    let exe = if cfg!(windows) { "manyan.exe" } else { "manyan" };
    let cache = cache()?;
    let dir = cache.join(name.trim_end_matches(".tar.gz").trim_end_matches(".zip"));
    if !dir.join(exe).is_file() {
        let bytes = fetch(&name)?;
        let aside = cache.join(format!("tmp-{}", std::process::id()));
        fs::create_dir_all(&aside)?;
        let done = unpack(&name, &bytes, &aside).and_then(|()| Ok(fs::rename(&aside, &dir)?));
        if let Err(error) = done {
            let _ = fs::remove_dir_all(&aside);
            if !dir.join(exe).is_file() {
                return Err(error); // else another run's rename came first
            }
        }
    }
    Ok(dir.join(exe))
}

#[cfg(unix)]
fn run(mut command: Command) -> std::io::Result<ExitCode> {
    use std::os::unix::process::CommandExt;
    Err(command.exec())
}

#[cfg(windows)]
fn run(mut command: Command) -> std::io::Result<ExitCode> {
    // Ctrl-C is the child's to act on: this process waits for it.
    unsafe extern "system" fn ignore(_: u32) -> i32 {
        1
    }
    unsafe extern "system" {
        fn SetConsoleCtrlHandler(handler: Option<unsafe extern "system" fn(u32) -> i32>, add: i32) -> i32;
    }
    unsafe { SetConsoleCtrlHandler(Some(ignore), 1) };
    let status = command.status()?;
    std::process::exit(status.code().unwrap_or(1))
}

fn main() -> ExitCode {
    let result = program().and_then(|exe| {
        let mut command = Command::new(&exe);
        command.args(std::env::args_os().skip(1));
        run(command).map_err(|error| format!("cannot run {}: {error}", exe.display()).into())
    });
    result.unwrap_or_else(|error| {
        eprintln!("manyan: {error}");
        ExitCode::from(1)
    })
}
