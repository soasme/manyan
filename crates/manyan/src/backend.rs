//! Other TLA⁺ model checkers, as `manyan -backend` runs them
//! ([docs/backends.md](https://github.com/soasme/manyan/blob/main/docs/backends.md)):
//! install, pin, remove and run TLC, Apalache and the others of
//! soasme/tlaplus-mc-standalone, with no `curl` or `tar`. Linux and macOS.
//!
//! The cache, the pin in `tlasm.json`, the messages and the exit statuses are
//! the `manyan` executable's, so the two share what they install. As it does,
//! these functions say on standard error what they install and what a pin
//! leaves unchecked.
//!
//! ```no_run
//! let tlc = manyan::backend::install("tlc", None)?;
//! println!("{}", tlc.dir.display());
//! let status = manyan::backend::run("tlc", None, &["DieHard"])?;
//! # Ok::<(), manyan::backend::Error>(())
//! ```

// This ports manyan.c's bk_*, byte for byte: keep the two in step, which
// tests/backends_parity.py checks.

use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs;
use std::io::{self, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::sync::{Arc, Mutex, Once, OnceLock};

use flate2::read::MultiGzDecoder;
use sha2::{Digest, Sha256};
use ureq::http::Uri;
use ureq::tls::{PemItem, RootCerts, TlsConfig};

const RELEASES: &str = "https://github.com/soasme/tlaplus-mc-standalone/releases/download";
const INDEX: &str = "https://github.com/soasme/tlaplus-mc-standalone/releases/latest/download/index.json";
const USAGE: &str = "usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC | -backend-list [-all] | -backend-install NAME[@VERSION] | -backend-remove NAME[@VERSION] | -backend-pin NAME[@VERSION]";
const ERROR: u8 = 255;

/// Why nothing was done: the line `manyan` prints, which `Display` gives.
#[derive(Debug)]
pub struct Error(pub(crate) String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Error>;

fn err<T>(message: impl fmt::Display) -> Result<T> {
    Err(Error(format!("manyan: {message}")))
}

/// An error about tlasm.json itself.
fn tl_err<T>(message: impl fmt::Display) -> Result<T> {
    Err(Error(format!("tlasm: {message}")))
}

fn say(line: impl fmt::Display) {
    let _ = writeln!(io::stderr(), "{line}");
}

fn out(line: impl fmt::Display) {
    let _ = writeln!(io::stdout(), "{line}");
}

fn lossy(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

fn env(names: &[&str]) -> Option<String> {
    names.iter().find_map(|n| std::env::var(n).ok().filter(|v| !v.is_empty()))
}

/// An installed checker.
#[derive(Debug, Clone)]
pub struct Checker {
    pub name: String,
    pub version: String,
    /// The release of soasme/tlaplus-mc-standalone it came from.
    pub release: String,
    /// Of its archive.
    pub sha256: String,
    /// Where it is installed: its executable is `dir/NAME/bin/NAME`.
    pub dir: PathBuf,
}

/// A checker the latest release has for this system.
#[derive(Debug, Clone)]
pub struct Available {
    pub name: String,
    pub version: String,
    /// Whether this version is installed.
    pub installed: bool,
}

/* ------------------------------------------------------------------ files */

/// path's tree removed, its directories made writable first; whether it is gone (#321).
fn remove_tree(path: &Path) -> bool {
    fn writable(p: &Path) {
        let Ok(meta) = fs::symlink_metadata(p) else {
            return;
        };
        if !meta.is_dir() {
            return;
        }
        let mode = meta.permissions().mode() | 0o700;
        let _ = fs::set_permissions(p, fs::Permissions::from_mode(mode));
        for e in fs::read_dir(p).into_iter().flatten().flatten() {
            writable(&e.path());
        }
    }
    writable(path);
    let _ = fs::remove_dir_all(path);
    fs::symlink_metadata(path).is_err()
}

fn mkdirs(path: &Path) -> Result<()> {
    match fs::create_dir_all(path) {
        Err(e) if e.kind() != io::ErrorKind::AlreadyExists => err(format_args!("cannot make {}", path.display())),
        _ => Ok(()),
    }
}

/// The scratch directories now held, for a signal to remove.
static SCRATCH: Mutex<Vec<PathBuf>> = Mutex::new(Vec::new());

/// A directory of its own, removed when dropped.
struct Scratch(PathBuf);

impl Scratch {
    fn new(parent: &Path) -> Result<Scratch> {
        let mut template = parent.as_os_str().as_bytes().to_vec();
        template.extend_from_slice(b"/.tmp-XXXXXX\0");
        // SAFETY: template ends in a NUL and in the Xs mkdtemp writes over.
        if unsafe { libc::mkdtemp(template.as_mut_ptr().cast()) }.is_null() {
            return err(format_args!("cannot make a directory in {}", parent.display()));
        }
        template.pop();
        let path = PathBuf::from(OsStr::from_bytes(&template));
        SCRATCH.lock().unwrap().push(path.clone());
        Ok(Scratch(path))
    }

    /// For what is read of the releases.
    fn tmp() -> Result<Scratch> {
        Scratch::new(Path::new(&env(&["TMPDIR"]).unwrap_or_else(|| "/tmp".into())))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        remove_tree(&self.0);
        SCRATCH.lock().unwrap().retain(|p| *p != self.0);
    }
}

/// A symlinked path (a manifest shared by projects) is written through.
fn save(path: &Path, data: &[u8]) -> Result<()> {
    let real = match fs::symlink_metadata(path) {
        Ok(m) if m.is_symlink() => fs::canonicalize(path).unwrap_or_else(|_| path.to_owned()),
        _ => path.to_owned(),
    };
    let mut staged = real.clone().into_os_string();
    staged.push(format!(".tmp{}", std::process::id()));
    let staged = PathBuf::from(staged);
    let write = || -> io::Result<()> {
        let mode = fs::metadata(&real).ok().map(|m| m.permissions());
        fs::write(&staged, data)?;
        if let Some(mode) = mode {
            fs::set_permissions(&staged, mode)?;
        }
        fs::rename(&staged, &real)
    };
    write().or_else(|_| {
        let _ = fs::remove_file(&staged);
        tl_err(format_args!("cannot write {}", real.display()))
    })
}

/* ------------------------------------------------------------------- JSON */

// manyan.c's json_parse and tl_write: keys keep their order, repeats and all,
// and numbers are written back as read.
#[derive(Debug, Clone)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    Number(Vec<u8>),
    String(Vec<u8>),
    Array(Vec<Json>),
    Object(Vec<(Vec<u8>, Json)>),
}

impl Json {
    pub(crate) fn get(&self, key: &[u8]) -> Option<&Json> {
        match self {
            Json::Object(o) => o.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    fn bytes(&self, key: &str) -> Option<&[u8]> {
        match self.get(key.as_bytes()) {
            Some(Json::String(s)) => Some(s),
            _ => None,
        }
    }

    pub(crate) fn str(&self, key: &str) -> Option<String> {
        self.bytes(key).map(lossy)
    }

    /// The value of key, in its place, put there if there is none.
    pub(crate) fn entry(&mut self, key: &[u8], otherwise: Json) -> Option<&mut Json> {
        let Json::Object(o) = self else { return None };
        let at = o.iter().position(|(k, _)| k == key).unwrap_or_else(|| {
            o.push((key.to_vec(), otherwise));
            o.len() - 1
        });
        Some(&mut o[at].1)
    }

    pub(crate) fn set(&mut self, key: &[u8], value: Json) {
        if let Some(at) = self.entry(key, Json::Null) {
            *at = value;
        }
    }
}

pub(crate) fn string(s: &str) -> Json {
    Json::String(s.as_bytes().to_vec())
}

struct Parser<'a> {
    s: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.get(self.at).copied()
    }

    fn space(&mut self, and: &[u8]) {
        while self.peek().is_some_and(|c| b" \t\r\n".contains(&c) || and.contains(&c)) {
            self.at += 1;
        }
    }

    fn hex4(&self, at: usize) -> Option<u32> {
        let h = self.s.get(at..at + 4)?;
        if !h.iter().all(u8::is_ascii_hexdigit) {
            return None;
        }
        u32::from_str_radix(std::str::from_utf8(h).ok()?, 16).ok()
    }

    /// The value here, read leniently.
    fn value(&mut self, depth: u32) -> Option<Json> {
        self.space(b"");
        if depth > 64 {
            return None;
        }
        let c = self.peek()?;
        match c {
            b'{' | b'[' => {
                let (mut object, mut array) = (Vec::new(), Vec::new());
                self.at += 1;
                loop {
                    self.space(b",");
                    if self.peek()? == if c == b'{' { b'}' } else { b']' } {
                        self.at += 1;
                        return Some(if c == b'{' { Json::Object(object) } else { Json::Array(array) });
                    }
                    if c == b'{' {
                        let Json::String(key) = self.value(depth + 1)? else {
                            return None;
                        };
                        self.space(b"");
                        if self.peek()? != b':' {
                            return None;
                        }
                        self.at += 1;
                        object.push((key, self.value(depth + 1)?));
                    } else {
                        array.push(self.value(depth + 1)?);
                    }
                }
            }
            b'"' => {
                let mut out = Vec::new();
                self.at += 1;
                while self.peek()? != b'"' {
                    let mut e = self.peek()?;
                    if e == b'\\' {
                        self.at += 1;
                        e = self.peek()?;
                        if e == b'u' {
                            let mut u = self.hex4(self.at + 1)?;
                            self.at += 4;
                            let low = (0xd800..0xdc00).contains(&u) && self.s.get(self.at + 1..self.at + 3) == Some(br"\u");
                            if let Some(low @ 0xdc00..0xe000) = low.then(|| self.hex4(self.at + 3)).flatten() {
                                u = 0x10000 + ((u - 0xd800) << 10) + (low - 0xdc00);
                                self.at += 6;
                            }
                            match char::from_u32(u) {
                                Some(c) => out.extend_from_slice(c.encode_utf8(&mut [0; 4]).as_bytes()),
                                // a lone surrogate, as its three bytes: manyan.c's
                                None => {
                                    out.extend_from_slice(&[0xe0 | (u >> 12) as u8, 0x80 | (u >> 6 & 0x3f) as u8, 0x80 | (u & 0x3f) as u8])
                                }
                            }
                            self.at += 1;
                            continue;
                        }
                        e = match e {
                            b'b' => 8,
                            b'f' => 12,
                            b'n' => b'\n',
                            b'r' => b'\r',
                            b't' => b'\t',
                            other => other,
                        };
                    }
                    out.push(e);
                    self.at += 1;
                }
                self.at += 1;
                Some(Json::String(out))
            }
            _ => {
                let rest = &self.s[self.at..];
                for (word, v) in [("true", Json::Bool(true)), ("false", Json::Bool(false)), ("null", Json::Null)] {
                    if rest.starts_with(word.as_bytes()) {
                        self.at += word.len();
                        return Some(v);
                    }
                }
                let n = rest.iter().position(|c| !c.is_ascii_alphanumeric() && !b"+-.".contains(c)).unwrap_or(rest.len());
                // the longest start of it that is a number, as strtod takes
                let n = (1..=n).rev().find(|&i| std::str::from_utf8(&rest[..i]).is_ok_and(|s| s.parse::<f64>().is_ok()))?;
                self.at += n;
                Some(Json::Number(rest[..n].to_vec()))
            }
        }
    }
}

fn parse(s: &[u8]) -> Option<Json> {
    Parser { s, at: 0 }.value(0)
}

fn read_json(path: &Path) -> Option<Json> {
    parse(&fs::read(path).ok()?)
}

fn quote(out: &mut Vec<u8>, s: &[u8]) {
    out.push(b'"');
    for &c in s {
        match c {
            8 => out.extend_from_slice(br"\b"),
            b'\t' => out.extend_from_slice(br"\t"),
            b'\n' => out.extend_from_slice(br"\n"),
            12 => out.extend_from_slice(br"\f"),
            b'\r' => out.extend_from_slice(br"\r"),
            b'"' | b'\\' => out.extend_from_slice(&[b'\\', c]),
            0..0x20 => out.extend_from_slice(format!("\\u{c:04x}").as_bytes()),
            _ => out.push(c),
        }
    }
    out.push(b'"');
}

/// An object's members, with their keys, or an array's.
type Items<'a> = Vec<(Option<&'a [u8]>, &'a Json)>;

/// j on lines of their own, but an array of scalars on one.
pub(crate) fn write_json(out: &mut Vec<u8>, j: &Json, depth: usize) {
    let (open, close, items): (u8, u8, Items) = match j {
        Json::Null => return out.extend_from_slice(b"null"),
        Json::Bool(b) => return out.extend_from_slice(b.to_string().as_bytes()),
        Json::Number(n) => return out.extend_from_slice(n),
        Json::String(s) => return quote(out, s),
        Json::Array(a) => (b'[', b']', a.iter().map(|v| (None, v)).collect()),
        Json::Object(o) => (b'{', b'}', o.iter().map(|(k, v)| (Some(&k[..]), v)).collect()),
    };
    let flat = open == b'[' && items.iter().all(|(_, v)| !matches!(v, Json::Array(_) | Json::Object(_)));
    let lines = !flat && !items.is_empty();
    out.push(open);
    for (i, (key, v)) in items.iter().enumerate() {
        if i > 0 {
            out.push(b',');
        }
        if lines {
            out.push(b'\n');
            out.resize(out.len() + 2 * depth + 2, b' ');
        }
        if let Some(key) = key {
            quote(out, key);
            out.extend_from_slice(b": ");
        }
        write_json(out, v, depth + 1);
    }
    if lines {
        out.push(b'\n');
        out.resize(out.len() + 2 * depth, b' ');
    }
    out.push(close);
}

/* -------------------------------------------------------------- downloads */

/// The proxy host is reached through, as curl takes it from the environment.
pub(crate) fn proxy_of(host: &str) -> std::result::Result<Option<ureq::Proxy>, ureq::Error> {
    let Some(proxy) = env(&["https_proxy", "HTTPS_PROXY", "all_proxy", "ALL_PROXY"]) else {
        return Ok(None);
    };
    let host = host.trim_matches(['[', ']']).to_ascii_lowercase();
    for no in env(&["no_proxy", "NO_PROXY"]).unwrap_or_default().split(',') {
        let no = no.trim().to_ascii_lowercase();
        let no = no.strip_prefix('.').unwrap_or(&no);
        if no == "*" || (!no.is_empty() && (host == no || host.ends_with(&format!(".{no}")))) {
            return Ok(None);
        }
    }
    let url = if proxy.contains("://") { proxy } else { format!("http://{proxy}") };
    let Some(rest) = url.strip_prefix("http://") else {
        return Err(ureq::Error::InvalidProxyUrl);
    };
    // curl's port for a proxy that names none
    let authority = rest.split('/').next().unwrap_or(rest);
    let host_port = authority.rsplit('@').next().unwrap_or(authority);
    let port = if host_port.rsplit(']').next().unwrap_or("").contains(':') { "" } else { ":1080" };
    ureq::Proxy::new(&format!("http://{authority}{port}")).map(Some)
}

/// The roots curl would trust: the file the environment names, else the system's.
pub(crate) fn roots() -> std::result::Result<RootCerts, ureq::Error> {
    let Some(file) = env(&["CURL_CA_BUNDLE", "SSL_CERT_FILE"]) else {
        return Ok(RootCerts::PlatformVerifier);
    };
    let pem = fs::read(file)?;
    let mut certs = Vec::new();
    for item in ureq::tls::parse_pem(&pem) {
        if let PemItem::Certificate(c) = item? {
            certs.push(c);
        }
    }
    Ok(RootCerts::new_with_certs(&certs))
}

/// https url's body in file: redirects followed, to https only.
fn download(url: &str, file: &Path) -> std::result::Result<(), ureq::Error> {
    let tls = TlsConfig::builder().root_certs(roots()?).build();
    let mut url: Uri = url.parse().map_err(|_| ureq::Error::BadUri(url.to_owned()))?;
    for _ in 0..=50 {
        if url.scheme_str() != Some("https") {
            break;
        }
        let config = ureq::Agent::config_builder()
            .https_only(true)
            .max_redirects(0)
            .max_redirects_will_error(false)
            .proxy(proxy_of(url.host().unwrap_or(""))?)
            .tls_config(tls.clone())
            .user_agent("manyan")
            .build();
        let response = ureq::Agent::new_with_config(config).get(&url).call()?;
        let status = response.status().as_u16();
        let location = response.headers().get("location").and_then(|l| l.to_str().ok());
        if let (301 | 302 | 303 | 307 | 308, Some(to)) = (status, location) {
            url = redirect(&url, to).ok_or_else(|| ureq::Error::BadUri(to.to_owned()))?;
            continue;
        }
        if status >= 300 {
            return Err(ureq::Error::StatusCode(status));
        }
        io::copy(&mut response.into_body().into_reader(), &mut fs::File::create(file)?)?;
        return Ok(());
    }
    Err(ureq::Error::TooManyRedirects)
}

/// Where a Location of `to` leads from `from`.
pub(crate) fn redirect(from: &Uri, to: &str) -> Option<Uri> {
    let origin = format!("{}://{}", from.scheme_str()?, from.authority()?);
    let url = if to.contains("://") {
        to.to_owned()
    } else if to.starts_with("//") {
        format!("{}:{to}", from.scheme_str()?)
    } else if to.starts_with('/') {
        format!("{origin}{to}")
    } else {
        let path = from.path();
        format!("{origin}{}{to}", &path[..=path.rfind('/')?])
    };
    url.parse().ok()
}

/// A file:// URL's path.
pub(crate) fn file_path(url: &str) -> PathBuf {
    let s = &url.as_bytes()["file://".len()..];
    let mut path = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let escaped = (s[i] == b'%')
            .then(|| s.get(i + 1..i + 3))
            .flatten()
            .and_then(|h| std::str::from_utf8(h).ok())
            .and_then(|h| u8::from_str_radix(h, 16).ok());
        path.push(escaped.unwrap_or(s[i]));
        i += if escaped.is_some() { 3 } else { 1 };
    }
    PathBuf::from(OsStr::from_bytes(&path))
}

/// url's content in file; whether it was had. Only https, and file:// where the
/// index came from one.
fn try_fetch(url: &str, file: &Path, local: bool) -> Result<bool> {
    let is_file = url.starts_with("file://");
    if !url.starts_with("https://") && !(local && is_file) {
        return err(format_args!("{url} is not an https:// URL"));
    }
    Ok(if is_file { fs::copy(file_path(url), file).is_ok() } else { download(url, file).is_ok() })
}

fn fetch(url: &str, file: &Path, local: bool) -> Result<()> {
    if try_fetch(url, file, local)? { Ok(()) } else { err(format_args!("cannot download {url}")) }
}

fn sha256(path: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    let read = fs::File::open(path).and_then(|mut f| {
        let mut chunk = vec![0; 1 << 16];
        loop {
            match f.read(&mut chunk)? {
                0 => return Ok(()),
                n => hash.update(&chunk[..n]),
            }
        }
    });
    if read.is_err() {
        return err(format_args!("cannot read {}", path.display()));
    }
    Ok(hash.finalize().iter().map(|b| format!("{b:02x}")).collect())
}

/* -------------------------------------------------------------------- tar */

type Archive = tar::Archive<MultiGzDecoder<fs::File>>;

fn open(archive: &Path) -> io::Result<Archive> {
    Ok(tar::Archive::new(MultiGzDecoder::new(fs::File::open(archive)?)))
}

/// Every entry of the archive is inside its one directory, name/.
fn check_entries(archive: &Path, name: &str) -> Result<()> {
    let unreadable = |_| Error(format!("manyan: cannot read the archive of {name}"));
    let mut tar = open(archive).map_err(unreadable)?;
    let mut seen = 0;
    for entry in tar.entries().map_err(unreadable)? {
        let entry = entry.map_err(unreadable)?;
        if entry.header().entry_type().is_pax_global_extensions() {
            continue;
        }
        seen += 1;
        let mut line = entry.path_bytes().into_owned();
        if entry.header().entry_type().is_dir() && !line.ends_with(b"/") {
            line.push(b'/');
        }
        let inside = line.strip_prefix(name.as_bytes()).is_some_and(|r| r.is_empty() || r.starts_with(b"/"));
        if !inside || line.split(|&c| c == b'/').any(|part| part == b"..") {
            return err(format_args!("the archive of {name} has {} outside of {name}/; nothing installed", lossy(&line)));
        }
    }
    if seen == 0 {
        return err(format_args!("cannot read the archive of {name}"));
    }
    Ok(())
}

fn refuse(why: &str) -> io::Error {
    io::Error::other(why)
}

fn parts(path: &[u8]) -> impl DoubleEndedIterator<Item = &[u8]> {
    path.split(|&c| c == b'/').filter(|p| !p.is_empty() && *p != b".")
}

/// x/path, each directory to it a true one, made if need be.
fn within(x: &Path, path: &[u8]) -> io::Result<PathBuf> {
    let parts: Vec<_> = parts(path).collect();
    let Some((last, dirs)) = parts.split_last() else {
        return Err(refuse("not inside"));
    };
    if parts.contains(&&b".."[..]) {
        return Err(refuse("not inside"));
    }
    let mut at = x.to_owned();
    for dir in dirs {
        at.push(OsStr::from_bytes(dir));
        if fs::create_dir(&at).is_err() && !fs::symlink_metadata(&at)?.is_dir() {
            return Err(refuse("through a link"));
        }
    }
    at.push(OsStr::from_bytes(last));
    Ok(at)
}

/// Where path leads from the directory at, its links followed, there or not.
fn follow(mut at: PathBuf, path: &[u8]) -> io::Result<PathBuf> {
    let mut left: Vec<Vec<u8>> = parts(path).rev().map(<[u8]>::to_vec).collect();
    let mut hops = 0;
    while let Some(part) = left.pop() {
        if part == *b".." {
            at.pop();
            continue;
        }
        at.push(OsStr::from_bytes(&part));
        let Ok(to) = fs::read_link(&at) else { continue };
        hops += 1;
        if hops > 40 {
            return Err(refuse("links without end"));
        }
        at.pop();
        let to = to.as_os_str().as_bytes();
        if to.starts_with(b"/") {
            at = PathBuf::from("/");
        }
        left.extend(parts(to).rev().map(<[u8]>::to_vec));
    }
    Ok(at)
}

/// archive unpacked into the directory x, writing nothing outside it: no entry
/// goes through a symlink, and no link points out.
fn unpack(archive: &Path, x: &Path) -> io::Result<()> {
    let mut links = Vec::new();
    for entry in open(archive)?.entries()? {
        let mut entry = entry?;
        let kind = entry.header().entry_type();
        if kind.is_pax_global_extensions() {
            continue;
        }
        let name = entry.path_bytes().into_owned();
        let link = entry.link_name_bytes().map(|l| l.into_owned()).unwrap_or_default();
        let at = within(x, &name)?;
        if kind.is_dir() {
            if fs::create_dir(&at).is_err() && !fs::symlink_metadata(&at)?.is_dir() {
                return Err(refuse("not a directory"));
            }
            continue;
        }
        match fs::remove_file(&at) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
        if kind.is_symlink() {
            if link.starts_with(b"/") {
                return Err(refuse("a link out"));
            }
            std::os::unix::fs::symlink(OsStr::from_bytes(&link), &at)?;
            links.push(at);
        } else if kind.is_hard_link() {
            let from = within(x, &link)?;
            if !fs::symlink_metadata(&from)?.is_file() {
                return Err(refuse("a link to no file"));
            }
            fs::hard_link(from, &at)?;
        } else if kind.is_file() || kind.is_contiguous() {
            let mut mode = (entry.header().mode()? & 0o755) | 0o600;
            if mode & 0o100 == 0 {
                mode &= !0o111;
            }
            let mut file = fs::OpenOptions::new().write(true).create_new(true).mode(mode).open(&at)?;
            if io::copy(&mut entry, &mut file)? != entry.size() {
                return Err(refuse("the archive ends early"));
            }
        } else {
            return Err(refuse("an entry of another kind"));
        }
    }
    let top = fs::canonicalize(x)?;
    for link in links {
        // a chain of links may lead out where each alone does not
        let inner = link.strip_prefix(x).map_err(|_| refuse("a link out"))?.as_os_str();
        if !follow(top.clone(), inner.as_bytes())?.starts_with(&top) {
            return Err(refuse("a link out"));
        }
    }
    Ok(())
}

/* ------------------------------------------------- the index and installs */

fn target() -> Result<&'static str> {
    Ok(match (std::env::consts::OS, std::env::consts::ARCH) {
        ("macos", "aarch64") => "macos-arm64",
        ("macos", "x86_64") => "macos-x86_64",
        ("linux", "aarch64") => "linux-arm64",
        ("linux", "x86_64") => "linux-x86_64",
        _ => return err("there are no prebuilt checkers for this system"),
    })
}

/// Whether s is safe as a path component: a checker's name or a version.
fn word(s: &str) -> bool {
    !s.is_empty() && !s.starts_with(['.', '-']) && s.bytes().all(|c| c.is_ascii_alphanumeric() || b"._+-".contains(&c))
}

fn hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

/// $MANYAN_HOME/backends, else under the user's data directory.
fn cache() -> Result<PathBuf> {
    let set = |name| std::env::var_os(name).filter(|v: &OsString| !v.is_empty());
    let (mut dir, rest) = if let Some(home) = set("MANYAN_HOME") {
        (home, "/backends")
    } else if let Some(xdg) = set("XDG_DATA_HOME") {
        (xdg, "/manyan/backends")
    } else if let Some(home) = set("HOME") {
        let rest = if cfg!(target_os = "macos") { "/Library/Application Support/manyan/backends" } else { "/.local/share/manyan/backends" };
        (home, rest)
    } else {
        return err("set MANYAN_HOME: there is no home directory");
    };
    dir.push(rest);
    if !dir.as_bytes().starts_with(b"/") {
        let mut relative = OsString::from("./");
        relative.push(dir);
        dir = relative;
    }
    Ok(dir.into())
}

fn index_url(release: Option<&str>) -> String {
    match release {
        Some(r) => {
            let base = env(&["MANYAN_BACKENDS_RELEASES"]).unwrap_or_else(|| RELEASES.into());
            format!("{base}/{r}/index.json")
        }
        None => env(&["MANYAN_BACKENDS_INDEX"]).unwrap_or_else(|| INDEX.into()),
    }
}

/// An entry of an index, for this system.
#[derive(Clone)]
struct Entry {
    name: String,
    version: String,
    sha: String,
    url: String,
}

#[derive(Default)]
struct Index {
    /// None where the index cannot be had.
    release: Option<String>,
    local: bool,
    mine: Vec<Entry>,
    /// Every system's artifacts.
    all: Vec<Json>,
}

impl Index {
    fn find(&self, name: &str, version: Option<&str>) -> Option<&Entry> {
        self.mine.iter().find(|e| e.name == name && version.is_none_or(|v| e.version == v))
    }
}

/// The index of the latest release, or of release's. With no release in it
/// where need is false and it cannot be had.
fn index(release: Option<&str>, need: bool) -> Result<Index> {
    let url = index_url(release);
    let scratch = Scratch::tmp()?;
    let file = scratch.0.join("index.json");
    let mut index = Index { local: url.starts_with("file://"), ..Index::default() };
    if need {
        fetch(&url, &file, index.local)?;
    } else if !try_fetch(&url, &file, index.local)? {
        return Ok(index);
    }
    let json = read_json(&file);
    let artifacts = json.as_ref().and_then(|j| j.get(b"artifacts"));
    let (Some(Json::Array(all)), Some(release)) = (artifacts, json.as_ref().and_then(|j| j.str("release"))) else {
        return err(format_args!("{url} is not a release index"));
    };
    if !word(&release) {
        return err(format_args!("{url} has a bad release")); // written into installed.json and a pin
    }
    index.all = all.clone();
    index.release = Some(release);
    let target = target()?;
    for e in all {
        let [Some(name), Some(version), Some(of), Some(at), Some(sha)] =
            ["checker", "version", "target", "url", "sha256"].map(|k| e.str(k))
        else {
            return err(format_args!("{url} has an entry with no checker, version, target, url or sha256"));
        };
        if of != target {
            continue;
        }
        if !word(&name) || !word(&version) || !hex(&sha) {
            return err(format_args!("{url} has a bad entry for {name}"));
        }
        index.mine.push(Entry { name, version, sha, url: at });
    }
    Ok(index)
}

fn place(name: &str, version: &str) -> Result<PathBuf> {
    Ok(cache()?.join(name).join(format!("{version}-{}", target()?)))
}

/// A version tag's numbers, as tl_version reads them.
fn numbers(s: &str) -> [u64; 3] {
    let mut v = [0; 3];
    let s = s.strip_prefix('v').unwrap_or(s);
    for (n, part) in v.iter_mut().zip(s.split('.')) {
        let digits = part.len() - part.trim_start_matches(|c: char| c.is_ascii_digit()).len();
        if digits == 0 || digits > 18 {
            break;
        }
        *n = part[..digits].parse().unwrap_or(0);
        if digits < part.len() {
            break;
        }
    }
    v
}

/// The installed checkers, the one released last first; name, if given, only.
/// Among those of one release, the file system's order, as manyan.c's.
fn scan(name: Option<&str>) -> Result<Vec<Checker>> {
    let cache = cache()?;
    let suffix = format!("-{}", target()?);
    let mut found = Vec::new();
    for top in fs::read_dir(&cache).into_iter().flatten().flatten() {
        let top_name = top.file_name();
        if top_name.as_bytes().starts_with(b".") || name.is_some_and(|n| top_name != n) {
            continue;
        }
        for e in fs::read_dir(top.path()).into_iter().flatten().flatten() {
            let n = e.file_name();
            if n.len() <= suffix.len() || !n.as_bytes().ends_with(suffix.as_bytes()) {
                continue;
            }
            let dir = cache.join(&top_name).join(&n);
            let Some(j) = read_json(&dir.join("installed.json")) else {
                continue;
            };
            let [Some(name), Some(version), Some(release), Some(sha256)] = ["checker", "version", "release", "sha256"].map(|k| j.str(k))
            else {
                continue;
            };
            if top_name != *name {
                continue;
            }
            found.push(Checker { name, version, release, sha256, dir });
        }
    }
    found.sort_by_key(|c| std::cmp::Reverse(numbers(&c.release)));
    Ok(found)
}

fn have(name: &str, version: &str, sha: &str) -> Result<Option<Checker>> {
    Ok(scan(Some(name))?.into_iter().find(|h| h.version == version && h.sha256 == sha))
}

/// c of the index, downloaded, checked and installed (or already there).
fn install_entry(from: &Index, c: &Entry) -> Result<Checker> {
    let Entry { name, version, sha, url } = c;
    let at = place(name, version)?;
    // once: another process may remove it before a second look (#667)
    if let Some(got) = have(name, version, sha)? {
        return Ok(got);
    }
    let target = target()?;
    say(format_args!("manyan: installing {name} {version} for {target}"));
    let cache = cache()?;
    mkdirs(&cache)?;
    let tmp = Scratch::new(&cache)?;
    let archive = tmp.0.join("archive.tar.gz");
    let x = tmp.0.join("x");
    fetch(url, &archive, from.local)?;
    let sum = sha256(&archive)?;
    if sum != *sha {
        return err(format_args!("{url} has SHA-256 {sum}, not the index's {sha}; nothing installed"));
    }
    check_entries(&archive, name)?;
    mkdirs(&x)?;
    if unpack(&archive, &x).is_err() {
        return err(format_args!("cannot unpack {}", archive.display()));
    }
    if !access(&x.join(name).join("bin").join(name), libc::X_OK) {
        return err(format_args!("the archive of {name} has no bin/{name}; nothing installed"));
    }
    let release = from.release.clone().unwrap_or_default();
    save(
        &x.join("installed.json"),
        format!("{{\"checker\": \"{name}\", \"version\": \"{version}\", \"target\": \"{target}\", \"release\": \"{release}\", \"sha256\": \"{sha}\"}}\n").as_bytes(),
    )?;
    mkdirs(&cache.join(name))?;
    // at is the whole install or none: rename is atomic
    let mut again = false;
    while let Err(e) = fs::rename(&x, &at) {
        // an install of the same made meanwhile (#320)
        if let Some(got) = have(name, version, sha)? {
            return Ok(got);
        }
        if again || !matches!(e.raw_os_error(), Some(libc::EEXIST | libc::ENOTEMPTY)) {
            let why = e.to_string();
            let why = why.split(" (os error").next().unwrap_or(&why);
            return err(format_args!("cannot move the install to {}: {why}", at.display()));
        }
        if !remove_tree(&at) {
            return err(format_args!("cannot remove {}, which is not this install", at.display()));
        }
        again = true;
    }
    Ok(Checker { name: name.clone(), version: version.clone(), release, sha256: sha.clone(), dir: at })
}

fn access(path: &Path, mode: libc::c_int) -> bool {
    let Ok(path) = std::ffi::CString::new(path.as_os_str().as_bytes()) else {
        return false;
    };
    // SAFETY: a NUL-terminated path.
    unsafe { libc::access(path.as_ptr(), mode) == 0 }
}

/* ----------------------------------------------------- the pin and locate */

/// The directory of the tlasm.json at or above from, as tlasm_nearest builds it:
/// "", "../" and so on after from.
pub(crate) fn nearest(from: &str) -> Option<String> {
    let mut p = from.to_owned();
    loop {
        let found = fs::metadata(format!("{p}tlasm.json")).is_ok();
        let here = fs::metadata(format!("{p}."));
        let up = fs::metadata(format!("{p}.."));
        if found {
            return Some(p);
        }
        match (here, up) {
            (Ok(h), Ok(u)) if (h.dev(), h.ino()) != (u.dev(), u.ino()) => p.push_str("../"),
            _ => return None,
        }
    }
}

/// The project's directory: the nearest one with a tlasm.json, or the root of
/// the workspace that lists it (docs/tlasm.md, Workspaces).
pub(crate) fn root(from: &str) -> Option<String> {
    let near = nearest(from)?;
    // one that cannot be read, or is no JSON object, is none
    let peek = |dir: &str| Ok::<_, Error>(read_json(Path::new(&format!("{dir}tlasm.json"))));
    workspace_of(&near, peek).ok()
}

/// The absolute path of a directory given as a prefix of paths.
pub(crate) fn real(dir: &str) -> Option<PathBuf> {
    fs::canonicalize(if dir.is_empty() { "." } else { dir }).ok()
}

/// The directory of the workspace that lists the project at near, else near:
/// the first "workspace" above it, as peek reads manifests, is the only one
/// asked.
pub(crate) fn workspace_of<E>(near: &str, peek: impl Fn(&str) -> std::result::Result<Option<Json>, E>) -> std::result::Result<String, E> {
    let Some(here) = real(near) else {
        return Ok(near.to_owned());
    };
    let (mut p, mut below) = (near.to_owned(), PathBuf::new());
    // the file system's root is its own parent
    while let Some(top) = real(&p).filter(|top| *top != below) {
        if let Some(ws) = peek(&p)?.as_ref().and_then(|m| m.get(b"workspace")) {
            if top == here {
                return Ok(p);
            }
            let listed = here.strip_prefix(&top).ok().is_some_and(|rel| {
                let rel = rel.as_os_str().as_bytes();
                matches(ws.get(b"members"), rel) && !matches(ws.get(b"exclude"), rel)
            });
            if listed {
                return Ok(p);
            }
            break;
        }
        below = top;
        p.push_str("../");
    }
    Ok(near.to_owned())
}

/// Whether the pattern matches rel: * any characters of one component, but not
/// the '.' that begins one; every other character itself.
fn glob(pattern: &[u8], rel: &[u8], first: bool) -> bool {
    match (pattern.first(), rel.first()) {
        (Some(b'*'), _) => {
            if first && rel.first() == Some(&b'.') {
                return false;
            }
            let span = rel.iter().position(|&c| c == b'/').unwrap_or(rel.len());
            (0..=span).any(|i| glob(&pattern[1..], &rel[i..], false))
        }
        (Some(p), Some(c)) => p == c && glob(&pattern[1..], &rel[1..], *c == b'/'),
        (None, None) => true,
        _ => false,
    }
}

/// Whether a pattern of list matches the directory rel.
fn matches(list: Option<&Json>, rel: &[u8]) -> bool {
    let Some(Json::Array(list)) = list else {
        return false;
    };
    list.iter().any(|p| matches!(p, Json::String(p) if glob(p, rel, true)))
}

/// Adds the directories under root that pattern names from rel.
fn expand(root: &str, rel: &str, pattern: &str, out: &mut Vec<String>) {
    let (part, rest) = pattern.split_once('/').map_or((pattern, None), |(p, r)| (p, Some(r)));
    let join = |name: &str| if rel.is_empty() { name.to_owned() } else { format!("{rel}/{name}") };
    let found: Vec<String> = if part.contains('*') {
        let at = format!("{root}{rel}");
        let entries = fs::read_dir(if at.is_empty() { "." } else { &at }).into_iter().flatten().flatten();
        entries
            .filter_map(|e| e.file_name().into_string().ok())
            .filter(|name| glob(part.as_bytes(), name.as_bytes(), true))
            .map(|name| join(&name))
            .filter(|next| fs::metadata(format!("{root}{next}")).is_ok_and(|m| m.is_dir()))
            .collect()
    } else {
        vec![join(part)]
    };
    for next in found {
        match rest {
            Some(rest) => expand(root, &next, rest, out),
            None => out.push(next),
        }
    }
}

/// The manifest of the directory dir, or None.
pub(crate) fn peek(dir: &str) -> Result<Option<Json>> {
    let path = format!("{dir}tlasm.json");
    manifest(&path)?.map(|text| parse_manifest(&text, &path)).transpose()
}

pub(crate) fn version_two(manifest: &Json) -> bool {
    matches!(manifest.get(b"tlasm"), Some(Json::Number(n)) if lossy(n).parse::<f64>().ok() == Some(2.0))
}

/// A manifest with a path dependency says "tlasm": 2, checked as it is read: a
/// lock that is current resolves nothing.
fn path_version(manifest: &Json, rel: &str) -> Result<()> {
    for key in [&b"dependencies"[..], b"devDependencies"] {
        if let Some(Json::Object(t)) = manifest.get(key) {
            if t.iter().any(|(_, d)| d.get(b"path").is_some()) && !version_two(manifest) {
                let slash = if rel.is_empty() { "" } else { "/" };
                return tl_err(format_args!("{rel}{slash}tlasm.json: a path dependency needs \"tlasm\": 2"));
            }
        }
    }
    Ok(())
}

pub(crate) struct Member {
    /// Its directory from the root, "" the root's own.
    pub rel: String,
    pub manifest: Json,
}

/// The project at root, its manifest given, and its workspace's members: the
/// root first, then they in the byte order of their directories (manyan.c's
/// tl_workspace).
pub(crate) fn members(root: &str, top: Json) -> Result<Vec<Member>> {
    path_version(&top, "")?;
    let ws = top.get(b"workspace").cloned();
    let two = version_two(&top);
    let mut members = vec![Member { rel: String::new(), manifest: top }];
    let Some(ws) = ws else {
        return Ok(members);
    };
    if !two {
        return tl_err("tlasm.json: a \"workspace\" needs \"tlasm\": 2");
    }
    let (listed, excluded): (&[Json], &[Json]) = match (ws.get(b"members"), ws.get(b"exclude")) {
        (Some(Json::Array(m)), None) => (m, &[]),
        (Some(Json::Array(m)), Some(Json::Array(e))) => (m, e),
        _ => return tl_err("tlasm.json: \"workspace\" takes a \"members\" array, and an \"exclude\" one if wanted"),
    };
    if !listed.iter().chain(excluded).all(|p| matches!(p, Json::String(p) if package_path(p))) {
        return tl_err("tlasm.json: \"workspace\" lists what is not a path under the root");
    }
    for p in listed {
        let Json::String(pattern) = p else { continue };
        let pattern = lossy(pattern);
        let mut dirs = Vec::new();
        expand(root, "", &pattern, &mut dirs);
        for rel in dirs {
            if matches(ws.get(b"exclude"), rel.as_bytes()) || members.iter().any(|m| m.rel == rel) {
                continue;
            }
            let dir = format!("{root}{rel}/");
            let Some(manifest) = peek(&dir)? else {
                if pattern.contains('*') {
                    continue;
                }
                return tl_err(format_args!("workspace member {rel} has no tlasm.json"));
            };
            if manifest.get(b"workspace").is_some() {
                return tl_err(format_args!("{rel}/tlasm.json: a workspace member cannot have a \"workspace\""));
            }
            if fs::symlink_metadata(format!("{dir}tlasm.lock")).is_ok() {
                return tl_err(format_args!("{rel}/tlasm.lock: a workspace has one lock, at its root; delete this one"));
            }
            path_version(&manifest, &rel)?;
            members.push(Member { rel, manifest });
        }
    }
    members[1..].sort_by(|a, b| a.rel.cmp(&b.rel));
    for i in 0..members.len() {
        for k in 0..i {
            let (a, b) = (members[k].manifest.str("name"), members[i].manifest.str("name"));
            if let Some(name) = a.filter(|a| Some(a) == b.as_ref()) {
                let first = if members[k].rel.is_empty() { "the root" } else { &members[k].rel };
                return tl_err(format_args!("{first} and {} are both named {name}", members[i].rel));
            }
        }
    }
    Ok(members)
}

/// The manifest's text, None if there is none: one that cannot be read is an error.
fn manifest(path: &str) -> Result<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(text) => Ok(Some(text)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => {
            let why = e.to_string();
            let why = why.split(" (os error").next().unwrap_or(&why);
            tl_err(format_args!("{path}: cannot read it: {why}"))
        }
    }
}

/// What follows the JSON value at s, after its blanks, as RFC 8259 has it, or
/// None, as json_valid: Parser reads more, which a file rewritten would not keep.
fn json_valid(s: &[u8], depth: u32) -> Option<&[u8]> {
    fn blank(s: &[u8]) -> &[u8] {
        &s[s.iter().take_while(|c| b" \t\r\n".contains(c)).count()..]
    }
    fn digits(s: &[u8]) -> Option<&[u8]> {
        let n = s.iter().take_while(|c| c.is_ascii_digit()).count();
        (n > 0).then(|| &s[n..])
    }
    let s = blank(s);
    let (&c, mut rest) = s.split_first()?;
    if depth > 64 {
        return None;
    }
    match c {
        b'{' | b'[' => {
            let close = if c == b'{' { b'}' } else { b']' };
            rest = blank(rest);
            if rest.first() == Some(&close) {
                return Some(&rest[1..]);
            }
            loop {
                if c == b'{' {
                    rest = blank(rest);
                    if rest.first() != Some(&b'"') {
                        return None;
                    }
                    rest = blank(json_valid(rest, depth + 1)?).strip_prefix(b":")?;
                }
                rest = blank(json_valid(rest, depth + 1)?);
                let (&next, after) = rest.split_first()?;
                rest = after;
                if next == close {
                    return Some(rest);
                }
                if next != b',' {
                    return None;
                }
            }
        }
        b'"' => loop {
            let (&c, after) = rest.split_first()?;
            rest = after;
            match c {
                b'"' => return Some(rest),
                0..0x20 => return None,
                b'\\' => {
                    let (&e, after) = rest.split_first()?;
                    rest = after;
                    if e == b'u' {
                        if !rest.get(..4)?.iter().all(u8::is_ascii_hexdigit) {
                            return None;
                        }
                        rest = &rest[4..];
                    } else if !br#""\/bfnrt"#.contains(&e) {
                        return None;
                    }
                }
                _ => {}
            }
        },
        _ => {
            for word in ["true", "false", "null"] {
                if let Some(rest) = s.strip_prefix(word.as_bytes()) {
                    return Some(rest);
                }
            }
            let s = s.strip_prefix(b"-").unwrap_or(s);
            let mut rest = digits(s)?;
            if s.len() - rest.len() > 1 && s[0] == b'0' {
                return None;
            }
            if let Some(fraction) = rest.strip_prefix(b".") {
                rest = digits(fraction)?;
            }
            if let [b'e' | b'E', exponent @ ..] = rest {
                rest = digits(exponent.strip_prefix(b"+").or_else(|| exponent.strip_prefix(b"-")).unwrap_or(exponent))?;
            }
            Some(rest)
        }
    }
}

/// n, which is 1 or more, as C's %g writes it.
fn general(n: f64) -> String {
    fn trimmed(s: &str) -> &str {
        if s.contains('.') { s.trim_end_matches('0').trim_end_matches('.') } else { s }
    }
    let scientific = format!("{n:.5e}");
    match scientific.split_once('e').and_then(|(m, x)| Some((m, x.parse::<usize>().ok()?))) {
        Some((_, x)) if x < 6 => trimmed(&format!("{n:.*}", 5 - x)).to_owned(),
        Some((m, x)) => format!("{}e+{x:02}", trimmed(m)),
        None => scientific, // inf
    }
}

pub(crate) fn parse_manifest(text: &[u8], what: &str) -> Result<Json> {
    if text.starts_with(b"\xef\xbb\xbf") {
        return tl_err(format_args!("{what} starts with a byte order mark"));
    }
    let text = text.split(|&c| c == 0).next().unwrap_or(text); // as tl_parse's C string
    let end = json_valid(text, 0).filter(|rest| rest.iter().all(|c| b" \t\r\n".contains(c)));
    let Some(j) = end.and_then(|_| parse(text)) else {
        return tl_err(format_args!("{what} is not valid JSON"));
    };
    let Json::Object(_) = j else {
        return tl_err(format_args!("{what} is not a JSON object"));
    };
    let n = match j.get(b"tlasm") {
        Some(Json::Number(n)) => lossy(n).parse::<f64>().ok(),
        _ => None,
    };
    match n {
        Some(n) if n == 1.0 || n == 2.0 => Ok(j),
        Some(n) if n >= 1.0 => tl_err(format_args!("{what} is of tlasm {}, newer than this manyan's 2", general(n))),
        _ => tl_err(format_args!("{what} has no \"tlasm\": 1")),
    }
}

#[derive(Default)]
struct Pin {
    version: Option<String>,
    release: Option<String>,
    sha: Option<String>,
}

/// What the project at or above from pins for name.
fn pinned(from: Option<&str>, name: &str) -> Result<Pin> {
    let mut pin = Pin::default();
    let Some(root) = from.and_then(root) else {
        return Ok(pin);
    };
    let path = format!("{root}tlasm.json");
    let Some(text) = manifest(&path)? else {
        return Ok(pin);
    };
    let m = parse_manifest(&text, &path)?;
    let b = m.get(b"backends");
    if b.is_some_and(|b| !matches!(b, Json::Object(_))) {
        return tl_err(format_args!("{path}: \"backends\" is not an object"));
    }
    match b.and_then(|b| b.get(name.as_bytes())) {
        Some(Json::String(s)) => pin.version = Some(lossy(s)),
        Some(p @ Json::Object(_)) => {
            pin.version = p.str("version");
            pin.release = p.str("release");
            let target = target()?;
            pin.sha = p.get(b"sha256").and_then(|h| h.str(target));
        }
        Some(_) => {
            return tl_err(format_args!("{path}: backends.{name} is neither a version nor an object"));
        }
        None => {}
    }
    Ok(pin)
}

/// The release that had name's version, by the latest release's versions.json;
/// else its URL, where the file cannot be had.
fn release_of(name: &str, version: &str, sha: Option<&str>) -> Result<(Option<String>, Option<String>)> {
    let latest = index_url(None);
    let Some(slash) = latest.rfind('/') else {
        return Ok((None, None));
    };
    let url = format!("{}versions.json", &latest[..=slash]);
    let scratch = Scratch::tmp()?;
    let file = scratch.0.join("versions.json");
    let json = if try_fetch(&url, &file, url.starts_with("file://"))? { read_json(&file) } else { None };
    let Some(checkers @ Json::Object(_)) = json.as_ref().and_then(|j| j.get(b"checkers")) else {
        return Ok((None, Some(url)));
    };
    let listed = checkers.get(name.as_bytes()).and_then(|c| c.get(version.as_bytes()));
    let target = target()?;
    if let Some(Json::Array(listed)) = listed {
        for e in listed {
            // newest first
            let h = e.get(b"sha256").and_then(|h| h.str(target));
            match (e.str("release"), h) {
                (Some(r), Some(h)) if word(&r) && sha.is_none_or(|s| s == h) => return Ok((Some(r), None)),
                _ => {}
            }
        }
    }
    Ok((None, None))
}

/// name's version (None: the latest) in release's index, or with no release in
/// the latest, else in the one versions.json names; and the index it is of.
fn locate(name: &str, version: Option<&str>, release: Option<&str>, sha: Option<&str>) -> Result<(Index, Entry)> {
    let from = index(release, true)?;
    if let Some(c) = from.find(name, version).cloned() {
        return Ok((from, c));
    }
    let mut unread = None;
    if let (Some(v), None) = (version, release) {
        let (had, url) = release_of(name, v, sha)?;
        unread = url;
        if let Some(had) = had {
            let old = index(Some(&had), true)?;
            if let Some(c) = old.find(name, version).cloned() {
                return Ok((old, c));
            }
        }
    }
    let has: String = from.mine.iter().map(|e| format!(" {}@{}", e.name, e.version)).collect();
    let version = version.map(|v| format!(" {v}")).unwrap_or_default();
    let mut message =
        format!("no {name}{version} for {} in release {}; it has:{has}", target()?, from.release.as_deref().unwrap_or_default());
    if let Some(other) = from.find(name, None) {
        message += &format!("\nmanyan: to pin one: manyan -backend-pin {name}@{}", other.version);
    }
    if let Some(url) = unread {
        message += &format!("\nmanyan: an older release may have it, but cannot read {url}");
    }
    err(message)
}

/// The checker name and version name: the version given, else the project's
/// pin, else the newest installed, else the index's; installed first if need be.
fn resolve_from(from: Option<&str>, name: &str, version: Option<&str>, warn: bool) -> Result<Checker> {
    let pin = pinned(from, name)?;
    let version = version.map(str::to_owned).or_else(|| pin.version.clone());
    let version = version.filter(|v| !v.is_empty());
    // the pin's release and hash are of its version
    let ours = pin.version.is_some() && version == pin.version;
    let release = pin.release.filter(|_| ours);
    let sha = pin.sha.filter(|_| ours);
    if let Some(r) = release.as_deref().filter(|r| !word(r)) {
        return err(format_args!("not a release: {r}"));
    }
    let gap = warn && ours && (release.is_none() || sha.is_none());
    if let Some(version) = version.as_ref().filter(|_| gap) {
        let gap = if release.is_some() { format!("hash for {}", target()?) } else { "release".into() };
        say(format_args!("manyan: {name} {version} pin has no {gap}; run `manyan -backend-pin {name}@{version}` to complete it"));
    }
    let installed = scan(Some(name))?.into_iter().find(|h| version.as_ref().is_none_or(|v| h.version == *v));
    if let Some(got) = installed {
        if let Some(sha) = sha.filter(|s| *s != got.sha256) {
            let version = version.unwrap_or_default();
            return err(format_args!(
                "{name} {version} is installed with SHA-256 {}, not the pin's {sha}; run -backend-remove {name}@{version}",
                got.sha256
            ));
        }
        return Ok(got);
    }
    let (index, c) = locate(name, version.as_deref(), release.as_deref(), sha.as_deref())?;
    if let Some(sha) = sha.filter(|s| *s != c.sha) {
        return err(format_args!(
            "{name} {} has SHA-256 {} in release {}, not the pin's {sha}; nothing installed",
            version.unwrap_or_default(),
            c.sha,
            index.release.unwrap_or_default()
        ));
    }
    install_entry(&index, &c)
}

fn check_words(name: &str, version: Option<&str>) -> Result<()> {
    if word(name) && version.is_none_or(word) {
        return Ok(());
    }
    let version = version.map(|v| format!("@{v}")).unwrap_or_default();
    err(format_args!("not a checker NAME[@VERSION]: {name}{version}"))
}

/// The directory of a module's path, with its `/`.
fn directory(module: &str) -> &str {
    &module[..module.rfind('/').map_or(0, |at| at + 1)]
}

/* ----------------------------------------------------------------- public */

/// Installs `name`, at `version` or the latest release's, whatever a pin says:
/// `-backend-install`.
pub fn install(name: &str, version: Option<&str>) -> Result<Checker> {
    check_words(name, version)?;
    let (from, c) = locate(name, version, None, None)?;
    install_entry(&from, &c)
}

/// Deletes a version of `name`, or every version: `-backend-remove`.
pub fn remove(name: &str, version: Option<&str>) -> Result<()> {
    check_words(name, version)?;
    let at = match version {
        Some(v) => place(name, v)?,
        None => cache()?.join(name),
    };
    if !access(&at, libc::F_OK) {
        let version = version.map(|v| format!(" {v}")).unwrap_or_default();
        return err(format_args!("{name}{version} is not installed"));
    }
    // out of place whole first, as an install comes: a removal stopped part-way leaves none
    let gone = Scratch::new(&cache()?)?;
    if let Ok(meta) = fs::metadata(&at) {
        let mode = meta.permissions().mode() | 0o700;
        let _ = fs::set_permissions(&at, fs::Permissions::from_mode(mode));
    }
    let cannot = || err(format_args!("cannot remove {}", at.display()));
    if fs::rename(&at, gone.0.join("old")).is_err() || !remove_tree(&gone.0) {
        return cannot();
    }
    Ok(())
}

/// Writes the version of `name` into the `tlasm.json` of the current
/// directory's project, installing it if need be: `-backend-pin`. The
/// manifest's path, and the checker pinned.
pub fn pin(name: &str, version: Option<&str>) -> Result<(PathBuf, Checker)> {
    check_words(name, version)?;
    let found = root("");
    let path = format!("{}tlasm.json", found.as_deref().unwrap_or(""));
    let text = manifest(&path)?;
    // @VERSION, from the pin's release if it is the pin's (#318)
    let from = version.map(|_| found.as_deref().unwrap_or(""));
    let c = resolve_from(from, name, version, false)?;
    let mut m = match text {
        Some(text) => parse_manifest(&text, &path)?,
        None => Json::Object(vec![(b"tlasm".to_vec(), Json::Number(b"1".to_vec()))]),
    };
    let Some(b @ Json::Object(_)) = m.entry(b"backends", Json::Object(Vec::new())) else {
        return tl_err(format_args!("{path}: \"backends\" is not an object"));
    };
    let old = b.get(name.as_bytes());
    let was = old.and_then(|o| o.str("version"));
    let release = old.and_then(|o| o.str("release")).filter(|_| was.is_some());
    let mut hashes = Json::Object(Vec::new());
    // of this archive: same release (#319)
    let same = was.as_deref() == Some(&c.version) && release.is_none_or(|r| r == c.release);
    if let Some(Json::Object(kept)) = old.and_then(|o| o.get(b"sha256")).filter(|_| same) {
        for (t, v) in kept {
            if matches!(v, Json::String(_)) {
                hashes.set(t, v.clone());
            }
        }
    }
    // every system's hash in the release's index, so a pin made here protects the others
    let mut from = index(None, false)?;
    if from.release.as_ref() != Some(&c.release) {
        from = index(Some(&c.release), false)?;
    }
    let target = target()?;
    if from.release.is_none() {
        say(format_args!("manyan: cannot read the index of release {}: only {target}'s hash is pinned", c.release));
    }
    for e in &from.all {
        let [n, v, Some(t), Some(sum)] = ["checker", "version", "target", "sha256"].map(|k| e.str(k)) else {
            continue;
        };
        if n.as_deref() != Some(name) || v.as_deref() != Some(&c.version) || !word(&t) || !hex(&sum) {
            continue;
        }
        let had = if t == target { Some(c.sha256.clone()) } else { hashes.str(&t) };
        if let Some(had) = had.filter(|h| *h != sum) {
            return err(format_args!(
                "{name} {} for {t} has SHA-256 {sum} in release {}, not {had}; {path} is left as it was",
                c.version, c.release
            ));
        }
        hashes.set(t.as_bytes(), string(&sum));
    }
    hashes.set(target.as_bytes(), string(&c.sha256));
    let entry = Json::Object(vec![
        (b"version".to_vec(), string(&c.version)),
        (b"release".to_vec(), string(&c.release)),
        (b"sha256".to_vec(), hashes),
    ]);
    b.set(name.as_bytes(), entry);
    let mut text = Vec::new();
    write_json(&mut text, &m, 0);
    text.push(b'\n');
    save(Path::new(&path), &text)?;
    Ok((path.into(), c))
}

/// The checker a run of the module at `module` takes: `version`, else the
/// project's pin, else the newest installed, else the latest release's;
/// installed first if need be.
pub fn resolve(module: &str, name: &str, version: Option<&str>) -> Result<Checker> {
    check_words(name, version)?;
    resolve_from(Some(directory(module)), name, version, true)
}

/// The installed checkers: `-backend-list`.
pub fn installed() -> Result<Vec<Checker>> {
    scan(None)
}

/// What the latest release has for this system: `-backend-list -all`.
pub fn available() -> Result<Vec<Available>> {
    let mut all = Vec::new();
    for e in index(None, true)?.mine {
        let installed = scan(Some(&e.name))?.iter().any(|h| h.version == e.version);
        all.push(Available { name: e.name, version: e.version, installed });
    }
    Ok(all)
}

/* -------------------------------------------------------------------- run */

const OWN: [&str; 22] = [
    "-coordinator",
    "-join",
    "-jit",
    "-symbolic",
    "-length",
    "-cinit",
    "-max-error",
    "-run-dir",
    "-typecheck",
    "-lint",
    "-fmt",
    "-allow-io",
    "-vacuity",
    "-strict",
    "-minimize",
    "-stack",
    "-integers",
    "-validateTrace",
    "-mcp",
    "-result",
    "-timeout",
    "-memory",
];

/// Apalache's spelling of what Manyan's flags mean there, and whether they take a value.
const APALACHE: [(&str, usize, &str); 8] = [
    ("-config", 1, "--config="),
    ("-deadlock", 0, "--no-deadlock"),
    ("-length", 1, "--length="),
    ("-inv", 1, "--inv="),
    ("-cinit", 1, "--cinit="),
    ("-max-error", 1, "--max-error="),
    ("-run-dir", 1, "--run-dir="),
    ("-symbolic", 0, ""),
];

#[derive(Clone, Copy, PartialEq)]
enum Family {
    /// Takes TLC's command line.
    Tlc,
    Apalache,
    /// Has only what its checker.json says, and -config.
    Other,
}

/// The checker's arguments for Manyan's, as bk_translate. The last is the module.
fn translate(name: &str, family: Family, run: &[Json], args: &[String], tmp: &str) -> Result<Vec<String>> {
    let Some(spec) = args.last().filter(|s| !s.starts_with('-')) else {
        return err(format_args!("{name}: no module to check"));
    };
    let strings: Vec<Option<String>> = run
        .iter()
        .map(|r| match r {
            Json::String(s) => Some(lossy(s)),
            _ => None,
        })
        .collect();
    let has = |p: &str| family != Family::Other || strings.iter().flatten().any(|s| s.contains(p));
    if !has("{module}") {
        return err(format_args!("{name}: its checker.json has no \"run\" that takes {{module}}; nothing was run"));
    }
    let takes = has("{config}");
    let mut a: Vec<String> = strings.iter().map_while(|s| s.clone().filter(|s| !s.starts_with('-') && !s.contains('{'))).collect();
    let prefix = a.len();
    let (mut config, mut metadir) = (None, false);
    let last = args.len() - 1;
    let mut i = 0;
    while i < last {
        let f = args[i].as_str();
        if f == "--" {
            // the rest is the checker's, as written
            for (j, arg) in args.iter().enumerate().take(last).skip(i + 1) {
                metadir |= arg == "-metadir" && j + 1 < last;
                a.push(arg.clone());
            }
            break;
        }
        i += 1;
        if family == Family::Tlc {
            if !f.starts_with('-') {
                a.push(f.into()); // an option's value, as -config MDP.cfg's (#324)
                continue;
            }
            if OWN.contains(&f) {
                return err(format_args!("{f} is Manyan's own, which {name} has no counterpart of; nothing was run"));
            }
            if f.starts_with("-D") {
                return err(format_args!("{f} is a Java option: set JAVA_TOOL_OPTIONS={f} for a Java checker; nothing was run"));
            }
            metadir |= f == "-metadir" && i < last;
            a.push(match f {
                "-noTE" => "-noGenerateSpecTE".into(),
                "-noTEBin" => "-noGenerateSpecTEBin".into(),
                _ => f.into(),
            });
            continue;
        }
        let known = APALACHE.iter().find(|k| k.0 == f);
        let known = known.filter(|_| family == Family::Apalache || (f == "-config" && takes));
        let Some(&(_, arity, to)) = known else {
            return err(format_args!("{name} has no counterpart of {f}; nothing was run"));
        };
        if arity > 0 && i >= last {
            return err(format_args!("{f} takes an argument"));
        }
        let value = if arity > 0 { args[i].as_str() } else { "" };
        if f == "-inv" && family == Family::Apalache && !value.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b',') {
            return err(format_args!("{name}: Apalache's --inv takes operator names, as Inv or InvA,InvB, not {value}; nothing was run"));
        }
        if f == "-config" {
            config = Some(value.to_owned());
        } else if family == Family::Apalache && !to.is_empty() {
            a.push(format!("{to}{value}"));
        }
        i += arity;
    }
    let stem = spec.strip_suffix(".tla").filter(|s| !s.is_empty()).unwrap_or(spec);
    if config.is_none() && family != Family::Tlc {
        let cfg = format!("{stem}.cfg"); // as Manyan's, the module's .cfg
        if access(Path::new(&cfg), libc::R_OK) {
            config = Some(cfg);
        }
    }
    match family {
        Family::Apalache => {
            if let Some(config) = config {
                a.push(format!("--config={config}"));
            }
            a.push(if stem != spec { spec.clone() } else { format!("{spec}.tla") });
        }
        Family::Tlc => {
            if !metadir {
                a.extend(["-metadir".into(), tmp.into()]); // or the states are kept in ./states
            }
            a.push(spec.clone());
        }
        Family::Other => {
            // checker.json's arguments, the config's left out where there is none
            for i in prefix..strings.len() {
                let s = strings[i].as_deref().unwrap_or("");
                if s.contains("{config}") && config.is_none() {
                    if s.contains("{module}") {
                        return err(format_args!(
                            "{name}: its checker.json takes the module and the config in one argument; nothing was run"
                        ));
                    }
                    let before = if i > prefix { strings[i - 1].as_deref().unwrap_or("") } else { "" };
                    if s == "{config}"
                        && a.len() > prefix
                        && before.starts_with('-')
                        && !before.contains('=')
                        && !before.contains("{module}")
                    {
                        a.pop(); // its flag
                    }
                    continue;
                }
                let mut t = s.to_owned();
                for (key, value) in [("{config}", config.as_deref()), ("{module}", Some(spec.as_str())), ("{tmp}", Some(tmp))] {
                    if let Some(value) = value {
                        t = t.replacen(key, value, 1);
                    }
                }
                a.push(t);
            }
        }
    }
    Ok(a)
}

/// The checker while it runs, and whether a signal is ending the command.
static CHILD: AtomicI32 = AtomicI32::new(0);
static ENDING: AtomicBool = AtomicBool::new(false);
/// Whether one was started: from then on SIGINT is its own, as in manyan.c.
static RAN: AtomicBool = AtomicBool::new(false);
/// The signals [`command`] has blocked, for its thread to wait for.
static BLOCKED: OnceLock<libc::sigset_t> = OnceLock::new();

/// Runs exe, its output going on as it comes; with scan, its last bytes are
/// kept. Its exit code, else the signal that killed it, negated.
fn execute(exe: &Path, args: &[String], scan: bool) -> (i32, Vec<u8>) {
    let mut command = Command::new(exe);
    command.args(args);
    if scan {
        command.stdout(Stdio::piped());
    }
    if let Some(&set) = BLOCKED.get() {
        // the checker takes them as ever: a child inherits the mask
        // SAFETY: only async-signal-safe calls between fork and exec.
        unsafe {
            command.pre_exec(move || {
                libc::signal(libc::SIGINT, libc::SIG_DFL);
                libc::pthread_sigmask(libc::SIG_UNBLOCK, &set, std::ptr::null_mut());
                Ok(())
            });
        }
    }
    let mut tail = Vec::new();
    let _ = io::stdout().flush();
    let Ok(mut child) = command.spawn() else {
        say(format_args!("manyan: cannot run {}", exe.display()));
        return (ERROR.into(), tail);
    };
    RAN.store(true, Ordering::SeqCst);
    CHILD.store(child.id() as i32, Ordering::SeqCst);
    if let Some(mut piped) = child.stdout.take() {
        let mut chunk = [0; 4096];
        while let Ok(n @ 1..) = piped.read(&mut chunk) {
            let mut stdout = io::stdout();
            let _ = stdout.write_all(&chunk[..n]).and_then(|()| stdout.flush());
            tail.extend_from_slice(&chunk[..n]);
            tail.drain(..tail.len().saturating_sub(8191));
        }
    }
    let status = child.wait();
    CHILD.store(0, Ordering::SeqCst);
    if ENDING.load(Ordering::SeqCst) {
        loop {
            std::thread::park(); // the signal's thread ends the process
        }
    }
    let code = match status {
        Ok(s) => s.code().unwrap_or_else(|| -s.signal().unwrap_or(0)),
        Err(_) => ERROR.into(),
    };
    (code, tail)
}

/// The status Manyan reports for the checker's: those it has; any other is 255.
fn status_of(name: &str, family: Family, code: i32, deadlock: bool) -> u8 {
    if code < 0 {
        say(format_args!("manyan: {name} killed by signal {}; reporting {ERROR}", -code));
        return ERROR;
    }
    if family == Family::Apalache && code == 12 && deadlock {
        return 11;
    }
    if let code @ (0 | 1 | 10..=14 | 75..=77 | 150 | 151 | 255) = code {
        return code as u8;
    }
    say(format_args!("manyan: {name} exited {code}, which has no Manyan status; reporting {ERROR}"));
    ERROR
}

/* The project's tlasm packages, as far as -backend tlc needs them (docs/tlasm.md). */

pub(crate) fn file_name(path: &[u8]) -> &[u8] {
    path.rsplit(|&c| c == b'/').next().unwrap_or(path)
}

/// A package's file path, as tl_file has it.
pub(crate) fn package_path(path: &[u8]) -> bool {
    path.split(|&c| c == b'/').all(|n| !matches!(n, b"" | b"." | b"..") && !n.starts_with(b"-") && !n.contains(&b'\\'))
}

pub(crate) fn module_name(name: &[u8]) -> bool {
    name.strip_suffix(b".tla")
        .is_some_and(|m| m.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_') && m.iter().any(u8::is_ascii_alphabetic))
}

fn ends(s: &[u8], end: &[u8]) -> bool {
    s.len() > end.len() && s.ends_with(end)
}

/// A URL tlasm takes from a lock, as tl_url with a file:// one.
pub(crate) fn package_url(url: &[u8]) -> bool {
    let dashed = (0..url.len()).any(|i| url[i] == b'-' && (i == 0 || b"/:@".contains(&url[i - 1])));
    if dashed || url.contains(&b' ') || url.windows(2).any(|w| w == b"::") {
        return false;
    }
    if [&b"https://"[..], b"ssh://", b"file://"].iter().any(|p| url.starts_with(p)) {
        return true;
    }
    let at = |c: u8| url.iter().position(|&x| x == c);
    match (at(b':'), at(b'@')) {
        (Some(colon), Some(at)) => at < colon && !url.windows(3).any(|w| w == b"://") && !url[..colon].contains(&b'/'),
        _ => false,
    }
}

/// A name in the lock's "requires" or "devRequires", or a workspace member's,
/// with no package: a lock badly merged, which installed as it is would
/// remove modules (#1508).
pub(crate) fn unpackaged(lock: &Json) -> Option<String> {
    let all = lock.get(b"packages");
    let members: &[(Vec<u8>, Json)] = match lock.get(b"members") {
        Some(Json::Object(m)) => m,
        _ => &[],
    };
    for t in std::iter::once(lock).chain(members.iter().map(|(_, m)| m)) {
        for key in [&b"requires"[..], b"devRequires"] {
            let Some(Json::Object(required)) = t.get(key) else { continue };
            if let Some((name, _)) = required.iter().find(|(name, _)| all.and_then(|a| a.get(name)).is_none()) {
                return Some(lossy(name).to_string());
            }
        }
    }
    None
}

struct Package {
    name: Vec<u8>,
    files: Vec<Vec<u8>>,
    hash: Vec<u8>,
}

/// tlasm.lock's packages.
fn locked(lock: &Json) -> Result<Vec<Package>> {
    if let Some(name) = unpackaged(lock) {
        return tl_err(format_args!("tlasm.lock: no package for {name}, which it requires; delete tlasm.lock and run manyan -sync"));
    }
    let Some(Json::Object(all)) = lock.get(b"packages") else {
        return Ok(Vec::new());
    };
    let mut ps = Vec::new();
    for (name, j) in all {
        let (Some(hash), Some(Json::Array(listed))) = (j.bytes("hash"), j.get(b"files")) else {
            return tl_err(format_args!("tlasm.lock: a bad entry for {}", lossy(name)));
        };
        let sound = match (j.bytes("path"), j.bytes("git"), j.bytes("commit")) {
            (Some(path), _, _) => path == b"." || package_path(path),
            (None, Some(git), Some(commit)) => {
                package_url(git) && commit.len() >= 40 && commit.iter().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
            }
            _ => false,
        };
        if !sound || hash.len() != 71 {
            return tl_err(format_args!("tlasm.lock: a bad entry for {}", lossy(name)));
        }
        let mut files = Vec::new();
        for f in listed {
            let f: &[u8] = match f {
                Json::String(f) => f,
                _ => b"",
            };
            if !package_path(f) || (ends(f, b".tla") && !module_name(file_name(f))) {
                return tl_err(format_args!("{}: not a file's path: {}", lossy(name), lossy(f)));
            }
            files.push(f.to_vec());
        }
        ps.push(Package { name: name.clone(), files, hash: hash.to_vec() });
    }
    Ok(ps)
}

/// Whether dir holds ps's files, each package's of its hash, and no other module.
fn synced_as(dir: &str, ps: &[Package]) -> bool {
    let listed = |f: &[u8]| ps.iter().any(|p| p.files.iter().any(|x| file_name(x) == f));
    let other = fs::read_dir(dir)
        .is_ok_and(|entries| entries.flatten().any(|e| ends(e.file_name().as_bytes(), b".tla") && !listed(e.file_name().as_bytes())));
    let digest = |data: &[u8]| Sha256::digest(data).iter().map(|b| format!("{b:02x}")).collect::<String>();
    !other
        && ps.iter().all(|p| {
            let mut lines = Vec::new();
            for f in &p.files {
                let name = file_name(f);
                let Ok(data) = fs::read(Path::new(dir).join(OsStr::from_bytes(name))) else {
                    return false;
                };
                lines.extend_from_slice(digest(&data).as_bytes());
                lines.extend_from_slice(b"  ");
                lines.extend_from_slice(name);
                lines.push(b'\n');
            }
            format!("sha256:{}", digest(&lines)).as_bytes() == p.hash
        })
}

/// The jars tlasm_modules holds of the packages the project of the spec in from
/// names itself, as tlasm.lock lists them, in name order, each after a ':' (#559).
fn project_jars(from: &str) -> Result<String> {
    let Some(r) = root(from) else {
        return Ok(String::new());
    };
    let (Some(lock), Some(own)) = (manifest(&format!("{r}tlasm.lock"))?, manifest(&format!("{r}tlasm.json"))?) else {
        return Ok(String::new());
    };
    let ps = locked(&parse_manifest(&lock, "tlasm.lock")?)?;
    let own = parse_manifest(&own, "tlasm.json")?;
    let members = members(&r, own)?;
    let named = |name: &[u8]| {
        let names = |m: &Json| [&b"dependencies"[..], b"devDependencies"].iter().any(|k| m.get(k).and_then(|t| t.get(name)).is_some());
        members.iter().any(|m| names(&m.manifest))
    };
    let mut jars: Vec<&[u8]> =
        ps.iter().filter(|p| named(&p.name)).flat_map(|p| p.files.iter().filter(|f| ends(f, b".jar"))).map(|f| file_name(f)).collect();
    if jars.is_empty() {
        return Ok(String::new());
    }
    let modules = format!("{r}tlasm_modules");
    if !synced_as(&modules, &ps) {
        return err("tlasm_modules does not match tlasm.lock; run manyan -sync");
    }
    jars.sort_unstable();
    let mut path = String::new();
    for jar in jars {
        if modules.contains(':') || jar.contains(&b':') {
            return err(format_args!("a class path cannot hold {modules}/{}", lossy(jar)));
        }
        path.push_str(&format!(":{modules}/{}", lossy(jar)));
    }
    Ok(path)
}

/// The project's tlasm_modules, which TLC is to search as Manyan does, or None
/// where there is none or the user names a TLA-Library (#1014).
fn project_library(from: &str) -> Option<String> {
    let modules = format!("{}tlasm_modules", root(from)?);
    let given = std::env::var_os("JAVA_TOOL_OPTIONS").is_some_and(|o| o.as_bytes().windows(14).any(|w| w == b"-DTLA-Library="));
    (!given && Path::new(&modules).is_dir()).then_some(modules)
}

/// Runs the checker on `args`, a `manyan` command line whose last argument is
/// the module, and gives the exit status `manyan` would: `-backend`. The
/// checker has this process's standard input, output and error. No signal is
/// handled here: what ends this process does not end the checker or remove its
/// scratch directory, as [`command`] does.
pub fn run<S: AsRef<str>>(name: &str, version: Option<&str>, args: &[S]) -> Result<u8> {
    check_words(name, version)?;
    let args: Vec<String> = args.iter().map(|a| a.as_ref().to_owned()).collect();
    let module = args.last().map_or("", String::as_str);
    let from = directory(module);
    let c = resolve_from(Some(from), name, version, true)?;
    let json = read_json(&c.dir.join(name).join("checker.json"));
    let run = match json.as_ref().and_then(|j| j.get(b"run")) {
        Some(Json::Array(run)) => &run[..],
        _ => &[],
    };
    let family = match name {
        "tlc" | "tlc-rs" | "bbcvc-tla-rs" => Family::Tlc,
        "apalache" => Family::Apalache,
        _ => Family::Other,
    };
    let tmp = Scratch::tmp()?;
    let a = translate(name, family, run, &args, &tmp.0.to_string_lossy())?;
    // TLC's own script gives it its jar alone and no property: with a project's
    // jars or tlasm_modules, run its Java as the script does
    let (mut exe, mut argv) = (c.dir.join(name).join("bin").join(name), a);
    let (jars, library) = if name == "tlc" { (project_jars(from)?, project_library(from)) } else { (String::new(), None) };
    if !jars.is_empty() || library.is_some() {
        let dir = c.dir.join(name);
        let mut java = vec!["-XX:+UseParallelGC".to_owned()];
        if let Some(library) = library {
            if library.contains(':') {
                return err(format_args!("TLA-Library cannot name a directory with a ':': {library}"));
            }
            java.push(format!("-DTLA-Library={library}"));
        }
        java.push("-cp".to_owned());
        java.push(format!("{}/lib/tla2tools.jar{jars}", dir.display()));
        java.push("tlc2.TLC".to_owned());
        java.append(&mut argv);
        (exe, argv) = (dir.join("jre/bin/java"), java);
    }
    say(format_args!("manyan: running {name} {}", c.version));
    let (code, tail) = execute(&exe, &argv, family == Family::Apalache);
    let deadlock = tail.windows(24).any(|w| w == b"The outcome is: Deadlock");
    Ok(status_of(name, family, code, deadlock))
}

/* --------------------------------------------------------------- commands */

/// On SIGINT, SIGTERM and SIGHUP: ends the checker, removes the scratch
/// directories and dies of the signal. They are blocked here, and so in threads
/// started after, and one thread waits for them.
fn catch_ends() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        // SAFETY: the set and actions are initialised before they are read.
        let set = *BLOCKED.get_or_init(|| unsafe {
            let mut set = std::mem::zeroed();
            libc::sigemptyset(&mut set);
            for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
                let mut was: libc::sigaction = std::mem::zeroed();
                if libc::sigaction(sig, std::ptr::null(), &mut was) == 0 && was.sa_sigaction != libc::SIG_IGN {
                    libc::sigaddset(&mut set, sig);
                }
            }
            libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut());
            set
        });
        let started = Arc::new(set);
        std::thread::spawn(move || end_on(&started));
    });
}

fn end_on(set: &libc::sigset_t) {
    loop {
        let mut sig = 0;
        // SAFETY: set was initialised by sigemptyset, sig is written.
        if unsafe { libc::sigwait(set, &mut sig) } != 0 {
            return;
        }
        if sig == libc::SIGINT && RAN.load(Ordering::SeqCst) {
            continue; // the checker is interrupted; this goes on to clean up
        }
        let child = CHILD.load(Ordering::SeqCst);
        if child > 0 {
            ENDING.store(true, Ordering::SeqCst);
            // SAFETY: a signal to the child, which is not yet reaped.
            unsafe { libc::kill(child, sig) };
            for _ in 0..100 {
                if CHILD.load(Ordering::SeqCst) == 0 {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(100));
            }
            if CHILD.load(Ordering::SeqCst) != 0 {
                // SAFETY: as above.
                unsafe { libc::kill(child, libc::SIGKILL) };
            }
        }
        for dir in SCRATCH.lock().unwrap().iter() {
            remove_tree(dir);
        }
        // SAFETY: the signal's default action, then the signal itself, unblocked here.
        unsafe {
            libc::signal(sig, libc::SIG_DFL);
            libc::pthread_sigmask(libc::SIG_UNBLOCK, set, std::ptr::null_mut());
            libc::raise(sig);
        }
    }
}

fn dispatch(args: &[String]) -> Result<u8> {
    let verb = args.first().and_then(|a| a.strip_prefix("-backend"));
    let split = |a: &String| match a.split_once('@') {
        Some((name, version)) => (name.to_owned(), Some(version.to_owned())),
        None => (a.clone(), None),
    };
    let usage = || {
        say(USAGE);
        Ok(ERROR)
    };
    let Some(verb) = verb else { return usage() };
    if verb.is_empty() {
        if args.len() < 3 {
            return err("usage: manyan -backend NAME[@VERSION] [OPTIONS] SPEC");
        }
        let (name, version) = split(&args[1]);
        return run(&name, version.as_deref(), &args[2..]);
    }
    if verb == "-list" && args.len() == 1 {
        let target = target()?;
        for c in installed()? {
            out(format_args!("{} {} {target} release {}", c.name, c.version, c.release));
        }
        return Ok(0);
    }
    if verb == "-list" && args.len() == 2 && args[1] == "-all" {
        for c in available()? {
            let installed = if c.installed { " (installed)" } else { "" };
            out(format_args!("{} {}{installed}", c.name, c.version));
        }
        return Ok(0);
    }
    if let [_, checker] = args {
        let (name, version) = split(checker);
        let version = version.as_deref();
        if word(&name) && version.is_none_or(word) {
            match verb {
                "-install" => {
                    let c = install(&name, version)?;
                    out(format_args!("{} {}: {}", c.name, c.version, c.dir.display()));
                    return Ok(0);
                }
                "-remove" => {
                    remove(&name, version)?;
                    return Ok(0);
                }
                "-pin" => {
                    let (path, c) = pin(&name, version)?;
                    out(format_args!("{}: {} {}", path.display(), c.name, c.version));
                    return Ok(0);
                }
                _ => {}
            }
        }
    }
    usage()
}

/// `manyan`'s `-backend` command line, its first argument starting with
/// `-backend`: does it, printing what `manyan` prints, and gives its exit
/// status. SIGINT, SIGTERM and SIGHUP then end the checker too and remove what
/// was being made, so call it from the main thread, before starting others.
pub fn command<I: IntoIterator<Item = S>, S: AsRef<str>>(args: I) -> u8 {
    catch_ends();
    let args: Vec<String> = args.into_iter().map(|a| a.as_ref().to_owned()).collect();
    dispatch(&args).unwrap_or_else(|e| {
        say(e);
        ERROR
    })
}
