//! What tlasm reads of a git repository: its refs, and the objects of a
//! commit. A `file://` repository is read where it lies; an https or SSH one is
//! asked in git's protocol, version 2, or 0 where the server takes no 2, over
//! its smart HTTP or through the system's `ssh`, which is the transport only. No `git` is run, and no object is written: each is kept under the
//! SHA-1 computed from its bytes, so a commit asked for by name is the one had.
//! What a server or a repository says is untrusted: sizes, counts and depths
//! are bounded.

use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io::{self, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};

use flate2::bufread::ZlibDecoder;
use sha1::Sha1;
use sha2::Digest;
use ureq::http::Uri;
use ureq::tls::TlsConfig;

use crate::backend::{file_path, proxy_of, redirect, roots};

const COMMIT: u8 = 1;
const TREE: u8 = 2;
const BLOB: u8 = 3;
const TAG: u8 = 4;

/// The largest object, all the objects of a pack, and a pack as sent.
const MAX_OBJECT: u64 = 1 << 28;
const MAX_UNPACKED: u64 = 1 << 30;
const MAX_PACK: usize = 1 << 29;
const MAX_OBJECTS: u32 = 1 << 22;
/// git makes chains of 50, and of 4095 at most.
const MAX_CHAIN: u32 = 4096;
const MAX_REFS: usize = 1 << 20;
/// What the refs of a server may take, their names and all.
const MAX_REF_BYTES: usize = 1 << 26;

#[derive(Clone)]
struct Object {
    kind: u8,
    data: Vec<u8>,
}

/// A ref: its name, what it names, and the commit an annotated tag points to.
pub(super) struct Ref {
    pub name: String,
    pub id: String,
    pub peeled: Option<String>,
}

/// An entry of a tree: its mode, its name, its object. git reads a mode by its
/// type bits, so 100664 is a file and 040000 a directory.
type TreeEntry = (u32, Vec<u8>, String);

pub(super) struct Repo {
    url: String,
    local: Option<Local>,
    remote: Option<Box<dyn Transport>>,
    refs: Option<Vec<Ref>>,
    objects: HashMap<String, Object>,
}

fn invalid() -> io::Error {
    io::Error::from(io::ErrorKind::InvalidData)
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// An object's name.
fn name_of(kind: u8, data: &[u8]) -> String {
    let word = ["", "commit", "tree", "blob", "tag"].get(usize::from(kind)).copied().unwrap_or("");
    let head = format!("{word} {}\0", data.len());
    hex(&Sha1::new().chain_update(head).chain_update(data).finalize())
}

fn is_name(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|c| matches!(c, b'0'..=b'9' | b'a'..=b'f'))
}

/// The zlib stream at the start of s, of MAX_OBJECT bytes at most, and how much
/// of s it took.
fn inflate(s: &[u8]) -> io::Result<(Vec<u8>, usize)> {
    let mut z = ZlibDecoder::new(s);
    let mut out = Vec::new();
    (&mut z).take(MAX_OBJECT + 1).read_to_end(&mut out)?;
    if out.len() as u64 > MAX_OBJECT {
        return Err(invalid());
    }
    Ok((out, z.total_in() as usize))
}

fn varint(d: &[u8], at: &mut usize) -> io::Result<u64> {
    let mut n = 0;
    for shift in (0..64).step_by(7) {
        let c = *d.get(*at).ok_or_else(invalid)?;
        *at += 1;
        n |= u64::from(c & 0x7f) << shift;
        if c < 0x80 {
            return Ok(n);
        }
    }
    Err(invalid())
}

/// base as delta changes it.
fn apply(base: &[u8], delta: &[u8]) -> io::Result<Vec<u8>> {
    let at = &mut 0;
    if varint(delta, at)? != base.len() as u64 {
        return Err(invalid());
    }
    let size = varint(delta, at)?;
    if size > MAX_OBJECT {
        return Err(invalid());
    }
    let size = size as usize;
    let mut out = Vec::new();
    while *at < delta.len() {
        let op = delta[*at];
        *at += 1;
        if op & 0x80 != 0 {
            let (mut from, mut n) = (0usize, 0usize);
            for bit in 0..7 {
                if op & (1 << bit) != 0 {
                    let byte = usize::from(*delta.get(*at).ok_or_else(invalid)?);
                    *at += 1;
                    if bit < 4 {
                        from |= byte << (8 * bit);
                    } else {
                        n |= byte << (8 * (bit - 4));
                    }
                }
            }
            let n = if n == 0 { 0x10000 } else { n };
            out.extend_from_slice(base.get(from..from + n).ok_or_else(invalid)?);
        } else {
            let n = usize::from(op);
            if n == 0 {
                return Err(invalid());
            }
            out.extend_from_slice(delta.get(*at..*at + n).ok_or_else(invalid)?);
            *at += n;
        }
        if out.len() > size {
            return Err(invalid());
        }
    }
    if out.len() == size { Ok(out) } else { Err(invalid()) }
}

enum Entry {
    Whole(Object),
    Offset(usize, Vec<u8>),
    Named(String, Vec<u8>),
}

/// The entry of pack at `at`, and where the next starts.
fn entry(pack: &[u8], at: usize) -> io::Result<(Entry, usize)> {
    let mut i = at;
    let mut c = *pack.get(i).ok_or_else(invalid)?;
    let kind = (c >> 4) & 7;
    while c >= 0x80 {
        i += 1;
        c = *pack.get(i).ok_or_else(invalid)?;
    }
    i += 1;
    let mut base = (0, String::new());
    if kind == 6 {
        let mut c = *pack.get(i).ok_or_else(invalid)?;
        let mut back = usize::from(c & 0x7f);
        while c >= 0x80 {
            i += 1;
            c = *pack.get(i).ok_or_else(invalid)?;
            back = back.checked_add(1).and_then(|b| b.checked_mul(128)).ok_or_else(invalid)? | usize::from(c & 0x7f);
        }
        i += 1;
        base.0 = at.checked_sub(back).filter(|_| back > 0).ok_or_else(invalid)?;
    } else if kind == 7 {
        base.1 = hex(pack.get(i..i + 20).ok_or_else(invalid)?);
        i += 20;
    }
    let (data, used) = inflate(pack.get(i..).ok_or_else(invalid)?)?;
    let e = match kind {
        COMMIT..=TAG => Entry::Whole(Object { kind, data }),
        6 => Entry::Offset(base.0, data),
        7 => Entry::Named(base.1, data),
        _ => return Err(invalid()),
    };
    Ok((e, i + used))
}

/// Every object of a pack that was fetched, which holds the bases of its deltas.
fn unpack(pack: &[u8], objects: &mut HashMap<String, Object>) -> io::Result<()> {
    let head = pack.get(..12).filter(|h| h.starts_with(b"PACK\0\0\0\x02")).ok_or_else(invalid)?;
    let count = u32::from_be_bytes([head[8], head[9], head[10], head[11]]);
    if count > MAX_OBJECTS {
        return Err(invalid());
    }
    let mut at = 12;
    // of what is kept inflated: the objects, and the deltas that wait
    let mut total = 0;
    let mut held = 0;
    let mut add = |o: Object, objects: &mut HashMap<String, Object>| {
        total += o.data.len() as u64;
        let name = name_of(o.kind, &o.data);
        objects.insert(name.clone(), o);
        if total > MAX_UNPACKED { Err(invalid()) } else { Ok(name) }
    };
    // the deltas that wait for the object at an offset, or of a name
    let mut on_offset: HashMap<usize, Vec<(usize, Vec<u8>)>> = HashMap::new();
    let mut on_name: HashMap<String, Vec<(usize, Vec<u8>)>> = HashMap::new();
    let mut ready: Vec<(usize, String, u32)> = Vec::new();
    let mut waiting = 0u32;
    for _ in 0..count {
        let (e, next) = entry(pack, at)?;
        if let Entry::Offset(_, delta) | Entry::Named(_, delta) = &e {
            held += delta.len() as u64;
            if held > MAX_UNPACKED {
                return Err(invalid());
            }
        }
        match e {
            Entry::Whole(o) => ready.push((at, add(o, objects)?, 0)),
            Entry::Offset(from, delta) => {
                on_offset.entry(from).or_default().push((at, delta));
                waiting += 1;
            }
            Entry::Named(name, delta) => {
                on_name.entry(name).or_default().push((at, delta));
                waiting += 1;
            }
        }
        at = next;
    }
    while let Some((at, name, depth)) = ready.pop() {
        let deltas = on_offset.remove(&at).into_iter().chain(on_name.remove(&name)).flatten();
        for (at, delta) in deltas {
            if depth >= MAX_CHAIN {
                return Err(invalid());
            }
            let base = objects.get(&name).ok_or_else(invalid)?;
            let o = Object { kind: base.kind, data: apply(&base.data, &delta)? };
            ready.push((at, add(o, objects)?, depth + 1));
            waiting -= 1;
        }
    }
    if waiting == 0 { Ok(()) } else { Err(invalid()) }
}

/* ------------------------------------------------------------ on this disk */

struct Pack {
    index: Vec<u8>,
    data: Vec<u8>,
}

impl Pack {
    /// Where the object of this name starts, by the pack's version 2 index.
    fn find(&self, name: &[u8]) -> Option<usize> {
        let x = &self.index;
        let word = |at: usize| Some(u32::from_be_bytes(x.get(at..at + 4)?.try_into().ok()?) as usize);
        if !x.starts_with(b"\xfftOc\0\0\0\x02") {
            return None;
        }
        let (first, n, len) = (*name.first()?, word(8 + 255 * 4)?, name.len());
        let mut low = if first == 0 { 0 } else { word(8 + (usize::from(first) - 1) * 4)? };
        let mut high = word(8 + usize::from(first) * 4)?;
        let names = 8 + 1024;
        while low < high {
            let mid = (low + high) / 2;
            match x.get(names + mid * len..names + (mid + 1) * len)?.cmp(name) {
                std::cmp::Ordering::Less => low = mid + 1,
                std::cmp::Ordering::Greater => high = mid,
                std::cmp::Ordering::Equal => {
                    let offsets = names + n * len + n * 4;
                    let at = word(offsets + mid * 4)?;
                    if at & 0x8000_0000 == 0 {
                        return Some(at);
                    }
                    let big = offsets + n * 4 + (at & 0x7fff_ffff) * 8;
                    return usize::try_from(u64::from_be_bytes(x.get(big..big + 8)?.try_into().ok()?)).ok();
                }
            }
        }
        None
    }
}

struct Local {
    dir: PathBuf,
    /// Where objects are: its own, and its alternates'.
    stores: Vec<PathBuf>,
    packs: Vec<Pack>,
}

impl Local {
    fn open(path: &Path) -> Option<Local> {
        let mut with_git = path.as_os_str().to_owned();
        with_git.push(".git");
        let dir = [path.join(".git"), path.to_owned(), PathBuf::from(with_git)].into_iter().find_map(|d| {
            // a .git that is a file names the directory
            let d = match fs::read_to_string(&d) {
                Ok(text) => d.parent()?.join(text.strip_prefix("gitdir:")?.trim()),
                Err(_) => d,
            };
            d.join("HEAD").is_file().then_some(d)
        })?;
        // a linked worktree keeps its refs and objects in the common directory
        let common = fs::read_to_string(dir.join("commondir")).map_or_else(|_| dir.clone(), |c| dir.join(c.trim()));
        let mut stores = vec![common.join("objects")];
        let mut i = 0;
        while i < stores.len() && stores.len() < 16 {
            let text = fs::read_to_string(stores[i].join("info/alternates")).unwrap_or_default();
            let more: Vec<_> = text.lines().filter(|l| !l.is_empty() && !l.starts_with('#')).map(|l| stores[i].join(l)).collect();
            stores.extend(more.into_iter().filter(|m| m.is_dir()));
            i += 1;
        }
        let mut packs = Vec::new();
        for store in &stores {
            for e in fs::read_dir(store.join("pack")).into_iter().flatten().flatten() {
                let index = e.path();
                if !index.extension().is_some_and(|x| x == "idx") {
                    continue;
                }
                if let (Ok(index), Ok(data)) = (fs::read(&index), fs::read(index.with_extension("pack"))) {
                    packs.push(Pack { index, data });
                }
            }
        }
        Some(Local { dir, stores, packs })
    }

    fn common(&self) -> PathBuf {
        self.stores[0].parent().unwrap_or(&self.dir).to_owned()
    }

    fn object(&self, name: &str, depth: u32) -> Option<Object> {
        if depth > 64 || !is_name(name) {
            return None;
        }
        for store in &self.stores {
            if let Ok(z) = fs::read(store.join(&name[..2]).join(&name[2..])) {
                let (data, _) = inflate(&z).ok()?;
                let nul = data.iter().position(|&c| c == 0)?;
                let kind = match data[..nul].split(|&c| c == b' ').next()? {
                    b"commit" => COMMIT,
                    b"tree" => TREE,
                    b"blob" => BLOB,
                    b"tag" => TAG,
                    _ => return None,
                };
                return Some(Object { kind, data: data.get(nul + 1..)?.to_vec() });
            }
        }
        let raw: Vec<u8> = (0..name.len()).step_by(2).filter_map(|i| u8::from_str_radix(&name[i..i + 2], 16).ok()).collect();
        let (pack, at) = self.packs.iter().find_map(|p| Some((p, p.find(&raw)?)))?;
        self.packed(pack, at, depth)
    }

    fn packed(&self, pack: &Pack, at: usize, depth: u32) -> Option<Object> {
        // the chain of deltas down to a whole object, then applied back up
        let (mut at, mut deltas) = (at, Vec::new());
        let base = loop {
            if deltas.len() > MAX_CHAIN as usize {
                return None;
            }
            match entry(&pack.data, at).ok()?.0 {
                Entry::Whole(o) => break o,
                Entry::Offset(from, d) => {
                    deltas.push(d);
                    at = from;
                }
                Entry::Named(name, d) => {
                    deltas.push(d);
                    break self.object(&name, depth + 1)?;
                }
            }
        };
        deltas.iter().rev().try_fold(base, |o, d| Some(Object { kind: o.kind, data: apply(&o.data, d).ok()? }))
    }

    /// The refs under refs/, loose over packed, and HEAD where it names one.
    fn refs(&self) -> BTreeMap<Vec<u8>, String> {
        fn loose(dir: &Path, name: &str, to: &mut BTreeMap<Vec<u8>, String>) {
            for e in fs::read_dir(dir).into_iter().flatten().flatten() {
                let Ok(file) = e.file_name().into_string() else {
                    continue;
                };
                let name = format!("{name}/{file}");
                if e.path().is_dir() {
                    loose(&e.path(), &name, to);
                } else if let Ok(text) = fs::read_to_string(e.path()) {
                    to.insert(name.into_bytes(), text.trim().to_owned());
                }
            }
        }
        let common = self.common();
        let mut refs = BTreeMap::new();
        for line in fs::read_to_string(common.join("packed-refs")).unwrap_or_default().lines() {
            if let Some((id, name)) = line.split_once(' ').filter(|(id, _)| is_name(id)) {
                refs.insert(name.as_bytes().to_vec(), id.to_owned());
            }
        }
        loose(&common.join("refs"), "refs", &mut refs);
        let mut head = fs::read_to_string(self.dir.join("HEAD")).unwrap_or_default().trim().to_owned();
        for _ in 0..5 {
            let Some(to) = head.strip_prefix("ref: ") else { break };
            head = refs.get(to.as_bytes()).cloned().unwrap_or_default();
        }
        let symbolic: Vec<_> = refs.iter().filter(|(_, v)| v.starts_with("ref: ")).map(|(k, v)| (k.clone(), v[5..].to_owned())).collect();
        for (name, to) in symbolic {
            match refs.get(to.as_bytes()).cloned() {
                Some(id) => refs.insert(name, id),
                None => refs.remove(&name),
            };
        }
        refs.retain(|_, id| is_name(id));
        if is_name(&head) {
            refs.insert(b"HEAD".to_vec(), head);
        }
        refs
    }
}

/* ------------------------------------------------------------ over a wire */

fn packet(out: &mut Vec<u8>, line: &str) {
    out.extend_from_slice(format!("{:04x}{line}", line.len() + 4).as_bytes());
}

enum Packet {
    Flush,
    Delimiter,
    Data(Vec<u8>),
}

fn read_packet(r: &mut impl Read) -> io::Result<Packet> {
    let mut head = [0; 4];
    r.read_exact(&mut head)?;
    let n = std::str::from_utf8(&head).ok().and_then(|h| usize::from_str_radix(h, 16).ok()).ok_or_else(invalid)?;
    match n {
        0 => Ok(Packet::Flush),
        1 => Ok(Packet::Delimiter),
        _ => {
            let mut data = vec![0; n.checked_sub(4).ok_or_else(invalid)?];
            r.read_exact(&mut data)?;
            if data.starts_with(b"ERR ") {
                return Err(invalid());
            }
            Ok(Packet::Data(data))
        }
    }
}

fn line(data: &[u8]) -> &[u8] {
    data.strip_suffix(b"\n").unwrap_or(data)
}

/// What a server says first: that it speaks version 2, or, where it did not
/// take that, its refs and what it can do, which is version 0.
enum Greeting {
    V2,
    V0 { refs: Vec<Ref>, can: String },
}

fn greeted(r: &mut impl Read) -> io::Result<Greeting> {
    let mut first = read_packet(r)?;
    if matches!(&first, Packet::Data(d) if d.starts_with(b"# service=")) {
        if !matches!(read_packet(r)?, Packet::Flush) {
            return Err(invalid());
        }
        first = read_packet(r)?;
    }
    if matches!(&first, Packet::Data(d) if line(d) == b"version 2") {
        for _ in 0..1000 {
            match read_packet(r)? {
                Packet::Flush => return Ok(Greeting::V2),
                Packet::Data(d) if line(&d).starts_with(b"object-format=") && line(&d) != b"object-format=sha1" => break,
                _ => {}
            }
        }
        return Err(invalid());
    }
    let (mut refs, mut can): (Vec<Ref>, String) = (Vec::new(), String::new());
    let mut next = first;
    let mut bytes = 0;
    loop {
        let data = match next {
            Packet::Flush => break,
            Packet::Delimiter => return Err(invalid()),
            Packet::Data(d) => d,
        };
        let data = line(&data);
        bytes += data.len();
        if bytes > MAX_REF_BYTES {
            return Err(invalid());
        }
        if !data.starts_with(b"version ") && !data.starts_with(b"shallow ") {
            let mut parts = data.splitn(2, |&c| c == 0);
            let first = String::from_utf8_lossy(parts.next().unwrap_or_default()).into_owned();
            if let Some(c) = parts.next() {
                can = format!(" {} ", String::from_utf8_lossy(c));
            }
            let (id, name) = first.split_once(' ').ok_or_else(invalid)?;
            // an empty repository names none but what it can do
            if name != "capabilities^{}" {
                if !is_name(id) || refs.len() >= MAX_REFS {
                    return Err(invalid());
                }
                match name.strip_suffix("^{}") {
                    Some(of) => {
                        if let Some(last) = refs.last_mut().filter(|l| l.name == of) {
                            last.peeled = Some(id.to_owned());
                        }
                    }
                    None => refs.push(Ref { name: name.to_owned(), id: id.to_owned(), peeled: None }),
                }
            }
        }
        next = read_packet(r)?;
    }
    if can.contains(" object-format=") && !can.contains(" object-format=sha1 ") {
        return Err(invalid());
    }
    Ok(Greeting::V0 { refs, can })
}

/// Version 0's request for the commits `wants`, of depth 1 if `shallow`.
fn request(wants: &[String], can: &str, shallow: bool) -> Vec<u8> {
    let with: String =
        ["side-band-64k", "ofs-delta", "no-progress"].iter().filter(|c| can.contains(&format!(" {c} "))).map(|c| format!(" {c}")).collect();
    let mut out = Vec::new();
    for (i, want) in wants.iter().enumerate() {
        packet(&mut out, &format!("want {want}{}\n", if i == 0 { &with } else { "" }));
    }
    if shallow {
        packet(&mut out, "deepen 1\n");
    }
    out.extend_from_slice(b"0000");
    packet(&mut out, "done\n");
    out
}

/// The pack of version 0's answer, past what it says of shallow commits.
fn answered(r: &mut impl Read, can: &str, shallow: bool) -> io::Result<Vec<u8>> {
    if shallow {
        while let Packet::Data(_) = read_packet(r)? {}
    }
    let Packet::Data(ack) = read_packet(r)? else {
        return Err(invalid());
    };
    if !ack.starts_with(b"NAK") && !ack.starts_with(b"ACK") {
        return Err(invalid());
    }
    let mut pack = Vec::new();
    if !can.contains(" side-band-64k ") {
        r.take(MAX_PACK as u64 + 1).read_to_end(&mut pack)?;
        return if pack.len() > MAX_PACK { Err(invalid()) } else { Ok(pack) };
    }
    loop {
        match read_packet(r)? {
            Packet::Flush => return Ok(pack),
            Packet::Delimiter => return Err(invalid()),
            Packet::Data(d) => match d.split_first() {
                Some((1, more)) if pack.len() + more.len() <= MAX_PACK => pack.extend_from_slice(more),
                Some((2, _)) => {}
                _ => return Err(invalid()),
            },
        }
    }
}

/// A command of the protocol and its arguments.
fn command(name: &str, arguments: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    packet(&mut out, &format!("command={name}\n"));
    packet(&mut out, "agent=manyan\n");
    out.extend_from_slice(b"0001");
    for a in arguments {
        packet(&mut out, &format!("{a}\n"));
    }
    out.extend_from_slice(b"0000");
    out
}

/// The answer to ls-refs.
fn listed(r: &mut impl Read) -> io::Result<Vec<Ref>> {
    let mut refs = Vec::new();
    let mut bytes = 0;
    loop {
        let data = match read_packet(r)? {
            Packet::Flush => return Ok(refs),
            Packet::Delimiter => return Err(invalid()),
            Packet::Data(d) => d,
        };
        bytes += data.len();
        if bytes > MAX_REF_BYTES {
            return Err(invalid());
        }
        let text = String::from_utf8_lossy(line(&data)).into_owned();
        let mut words = text.split(' ');
        let (Some(id), Some(name)) = (words.next(), words.next()) else {
            return Err(invalid());
        };
        if !is_name(id) || refs.len() >= MAX_REFS {
            return Err(invalid());
        }
        let peeled = words.find_map(|w| w.strip_prefix("peeled:")).filter(|p| is_name(p)).map(str::to_owned);
        refs.push(Ref { name: name.to_owned(), id: id.to_owned(), peeled });
    }
}

/// The pack of the answer to fetch, past what it says of shallow commits.
fn sent(r: &mut impl Read) -> io::Result<Vec<u8>> {
    let mut pack = Vec::new();
    let mut in_pack = false;
    loop {
        match read_packet(r)? {
            Packet::Flush if in_pack => return Ok(pack),
            Packet::Flush => return Err(invalid()),
            Packet::Delimiter => {}
            Packet::Data(d) if !in_pack => in_pack = line(&d) == b"packfile",
            Packet::Data(d) => match d.split_first() {
                Some((1, more)) if pack.len() + more.len() <= MAX_PACK => pack.extend_from_slice(more),
                Some((2, _)) => {}
                _ => return Err(invalid()),
            },
        }
    }
}

/// The response of an https request, redirects followed to https only, and the
/// URL that gave it.
fn https(url: &str, post: Option<&[u8]>) -> Result<(Box<dyn Read>, String), ureq::Error> {
    let tls = TlsConfig::builder().root_certs(roots()?).build();
    let bad = || ureq::Error::BadUri(url.to_owned());
    let mut at: Uri = url.parse().map_err(|_| bad())?;
    for _ in 0..=20 {
        if at.scheme_str() != Some("https") {
            break;
        }
        let config = ureq::Agent::config_builder()
            .https_only(true)
            .max_redirects(0)
            .max_redirects_will_error(false)
            .proxy(proxy_of(at.host().unwrap_or(""))?)
            .tls_config(tls.clone())
            .user_agent("git/2.0 (manyan)")
            .build();
        let agent = ureq::Agent::new_with_config(config);
        let response = match post {
            None => agent.get(&at).header("Git-Protocol", "version=2").call()?,
            Some(body) => agent
                .post(&at)
                .header("Git-Protocol", "version=2")
                .header("Content-Type", "application/x-git-upload-pack-request")
                .header("Accept", "application/x-git-upload-pack-result")
                .send(body)?,
        };
        let status = response.status().as_u16();
        let location = response.headers().get("location").and_then(|l| l.to_str().ok());
        if let (301 | 302 | 303 | 307 | 308, Some(to)) = (status, location) {
            at = redirect(&at, to).ok_or_else(bad)?;
            continue;
        }
        if status >= 300 {
            return Err(ureq::Error::StatusCode(status));
        }
        return Ok((Box::new(BufReader::new(response.into_body().into_reader())), at.to_string()));
    }
    Err(ureq::Error::TooManyRedirects)
}

/// What a server is asked, given its greeting; None where the greeting said it
/// all, as version 0's refs.
type Ask<'a> = dyn Fn(&Greeting) -> Option<Vec<u8>> + 'a;

/// How a repository that is not on this disk is asked: once, of a server that
/// greets first. The URL's scheme decides which.
trait Transport {
    /// The server's greeting and its answer to what `ask` makes of it.
    fn ask(&self, ask: &Ask<'_>) -> Option<(Greeting, Box<dyn Read>)>;
}

fn transport(url: &str) -> Option<Box<dyn Transport>> {
    if url.starts_with("https://") {
        return Some(Box::new(Https(url.trim_end_matches('/').to_owned())));
    }
    if url.starts_with("file://") {
        return None;
    }
    Some(Box::new(Ssh::of(url)?))
}

/// The `%XX` of an `ssh://` URL's part.
fn decoded(s: &str) -> Option<String> {
    String::from_utf8(file_path(&format!("file://{s}")).into_os_string().into_encoded_bytes()).ok()
}

/// s as one word of the remote shell's, quoted as git quotes it.
fn quoted(s: &str) -> String {
    format!("'{}'", s.replace('\'', r"'\''").replace('!', r"'\!'"))
}

/// `ssh://[user@]host[:port]/path` or `user@host:path`.
struct Ssh {
    port: Option<String>,
    /// `[user@]host`
    to: String,
    path: String,
}

impl Ssh {
    fn of(url: &str) -> Option<Ssh> {
        let (to, port, path) = match url.strip_prefix("ssh://") {
            Some(rest) => {
                let (authority, path) = rest.split_at(rest.find('/')?);
                let (user, host) = authority.rsplit_once('@').map_or((None, authority), |(u, h)| (Some(u), h));
                let (host, port) = match host.strip_prefix('[') {
                    Some(v6) => v6.split_once(']').map(|(h, p)| (h, p.strip_prefix(':')))?,
                    None => host.split_once(':').map_or((host, None), |(h, p)| (h, Some(p))),
                };
                let to = match user {
                    Some(user) => format!("{}@{}", decoded(user)?, decoded(host)?),
                    None => decoded(host)?,
                };
                let path = decoded(path)?;
                let path = if path.starts_with("/~") { path[1..].to_owned() } else { path };
                (to, port.filter(|p| !p.is_empty()).map(str::to_owned), path)
            }
            None => {
                let (to, path) = url.split_once(':')?;
                (to.to_owned(), None, path.to_owned())
            }
        };
        // neither a user, a host nor a port that ssh would take for an option
        let option = |s: &str| s.starts_with('-');
        let host = to.rsplit_once('@').map_or(to.as_str(), |(_, h)| h);
        if host.is_empty() || option(&to) || option(host) || port.as_deref().is_some_and(option) {
            return None;
        }
        Some(Ssh { port, to, path })
    }

    /// ssh, as git finds it: what `GIT_SSH_COMMAND` says, a command line of the
    /// shell's, else the program `GIT_SSH` names, else `ssh`.
    fn program() -> Command {
        let env = |name| std::env::var(name).ok().filter(|v: &String| !v.is_empty());
        match env("GIT_SSH_COMMAND") {
            // the arguments are the shell's "$@", never part of the line
            Some(line) => {
                let mut c = Command::new("sh");
                c.arg("-c").arg(format!("{line} \"$@\"")).arg(line);
                c
            }
            None => Command::new(env("GIT_SSH").unwrap_or_else(|| "ssh".into())),
        }
    }
}

/// Whether there is an ssh to run.
pub(super) fn has_ssh() -> bool {
    use std::os::unix::fs::PermissionsExt;
    let runs = |p: PathBuf| fs::metadata(p).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0);
    ["GIT_SSH_COMMAND", "GIT_SSH"].iter().any(|n| std::env::var_os(n).is_some_and(|v| !v.is_empty()))
        || std::env::var_os("PATH").is_some_and(|path| std::env::split_paths(&path).any(|d| runs(d.join("ssh"))))
}

/// An answer read from ssh, which is waited for once dropped.
struct Piped {
    out: Option<BufReader<ChildStdout>>,
    child: Child,
}

impl Read for Piped {
    fn read(&mut self, to: &mut [u8]) -> io::Result<usize> {
        self.out.as_mut().map_or(Ok(0), |o| o.read(to))
    }
}

impl Drop for Piped {
    fn drop(&mut self) {
        self.out = None; // it writes no more
        let _ = self.child.wait();
    }
}

impl Transport for Ssh {
    fn ask(&self, ask: &Ask<'_>) -> Option<(Greeting, Box<dyn Read>)> {
        let mut ssh = Ssh::program();
        ssh.args(["-o", "SendEnv=GIT_PROTOCOL"]);
        if let Some(port) = &self.port {
            ssh.args(["-p", port]);
        }
        ssh.arg(&self.to).arg(format!("git-upload-pack {}", quoted(&self.path)));
        let mut child = ssh.env("GIT_PROTOCOL", "version=2").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().ok()?;
        let (to, out) = (child.stdin.take(), child.stdout.take());
        let mut answer = Piped { out: out.map(BufReader::new), child };
        // then nothing more: ssh's input ends here. It ends before the answer
        // is dropped too, or a server not asked would wait for more
        let mut to = to?;
        let asked = greeted(&mut answer).and_then(|greeting| {
            // a flush ends a session that asks nothing
            to.write_all(&ask(&greeting).unwrap_or_else(|| b"0000".to_vec()))?;
            Ok(greeting)
        });
        drop(to);
        Some((asked.ok()?, Box::new(answer)))
    }
}

/// git's smart HTTP.
struct Https(String);

impl Transport for Https {
    fn ask(&self, ask: &Ask<'_>) -> Option<(Greeting, Box<dyn Read>)> {
        let tail = "/info/refs?service=git-upload-pack";
        let (mut body, at) = https(&format!("{}{tail}", self.0), None).ok()?;
        let greeting = greeted(&mut body).ok()?;
        let Some(request) = ask(&greeting) else {
            return Some((greeting, body));
        };
        // where the server is, past its redirects
        let server = format!("{}/git-upload-pack", at.strip_suffix(tail).unwrap_or(&self.0));
        Some((greeting, https(&server, Some(&request)).ok()?.0))
    }
}

impl Repo {
    /// The repository at a `file://`, `https://` or SSH URL.
    pub(super) fn new(url: &str) -> Repo {
        let local = url.starts_with("file://").then(|| Local::open(&file_path(url))).flatten();
        Repo { url: url.to_owned(), local, remote: transport(url), refs: None, objects: HashMap::new() }
    }

    fn ls_refs(&self) -> Option<Vec<Ref>> {
        let arguments: Vec<String> =
            ["peel", "ref-prefix HEAD", "ref-prefix refs/heads/", "ref-prefix refs/tags/"].map(String::from).into();
        let ask = |g: &Greeting| matches!(g, Greeting::V2).then(|| command("ls-refs", &arguments));
        match self.remote.as_ref()?.ask(&ask)? {
            (Greeting::V0 { refs, .. }, _) => Some(refs),
            (Greeting::V2, mut answer) => listed(&mut answer).ok(),
        }
    }

    /// Has the objects of `wants`, of depth 1 if `shallow`.
    fn want(&mut self, wants: &[String], shallow: bool) -> Option<()> {
        // version 0's server is asked for no depth it does not know
        let deepens = |can: &str| shallow && can.contains(" shallow ");
        let ask = |g: &Greeting| {
            Some(match g {
                Greeting::V2 => {
                    let mut arguments: Vec<String> = ["ofs-delta", "no-progress"].map(String::from).into();
                    arguments.extend(wants.iter().map(|w| format!("want {w}")));
                    arguments.extend(shallow.then(|| "deepen 1".to_owned()));
                    arguments.push("done".to_owned());
                    command("fetch", &arguments)
                }
                Greeting::V0 { can, .. } => request(wants, can, deepens(can)),
            })
        };
        let pack = match self.remote.as_ref()?.ask(&ask)? {
            (Greeting::V2, mut answer) => sent(&mut answer),
            (Greeting::V0 { can, .. }, mut answer) => answered(&mut answer, &can, deepens(&can)),
        };
        unpack(&pack.ok()?, &mut self.objects).ok()
    }

    /// HEAD and the refs, in the order `git ls-remote` lists them; None if the
    /// repository cannot be read.
    pub(super) fn refs(&mut self) -> Option<&[Ref]> {
        if self.refs.is_none() {
            let refs = if self.url.starts_with("file://") {
                let local = self.local.as_ref()?;
                let refs = local.refs().into_iter().map(|(name, id)| {
                    let (mut at, mut peeled) = (id.clone(), None);
                    // a chain of tags, each the object its name says, and so no loop
                    let tag = |at: &str| local.object(at, 0).filter(|o| o.kind == TAG && name_of(o.kind, &o.data) == at);
                    while let Some(to) = tag(&at).and_then(|o| tagged(&o.data)) {
                        at = to;
                        peeled = Some(at.clone());
                    }
                    Ref { name: String::from_utf8_lossy(&name).into_owned(), id, peeled }
                });
                refs.collect()
            } else {
                self.ls_refs()?
            };
            self.refs = Some(refs);
        }
        self.refs.as_deref()
    }

    fn get(&mut self, name: &str) -> Option<&Object> {
        if !self.objects.contains_key(name) {
            let o = self.local.as_ref()?.object(name, 0)?;
            if name_of(o.kind, &o.data) != name {
                return None;
            }
            self.objects.insert(name.to_owned(), o);
        }
        self.objects.get(name)
    }

    /// The tree of the commit `name` or of the commit a tag of this name points to.
    fn tree_of(&mut self, name: &str) -> Option<String> {
        let mut at = name.to_owned();
        for _ in 0..10 {
            let o = self.get(&at)?;
            match o.kind {
                COMMIT => return header(&o.data, b"tree "),
                TAG => at = tagged(&o.data)?,
                _ => return None,
            }
        }
        None
    }

    /// Has the objects of commit, fetched once; whether it did.
    pub(super) fn fetch(&mut self, commit: &str) -> bool {
        if self.tree_of(commit).is_some() {
            return true;
        }
        if self.url.starts_with("file://") {
            return false;
        }
        self.want(&[commit.to_owned()], true);
        if self.tree_of(commit).is_some() {
            return true;
        }
        // a server that gives no commit by name: all its branches and tags
        let Some(refs) = self.refs() else {
            return false;
        };
        let mut wants: Vec<String> =
            refs.iter().filter(|r| r.name.starts_with("refs/heads/") || r.name.starts_with("refs/tags/")).map(|r| r.id.clone()).collect();
        wants.sort_unstable();
        wants.dedup();
        if !wants.is_empty() {
            let _ = self.want(&wants, false); // if not, there is no commit
        }
        self.tree_of(commit).is_some()
    }

    /// The entries of a tree: mode, name, object.
    fn entries(&mut self, tree: &str) -> Option<Vec<TreeEntry>> {
        let len = tree.len() / 2;
        let o = self.get(tree).filter(|o| o.kind == TREE)?;
        let mut rest = &o.data[..];
        let mut out = Vec::new();
        while !rest.is_empty() {
            let space = rest.iter().position(|&c| c == b' ')?;
            let nul = rest.iter().position(|&c| c == 0)?;
            let id = hex(rest.get(nul + 1..nul + 1 + len)?);
            let mode = std::str::from_utf8(&rest[..space]).ok().and_then(|m| u32::from_str_radix(m, 8).ok())?;
            out.push((mode, rest.get(space + 1..nul)?.to_vec(), id));
            rest = &rest[nul + 1 + len..];
        }
        Some(out)
    }

    /// The type bits of a directory and of a regular file.
    pub(super) const TREE_MODE: u32 = 0o040000;
    pub(super) const FILE_MODE: u32 = 0o100000;

    pub(super) fn kind(mode: u32) -> u32 {
        mode & 0o170000
    }

    /// The mode and object at path of a commit that was fetched: Err if a
    /// tree of it cannot be read, None if there is nothing there.
    pub(super) fn find(&mut self, commit: &str, path: &str) -> Result<Option<(u32, String)>, ()> {
        let mut at = (Self::TREE_MODE, self.tree_of(commit).ok_or(())?);
        for part in path.split('/') {
            if Self::kind(at.0) != Self::TREE_MODE {
                return Ok(None);
            }
            let entries = self.entries(&at.1).ok_or(())?;
            match entries.into_iter().find(|(_, name, _)| name == part.as_bytes()) {
                Some((mode, _, id)) => at = (mode, id),
                None => return Ok(None),
            }
        }
        Ok(Some(at))
    }

    pub(super) fn blob(&mut self, name: &str) -> Option<Vec<u8>> {
        self.get(name).filter(|o| o.kind == BLOB).map(|o| o.data.clone())
    }

    /// The names of the files directly in the tree `of` names: the commit's
    /// root, or its directory `dir`; None if that is no directory.
    pub(super) fn files(&mut self, commit: &str, dir: Option<&str>) -> Option<Vec<Vec<u8>>> {
        let tree = match dir {
            None => self.tree_of(commit)?,
            Some(dir) => self.find(commit, dir).ok()?.filter(|(mode, _)| Self::kind(*mode) == Self::TREE_MODE)?.1,
        };
        Some(
            self.entries(&tree)?.into_iter().filter(|(mode, _, _)| Self::kind(*mode) == Self::FILE_MODE).map(|(_, name, _)| name).collect(),
        )
    }
}

/// The value of an object's header line.
fn header(data: &[u8], key: &[u8]) -> Option<String> {
    let value = data.split(|&c| c == b'\n').take_while(|l| !l.is_empty()).find_map(|l| l.strip_prefix(key))?;
    String::from_utf8(value.to_vec()).ok().filter(|v| is_name(v))
}

/// What an annotated tag points to.
fn tagged(data: &[u8]) -> Option<String> {
    header(data, b"object ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    fn deflate(data: &[u8]) -> Vec<u8> {
        let mut z = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        z.write_all(data).unwrap();
        z.finish().unwrap()
    }

    /// A blob, a delta on it by offset, and one on that by name.
    fn pack() -> (Vec<u8>, [String; 3]) {
        let texts: [&[u8]; 3] = [b"hello", b"hello!", b"hello!?"];
        let names = texts.map(|t| name_of(BLOB, t));
        let mut pack = b"PACK\0\0\0\x02\0\0\0\x03".to_vec();
        let first = pack.len();
        pack.push(0x30 | 5);
        pack.extend(deflate(texts[0]));
        // copy 5 from 0, then add one byte
        let delta = [5, 6, 0x90, 5, 1, b'!'];
        let second = pack.len();
        pack.push(0x60 | delta.len() as u8);
        pack.push((second - first) as u8);
        pack.extend(deflate(&delta));
        let delta = [6, 7, 0x90, 6, 1, b'?'];
        pack.push(0x70 | delta.len() as u8);
        pack.extend((0..20).map(|i| u8::from_str_radix(&names[1][2 * i..2 * i + 2], 16).unwrap()));
        pack.extend(deflate(&delta));
        (pack, names)
    }

    /// A loose tag that names itself, under a name its contents do not have.
    #[test]
    fn peels_no_tag_that_names_itself() {
        let dir = std::env::temp_dir().join(format!("manyan-tlasm-tag{}", std::process::id()));
        let name = "1".repeat(40);
        fs::create_dir_all(dir.join("refs/tags")).unwrap();
        fs::create_dir_all(dir.join("objects").join(&name[..2])).unwrap();
        fs::write(dir.join("HEAD"), "ref: refs/heads/main\n").unwrap();
        fs::write(dir.join("refs/tags/v1"), &name).unwrap();
        let body = format!("object {name}\ntype tag\n");
        let object = format!("tag {}\0{body}", body.len());
        fs::write(dir.join("objects").join(&name[..2]).join(&name[2..]), deflate(object.as_bytes())).unwrap();
        let mut repo = Repo::new(&format!("file://{}", dir.display()));
        let peeled: Vec<_> = repo.refs().unwrap().iter().map(|r| r.peeled.clone()).collect();
        fs::remove_dir_all(dir).unwrap();
        assert_eq!(peeled, [None]);
    }

    #[test]
    fn unpacks_deltas() {
        let (pack, names) = pack();
        let mut objects = HashMap::new();
        unpack(&pack, &mut objects).unwrap();
        assert_eq!(objects[&names[2]].data, b"hello!?");
        assert_eq!(objects.len(), 3);
    }

    /// Every truncation is refused, and no corruption panics.
    #[test]
    fn refuses_broken_packs() {
        let (pack, _) = pack();
        for n in 0..pack.len() {
            assert!(unpack(&pack[..n], &mut HashMap::new()).is_err(), "{n}");
        }
        for i in 0..pack.len() {
            for flip in [1, 0x10, 0x80, 0xff] {
                let mut bad = pack.clone();
                bad[i] ^= flip;
                let _ = unpack(&bad, &mut HashMap::new());
            }
        }
        // more objects than it holds, a delta with no base, one too large
        let mut bad = pack.clone();
        bad[8..12].copy_from_slice(&u32::MAX.to_be_bytes());
        assert!(unpack(&bad, &mut HashMap::new()).is_err());
        let mut alone = b"PACK\0\0\0\x02\0\0\0\x01\x76".to_vec();
        alone.extend([0; 20]);
        alone.extend(deflate(&[1, 1, 1, b'x', 0, 0]));
        assert!(unpack(&alone, &mut HashMap::new()).is_err());
        assert!(apply(b"a", &[1, 0xff, 0xff, 0xff, 0xff, 0x7f]).is_err());
    }

    #[test]
    fn reads_no_broken_packet() {
        for bad in [&b"zzzz"[..], b"0002", b"0003", b"fff0x", b"000bERR no\n", b""] {
            assert!(listed(&mut &bad[..]).is_err());
            assert!(sent(&mut &bad[..]).is_err());
            assert!(greeted(&mut &bad[..]).is_err());
        }
    }
}
